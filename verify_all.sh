#!/usr/bin/env bash
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
#
# Complete read-only clean-room verification pipeline:
#   0. Pre-run MANIFEST.sha256 LF-only framing, lexical normpath symlink rejection,
#      exact regular-file & directory inventory (rejects unexpected empty directories),
#      strict file/dir permission check (rejects world-writable/special modes),
#      < 10,000,000 bytes (10 MB) size check, optional EXPECTED_MANIFEST_SHA256 anchor, and direct Python
#      O_NONBLOCK|O_NOFOLLOW SHA-256 verification (rejects FIFOs)
#   1. Layer 1: Pure Zero-Mathlib Lean 4.36.0 across 3 independent proof kernels in 4 runs
#               (lake --wfail build, leanchecker --fresh, nanoda_bin, con-ron --verified)
#   2. Layer 2: Dual independent verifiers (with empty-stderr enforcement):
#               (a) C++17 overflow-checked 128-bit exact rational verifier
#                   (-O3 == ASan/UBSan -fno-sanitize-recover=all == receipt)
#               (b) Python exact Fraction + Z3 SMT-LRA verifier (== receipt)
#   3. Layer 3: 80-control adversarial tamper, overflow, hygiene, & consistency suite
#   4. Layer 4: 2/2 bit-exact deterministic Tectonic PDF reproducibility & 0-warning check
#   5. Post-run MANIFEST.sha256 inventory, O_NONBLOCK|O_NOFOLLOW hash, & INIT==FINAL continuity
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
if [ -n "${PYTHON_BIN:-}" ] && [ -x "$PYTHON_BIN" ]; then
  PY="$PYTHON_BIN"
elif [ -x "$HOME/venvs/math/bin/python3" ]; then
  PY="$HOME/venvs/math/bin/python3"
else
  PY="python3"
fi

resolve_tectonic() {
  if [ -n "${TECTONIC_BIN:-}" ] && [ -x "$TECTONIC_BIN" ]; then
    echo "$TECTONIC_BIN"
    return 0
  fi
  if command -v tectonic >/dev/null 2>&1; then
    command -v tectonic
    return 0
  fi
  if [ -x "$HOME/.local/bin/tectonic" ]; then
    echo "$HOME/.local/bin/tectonic"
    return 0
  fi
  echo "ERROR: Could not locate tectonic binary." >&2
  exit 1
}

resolve_cxx() {
  if [ -n "${CXX_BIN:-}" ] && [ -x "$CXX_BIN" ]; then
    echo "$CXX_BIN"
    return 0
  fi
  if command -v clang++ >/dev/null 2>&1; then
    command -v clang++
    return 0
  fi
  if command -v g++ >/dev/null 2>&1; then
    command -v g++
    return 0
  fi
  echo "ERROR: Could not locate C++17 compiler (clang++ or g++)." >&2
  exit 1
}

sha256_regular_file() {
  local target_file="$1"
  "$PY" -O -B - "$target_file" << 'PYEOF'
import hashlib, os, stat, sys
p = sys.argv[1]
lst = os.lstat(p)
if not stat.S_ISREG(lst.st_mode) or stat.S_ISLNK(lst.st_mode):
    raise RuntimeError(f"Not a regular non-symlink file: {p}")
flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
fd = os.open(p, flags)
try:
    st = os.fstat(fd)
    if not stat.S_ISREG(st.st_mode):
        raise RuntimeError(f"Opened fd is not a regular file: {p}")
    h = hashlib.sha256()
    while True:
        chunk = os.read(fd, 65536)
        if not chunk:
            break
        h.update(chunk)
finally:
    os.close(fd)
print(h.hexdigest())
PYEOF
}

verify_manifest_and_inventory() {
  local target_root="$1"

  "$PY" -O -B - "$target_root" << 'PYEOF'
import hashlib, os, pathlib, re, stat, sys

def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)

def check_safe_mode(st_mode, path_obj, is_dir):
    perm = stat.S_IMODE(st_mode)
    require((perm & 0o7002) == 0,
            f"Unsafe world-writable or special mode ({oct(perm)}) on {path_obj}")
    if is_dir:
        require((perm & 0o500) == 0o500,
                f"Directory lacks owner read/traverse bits ({oct(perm)}): {path_obj}")
    else:
        require((perm & 0o400) == 0o400,
                f"File lacks owner read bit ({oct(perm)}): {path_obj}")

def read_regular_file_bytes(path_obj):
    lst = os.lstat(path_obj)
    require(stat.S_ISREG(lst.st_mode) and not stat.S_ISLNK(lst.st_mode),
            f"Target is not a regular non-symlink file: {path_obj}")
    check_safe_mode(lst.st_mode, path_obj, is_dir=False)
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    fd = os.open(str(path_obj), flags)
    try:
        st = os.fstat(fd)
        require(stat.S_ISREG(st.st_mode), f"Opened fd is not a regular file: {path_obj}")
        chunks = []
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            chunks.append(chunk)
        return b"".join(chunks), st.st_size
    finally:
        os.close(fd)

raw_arg = sys.argv[1]
lexical_root = os.path.normpath(os.path.abspath(raw_arg))
rst = os.lstat(lexical_root)
require(stat.S_ISDIR(rst.st_mode) and not stat.S_ISLNK(rst.st_mode),
        f"Target root is not a real non-symlink directory: {lexical_root}")
check_safe_mode(rst.st_mode, lexical_root, is_dir=True)
root = pathlib.Path(lexical_root)

manifest_path = root / "MANIFEST.sha256"
manifest_bytes, manifest_size = read_regular_file_bytes(manifest_path)

manifest_sha = hashlib.sha256(manifest_bytes).hexdigest()
expected_anchor = os.environ.get("EXPECTED_MANIFEST_SHA256", "").strip()
if expected_anchor:
    require(manifest_sha == expected_anchor,
            f"MANIFEST.sha256 anchor mismatch: got {manifest_sha} expected {expected_anchor}")

require(len(manifest_bytes) > 0, "Empty MANIFEST.sha256")
require(b"\r" not in manifest_bytes, "Non-LF CR character forbidden in MANIFEST.sha256")
require(manifest_bytes.endswith(b"\n"), "MANIFEST.sha256 must be LF-terminated")

manifest_text = manifest_bytes.decode("utf-8")
FORBIDDEN_SEPS = ("\x0b", "\x0c", "\x1c", "\x1d", "\x1e", "\x85", "\u2028", "\u2029")
for sep in FORBIDDEN_SEPS:
    require(sep not in manifest_text, f"Non-LF line separator {sep!r} forbidden in MANIFEST.sha256")

raw_lines = manifest_text[:-1].split("\n")
require(len(raw_lines) > 0, "Empty MANIFEST.sha256")

line_pat = re.compile(r"^([0-9a-f]{64})  ([^\x00-\x1f\x7f]+)$")
listed = []
expected_digests = {}
expected_dirs = set()
for idx, ln in enumerate(raw_lines, 1):
    require(len(ln) > 0, f"Blank line forbidden in MANIFEST.sha256 at line {idx}")
    m = line_pat.match(ln)
    require(m is not None, f"Malformed MANIFEST.sha256 line {idx}: {ln!r}")
    digest_hex, rel = m.group(1), m.group(2)
    require(not rel.startswith("/") and not rel.endswith("/") and "//" not in rel,
            f"Unsafe path in MANIFEST.sha256 line {idx}: {rel!r}")
    require(rel != "-", f"Forbidden dash relative path '-' in MANIFEST.sha256 line {idx}")
    parts = pathlib.PurePosixPath(rel).parts
    require(len(parts) > 0, f"Empty path components in MANIFEST.sha256 line {idx}")
    for comp in parts:
        require(comp not in (".", "..", "-") and not comp.startswith("-"),
                f"Unsafe path component {comp!r} in MANIFEST.sha256 line {idx}: {rel!r}")
    require(rel != "MANIFEST.sha256", "MANIFEST.sha256 must not list itself")
    listed.append(rel)
    require(rel not in expected_digests, f"Duplicate file entry in MANIFEST.sha256: {rel!r}")
    expected_digests[rel] = digest_hex
    for k in range(1, len(parts)):
        expected_dirs.add("/".join(parts[:k]))

require(listed == sorted(listed), "MANIFEST.sha256 entries are not canonically sorted")

def on_walk_error(err):
    raise RuntimeError(f"Filesystem traversal error during manifest audit: {err}")

actual = []
actual_dirs = set()
total_bytes = manifest_size
for dirpath, dirnames, filenames in os.walk(root, onerror=on_walk_error, followlinks=False):
    dp = pathlib.Path(dirpath)
    for dname in list(dirnames):
        full_d = dp / dname
        dst = os.lstat(full_d)
        require(stat.S_ISDIR(dst.st_mode) and not stat.S_ISLNK(dst.st_mode),
                f"Forbidden non-directory or symlink directory in release bundle: {full_d}")
        check_safe_mode(dst.st_mode, full_d, is_dir=True)
        actual_dirs.add(full_d.relative_to(root).as_posix())
    for fname in filenames:
        full_f = dp / fname
        fst = os.lstat(full_f)
        require(stat.S_ISREG(fst.st_mode) and not stat.S_ISLNK(fst.st_mode),
                f"Forbidden symlink or non-regular file in release bundle: {full_f}")
        check_safe_mode(fst.st_mode, full_f, is_dir=False)
        rel = full_f.relative_to(root).as_posix()
        if rel == "MANIFEST.sha256":
            continue
        actual.append(rel)
        total_bytes += fst.st_size

require(total_bytes < 10_000_000, f"Release bundle exceeds 10,000,000-byte (10 MB) limit: {total_bytes} bytes")

unexpected_dirs = sorted(actual_dirs - expected_dirs)
require(not unexpected_dirs, f"Unexpected empty or unlisted directory(ies) in release bundle: {unexpected_dirs}")

actual.sort()
nested_sha = [
    rel for rel in actual
    if rel.lower().endswith(".sha256") or pathlib.Path(rel).name.lower().startswith("manifest")
]
require(not nested_sha, f"Unexpected nested SHA/manifest file(s): {nested_sha}")
require(listed == actual,
        f"MANIFEST.sha256 inventory mismatch: unlisted={sorted(set(actual) - set(listed))}, "
        f"missing={sorted(set(listed) - set(actual))}")

mismatches = []
for rel in listed:
    full_f = root / rel
    raw, _ = read_regular_file_bytes(full_f)
    got = hashlib.sha256(raw).hexdigest()
    exp = expected_digests[rel]
    if got != exp:
        print(f"{rel}: FAILED", file=sys.stderr)
        mismatches.append((rel, exp, got))
require(not mismatches, f"SHA-256 verification FAILED for {len(mismatches)} file(s): {[x[0] for x in mismatches]}")

print(f"MANIFEST_EXACT_INVENTORY_OK: {len(actual)}/{len(actual)} regular files, {len(actual_dirs)} dirs, {total_bytes} bytes (< 10,000,000 bytes / 10 MB), 0 unlisted, 0 empty dirs, 0 unsafe modes, 0 duplicates, 0 symlinks, 0 FIFOs, 0 nested manifests")
PYEOF
}

if [ "${1:-}" = "--check-manifest-only" ]; then
  shift
  TARGET_DIR="${1:-$ROOT}"
  verify_manifest_and_inventory "$TARGET_DIR"
  exit 0
fi

TMP_BASE="$(cd "${TMPDIR:-/tmp}" && pwd -P)"
TMP_WORK="$(mktemp -d "$TMP_BASE/qm_verify_all.XXXXXX")"
TMP_WORK="$(cd "$TMP_WORK" && pwd -P)"
case "$TMP_WORK" in
  "$TMP_BASE"/*) ;;
  *) echo "ERROR: Resolved temp workspace $TMP_WORK escapes $TMP_BASE" >&2; exit 1 ;;
esac
trap 'rm -rf "$TMP_WORK"' EXIT

echo "=== [0/5] Pre-run MANIFEST.sha256 hash & exact inventory verification ==="
verify_manifest_and_inventory "$ROOT"
INIT_MANIFEST_SHA256="$(sha256_regular_file "$ROOT/MANIFEST.sha256")"

echo "=== [1/5] Layer 1: Pure Zero-Mathlib Lean 4.36.0 verification (3 kernels / 4 runs) ==="
PYTHON_BIN="$PY" bash "$ROOT/lean/verify_lean.sh"

echo "=== [2/5] Layer 2: Dual independent verifiers (C++17 -O3/ASan+UBSan & Python Fraction/Z3) ==="
CXX="$(resolve_cxx)"
"$CXX" -std=c++17 -O3 -Wall -Wextra -Werror \
  "$ROOT/verifiers/verify_exact_cpp.cpp" -o "$TMP_WORK/verify_qm_o3"
"$CXX" -std=c++17 -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -Wall -Wextra -Werror \
  "$ROOT/verifiers/verify_exact_cpp.cpp" -o "$TMP_WORK/verify_qm_san"

"$TMP_WORK/verify_qm_o3" "$ROOT/receipts/certificates/quantile_matching_cert.json" \
  > "$TMP_WORK/cpp_o3.json" 2> "$TMP_WORK/cpp_o3.err"
if [ -s "$TMP_WORK/cpp_o3.err" ]; then
  echo "ERROR: C++17 -O3 verifier wrote unexpected stderr:" >&2
  cat "$TMP_WORK/cpp_o3.err" >&2
  exit 1
fi
"$TMP_WORK/verify_qm_san" "$ROOT/receipts/certificates/quantile_matching_cert.json" \
  > "$TMP_WORK/cpp_san.json" 2> "$TMP_WORK/cpp_san.err"
if [ -s "$TMP_WORK/cpp_san.err" ]; then
  echo "ERROR: C++17 ASan/UBSan verifier wrote unexpected stderr:" >&2
  cat "$TMP_WORK/cpp_san.err" >&2
  exit 1
fi
cmp -s "$TMP_WORK/cpp_o3.json" "$TMP_WORK/cpp_san.json" \
  || { echo "ERROR: C++17 -O3 and ASan/UBSan outputs differ!" >&2; exit 1; }
cmp -s "$TMP_WORK/cpp_o3.json" "$ROOT/receipts/verifiers/cpp17_exact_summary.json" \
  || { echo "ERROR: Fresh C++17 output does not match archived receipt!" >&2; exit 1; }
echo "LAYER2B_CPP17_O3_EQ_ASAN_UBSAN_AND_RECEIPT_EMPTY_STDERR: PASS"

OMP_NUM_THREADS="${OMP_NUM_THREADS:-2}" "$PY" -O -B "$ROOT/verifiers/verify_exact_python.py" \
  "$ROOT/receipts/certificates/quantile_matching_cert.json" \
  > "$TMP_WORK/py_z3_out.json" 2> "$TMP_WORK/py_z3.err"
if [ -s "$TMP_WORK/py_z3.err" ]; then
  echo "ERROR: Python+Z3 verifier wrote unexpected stderr:" >&2
  cat "$TMP_WORK/py_z3.err" >&2
  exit 1
fi
cmp -s "$TMP_WORK/py_z3_out.json" "$ROOT/receipts/verifiers/python_z3_summary.json" \
  || { echo "ERROR: Fresh Python+Z3 output does not match archived receipt!" >&2; exit 1; }
echo "LAYER2A_PYTHON_FRACTION_Z3_EQ_RECEIPT_EMPTY_STDERR: PASS"

echo "=== [3/5] Layer 3: 80-control adversarial tamper, overflow, hygiene, & consistency suite ==="
OMP_NUM_THREADS="${OMP_NUM_THREADS:-2}" "$PY" -O -B "$ROOT/audit/tamper_suite.py" \
  --bundle-root "$ROOT" \
  --out-json "$TMP_WORK/tamper_summary.json"

echo "=== [4/5] Layer 4: 2/2 bit-exact deterministic Tectonic PDF & 0-warning check ==="
TECTONIC="$(resolve_tectonic)"
mkdir -p "$TMP_WORK/pdf1" "$TMP_WORK/pdf2"
cp "$ROOT/paper/quantile_matching_impossibility.tex" "$TMP_WORK/pdf1/"
cp "$ROOT/paper/quantile_matching_impossibility.tex" "$TMP_WORK/pdf2/"

(cd "$TMP_WORK/pdf1" && TZ=UTC SOURCE_DATE_EPOCH=1798243200 "$TECTONIC" -X compile --reruns 2 --keep-logs quantile_matching_impossibility.tex) \
  > "$TMP_WORK/tectonic_run1_stdout.log" 2>&1
(cd "$TMP_WORK/pdf2" && TZ=UTC SOURCE_DATE_EPOCH=1798243200 "$TECTONIC" -X compile --reruns 2 --keep-logs quantile_matching_impossibility.tex) \
  > "$TMP_WORK/tectonic_run2_stdout.log" 2>&1

cmp -s "$TMP_WORK/pdf1/quantile_matching_impossibility.pdf" "$TMP_WORK/pdf2/quantile_matching_impossibility.pdf" \
  || { echo "ERROR: Tectonic PDF builds 1 and 2 are NOT bit-exact!" >&2; exit 1; }
cmp -s "$TMP_WORK/pdf1/quantile_matching_impossibility.pdf" "$ROOT/paper/quantile_matching_impossibility.pdf" \
  || { echo "ERROR: Fresh Tectonic PDF does NOT match archived paper/quantile_matching_impossibility.pdf!" >&2; exit 1; }

for logf in \
  "$TMP_WORK/tectonic_run1_stdout.log" \
  "$TMP_WORK/tectonic_run2_stdout.log" \
  "$TMP_WORK/pdf1/quantile_matching_impossibility.log" \
  "$TMP_WORK/pdf2/quantile_matching_impossibility.log"; do
  set +e
  grep -iE 'warning:|overfull|underfull|undefined reference|multiply-defined|rerun to get' "$logf"
  grc=$?
  set -e
  if [ "$grc" -eq 0 ]; then
    echo "ERROR: LaTeX/Tectonic warning or box issue detected in $logf" >&2
    exit 1
  elif [ "$grc" -ne 1 ]; then
    echo "ERROR: grep failed (rc=$grc) while inspecting $logf" >&2
    exit 1
  fi
done
PDF_SHA="$(sha256_regular_file "$ROOT/paper/quantile_matching_impossibility.pdf")"
echo "PDF_REPRODUCIBILITY_2OF2_BIT_EXACT_ZERO_WARNINGS: PASS (sha256=$PDF_SHA)"

echo "=== [5/5] Post-run MANIFEST.sha256 hash, continuity, & exact inventory verification ==="
verify_manifest_and_inventory "$ROOT"
FINAL_MANIFEST_SHA256="$(sha256_regular_file "$ROOT/MANIFEST.sha256")"
if [ "$INIT_MANIFEST_SHA256" != "$FINAL_MANIFEST_SHA256" ]; then
  echo "ERROR: MANIFEST.sha256 changed during read-only run ($INIT_MANIFEST_SHA256 != $FINAL_MANIFEST_SHA256)" >&2
  exit 1
fi
echo "MANIFEST_DIGEST_CONTINUITY_OK: $FINAL_MANIFEST_SHA256"
echo "=== ALL VERIFICATION GATES PASSED (100% READ-ONLY CLEAN-ROOM REPLAY) ==="
