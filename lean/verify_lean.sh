#!/usr/bin/env bash
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
#
# Read-only multi-kernel Lean 4.36.0 verification harness (3 independent kernels / 4 runs):
#   Run 1: Official Lean 4.36.0 kernel (lake --wfail build QuantileMatching)
#          + strict 32-theorem #print axioms gate ({propext, Classical.choice, Quot.sound})
#   Run 2: Fresh official Lean 4.36.0 kernel replay (leanchecker --fresh -v)
#          + strict structural NDJSON export coverage gate
#   Run 3: Independent Rust kernel (nanoda_bin, strict 3-axiom allowlist)
#   Run 4: Independent verified Rust kernel (con-ron --verified --jobs=2)
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
BUNDLE_ROOT="$(cd "$SCRIPT_DIR/.." && pwd -P)"
OUT_DIR="${1:-}"
PYTHON_BIN="${PYTHON_BIN:-python3}"

resolve_toolchain() {
  if [ -n "${LEAN_TOOLCHAIN_BIN:-}" ] && [ -x "${LEAN_TOOLCHAIN_BIN}/lean" ]; then
    echo "$LEAN_TOOLCHAIN_BIN"
    return 0
  fi
  local candidate="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
  if [ -x "$candidate/lean" ]; then
    echo "$candidate"
    return 0
  fi
  if command -v lean >/dev/null 2>&1; then
    dirname "$(command -v lean)"
    return 0
  fi
  echo "ERROR: Could not locate Lean 4.36.0 toolchain binaries." >&2
  exit 1
}

TOOLCHAIN="$(resolve_toolchain)"
for tool in lean lake leanchecker leanexport nanoda_bin con-ron; do
  if [ ! -x "$TOOLCHAIN/$tool" ]; then
    echo "ERROR: Required kernel tool missing or not executable: $TOOLCHAIN/$tool" >&2
    exit 1
  fi
done

TMP_BASE="$(cd "${TMPDIR:-/tmp}" && pwd -P)"
TMP_WORK="$(mktemp -d "$TMP_BASE/qm_lean_verify.XXXXXX")"
TMP_WORK="$(cd "$TMP_WORK" && pwd -P)"
case "$TMP_WORK" in
  "$TMP_BASE"/*) ;;
  *) echo "ERROR: Resolved temp workspace $TMP_WORK escapes $TMP_BASE" >&2; exit 1 ;;
esac
trap 'rm -rf "$TMP_WORK"' EXIT

if [ -n "$OUT_DIR" ]; then
  mkdir -p "$OUT_DIR"
  OUT="$(cd "$OUT_DIR" && pwd -P)"
else
  OUT="$TMP_WORK/receipts"
  mkdir -p "$OUT"
fi

# Snapshot source tree before run to prove read-only immutability
(cd "$SCRIPT_DIR" && find . -maxdepth 4 -not -path './.lake/*' -not -path './.lake' -type f | LC_ALL=C sort | xargs shasum -a 256) > "$TMP_WORK/src_before.sha256"

# Copy clean source files into isolated temporary workspace
WORK="$TMP_WORK/lean_proj"
mkdir -p "$WORK/QuantileMatching"
cp "$SCRIPT_DIR/lean-toolchain" "$WORK/"
cp "$SCRIPT_DIR/lakefile.toml" "$WORK/"
cp "$SCRIPT_DIR/lake-manifest.json" "$WORK/"
cp "$SCRIPT_DIR/QuantileMatching.lean" "$WORK/"
cp "$SCRIPT_DIR/CheckAxioms.lean" "$WORK/"
cp "$SCRIPT_DIR"/QuantileMatching/*.lean "$WORK/QuantileMatching/"

: > "$OUT/summary.log"

echo "=== [1/5] Run 1 — Official Lean 4.36.0 kernel (lake --wfail build) ==="
EXPECTED_LEAN_VER="$(sed -E 's/^.*:v?([0-9.]+).*$/\1/' "$SCRIPT_DIR/lean-toolchain" | tr -d '[:space:]')"
"$TOOLCHAIN/lean" --version | tee "$OUT/toolchain.log"
# Record external proof-checker binary digests (non-invasive, logged only into $OUT)
(for t in lean leanchecker leanexport nanoda_bin con-ron; do
  shasum -a 256 "$TOOLCHAIN/$t" | awk -v name="$t" '{print $1 "  " name}'
done) > "$OUT/tool_digests.log"
ACTUAL_LEAN_VER="$(sed -nE 's/^Lean \(version ([^,]+),.*$/\1/p' "$OUT/toolchain.log" | head -n 1)"
if [ "$ACTUAL_LEAN_VER" != "$EXPECTED_LEAN_VER" ]; then
  echo "ERROR: Lean toolchain mismatch! Expected literal version '${EXPECTED_LEAN_VER}', got '${ACTUAL_LEAN_VER}'" >&2
  exit 1
fi
(cd "$WORK" && "$TOOLCHAIN/lake" --wfail build QuantileMatching) 2>&1 | tee "$OUT/lake_build.log"
echo "GATE_1_LAKE_WFAIL_BUILD: PASS" | tee -a "$OUT/summary.log"

echo "=== [2/5] Strict axiom allowlist & duplicate-rejecting CheckAxioms gate ==="
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/lean" CheckAxioms.lean) 2>&1 | tee "$OUT/axioms.log"
"$PYTHON_BIN" -O -B "$BUNDLE_ROOT/verifiers/check_axioms_output.py" "$OUT/axioms.log"
echo "GATE_2_AXIOMS_STRICT: PASS" | tee -a "$OUT/summary.log"

echo "=== [3/5] Run 2 — Fresh official Lean 4.36.0 kernel replay (leanchecker --fresh) ==="
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/leanchecker" --fresh -v QuantileMatching) 2>&1 | tee "$OUT/leanchecker_fresh.log"
echo "GATE_3_LEANCHECKER_FRESH: PASS" | tee -a "$OUT/summary.log"

TARGETS=(
  QuantileMatching.exists_unique_quantileRep
  QuantileMatching.quantileRep_weakPref_iff
  QuantileMatching.master_impossibility
  QuantileMatching.impossibility_identical_quantiles
  QuantileMatching.impossibility_heterogeneous_region
  QuantileMatching.impossibility_heterogeneous_4_7_1_7
  QuantileMatching.impossibility_heterogeneous_half_zero
  QuantileMatching.open_problem_2_negative
  QuantileMatching.upper_boundary_third_feasible
  QuantileMatching.ablation_only_B_deviation_feasible
  QuantileMatching.ablation_only_C_deviation_feasible
  QuantileMatching.doubly_stochastic_has_support_perm
  QuantileMatching.positive_zero_quantile_mechanism
  QuantileMatching.doubly_stochastic_has_threshold_perm
  QuantileMatching.positive_small_quantile_mechanism
  QuantileMatching.positive_uniform_three_quarters_mechanism
  QuantileMatching.positive_large_quantile_mechanism
  QuantileMatching.Real.real_dedekind_complete
  QuantileMatching.impossibility_identical_quantiles_real
  QuantileMatching.impossibility_heterogeneous_region_real
  QuantileMatching.open_problem_2_negative_real
  QuantileMatching.upper_boundary_third_feasible_real
  QuantileMatching.positive_zero_quantile_mechanism_real
  QuantileMatching.positive_small_quantile_mechanism_real
  QuantileMatching.positive_large_quantile_mechanism_real
  QuantileMatching.impossibility_identical_quantiles_rat
  QuantileMatching.impossibility_heterogeneous_region_rat
  QuantileMatching.open_problem_2_negative_rat
  QuantileMatching.upper_boundary_third_feasible_rat
  QuantileMatching.positive_zero_quantile_mechanism_rat
  QuantileMatching.positive_small_quantile_mechanism_rat
  QuantileMatching.positive_large_quantile_mechanism_rat
)

echo "=== Exporting declarations via leanexport & checking structural Name-tuple coverage ==="
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/leanexport" QuantileMatching -- "${TARGETS[@]}") > "$TMP_WORK/solution.ndjson"
"$PYTHON_BIN" -O -B "$BUNDLE_ROOT/verifiers/check_ndjson_export.py" "$TMP_WORK/solution.ndjson" "${TARGETS[@]}"

echo "=== [4/5] Run 3 — Independent Rust kernel (nanoda_bin) ==="
cat > "$TMP_WORK/nanoda.json" <<JSONEOF
{
  "export_file_path": "$TMP_WORK/solution.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true,
  "pp_to_stdout": true,
  "print_axioms": true
}
JSONEOF
cat > "$OUT/nanoda.json" <<'JSONEOF'
{
  "export_file_path": "<tmp_work>/solution.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true,
  "pp_to_stdout": true,
  "print_axioms": true
}
JSONEOF
"$TOOLCHAIN/nanoda_bin" "$TMP_WORK/nanoda.json" 2>&1 | tee "$OUT/nanoda.log"
grep -q "with no errors" "$OUT/nanoda.log" || { echo "ERROR: nanoda_bin did not report zero errors" >&2; exit 1; }
echo "GATE_4_NANODA_RUST_KERNEL: PASS" | tee -a "$OUT/summary.log"

echo "=== [5/5] Run 4 — Independent verified Rust kernel (con-ron --verified) ==="
"$TOOLCHAIN/con-ron" --verified --jobs=2 "$TMP_WORK/solution.ndjson" 2>&1 | tee "$OUT/con_ron.log"
grep -q "accepted .* declarations (--verified)" "$OUT/con_ron.log" || { echo "ERROR: con-ron --verified did not accept declarations" >&2; exit 1; }
echo "GATE_5_CON_RON_VERIFIED_KERNEL: PASS" | tee -a "$OUT/summary.log"

# Verify read-only immutability of source Lean tree
(cd "$SCRIPT_DIR" && find . -maxdepth 4 -not -path './.lake/*' -not -path './.lake' -type f | LC_ALL=C sort | xargs shasum -a 256) > "$TMP_WORK/src_after.sha256"
cmp -s "$TMP_WORK/src_before.sha256" "$TMP_WORK/src_after.sha256" || { echo "ERROR: Lean source tree was mutated during verification!" >&2; exit 1; }
echo "POST_CHECK_LEAN_TREE_IMMUTABLE: PASS" | tee -a "$OUT/summary.log"
echo "=== ALL 3 INDEPENDENT LEAN KERNELS ACROSS 4 RUNS PASSED ==="
