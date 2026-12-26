#!/usr/bin/env python3
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
"""80-control adversarial tamper, overflow, parser-harmony, manifest security, and generic release hygiene suite."""
import argparse
import ast
import copy
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import zlib


EXPECTED_THEOREMS = [
    "QuantileMatching.exists_unique_quantileRep",
    "QuantileMatching.quantileRep_weakPref_iff",
    "QuantileMatching.master_impossibility",
    "QuantileMatching.impossibility_identical_quantiles",
    "QuantileMatching.impossibility_heterogeneous_region",
    "QuantileMatching.impossibility_heterogeneous_4_7_1_7",
    "QuantileMatching.impossibility_heterogeneous_half_zero",
    "QuantileMatching.open_problem_2_negative",
    "QuantileMatching.upper_boundary_third_feasible",
    "QuantileMatching.ablation_only_B_deviation_feasible",
    "QuantileMatching.ablation_only_C_deviation_feasible",
    "QuantileMatching.doubly_stochastic_has_support_perm",
    "QuantileMatching.positive_zero_quantile_mechanism",
    "QuantileMatching.doubly_stochastic_has_threshold_perm",
    "QuantileMatching.positive_small_quantile_mechanism",
    "QuantileMatching.positive_uniform_three_quarters_mechanism",
    "QuantileMatching.positive_large_quantile_mechanism",
    "QuantileMatching.Real.real_dedekind_complete",
    "QuantileMatching.impossibility_identical_quantiles_real",
    "QuantileMatching.impossibility_heterogeneous_region_real",
    "QuantileMatching.open_problem_2_negative_real",
    "QuantileMatching.upper_boundary_third_feasible_real",
    "QuantileMatching.positive_zero_quantile_mechanism_real",
    "QuantileMatching.positive_small_quantile_mechanism_real",
    "QuantileMatching.positive_large_quantile_mechanism_real",
    "QuantileMatching.impossibility_identical_quantiles_rat",
    "QuantileMatching.impossibility_heterogeneous_region_rat",
    "QuantileMatching.open_problem_2_negative_rat",
    "QuantileMatching.upper_boundary_third_feasible_rat",
    "QuantileMatching.positive_zero_quantile_mechanism_rat",
    "QuantileMatching.positive_small_quantile_mechanism_rat",
    "QuantileMatching.positive_large_quantile_mechanism_rat",
]

# Generic non-sensitive hygiene patterns (absolute host paths, file URIs, secret headers, drafting tags)
GENERIC_HYGIENE_PATTERNS = [
    ("abs_macos_home", re.compile(r"/Users/[A-Za-z0-9_.-]+")),  # HYGIENE_PATTERN_LITERAL
    ("abs_linux_home", re.compile(r"/home/[A-Za-z0-9_.-]+")),  # HYGIENE_PATTERN_LITERAL
    ("abs_private_tmp", re.compile(r"/private/tmp/|/var/folders/")),  # HYGIENE_PATTERN_LITERAL
    ("abs_win_home", re.compile(r"[A-Za-z]:\\Users\\")),  # HYGIENE_PATTERN_LITERAL
    ("file_uri", re.compile(r"file://")),  # HYGIENE_PATTERN_LITERAL
    ("private_key_header", re.compile(r"BEGIN\s+[A-Z ]*PRIVATE\s+KEY")),  # HYGIENE_PATTERN_LITERAL
    ("token_prefix", re.compile(r"\b(ghp_[A-Za-z0-9]{20,}|xoxb-[A-Za-z0-9-]{10,})\b")),  # HYGIENE_PATTERN_LITERAL
]
DRAFTING_NOTE_PATTERN = re.compile(r"\b(?:Wait|FIXME|XXX):")  # HYGIENE_PATTERN_LITERAL


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def run_cmd(cmd, cwd=None, env=None, timeout=60):
    return subprocess.run(
        cmd,
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=timeout,
    )


def resolve_cxx() -> str:
    for cand in (os.environ.get("CXX_BIN", ""), "clang++", "g++"):
        if cand:
            p = shutil.which(cand)
            if p:
                return p
    raise RuntimeError("Could not locate C++17 compiler")


def extract_pdf_searchable_text(pdf_bytes: bytes) -> str:
    """Extract raw PDF text plus all decompressed FlateDecode stream contents."""
    parts = [pdf_bytes.decode("latin1", errors="ignore")]
    for m in re.finditer(rb"stream\r?\n(.*?)\r?\nendstream", pdf_bytes, re.DOTALL):
        raw = m.group(1)
        try:
            dec = zlib.decompress(raw)
            parts.append(dec.decode("latin1", errors="ignore"))
        except Exception:
            parts.append(raw.decode("latin1", errors="ignore"))
    return "\n".join(parts)


def make_valid_axioms_text() -> str:
    return "\n".join(
        f"'{t}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        for t in EXPECTED_THEOREMS
    ) + "\n"


def make_valid_ndjson_lines():
    return [
        json.dumps({"meta": {"exporter": {"name": "lean4export", "version": "3.1.0"}, "format": {"version": "3.1.0"}, "lean": {"githash": "611c117", "version": "4.36.0"}}}),
        json.dumps({"in": 1, "str": {"pre": 0, "str": "T"}}),
        json.dumps({"in": 2, "str": {"pre": 0, "str": "p"}}),
        json.dumps({"in": 3, "str": {"pre": 0, "str": "propext"}}),
        json.dumps({"ie": 0, "sort": 0}),
        json.dumps({"ie": 1, "bvar": 0}),
        json.dumps({"ie": 2, "forallE": {"name": 2, "type": 0, "body": 0, "binderInfo": "default"}}),
        json.dumps({"ie": 3, "lam": {"name": 2, "type": 0, "body": 1, "binderInfo": "default"}}),
        json.dumps({"axiom": {"name": 3, "levelParams": [], "type": 0, "isUnsafe": False}}),
        json.dumps({"thm": {"name": 1, "levelParams": [], "type": 2, "value": 3, "all": [1]}}),
    ]


def build_valid_manifest_dir(dest: pathlib.Path) -> pathlib.Path:
    dest.mkdir(parents=True, exist_ok=True)
    os.chmod(dest, 0o755)
    sub = dest / "sub"
    sub.mkdir()
    os.chmod(sub, 0o755)
    f1 = dest / "alpha.txt"
    f2 = sub / "beta.txt"
    f1.write_bytes(b"alpha content\n")
    f2.write_bytes(b"beta content\n")
    os.chmod(f1, 0o644)
    os.chmod(f2, 0o644)
    entries = []
    for rel in sorted(["alpha.txt", "sub/beta.txt"]):
        dig = sha256_bytes((dest / rel).read_bytes())
        entries.append(f"{dig}  {rel}")
    mf = dest / "MANIFEST.sha256"
    mf.write_bytes(("\n".join(entries) + "\n").encode("utf-8"))
    os.chmod(mf, 0o644)
    return dest


def main() -> None:
    parser = argparse.ArgumentParser(description="80-control adversarial tamper & release hygiene suite")
    parser.add_argument("--bundle-root", required=True)
    parser.add_argument("--out-json", required=False)
    args = parser.parse_args()

    root = pathlib.Path(args.bundle_root).resolve()
    py = sys.executable
    cxx = resolve_cxx()
    vall = root / "verify_all.sh"
    chk_ax = root / "verifiers/check_axioms_output.py"
    chk_nd = root / "verifiers/check_ndjson_export.py"
    ver_py = root / "verifiers/verify_exact_python.py"
    ver_cpp_src = root / "verifiers/verify_exact_cpp.cpp"
    cert_path = root / "receipts/certificates/quantile_matching_cert.json"

    results = []

    def record(cid: str, ok: bool, detail: str = "") -> None:
        results.append({"id": cid, "passed": bool(ok), "detail": detail})
        if not ok:
            print(f"FAIL [{cid}]: {detail}", file=sys.stderr)

    # =========================================================================
    # Group 1: Release Hygiene & Bundle Integrity (8 controls: 01-08)
    # =========================================================================
    total_bytes = 0
    nested_manifests = []
    for dp, _, fns in os.walk(root, followlinks=False):
        for fn in fns:
            fp = pathlib.Path(dp) / fn
            total_bytes += fp.lstat().st_size
            rel = fp.relative_to(root).as_posix()
            if rel != "MANIFEST.sha256" and (
                rel.lower().endswith(".sha256") or pathlib.Path(rel).name.lower().startswith("manifest")
            ):
                nested_manifests.append(rel)

    record("01_bundle_size_under_10mb", total_bytes < 10_000_000, f"bytes={total_bytes}")
    record("02_no_nested_sha256_or_manifest", len(nested_manifests) == 0, f"nested={nested_manifests}")

    banned_lean_pat = re.compile(r"\b(sorry|admit|native_decide|Float|unsafe|implemented_by|extern)\b")
    lean_hits = []
    for lf in sorted((root / "lean").rglob("*.lean")):
        txt = lf.read_text(encoding="utf-8")
        for idx, ln in enumerate(txt.splitlines(), 1):
            stripped = ln.split("--", 1)[0]
            if banned_lean_pat.search(stripped):
                lean_hits.append(f"{lf.relative_to(root)}:{idx}")
    record("03_lean_zero_sorry_admit_native_decide_float_unsafe", len(lean_hits) == 0, f"hits={lean_hits}")

    # AST check: verify_exact_python.py must not call float() or contain float literals
    py_tree = ast.parse(ver_py.read_text(encoding="utf-8"))
    float_hits = []
    for node in ast.walk(py_tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_hits.append(f"const:{node.lineno}")
        if isinstance(node, ast.Name) and node.id == "float":
            float_hits.append(f"name:{node.lineno}")
    record("04_python_verifier_ast_zero_float", len(float_hits) == 0, f"hits={float_hits}")

    cpp_txt = ver_cpp_src.read_text(encoding="utf-8")
    cpp_float_hits = []
    for idx, ln in enumerate(cpp_txt.splitlines(), 1):
        code = ln.split("//", 1)[0]
        if re.search(r"\b(float|double|long\s+double)\b", code):
            cpp_float_hits.append(f"line:{idx}")
    record("05_cpp_verifier_zero_float_double", len(cpp_float_hits) == 0, f"hits={cpp_float_hits}")

    # Generic non-sensitive hygiene scan across EVERY file (including audit/tamper_suite.py
    # outside its narrowly bounded pattern-literal lines, and raw PDF + decompressed Flate streams)
    hygiene_hits = []
    self_pattern_lines = 0
    for dp, _, fns in os.walk(root, followlinks=False):
        for fn in fns:
            fp = pathlib.Path(dp) / fn
            rel = fp.relative_to(root).as_posix()
            raw = fp.read_bytes()
            if rel == "audit/tamper_suite.py":
                kept = []
                for idx, ln in enumerate(raw.decode("utf-8", errors="ignore").splitlines(), 1):
                    if ln.rstrip().endswith("# HYGIENE_PATTERN_LITERAL") and idx <= 80:
                        self_pattern_lines += 1
                        continue
                    kept.append(ln)
                blob = "\n".join(kept)
            elif rel.endswith(".pdf"):
                blob = extract_pdf_searchable_text(raw)
            else:
                blob = raw.decode("utf-8", errors="ignore")
            for pname, pat in GENERIC_HYGIENE_PATTERNS:
                if pat.search(blob):
                    hygiene_hits.append(f"{rel}:{pname}")
            if DRAFTING_NOTE_PATTERN.search(blob):
                hygiene_hits.append(f"{rel}:drafting_note")
    expected_self_lines = len(GENERIC_HYGIENE_PATTERNS) + 1
    if self_pattern_lines != expected_self_lines:
        hygiene_hits.append(f"audit/tamper_suite.py:unexpected_pattern_line_count({self_pattern_lines}!={expected_self_lines})")
    record("06_generic_hygiene_paths_uris_secrets_drafting_all_files_and_pdf", len(hygiene_hits) == 0, f"hits={hygiene_hits}")

    py_rec = json.loads((root / "receipts/verifiers/python_z3_summary.json").read_text(encoding="utf-8"))
    cpp_rec = json.loads((root / "receipts/verifiers/cpp17_exact_summary.json").read_text(encoding="utf-8"))
    cert_obj = json.loads(cert_path.read_text(encoding="utf-8"))
    chk_ax_txt = (root / "lean/CheckAxioms.lean").read_text(encoding="utf-8")
    all_in_check_axioms = all(t in chk_ax_txt for t in EXPECTED_THEOREMS)
    cross_ok = (
        py_rec["all_checks_passed"] is True
        and cpp_rec["all_checks_passed"] is True
        and cpp_rec.get("rank_vector_enumeration_verified") is True
        and py_rec["symbolic_identical_interval_1_4_to_1_3"] == "UNSAT"
        and len(py_rec["identical_samples"]) == cpp_rec["identical_samples_verified"] == len(cert_obj["identical_quantile_samples"])
        and len(py_rec["heterogeneous_samples"]) == cpp_rec["heterogeneous_samples_verified"] == len(cert_obj["heterogeneous_samples"])
        and all_in_check_axioms
    )
    record("07_receipt_and_theorem_cross_consistency", cross_ok, f"id={cpp_rec['identical_samples_verified']},het={cpp_rec['heterogeneous_samples_verified']}")

    lake_man = json.loads((root / "lean/lake-manifest.json").read_text(encoding="utf-8"))
    tc_txt = (root / "lean/lean-toolchain").read_text(encoding="utf-8").strip()
    record(
        "08_lean_zero_mathlib_and_v4360_toolchain",
        lake_man.get("packages") == [] and tc_txt == "leanprover/lean4:v4.36.0",
        f"packages={lake_man.get('packages')}, tc={tc_txt}",
    )

    with tempfile.TemporaryDirectory(prefix="qm_tamper_") as td_str:
        td = pathlib.Path(td_str)

        # =====================================================================
        # Group 2: Lean Axiom Gate Controls (9 controls: 09-17)
        # =====================================================================
        valid_ax_str = make_valid_axioms_text()
        ax_ok_file = td / "ax_valid.log"
        ax_ok_file.write_bytes(valid_ax_str.encode("utf-8"))
        r = run_cmd([py, "-O", "-B", str(chk_ax), str(ax_ok_file)])
        record("09_axioms_accept_valid_32_theorems", r.returncode == 0, f"rc={r.returncode}")

        def ax_expect_fail(cid: str, payload: bytes) -> None:
            f = td / f"{cid}.log"
            f.write_bytes(payload)
            res = run_cmd([py, "-O", "-B", str(chk_ax), str(f)])
            record(cid, res.returncode != 0, f"rc={res.returncode}")

        ax_expect_fail("10_axioms_reject_sorryAx", valid_ax_str.replace("Quot.sound", "sorryAx").encode("utf-8"))
        ax_expect_fail("11_axioms_reject_ofReduceBool", valid_ax_str.replace("Quot.sound", "Lean.ofReduceBool").encode("utf-8"))
        ax_expect_fail("12_axioms_reject_trustCompiler", valid_ax_str.replace("Quot.sound", "Lean.trustCompiler").encode("utf-8"))
        ax_expect_fail("13_axioms_reject_custom_axiom", valid_ax_str.replace("Quot.sound", "CustomAxiom").encode("utf-8"))
        ax_expect_fail("14_axioms_reject_missing_theorem", "\n".join(valid_ax_str.splitlines()[:-1]).encode("utf-8") + b"\n")
        ax_expect_fail("15_axioms_reject_extra_theorem", (valid_ax_str + "'QuantileMatching.extra' does not depend on any axioms\n").encode("utf-8"))
        ax_expect_fail("16_axioms_reject_duplicate_theorem", (valid_ax_str + valid_ax_str.splitlines()[0] + "\n").encode("utf-8"))
        ax_expect_fail("17_axioms_reject_crlf", valid_ax_str.replace("\n", "\r\n").encode("utf-8"))

        # =====================================================================
        # Group 3: Structural NDJSON Export Controls (10 controls: 18-27)
        # =====================================================================
        base_nd = make_valid_ndjson_lines()

        def run_nd(name: str, payload: bytes, targets):
            f = td / f"{name}.ndjson"
            f.write_bytes(payload)
            return run_cmd([py, "-O", "-B", str(chk_nd), str(f)] + targets)

        r = run_nd("18_nd_valid", ("\n".join(base_nd) + "\n").encode("utf-8"), ["T"])
        record("18_ndjson_accept_valid", r.returncode == 0, f"rc={r.returncode}")

        def nd_expect_fail(cid: str, payload: bytes, targets=None) -> None:
            res = run_nd(cid, payload, targets or ["T"])
            record(cid, res.returncode != 0, f"rc={res.returncode}")

        nd_expect_fail("19_ndjson_reject_missing_meta", ("\n".join(base_nd[1:]) + "\n").encode("utf-8"))
        nd_expect_fail("20_ndjson_reject_bad_axiom", ("\n".join(base_nd).replace('"propext"', '"sorryAx"') + "\n").encode("utf-8"))
        nd_expect_fail("21_ndjson_reject_missing_target", ("\n".join(base_nd) + "\n").encode("utf-8"), ["T", "MissingThm"])
        nd_expect_fail("22_ndjson_reject_duplicate_target", ("\n".join(base_nd) + "\n").encode("utf-8"), ["T", "T"])
        nd_expect_fail("23_ndjson_reject_unresolved_ref", ("\n".join(base_nd).replace('"all": [1]', '"all": [99]') + "\n").encode("utf-8"))
        nd_expect_fail("24_ndjson_reject_bad_expr_ref", ("\n".join(base_nd).replace('"value": 3', '"value": 99') + "\n").encode("utf-8"))
        nd_expect_fail("25_ndjson_reject_malformed_json", (("\n".join(base_nd) + "\n{bad json\n").encode("utf-8")))
        nd_expect_fail("26_ndjson_reject_extra_key", ("\n".join(base_nd).replace('"isUnsafe": false', '"isUnsafe": false, "extra": 1') + "\n").encode("utf-8"))
        nd_expect_fail("27_ndjson_reject_empty", b"")

        # =====================================================================
        # Group 4: Mathematical, Overflow & Field-Validation Controls (30 controls: 28-57)
        # =====================================================================
        cpp_bin = td / "verify_cpp_tamper_o3"
        cpp_san_bin = td / "verify_cpp_tamper_san"
        cr = run_cmd([cxx, "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror", str(ver_cpp_src), "-o", str(cpp_bin)])
        require(cr.returncode == 0, f"Failed to compile C++ -O3 verifier: {cr.stderr.decode()}")
        crs = run_cmd([
            cxx, "-std=c++17", "-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
            "-fno-omit-frame-pointer", "-Wall", "-Wextra", "-Werror", str(ver_cpp_src), "-o", str(cpp_san_bin)
        ])
        require(crs.returncode == 0, f"Failed to compile C++ ASan/UBSan verifier: {crs.stderr.decode()}")

        def math_expect_both_fail(cid_py: str, cid_cpp: str, mut_fn, cpp_reason_substr: str = "") -> None:
            c = copy.deepcopy(cert_obj)
            mut_fn(c)
            fp = td / f"{cid_py}.json"
            fp.write_text(json.dumps(c, indent=2), encoding="utf-8")
            rp = run_cmd([py, "-O", "-B", str(ver_py), str(fp)])
            rc = run_cmd([str(cpp_bin), str(fp)])
            err_cpp = rc.stderr.decode("utf-8", errors="ignore")
            cpp_ok = rc.returncode != 0 and (not cpp_reason_substr or cpp_reason_substr in err_cpp)
            record(cid_py, rp.returncode != 0, f"rc={rp.returncode}")
            record(cid_cpp, cpp_ok, f"rc={rc.returncode}, err={err_cpp.strip()[:120]}")

        math_expect_both_fail(
            "28_py_reject_identical_h_at_third",
            "29_cpp_reject_identical_h_at_third",
            lambda c: c["identical_quantile_samples"][0].__setitem__("h", "1/3"),
        )
        math_expect_both_fail(
            "30_py_reject_identical_h_below_quarter",
            "31_cpp_reject_identical_h_below_quarter",
            lambda c: c["identical_quantile_samples"][0].__setitem__("h", "1/5"),
        )
        math_expect_both_fail(
            "32_py_reject_hetero_sum_eq_1",
            "33_cpp_reject_hetero_sum_eq_1",
            lambda c: c["heterogeneous_samples"][0].__setitem__("h", ["1/2", "1/4", "1/4", "1/2"]),
        )
        math_expect_both_fail(
            "34_py_reject_corrupt_endowment_row_sum",
            "35_cpp_reject_corrupt_endowment_row_sum",
            lambda c: c["heterogeneous_samples"][0]["endowment"][0].__setitem__(0, "1/4"),
        )
        math_expect_both_fail(
            "36_py_reject_corrupt_upper_boundary_x0",
            "37_cpp_reject_corrupt_upper_boundary_x0",
            lambda c: c["upper_boundary_third"]["x_P0"][2].__setitem__(2, "1/4"),
        )
        math_expect_both_fail(
            "38_py_reject_zero_ttc_non_support_perm",
            "39_cpp_reject_zero_ttc_non_support_perm",
            lambda c: c["zero_quantile_ttc_check"].__setitem__("support_perm", ["a", "b", "c", "d"]),
        )

        # 128-bit integer overflow controls on BOTH -O3 and ASan/UBSan (-fno-sanitize-recover=all)
        def cpp_overflow_expect_fail(cid_o3: str, cid_san: str, mut_fn) -> None:
            c = copy.deepcopy(cert_obj)
            mut_fn(c)
            fp = td / f"{cid_o3}.json"
            fp.write_text(json.dumps(c, indent=2), encoding="utf-8")
            ro3 = run_cmd([str(cpp_bin), str(fp)])
            rsan = run_cmd([str(cpp_san_bin), str(fp)])
            e_o3 = ro3.stderr.decode("utf-8", errors="ignore")
            e_san = rsan.stderr.decode("utf-8", errors="ignore")
            record(cid_o3, ro3.returncode != 0 and "overflow" in e_o3.lower(), f"rc={ro3.returncode}, err={e_o3.strip()[:100]}")
            record(cid_san, rsan.returncode != 0 and "overflow" in e_san.lower(), f"rc={rsan.returncode}, err={e_san.strip()[:100]}")

        cpp_overflow_expect_fail(
            "40_cpp_o3_reject_i128_overflow_endowment",
            "41_cpp_san_reject_i128_overflow_endowment",
            lambda c: c["heterogeneous_samples"][0]["endowment"][0].__setitem__(1, "340282366920938463463374607431768211457/2"),
        )
        cpp_overflow_expect_fail(
            "42_cpp_o3_reject_i128_overflow_identical_h",
            "43_cpp_san_reject_i128_overflow_identical_h",
            lambda c: c["identical_quantile_samples"][0].__setitem__("h", "340282366920938463463374607431768211457/4"),
        )

        # Unilateral deviation, false obstruction, comparator swap/delete, zero-TTC field controls
        math_expect_both_fail(
            "44_py_reject_non_unilateral_PB_agent_A",
            "45_cpp_reject_non_unilateral_PB_agent_A",
            lambda c: c["profiles"]["PB"].__setitem__("A", ["b", "d", "c", "a"]),
            cpp_reason_substr="unilateral",
        )
        math_expect_both_fail(
            "46_py_reject_non_unilateral_PC_agent_D",
            "47_cpp_reject_non_unilateral_PC_agent_D",
            lambda c: c["profiles"]["PC"].__setitem__("D", ["a", "b", "d", "c"]),
            cpp_reason_substr="unilateral",
        )

        def mutate_false_obstruction(c):
            c["profiles"]["P0"]["C"] = ["a", "d", "c", "b"]
            c["profiles"]["PB"]["C"] = ["a", "d", "c", "b"]

        math_expect_both_fail(
            "48_py_reject_false_obstruction_C_adcb",
            "49_cpp_reject_false_obstruction_C_adcb",
            mutate_false_obstruction,
            cpp_reason_substr="NO OBSTRUCTION",
        )

        def mutate_swap_comparators(c):
            m1, m2 = c["comparator_matchings"]["m1"], c["comparator_matchings"]["m2"]
            c["comparator_matchings"]["m1"] = m2
            c["comparator_matchings"]["m2"] = m1

        math_expect_both_fail(
            "50_py_reject_swapped_comparators_m1_m2",
            "51_cpp_reject_swapped_comparators_m1_m2",
            mutate_swap_comparators,
            cpp_reason_substr="m1",
        )
        math_expect_both_fail(
            "52_py_reject_deleted_comparator_m2",
            "53_cpp_reject_deleted_comparator_m2",
            lambda c: c["comparator_matchings"].pop("m2"),
            cpp_reason_substr="Missing JSON key: m2",
        )
        math_expect_both_fail(
            "54_py_reject_zero_ttc_nonzero_h",
            "55_cpp_reject_zero_ttc_nonzero_h",
            lambda c: c["zero_quantile_ttc_check"].__setitem__("h", ["1/4", "1/4", "1/4", "1/4"]),
            cpp_reason_substr="zero_ttc h entry != 0",
        )
        math_expect_both_fail(
            "56_py_reject_zero_ttc_non_bijective_support_perm",
            "57_cpp_reject_zero_ttc_non_bijective_support_perm",
            lambda c: c["zero_quantile_ttc_check"].__setitem__("support_perm", ["b", "a", "c", "a"]),
            cpp_reason_substr="duplicate item",
        )

        # =====================================================================
        # Group 5: Manifest, Permissions, Empty-Dir, Duplicate, FIFO, Symlink & Anchor (15 controls: 58-72)
        # All synthetic fixtures isolate env by removing EXPECTED_MANIFEST_SHA256!
        # =====================================================================
        base_env = os.environ.copy()
        base_env.pop("EXPECTED_MANIFEST_SHA256", None)

        d_pos = build_valid_manifest_dir(td / "m_pos")
        r = run_cmd(["bash", str(vall), "--check-manifest-only", str(d_pos)], env=base_env)
        record("58_manifest_accept_valid_unanchored", r.returncode == 0, f"rc={r.returncode}")

        anchor_val = sha256_bytes((d_pos / "MANIFEST.sha256").read_bytes())
        env_pos_anchor = base_env.copy()
        env_pos_anchor["EXPECTED_MANIFEST_SHA256"] = anchor_val
        r = run_cmd(["bash", str(vall), "--check-manifest-only", str(d_pos)], env=env_pos_anchor)
        record("59_manifest_accept_matching_anchor", r.returncode == 0, f"rc={r.returncode}")

        def manifest_expect_fail(cid: str, mut_fn, extra_env=None, pass_dir_fn=None, reason_substr: str = "") -> None:
            d = build_valid_manifest_dir(td / cid)
            mut_fn(d)
            target = pass_dir_fn(d) if pass_dir_fn else d
            env = base_env.copy()
            if extra_env:
                env.update(extra_env)
            res = run_cmd(["bash", str(vall), "--check-manifest-only", str(target)], env=env, timeout=10)
            err = res.stderr.decode("utf-8", errors="ignore")
            ok = res.returncode != 0 and (not reason_substr or reason_substr in err)
            record(cid, ok, f"rc={res.returncode}, err={err.strip()[:120]}")

        manifest_expect_fail("60_manifest_reject_wrong_anchor", lambda d: None, extra_env={"EXPECTED_MANIFEST_SHA256": "0" * 64})
        manifest_expect_fail("61_manifest_reject_modified_file", lambda d: (d / "alpha.txt").write_bytes(b"TAMPERED\n"))
        manifest_expect_fail("62_manifest_reject_unlisted_file", lambda d: (d / "extra.txt").write_bytes(b"extra\n"))
        manifest_expect_fail("63_manifest_reject_missing_file", lambda d: (d / "alpha.txt").unlink())
        manifest_expect_fail(
            "64_manifest_reject_unsorted",
            lambda d: (d / "MANIFEST.sha256").write_bytes(
                b"\n".join(reversed((d / "MANIFEST.sha256").read_bytes().splitlines())) + b"\n"
            ),
            reason_substr="not canonically sorted",
        )
        manifest_expect_fail(
            "65_manifest_reject_duplicate_entry",
            lambda d: (d / "MANIFEST.sha256").write_bytes(
                (lambda lns: b"\n".join([lns[0], lns[0], lns[1]]) + b"\n")(
                    (d / "MANIFEST.sha256").read_bytes().splitlines()
                )
            ),
            reason_substr="Duplicate file entry",
        )
        manifest_expect_fail(
            "66_manifest_reject_crlf",
            lambda d: (d / "MANIFEST.sha256").write_bytes(
                (d / "MANIFEST.sha256").read_bytes().replace(b"\n", b"\r\n")
            ),
        )
        manifest_expect_fail(
            "67_manifest_reject_file_symlink",
            lambda d: ((d / "alpha.txt").unlink(), os.symlink(str(d / "sub/beta.txt"), str(d / "alpha.txt"))),
        )
        manifest_expect_fail(
            "68_manifest_reject_root_symlink",
            lambda d: os.symlink(str(d), str(td / "root_symlink_68")),
            pass_dir_fn=lambda d: td / "root_symlink_68",
        )
        manifest_expect_fail(
            "69_manifest_reject_fifo_nonblocking",
            lambda d: ((d / "MANIFEST.sha256").unlink(), os.mkfifo(str(d / "MANIFEST.sha256"))),
        )
        manifest_expect_fail(
            "70_manifest_reject_empty_directory",
            lambda d: (d / "empty_stray_dir").mkdir(),
            reason_substr="Unexpected empty or unlisted directory",
        )
        manifest_expect_fail(
            "71_manifest_reject_world_writable_file",
            lambda d: os.chmod(d / "alpha.txt", 0o777),
            reason_substr="Unsafe world-writable",
        )
        manifest_expect_fail(
            "72_manifest_reject_world_writable_dir",
            lambda d: os.chmod(d / "sub", 0o777),
            reason_substr="Unsafe world-writable",
        )

        # =====================================================================
        # Group 6: JSON Parser & Schema Harmony Controls (8 controls: 73-80)
        # =====================================================================
        raw_cert_txt = cert_path.read_text(encoding="utf-8")

        def raw_json_expect_both_fail(cid_py: str, cid_cpp: str, mutated_txt: str) -> None:
            fp = td / f"{cid_py}.json"
            fp.write_text(mutated_txt, encoding="utf-8")
            rp = run_cmd([py, "-O", "-B", str(ver_py), str(fp)])
            rc = run_cmd([str(cpp_bin), str(fp)])
            record(cid_py, rp.returncode != 0, f"rc={rp.returncode}")
            record(cid_cpp, rc.returncode != 0, f"rc={rc.returncode}")

        raw_json_expect_both_fail(
            "73_py_reject_backslash_b_escape",
            "74_cpp_reject_backslash_b_escape",
            raw_cert_txt.replace('"b"', '"\\b"', 1),
        )
        raw_json_expect_both_fail(
            "75_py_reject_duplicate_json_key",
            "76_cpp_reject_duplicate_json_key",
            raw_cert_txt.replace(
                '"agents": ["A", "B", "C", "D"],',
                '"agents": ["A", "B", "C", "D"], "agents": ["A", "B", "C", "D"],',
                1,
            ),
        )
        raw_json_expect_both_fail(
            "77_py_reject_five_entry_het_h",
            "78_cpp_reject_five_entry_het_h",
            raw_cert_txt.replace('["4/7", "1/7", "1/7", "4/7"]', '["4/7", "1/7", "1/7", "4/7", "0"]', 1),
        )
        empty_id_cert = copy.deepcopy(cert_obj)
        empty_id_cert["identical_quantile_samples"] = []
        raw_json_expect_both_fail(
            "79_py_reject_empty_identical_samples",
            "80_cpp_reject_empty_identical_samples",
            json.dumps(empty_id_cert, indent=2),
        )

    passed = sum(1 for r in results if r["passed"])
    total = len(results)
    summary = {
        "suite": "quantile_matching_adversarial_tamper_suite",
        "passed": passed,
        "total": total,
        "all_passed": passed == total,
        "controls": results,
    }
    if args.out_json:
        pathlib.Path(args.out_json).write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"TAMPER_SUITE_SUMMARY: {passed}/{total} controls PASSED")
    require(passed == total, f"Tamper suite failed: {passed}/{total} passed")


if __name__ == "__main__":
    main()
