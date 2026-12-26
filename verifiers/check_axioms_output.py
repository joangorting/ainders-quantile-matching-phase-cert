#!/usr/bin/env python3
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
"""Strict #print axioms parser: enforces exact 32-theorem coverage, no duplicates,
and axiom allowlist <= {propext, Classical.choice, Quot.sound}."""
import re
import sys

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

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


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def check_axioms_text(text: str) -> int:
    require("\r" not in text, "CR character forbidden in #print axioms output")
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    require(len(lines) > 0, "Empty #print axioms output")

    pat_deps = re.compile(r"^'([A-Za-z0-9_.]+)' depends on axioms: \[([^\]]*)\]$")
    pat_none = re.compile(r"^'([A-Za-z0-9_.]+)' does not depend on any axioms$")

    seen = {}
    for ln in lines:
        m1 = pat_deps.match(ln)
        m2 = pat_none.match(ln)
        require(m1 is not None or m2 is not None, f"Unrecognized #print axioms line: {ln!r}")
        if m1 is not None:
            thm = m1.group(1)
            raw_ax = m1.group(2).strip()
            axioms = [a.strip() for a in raw_ax.split(",") if a.strip()] if raw_ax else []
            require(len(axioms) == len(set(axioms)), f"Duplicate axioms in line for {thm}: {axioms}")
            bad = sorted(set(axioms) - ALLOWED_AXIOMS)
            require(not bad, f"Forbidden axiom(s) for {thm}: {bad}")
        else:
            thm = m2.group(1)
            axioms = []
        require(thm not in seen, f"Duplicate theorem entry in #print axioms output: {thm}")
        seen[thm] = axioms

    expected_set = set(EXPECTED_THEOREMS)
    seen_set = set(seen.keys())
    missing = sorted(expected_set - seen_set)
    extra = sorted(seen_set - expected_set)
    require(not missing, f"Missing expected theorem(s) in #print axioms output: {missing}")
    require(not extra, f"Unexpected extra theorem(s) in #print axioms output: {extra}")
    return len(seen)


def main() -> None:
    if len(sys.argv) != 2:
        raise RuntimeError("Usage: check_axioms_output.py <axioms_log_file>")
    raw = open(sys.argv[1], "rb").read()
    require(b"\r" not in raw, "CR byte forbidden in axioms log")
    text = raw.decode("utf-8")
    n = check_axioms_text(text)
    print(f"AXIOMS_GATE_OK: {n}/{len(EXPECTED_THEOREMS)} distinct theorems strictly within {sorted(ALLOWED_AXIOMS)}")


if __name__ == "__main__":
    main()
