#!/usr/bin/env python3
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
"""Layer 2A independent verifier:
  - Pure exact rational (`fractions.Fraction`, zero floating-point) verification of all
    profile unilateral-deviation constraints, verbatim quantile representatives, doubly-
    stochastic matrices, Farkas column cuts, comparator matchings, upper-boundary witness,
    single-deviation ablations, and zero-quantile TTC witness.
  - Independent Z3 SMT-LRA solver verification over real-valued variables (`z3.Real`),
    including UNSAT of the sufficient 48-variable impossibility relaxation both symbolically
    for real `h in [1/4, 1/3)` (with symbolic doubly-stochasticity and representative
    verification) and concretely on all six rational instances, plus exact witness and
    rank-feasibility frontier verification for `h = 1/3`, single-deviation ablations, and
    the worked `h = 0` TTC check.
"""
import itertools
import json
import sys
from fractions import Fraction

import z3


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def reject_duplicate_keys(pairs):
    obj = {}
    for k, v in pairs:
        require(k not in obj, f"Duplicate JSON key: {k!r}")
        obj[k] = v
    return obj


def z3_check_decisive(solver: z3.Solver, label: str):
    res = solver.check()
    if res not in (z3.sat, z3.unsat):
        raise RuntimeError(f"{label}: Z3 returned {res}: {solver.reason_unknown()}")
    return res


def parse_frac(s: str) -> Fraction:
    require(isinstance(s, str) and "." not in s and "e" not in s.lower(), f"Non-rational token: {s!r}")
    return Fraction(s)


def check_doubly_stochastic(mat, label: str) -> None:
    require(len(mat) == 4 and all(len(row) == 4 for row in mat), f"{label}: not 4x4")
    for i in range(4):
        for g in range(4):
            require(mat[i][g] >= 0, f"{label}: negative entry at ({i},{g})")
        require(sum(mat[i]) == 1, f"{label}: row {i} sum != 1")
    for g in range(4):
        require(sum(mat[i][g] for i in range(4)) == 1, f"{label}: col {g} sum != 1")


def identical_endowment(h: Fraction):
    require(Fraction(0) <= h <= Fraction(1, 2), f"Invalid h for e(h): {h}")
    q = 1 - h
    return [
        [Fraction(0), q, Fraction(0), h],
        [h, Fraction(0), Fraction(1, 2), Fraction(1, 2) - h],
        [Fraction(0), h, Fraction(1, 2), Fraction(1, 2) - h],
        [q, Fraction(0), Fraction(0), h],
    ]


def det_lottery(matching, items):
    mat = [[Fraction(0) for _ in range(4)] for _ in range(4)]
    for i, item in enumerate(matching):
        mat[i][items.index(item)] = Fraction(1)
    return mat


def quantile_rep(dist, pref, h: Fraction, items):
    """Verbatim Section 2 definition: sum_{o > o'} x(o') <= h < sum_{o >= o'} x(o')."""
    require(Fraction(0) <= h < 1, f"h out of [0,1): {h}")
    found = []
    for k, o in enumerate(pref):
        strictly_worse = sum(dist[items.index(o2)] for o2 in pref[k + 1:])
        weakly_worse = strictly_worse + dist[items.index(o)]
        if strictly_worse <= h < weakly_worse:
            found.append((k + 1, o))
    require(len(found) == 1, f"Non-unique quantile rep: {found}")
    return found[0]


def z3_rank_feasible(prof, h_vec, ranks, items):
    s = z3.Solver()
    X = [[z3.Real(f"x_{i}_{g}") for g in range(4)] for i in range(4)]
    for i in range(4):
        for g in range(4):
            s.add(X[i][g] >= 0)
        s.add(z3.Sum(X[i]) == 1)
    for g in range(4):
        s.add(z3.Sum([X[i][g] for i in range(4)]) == 1)
    for i in range(4):
        top_items = [items.index(o) for o in prof[i][:ranks[i]]]
        q = 1 - h_vec[i]
        s.add(z3.Sum([X[i][g] for g in top_items]) >= z3.Q(q.numerator, q.denominator))
    return z3_check_decisive(s, "z3_rank_feasible") == z3.sat


def efficient_ir_rank_vectors(prof, h_vec, endowment, items):
    ir = tuple(quantile_rep(endowment[i], prof[i], h_vec[i], items)[0] for i in range(4))
    feas = []
    for r in itertools.product(range(1, 5), repeat=4):
        if all(a <= b for a, b in zip(r, ir)):
            if z3_rank_feasible(prof, h_vec, r, items):
                feas.append(r)
    eff = [
        r for r in feas
        if not any(s != r and all(a <= b for a, b in zip(s, r)) for s in feas)
    ]
    return ir, eff


def verify_instance_impossibility(label, h_vec, endowment, profiles, m1, m2, items):
    check_doubly_stochastic(endowment, f"{label}_endowment")
    for hi in h_vec:
        require(Fraction(0) <= hi < 1, f"{label}: invalid h {hi}")

    # 1. Verify the 6 exact Farkas / Master-Lemma inequalities directly in exact Fraction arithmetic:
    q = [1 - hi for hi in h_vec]
    require(endowment[0][items.index("b")] >= q[0], f"{label}: e_Ab < 1 - h_A")
    require(endowment[3][items.index("a")] >= q[3], f"{label}: e_Da < 1 - h_D")
    require(endowment[1][items.index("c")] + endowment[1][items.index("a")] >= q[1], f"{label}: e_Bc+e_Ba < 1 - h_B")
    require(endowment[2][items.index("c")] + endowment[2][items.index("b")] >= q[2], f"{label}: e_Cc+e_Cb < 1 - h_C")
    require(h_vec[0] + h_vec[1] + h_vec[2] < 1, f"{label}: h_A+h_B+h_C >= 1")
    require(h_vec[3] + h_vec[1] + h_vec[2] < 1, f"{label}: h_D+h_B+h_C >= 1")

    # 2. Independent Z3 enumeration of all efficient IR rank vectors at P0, PB, PC:
    ir0, eff0 = efficient_ir_rank_vectors(profiles["P0"], h_vec, endowment, items)
    irB, effB = efficient_ir_rank_vectors(profiles["PB"], h_vec, endowment, items)
    irC, effC = efficient_ir_frontier_C = efficient_ir_rank_vectors(profiles["PC"], h_vec, endowment, items)

    require(len(effB) > 0 and all(r[1] == 1 for r in effB), f"{label}: PB does not force B rank 1: {effB}")
    require(len(effC) > 0 and all(r[2] == 1 for r in effC), f"{label}: PC does not force C rank 1: {effC}")

    # 2b. Verify comparator matchings m1 and m2 are genuine efficient IR ablation witnesses:
    m1_mat = det_lottery(m1, items)
    m2_mat = det_lottery(m2, items)
    rm1_P0 = tuple(quantile_rep(m1_mat[i], profiles["P0"][i], h_vec[i], items)[0] for i in range(4))
    rm1_PB = tuple(quantile_rep(m1_mat[i], profiles["PB"][i], h_vec[i], items)[0] for i in range(4))
    rm2_P0 = tuple(quantile_rep(m2_mat[i], profiles["P0"][i], h_vec[i], items)[0] for i in range(4))
    rm2_PC = tuple(quantile_rep(m2_mat[i], profiles["PC"][i], h_vec[i], items)[0] for i in range(4))
    require(rm1_P0 in eff0 and rm1_PB in effB, f"{label}: comparator m1 not efficient IR on {{P0, PB}}")
    require(rm2_P0 in eff0 and rm2_PC in effC, f"{label}: comparator m2 not efficient IR on {{P0, PC}}")

    # 3. Direct 48-variable SMT-LRA sufficient-relaxation unsatisfiability check over Z3 Reals:
    s = z3.Solver()
    X = [[[z3.Real(f"v_{p}_{i}_{g}") for g in range(4)] for i in range(4)] for p in range(3)]
    for p in range(3):
        for i in range(4):
            for g in range(4):
                s.add(X[p][i][g] >= 0)
            s.add(z3.Sum(X[p][i]) == 1)
        for g in range(4):
            s.add(z3.Sum([X[p][i][g] for i in range(4)]) == 1)
    q_z3 = [z3.Q(qi.numerator, qi.denominator) for qi in q]
    p_list = [profiles["P0"], profiles["PB"], profiles["PC"]]
    ir_list = [ir0, irB, irC]
    for p in range(3):
        for i in range(4):
            top = [items.index(o) for o in p_list[p][i][:ir_list[p][i]]]
            s.add(z3.Sum([X[p][i][g] for g in top]) >= q_z3[i])

    def not_pareto_dom_by_det(mat, prof, det_m):
        strict_better_than_det = []
        strictly_worse_than_det = []
        for i in range(4):
            rk = prof[i].index(det_m[i]) + 1
            if rk > 1:
                strict_better_than_det.append(
                    z3.Sum([mat[i][items.index(o)] for o in prof[i][:rk - 1]]) >= q_z3[i]
                )
            strictly_worse_than_det.append(
                z3.Sum([mat[i][items.index(o)] for o in prof[i][:rk]]) < q_z3[i]
            )
        return z3.Or(*(strict_better_than_det + [z3.Not(z3.Or(*strictly_worse_than_det))]))

    s.add(not_pareto_dom_by_det(X[1], profiles["PB"], m1))
    s.add(not_pareto_dom_by_det(X[2], profiles["PC"], m2))

    def sp_constraint(mat_truth, mat_dev, true_pref, agent_idx):
        clauses = []
        for rk in range(1, 5):
            top = [items.index(o) for o in true_pref[:rk]]
            clauses.append(z3.Implies(
                z3.Sum([mat_dev[agent_idx][g] for g in top]) >= q_z3[agent_idx],
                z3.Sum([mat_truth[agent_idx][g] for g in top]) >= q_z3[agent_idx],
            ))
        return z3.And(*clauses)

    s.add(sp_constraint(X[0], X[1], profiles["P0"][1], 1))
    s.add(sp_constraint(X[0], X[2], profiles["P0"][2], 2))
    res = z3_check_decisive(s, f"{label}: SMT-LRA relaxation")
    require(res == z3.unsat, f"{label}: SMT-LRA relaxation unexpectedly returned {res}")

    # 4. Ablation SAT checks (dropping PC or dropping PB is SAT):
    def check_ablation_sat(drop_idx):
        sa = z3.Solver()
        Y = [[[z3.Real(f"a_{p}_{i}_{g}") for g in range(4)] for i in range(4)] for p in range(3)]
        for p in range(3):
            for i in range(4):
                for g in range(4):
                    sa.add(Y[p][i][g] >= 0)
                sa.add(z3.Sum(Y[p][i]) == 1)
            for g in range(4):
                sa.add(z3.Sum([Y[p][i][g] for i in range(4)]) == 1)
        for p in range(3):
            for i in range(4):
                top = [items.index(o) for o in p_list[p][i][:ir_list[p][i]]]
                sa.add(z3.Sum([Y[p][i][g] for g in top]) >= q_z3[i])
        sa.add(not_pareto_dom_by_det(Y[1], profiles["PB"], m1))
        sa.add(not_pareto_dom_by_det(Y[2], profiles["PC"], m2))
        if drop_idx == 2:
            sa.add(sp_constraint(Y[0], Y[1], profiles["P0"][1], 1))
            sa.add(sp_constraint(Y[1], Y[0], profiles["PB"][1], 1))
        else:
            sa.add(sp_constraint(Y[0], Y[2], profiles["P0"][2], 2))
            sa.add(sp_constraint(Y[2], Y[0], profiles["PC"][2], 2))
        res_a = z3_check_decisive(sa, f"{label}: ablation drop={drop_idx}")
        require(res_a == z3.sat, f"{label}: ablation drop={drop_idx} should be SAT (got {res_a})")

    check_ablation_sat(2)
    check_ablation_sat(1)

    return {
        "label": label,
        "h": [str(x) for x in h_vec],
        "ir_P0": list(ir0),
        "ir_PB": list(irB),
        "ir_PC": list(irC),
        "eff_P0": [list(r) for r in eff0],
        "eff_PB": [list(r) for r in effB],
        "eff_PC": [list(r) for r in effC],
        "smt_lra_status": "UNSAT",
        "ablation_drop_PC": "SAT",
        "ablation_drop_PB": "SAT",
    }


def verify_symbolic_identical_interval(profiles, m1, m2, items):
    """Symbolic Z3 verification over real variable h in [1/4, 1/3) simultaneously."""
    h = z3.Real("h")
    q = 1 - h
    half = z3.Q(1, 2)
    e_sym = [
        [z3.RealVal(0), q, z3.RealVal(0), h],
        [h, z3.RealVal(0), half, half - h],
        [z3.RealVal(0), h, half, half - h],
        [q, z3.RealVal(0), z3.RealVal(0), h],
    ]
    ir_map = [(1, 2, 3, 1), (1, 2, 3, 1), (1, 2, 2, 1)]
    p_list = [profiles["P0"], profiles["PB"], profiles["PC"]]

    # Verify symbolically that e(h) is doubly stochastic AND has exact IR ranks ir_map for ALL h in [1/4, 1/3):
    s_ir = z3.Solver()
    s_ir.add(h >= z3.Q(1, 4), h < z3.Q(1, 3))
    ds_and_ir_viol = []
    for i in range(4):
        for g in range(4):
            ds_and_ir_viol.append(e_sym[i][g] < 0)
        ds_and_ir_viol.append(z3.Sum(e_sym[i]) != 1)
    for g in range(4):
        ds_and_ir_viol.append(z3.Sum([e_sym[i][g] for i in range(4)]) != 1)
    for p in range(3):
        for i in range(4):
            rk = ir_map[p][i]
            prof_i = p_list[p][i]
            strictly_worse = z3.Sum([e_sym[i][items.index(o)] for o in prof_i[rk:]])
            weakly_worse = z3.Sum([e_sym[i][items.index(o)] for o in prof_i[rk - 1:]])
            ds_and_ir_viol.append(z3.Not(z3.And(strictly_worse <= h, h < weakly_worse)))
    s_ir.add(z3.Or(*ds_and_ir_viol))
    res_ir = z3_check_decisive(s_ir, "Symbolic e(h) double-stochasticity and IR rank map")
    require(res_ir == z3.unsat, "Symbolic e(h) double-stochasticity or IR rank map check failed on [1/4, 1/3)")

    s = z3.Solver()
    s.add(h >= z3.Q(1, 4), h < z3.Q(1, 3))
    X = [[[z3.Real(f"s_{p}_{i}_{g}") for g in range(4)] for i in range(4)] for p in range(3)]
    for p in range(3):
        for i in range(4):
            for g in range(4):
                s.add(X[p][i][g] >= 0)
            s.add(z3.Sum(X[p][i]) == 1)
        for g in range(4):
            s.add(z3.Sum([X[p][i][g] for i in range(4)]) == 1)

    for p in range(3):
        for i in range(4):
            top = [items.index(o) for o in p_list[p][i][:ir_map[p][i]]]
            s.add(z3.Sum([X[p][i][g] for g in top]) >= q)

    def not_dom(mat, prof, det_m):
        sb, sw = [], []
        for i in range(4):
            rk = prof[i].index(det_m[i]) + 1
            if rk > 1:
                sb.append(z3.Sum([mat[i][items.index(o)] for o in prof[i][:rk - 1]]) >= q)
            sw.append(z3.Sum([mat[i][items.index(o)] for o in prof[i][:rk]]) < q)
        return z3.Or(*(sb + [z3.Not(z3.Or(*sw))]))

    s.add(not_dom(X[1], profiles["PB"], m1))
    s.add(not_dom(X[2], profiles["PC"], m2))

    def sp(mat_t, mat_d, pref, idx):
        return z3.And(*[
            z3.Implies(
                z3.Sum([mat_d[idx][items.index(o)] for o in pref[:rk]]) >= q,
                z3.Sum([mat_t[idx][items.index(o)] for o in pref[:rk]]) >= q,
            )
            for rk in range(1, 5)
        ])

    s.add(sp(X[0], X[1], profiles["P0"][1], 1))
    s.add(sp(X[0], X[2], profiles["P0"][2], 2))
    res = z3_check_decisive(s, "Symbolic h in [1/4, 1/3) SMT-LRA relaxation")
    require(res == z3.unsat, f"Symbolic h in [1/4, 1/3) check returned {res}")
    return "UNSAT"


def verify_upper_boundary_third(ub, profiles, items):
    h_vec = [parse_frac(x) for x in ub["h"]]
    require(h_vec == [Fraction(1, 3)] * 4, "Upper boundary h must be 1/3")
    e3 = [[parse_frac(c) for c in row] for row in ub["endowment"]]
    x0 = [[parse_frac(c) for c in row] for row in ub["x_P0"]]
    yB = [[parse_frac(c) for c in row] for row in ub["y_PB"]]
    zC = [[parse_frac(c) for c in row] for row in ub["z_PC"]]
    check_doubly_stochastic(e3, "e_third")
    check_doubly_stochastic(x0, "x_P0_third")
    check_doubly_stochastic(yB, "y_PB_third")
    check_doubly_stochastic(zC, "z_PC_third")
    require(e3 == identical_endowment(Fraction(1, 3)), "e3 != identical_endowment(1/3)")

    reps = {}
    for pname, mat in [("P0", x0), ("PB", yB), ("PC", zC)]:
        prof = profiles[pname]
        r_mat = tuple(quantile_rep(mat[i], prof[i], h_vec[i], items)[0] for i in range(4))
        ir, eff = efficient_ir_rank_vectors(prof, h_vec, e3, items)
        require(all(a <= b for a, b in zip(r_mat, ir)), f"h=1/3 {pname}: IR failed {r_mat} vs {ir}")
        require(r_mat in eff, f"h=1/3 {pname}: not Pareto-efficient {r_mat} not in {eff}")
        reps[pname] = list(r_mat)

    rB_0 = quantile_rep(x0[1], profiles["P0"][1], h_vec[1], items)[0]
    rB_dev = quantile_rep(yB[1], profiles["P0"][1], h_vec[1], items)[0]
    require(rB_0 <= rB_dev, "h=1/3: B gains P0->PB")
    rB_B = quantile_rep(yB[1], profiles["PB"][1], h_vec[1], items)[0]
    rB_back = quantile_rep(x0[1], profiles["PB"][1], h_vec[1], items)[0]
    require(rB_B <= rB_back, "h=1/3: B gains PB->P0")

    rC_0 = quantile_rep(x0[2], profiles["P0"][2], h_vec[2], items)[0]
    rC_dev = quantile_rep(zC[2], profiles["P0"][2], h_vec[2], items)[0]
    require(rC_0 <= rC_dev, "h=1/3: C gains P0->PC")
    rC_C = quantile_rep(zC[2], profiles["PC"][2], h_vec[2], items)[0]
    rC_back = quantile_rep(x0[2], profiles["PC"][2], h_vec[2], items)[0]
    require(rC_C <= rC_back, "h=1/3: C gains PC->P0")

    return {"status": "SAT_AND_VERIFIED", "reps": reps}


def run_ttc(prof, support_perm):
    alive = [True] * 4
    partner = [None] * 4
    while any(alive):
        ptr = {}
        for i in range(4):
            if alive[i]:
                best_j = min(
                    (j for j in range(4) if alive[j]),
                    key=lambda j: prof[i].index(support_perm[j]),
                )
                ptr[i] = best_j
        exiting = []
        for i in range(4):
            if alive[i]:
                cur = i
                for _ in range(4):
                    cur = ptr[cur]
                    if cur == i:
                        exiting.append(i)
                        break
        require(len(exiting) > 0, "TTC found no cycle")
        for i in exiting:
            partner[i] = ptr[i]
            alive[i] = False
    return [support_perm[partner[i]] for i in range(4)]


def verify_zero_quantile_ttc(zcheck, profiles, items):
    h_vec = [parse_frac(x) for x in zcheck["h"]]
    require(h_vec == [Fraction(0)] * 4, "Zero-quantile check must have h=0")
    e = [[parse_frac(c) for c in row] for row in zcheck["endowment"]]
    check_doubly_stochastic(e, "zero_quantile_endowment")
    perm = zcheck["support_perm"]
    require(len(perm) == 4 and sorted(perm) == sorted(items), "support_perm not a bijection")
    for i in range(4):
        require(e[i][items.index(perm[i])] > 0, f"support_perm[{i}] not in positive support")

    ttc_outcomes = {}
    for pname in ("P0", "PB", "PC"):
        prof = profiles[pname]
        out = run_ttc(prof, perm)
        require(sorted(out) == sorted(items), f"TTC output at {pname} not a bijection")
        mat = det_lottery(out, items)
        ir, eff = efficient_ir_rank_vectors(prof, h_vec, e, items)
        r_out = tuple(quantile_rep(mat[i], prof[i], Fraction(0), items)[0] for i in range(4))
        require(all(a <= b for a, b in zip(r_out, ir)), f"TTC IR failed at {pname}")
        require(r_out in eff, f"TTC lottery efficiency failed at {pname}")
        ttc_outcomes[pname] = out

    require(profiles["P0"][1].index(ttc_outcomes["P0"][1]) <= profiles["P0"][1].index(ttc_outcomes["PB"][1]), "TTC SP B P0->PB failed")
    require(profiles["PB"][1].index(ttc_outcomes["PB"][1]) <= profiles["PB"][1].index(ttc_outcomes["P0"][1]), "TTC SP B PB->P0 failed")
    require(profiles["P0"][2].index(ttc_outcomes["P0"][2]) <= profiles["P0"][2].index(ttc_outcomes["PC"][2]), "TTC SP C P0->PC failed")
    require(profiles["PC"][2].index(ttc_outcomes["PC"][2]) <= profiles["PC"][2].index(ttc_outcomes["P0"][2]), "TTC SP C PC->P0 failed")
    return {"status": "PASS", "outcomes": ttc_outcomes}


def main():
    require(len(sys.argv) == 2, "Usage: verify_exact_python.py <cert.json>")
    cert = json.loads(open(sys.argv[1], "r", encoding="utf-8").read(), object_pairs_hook=reject_duplicate_keys)
    agents = cert["agents"]
    items = cert["items"]
    require(agents == ["A", "B", "C", "D"] and items == ["a", "b", "c", "d"], "Unexpected agents/items")

    profiles = {}
    for pname in ("P0", "PB", "PC"):
        profiles[pname] = [cert["profiles"][pname][a] for a in agents]
        for i in range(4):
            require(
                len(profiles[pname][i]) == 4 and sorted(profiles[pname][i]) == sorted(items),
                f"Invalid ranking at {pname}/{agents[i]}",
            )

    # Unilateral deviation checks (essential for strategyproofness step):
    require(
        profiles["PB"][0] == profiles["P0"][0]
        and profiles["PB"][2] == profiles["P0"][2]
        and profiles["PB"][3] == profiles["P0"][3]
        and profiles["PB"][1] != profiles["P0"][1],
        "PB is not a genuine unilateral deviation by agent B from P0",
    )
    require(
        profiles["PC"][0] == profiles["P0"][0]
        and profiles["PC"][1] == profiles["P0"][1]
        and profiles["PC"][3] == profiles["P0"][3]
        and profiles["PC"][2] != profiles["P0"][2],
        "PC is not a genuine unilateral deviation by agent C from P0",
    )

    m1 = cert["comparator_matchings"]["m1"]
    m2 = cert["comparator_matchings"]["m2"]
    require(
        len(m1) == 4 and sorted(m1) == sorted(items)
        and len(m2) == 4 and sorted(m2) == sorted(items),
        "Invalid comparator matchings",
    )

    id_samples = cert["identical_quantile_samples"]
    require(isinstance(id_samples, list) and len(id_samples) > 0, "Empty or non-list identical_quantile_samples")
    identical_results = []
    for sample in id_samples:
        h = parse_frac(sample["h"])
        require(Fraction(1, 4) <= h < Fraction(1, 3), f"Identical sample h out of [1/4, 1/3): {h}")
        e_h = identical_endowment(h)
        identical_results.append(
            verify_instance_impossibility(sample["label"], [h] * 4, e_h, profiles, m1, m2, items)
        )

    het_samples = cert["heterogeneous_samples"]
    require(isinstance(het_samples, list) and len(het_samples) > 0, "Empty or non-list heterogeneous_samples")
    hetero_results = []
    for sample in het_samples:
        require(isinstance(sample["h"], list) and len(sample["h"]) == 4, f"{sample['label']}: h len != 4")
        h_vec = [parse_frac(x) for x in sample["h"]]
        e_mat = [[parse_frac(c) for c in row] for row in sample["endowment"]]
        hetero_results.append(
            verify_instance_impossibility(sample["label"], h_vec, e_mat, profiles, m1, m2, items)
        )

    symbolic_status = verify_symbolic_identical_interval(profiles, m1, m2, items)
    upper_res = verify_upper_boundary_third(cert["upper_boundary_third"], profiles, items)
    zero_res = verify_zero_quantile_ttc(cert["zero_quantile_ttc_check"], profiles, items)

    # Verify canonical profile and comparator definitions match Table 1 & eq. (4):
    canon_P0 = [["b", "c", "d", "a"], ["c", "d", "a", "b"], ["a", "c", "d", "b"], ["a", "d", "b", "c"]]
    canon_PB = [["b", "c", "d", "a"], ["c", "a", "d", "b"], ["a", "c", "d", "b"], ["a", "d", "b", "c"]]
    canon_PC = [["b", "c", "d", "a"], ["c", "d", "a", "b"], ["c", "b", "d", "a"], ["a", "d", "b", "c"]]
    require(
        profiles["P0"] == canon_P0 and profiles["PB"] == canon_PB and profiles["PC"] == canon_PC,
        "Profiles do not match canonical Table 1 definitions",
    )
    require(m1 == ["b", "c", "d", "a"] and m2 == ["b", "d", "c", "a"],
            "Comparator matchings do not match canonical m1=(b,c,d,a), m2=(b,d,c,a)")

    summary = {
        "verifier": "exact_python_fraction_and_z3_smt_lra",
        "schema_version": cert["schema_version"],
        "symbolic_identical_interval_1_4_to_1_3": symbolic_status,
        "identical_samples": identical_results,
        "heterogeneous_samples": hetero_results,
        "upper_boundary_third": upper_res,
        "zero_quantile_ttc": zero_res,
        "all_checks_passed": True,
    }
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
