# Impossibility of Strategyproof, Efficient, and Endowment-Dominating Matching under Quantile Utilities

**Author:** Anders Houlberg ([ORCID 0009-0001-5943-3957](https://orcid.org/0009-0001-5943-3957))  
**License:** MIT (see `LICENSE`)

## Summary of Results

This repository contains the manuscript, Pure Zero-Mathlib Lean 4.36.0 formalization,
dual independent exact-rational and SMT verifiers, and read-only adversarial verification
bundle settling **Open Problem 2** of Caragiannis, Frank, and Roy
(`arXiv:2502.13772v2`, 2026) in the negative and mapping the four-agent
identical-quantile compatibility phase diagram:

1. **Master Three-Profile Impossibility (Theorem 3.2):**
   Over any linearly ordered field $K$ (including $\mathbb{Q}$ and $\mathbb{R}$),
   on $n = 4$ agents, $n = 4$ items, and three preference profiles $(P_0, P_B, P_C)$,
   any doubly stochastic endowment $e$ and quantile vector $\mathbf{h} \in [0, 1)_K^4$
   satisfying two column-pair capacity cuts and the six Master inequalities admit no
   strategyproof, Pareto-efficient matching mechanism weakly dominating $e$.
2. **Identical-Quantile Impossibility for all $h \in [1/4, 1/3)$ (Theorem 3.3 & Corollary 3.5):**
   For every common quantile $h \in [1/4, 1/3)_K$, the explicit $4 \times 4$
   doubly stochastic endowment $e(h)$ admits no strategyproof, efficient,
   endowment-dominating matching mechanism (with $h = 1/4$ the exact lower limit
   of Theorem 3.2's hypotheses for identical quantiles, and an analytic embedding
   into every $n > 4$ in Proposition 3.6).
3. **Heterogeneous Four-Dimensional Region $H_{\mathrm{het}}$ (Theorem 3.7):**
   For the parameter-free equal-mixture endowment $e_{\mathrm{half}}$,
   impossibility holds across all $\mathbf{h} \in H_{\mathrm{het}} =
   \{\mathbf{h} \in [0,1)_K^4 : h_A, h_D \ge 1/2,\; h_A + h_B + h_C < 1,\;
   h_D + h_B + h_C < 1\}$ (including $(4/7, 1/7, 1/7, 4/7)$ and $(1/2, 0, 0, 1/2)$).
4. **Complete Four-Agent Identical-Quantile Phase Diagram (Section 4 & Table 4):**
   - **$h \in [0, 1/6)$ — Positive (Theorem 4.4 & Corollary 4.5):**
     Threshold-Hall ($\min_{1 \le k \le 4,\, 0 \le t < k} \frac{k-t}{k(4-t)} = 1/6$)
     guarantees a permutation $\pi$ with $e_{i,\pi(i)} > h$ for every $4 \times 4$
     endowment $e$; running simultaneous-cycle Top Trading Cycles from $\pi$ is
     strategyproof, lottery Pareto efficient, and weakly dominates $e$ (strictly
     generalizing $h = 0$).
   - **$h \in [1/6, 1/4)$ — Open.**
   - **$h \in [1/4, 1/3)$ — Negative (Theorem 3.3):** Master 3-profile impossibility.
   - **$h \in [1/3, 1/2)$ — Open** (our three-profile obstruction terminates tightly
     at $h = 1/3$ via $(x^{(1/3)}, x^{(1/3)}, \delta_{m_2})$, Theorem 4.1; both
     unilateral deviations $P_B, P_C$ are necessary, Theorem 4.2).
   - **$h \in [1/2, 1)$ — Positive (Proposition 4.7 & Theorem 4.8):**
     The constant uniform lottery $u_{ig} = 1/4$ works trivially on $[3/4, 1)$, and
     an explicit closed-form **Priority-Capped Top-Choice** mechanism ($k = 2$ on
     $[1/2, 2/3)$, $k = 3$ on $[2/3, 3/4)$) is strategyproof, lottery Pareto
     efficient, and weakly dominates every $4 \times 4$ endowment $e$.

## Requirements and Reproducible Environment

Tested reference environment (macOS `arm64`):

- **Lean 4 toolchain (official kernel + fresh replay):**
  `leanprover/lean4:v4.36.0` ([`leanprover/lean4`](https://github.com/leanprover/lean4),
  commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; literal version `4.36.0`
  strictly enforced against `lean/lean-toolchain` by `lean/verify_lean.sh`).
  - `leanchecker` ([`leanprover/lean4checker`](https://github.com/leanprover/lean4checker),
    bundled with the `v4.36.0` toolchain; reference `arm64` SHA-256:
    `30ef5b70a29002c8835d6a44979876daad8c75380b7a95c05720750f403a0092`)
- **Exporter and independent Rust proof kernels** (co-located in `$LEAN_TOOLCHAIN_BIN`,
  defaulting to `$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin`):
  - `leanexport`: [`leanprover/lean4export`](https://github.com/leanprover/lean4export),
    NDJSON export format `3.1.0` (built against Lean `v4.36.0`; reference `arm64` SHA-256:
    `f636fac376b5e32381aa32aa90e4a51e4092176b2a9ad28bc7d7c74d61237897`)
  - `nanoda_bin`: [`ammkrn/nanoda_lib`](https://github.com/ammkrn/nanoda_lib),
    version `0.4.17` (`cargo build --release`; reference `arm64` SHA-256:
    `85daddc584afe0d8fa28e18d4c566219bc3c8ddd8b0d43b90285a8f5b35faf2c`)
  - `con-ron`: [`leanprover/con-ron`](https://github.com/leanprover/con-ron),
    verified Rust port of [`leanprover/con-leche`](https://github.com/leanprover/con-leche)
    (`cargo build --release`, invoked as `con-ron --verified --jobs=2`; reference
    `arm64` SHA-256:
    `7465bff67f9fdb1313bae4ad3cd32a876b8271bd09143e28c78ed452649fa6b3`)
- **Python 3** with `z3-solver` (override with `PYTHON_BIN`)
- **C++17 compiler** (`clang++` or `g++` with ASan/UBSan support; override with `CXX_BIN`)
- **Tectonic** (`tectonic` on `$PATH` or `$HOME/.local/bin/tectonic`; override with `TECTONIC_BIN`)

## Read-Only Clean-Room Verification

Run the complete five-gate read-only verification pipeline anchored to the published
SHA-256 digest of `MANIFEST.sha256`:

```bash
EXPECTED_MANIFEST_SHA256="<published_manifest_sha256>" \
OMP_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1 \
bash verify_all.sh
```

(Omit `EXPECTED_MANIFEST_SHA256` during local development; `verify_all.sh` still
enforces exact pre/post inventory integrity and `INIT == FINAL` manifest continuity.)

### What `verify_all.sh` Verifies

- **Gates 0 & 5 (Pre/Post Manifest Integrity):**
  Binary-safe LF-only `MANIFEST.sha256` framing, optional external digest anchor,
  exact regular-file and directory inventory (rejecting symlinks, FIFOs via
  `O_NONBLOCK | O_NOFOLLOW`, unexpected empty directories, world-writable/special
  modes, and nested manifests), strict decimal `< 10,000,000` bytes (10 MB) bundle
  size limit, and `INIT == FINAL` manifest digest continuity.
- **Gate 1 (Layer 1 — Pure Zero-Mathlib Lean 4.36.0, 3 independent kernels in 4 runs):**
  - Run 1: `lake --wfail build QuantileMatching` (18 jobs, 0 warnings, `packages = []`)
    plus strict 32-theorem `#print axioms` gate (`<= {propext, Classical.choice, Quot.sound}`).
  - Run 2: `leanchecker --fresh -v QuantileMatching` plus strict structural NDJSON
    export coverage check (`32/32` targets, `3` allowed axioms, `4,150` unique decls).
  - Run 3: `nanoda_bin` (`4,150` declarations checked, `0` errors, strict 3-axiom allowlist).
  - Run 4: `con-ron --verified --jobs=2` (`3,770` declarations accepted).
  - Post-run read-only Lean source tree immutability check.
- **Gate 2 (Layer 2 — Dual Independent Verifiers, empty-stderr enforced):**
  - `verifiers/verify_exact_cpp.cpp`: zero-dependency C++17 overflow-checked 128-bit
    exact rational verifier with strict RFC 8259 JSON escape/duplicate-key parsing
    and exhaustive `4^4 = 256` rank-vector enumeration per profile (6,144 feasibility
    evaluations across all 8 certificate instances) before IR filtering, compiled in
    both `-O3` and `-O1 -fsanitize=address,undefined -fno-sanitize-recover=all`
    modes matching `receipts/verifiers/cpp17_exact_summary.json` bit for bit.
  - `verifiers/verify_exact_python.py`: exact `fractions.Fraction` + Z3 SMT-LRA
    verifier (duplicate-key JSON rejection, decisive `sat`/`unsat` Z3 checks,
    UNSAT of the sufficient 48-variable impossibility relaxation symbolically for
    real $h \in [1/4, 1/3)$—with symbolic double-stochasticity and representative
    checks—and concretely on all 6 rational instances, plus exact witness and
    frontier checks for $h = 1/3$, ablations, and worked $h = 0$ TTC) matching
    `receipts/verifiers/python_z3_summary.json` bit for bit.
- **Gate 3 (Layer 3 — Adversarial Tamper & Hygiene Suite):**
  `audit/tamper_suite.py` executes 80 positive and negative controls covering
  generic release hygiene (scanning all text files including `tamper_suite.py`
  outside its bounded pattern-literal lines, plus raw and decompressed PDF streams),
  axiom gates, NDJSON exports, 128-bit overflow, JSON parser/schema harmony across
  Python and C++17, unilateral deviations, false obstructions, comparator mutations,
  zero-TTC field validation, duplicate/unsorted manifests, empty directories,
  world-writable permissions, anchored replay, symlinks, and FIFO manifests.
- **Gate 4 (Layer 4 — Deterministic Manuscript Build):**
  Two independent Tectonic builds (`TZ=UTC SOURCE_DATE_EPOCH=1798243200`) verify
  bit-exact PDF reproducibility matching `paper/quantile_matching_impossibility.pdf`
  (17 pages, 0 warnings, 0 overfull/underfull boxes).

## Directory Layout

- `lean/`: Pure Zero-Mathlib Lean 4.36.0 formalization (7 modules under `QuantileMatching/`, `CheckAxioms.lean`, `verify_lean.sh`)
- `verifiers/`: Independent Python/Z3 verifier, C++17 overflow-checked 128-bit exact rational verifier, axiom & NDJSON checkers
- `audit/`: 80-control adversarial tamper & generic release hygiene suite (`tamper_suite.py`)
- `receipts/`: Exact rational certificate JSON and archived Layer 2 verifier summaries
- `paper/`: LaTeX source (`quantile_matching_impossibility.tex`) and reproducible PDF
- `verify_all.sh`: Master read-only clean-room verification harness
- `MANIFEST.sha256`: Frozen canonical SHA-256 inventory
