# Authors and Attribution

## Author

- **Anders Houlberg**
  ORCID: `0009-0001-5943-3957`
  Email: `anders@ainders.dk`
  Affiliation: Ainders Math Lab, Copenhagen, Denmark

## AI-Assisted Research and Verification Disclosure

This research, its mathematical proofs, the Pure Zero-Mathlib Lean 4.36.0
formalization, the independent Python/Z3 and C++17 exact-rational verification
software, and the manuscript preparation were carried out by Anders Houlberg
with assistance from frontier AI systems developed by **Google**, **OpenAI**,
and **Anthropic**.

The verification scope is divided transparently across four layers (detailed in
`README.md` and Section 5 of the manuscript):
1. **Pure Zero-Mathlib Lean 4.36.0 (three independent proof kernels in four runs):**
   All 32 exported theorems across seven modules—from an axiom-free linearly
   ordered field interface, verbatim quantile-representative and matching-mechanism
   definitions from Caragiannis, Frank & Roy (`arXiv:2502.13772v2`), the Master
   3-profile impossibility theorem, the identical-quantile impossibility theorem
   for all `h in [1/4, 1/3)`, the 4D heterogeneous region `H_het` theorem for
   the equal-mixture endowment, upper-boundary obstruction tightness (`h = 1/3`,
   including exact rank vectors and 4-way strategyproofness) and single-deviation
   minimality theorems (with bidirectional strategyproofness), small-quantile
   positive compatibility for all `h in [0, 1/6)` via Threshold-Hall and Top
   Trading Cycles (including `h = 0`), large-quantile positive compatibility for
   all `h in [1/2, 1)` via Priority-Capped Top-Choice and the constant uniform
   lottery on `[3/4, 1)`, a self-contained Dedekind-complete real field `Real`,
   and concrete specializations of all seven headline theorems to both `Real`
   and `ExactRat`—are independently checked by the official Lean 4.36.0 kernel
   (`lake --wfail build` and `leanchecker --fresh`), the independent Rust kernel
   `nanoda_bin` (4,150 declarations), and the independent verified Rust kernel
   `con-ron --verified` (3,770 declarations).
   (The analytic `n > 4` embedding Proposition 3.6 is presented in the manuscript.)
2. **Dual independent exact-rational and SMT verifiers (symbolic interval & concrete certificate instances):**
   - `verifiers/verify_exact_python.py` (exact `fractions.Fraction` arithmetic +
     independent Z3 SMT-LRA real-variable solver checking UNSAT of the sufficient
     48-variable impossibility relaxation symbolically for real `h in [1/4, 1/3)`—with
     symbolic double-stochasticity and representative-rank verification—and concretely
     on six rational impossibility instances, plus exact witness and rank-feasibility
     frontier checks for the `h = 1/3` witness, single-deviation ablations, and the
     worked `h = 0` TTC check).
   - `verifiers/verify_exact_cpp.cpp` (standalone zero-dependency C++17
     overflow-checked 128-bit exact rational verifier with strict RFC 8259 JSON
     parsing and exhaustive 256-rank-vector enumeration per profile via exact
     16-subset min-cuts, compiled in both `-O3` and
     `-O1 -fsanitize=address,undefined -fno-sanitize-recover=all` modes with
     empty-stderr enforcement and bit-identical JSON output).
3. **Read-only integrity harness and adversarial tamper suite:**
   `verify_all.sh` and `audit/tamper_suite.py` check frozen manifest hashes via
   `O_NONBLOCK | O_NOFOLLOW` regular-file reads (rejecting symlinks, FIFOs,
   unexpected empty directories, and world-writable/special modes), enforce the
   strict decimal `< 10,000,000`-byte (10 MB) bundle size ceiling, inspect generic
   release hygiene across all text files and decompressed PDF streams, and execute
   80 positive and negative tamper controls.
4. **Deterministic manuscript build:**
   `paper/quantile_matching_impossibility.tex` compiles bit-identically across
   two fresh Tectonic runs (`SOURCE_DATE_EPOCH=1798243200`) with zero warnings
   and zero box overflows (17 pages).

Anders Houlberg takes full responsibility as sole human author for the content,
scientific claims, and integrity of this release.
