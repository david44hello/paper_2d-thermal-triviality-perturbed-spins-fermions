<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved given cited results from the literature. Theorem B1 uses [BV05], both parts of Theorem B2 use [AR95], and Theorem C.1 uses its stated contact hypothesis. There are zero custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs pass Lean's kernel | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_2d-thermal-triviality-perturbed-spins-fermions/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Weak Noncommuting Perturbations Keep 2D Commuting Spins and Free Fermions Thermally Trivial at Every Positive Temperature

Theorem numbers as in version 2 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_2d-thermal-triviality-perturbed-spins-fermions).

## Assumptions and main results

The three targets in `RegistryChallenge.lean` are `theorem_B1`, `theorem_B2` and `theorem_C1`. One follows without outside results. The two published results below are passed as theorem parameters. The proofs of these cited results are not formalized in Lean here. There are no declared axioms for cited work.

Throughout, the inverse temperature `β` is positive and the two-dimensional squares and rectangles are nonempty. The error is measured in the unhalved trace norm. The site count on a square of side `L` is `n = L²`, and logarithms are natural.

- **Theorem B1 (5.1).** Both conclusions assume the finite-dimensional algebra decomposition `BravyiVyalyi2005Structure` [BV05]. The commuting Hermitian spin terms and Hermitian perturbation terms have support diameters at most `R ≥ 1` in the maximum metric. The sums of their operator norms over terms containing any given site have bounds `J ≥ 0` and `0 ≤ λ ≤ b1Lambda0 β J R`, respectively. All sites have the same dimension `d ≥ 1`. On open squares the Gibbs state has logarithmic preparation range for `0 < ε < 1`. On any core containing the contacts, good terms have exact product contact marginals. For `g ≥ g₀` the bad terms together have marginal at most `C_pref exp(-c_R g)` times the full marginal in operator order.
- **Theorem B2 (6.1).** Both parts assume `AbdesselamRivasseau1995BKAR` [AR95], the forest formula and positive semidefiniteness of its interpolation matrix. The quadratic Majorana model has `k₀ ≥ 1` mode pairs per site, range bound `r` and one-particle norm bound `J ≥ 0`. The one-particle matrix `A₀` is real and skew-symmetric. Range and perturbation balls use Manhattan distance. The perturbations are `λ` times Hermitian even operators of norm at most one on radius-`r` balls, one per site. A positive threshold depending only on `k₀, r, β, J` works in both parts for `0 ≤ λ ≤ λ₀`. Part (1) proves two-sided Loewner factorization with positive definite even factors for `g ≥ g₀`. Part (2) uses Part (1) and Theorem C.1 to obtain fermionic thermal triviality at polylogarithmic range on open squares for `0 < ε < 1`.
- **Theorem C.1.** On an open square with `k₀ ≥ 1`, consider Hermitian even local terms with Manhattan support diameter at most `r` and per-site norm sum at most `J ≥ 0`. For sufficiently large `a`, sufficiently small positive `c₀` and sufficiently small nonnegative `q`, the theorem chooses a positive tile power `d` before the square size and accuracy. For `0 < ε < 1/2` it deduces fermionic thermal triviality from the contact test below, without an outside result.

**Contact geometry.** The two model estimates use a positive reference side `H_side` with each side length between `H_side/C_asp` and `C_asp H_side`, where `C_asp ≥ 1`. Each of one to six nonempty contacts lies within distance `t_K ≤ C_K g` of its side for `C_K > 0`. This counts the boundary as distance zero. Following [GoI, Section 2.4](https://doi.org/10.5281/zenodo.25436814), there are at most two contacts per vertical side and one per horizontal side. Pairwise Manhattan distance is at least `g > 0`. On a shared side, one contact’s longitudinal interval lies entirely before the other’s with a gap of at least `g`.

**Contact test for C.1.** Put `ℓ = log(100 n/ε)`, `b = ⌈a log ℓ⌉` and `t = ⌊b/100⌋`. Use the geometry above with `H_side = ⌈ℓ^d⌉`, `C_asp = 3`, `C_K = 1`, `g = ⌈b/4⌉` and `t_K ≤ 4t`. Enlarge each nonempty depth-`t` leg by `t` in the maximum metric. These notches are pairwise disjoint. Each contact lies in the remaining core within distance `t` of its own notch. For every such translated layout in the square the whole-term core Gibbs operator must admit a finite sum of positive semidefinite even operators. The bad marginal is bounded by `q` times the full marginal. Each good marginal satisfies both order bounds with strictly positive even contact factors and relative error `c₀ ℓ⁻³`.

## Supporting results and limits

The 14 declarations in `PerturbedThermalTriviality/Paper/Statements.lean` include the corner count and a check that four structures are inhabited on a 2×2 square with one single-site contact, `g = 1`, and zero Hamiltonians. This example only tests the data structures.

- **Construction in the library**
  - The graded reduction builds the outer circuit, controls both amplitude errors, performs the pair and interior trials and runs the contact instruments. It partitions the retained resources, prepares the doubled modes and proves the physical identity after the auxiliary trace.
  - `TileContactInput` uses translated rectangles, notches cut out by enlarged boundary legs, and a fixed power of the logarithmic scale. Theorem C.1 uses sufficiently large `a` and sufficiently small `c₀, q`, including `q = 0`. For B2(2), translation preserves the Majorana operators and the contact estimates. Tracing out the padding cancels a dimension factor against the rescaling of one contact.
  - `goI_prop317_spectral_flow_blocking_proof` proves the spectral-flow preparation of a retained word. It combines initialization, four layers of parity-even gates, the given final layers, and contraction under mode-grouped partial trace. The proof uses its own uniform polylogarithmic range estimate.
  - The C.3 modules place the vertical seams, including the two empty exterior lines. They bound the error of the truncated Gaussian evolutions by restricting the comparison to the current component. The vertical weights split at successful gaps, and the proof selects a common successful height for each paired window. Each horizontal cut acts in its strip. The approximation includes the effect of the two incident vertical seams and the preceding horizontal band.
  - The C.4 modules construct graded Kraus columns and prove contact support, factorization of the reference effect and its square root, and the polar form with a possibly singular reference. On a translated tile the trial uses the contact test, arm supports, capacity, trace-preserving output and both branch continuations, with the combined error bounded by `η < 1`. The positive even input supported outside the core may have correlations across tiles. The proof constructs the partition and gives the clean tiles a simultaneous circuit realization on doubled modes.
  - `goI_lemma_2_6_corner_count`, `lemma_C_2_car_ce_and_lr`, `lemma_C_3_parity_even_net`, `lemma_C_4_graded_kraus`, `lemma_C_5_commuting_idempotents_gap`, `lemma_C_5_parent_path_gap`, and `witness_jointly_satisfiable` are proved with no external hypotheses. The proof of C.1 uses the cut, thinning and percolation arguments directly. The separate `lemma_C_3_parity_even_net` proves that there is a commuting local algebra net on the Fock space whose algebra at each `S` contains every parity-even operator supported on `S`.
- **Scope of the supporting results.** The library includes complete positivity of the CAR conditional expectation, commutator and localization bounds for continuous time-dependent generators, and ground-state uniqueness for the retained-word path. It does not separately formalize the auxiliary Gaussian state and homomorphism of Lemma 6.3(4), the scalar bounds and zero-perturbation sandwich of Lemma 6.4(2), the all-real assertion and explicit family sum for the polymer expansion, or the specific constants and routing construction in Lemma C.5. The counts in [GoI, Lemma 2.6] are stated separately from its covering assertion, which is omitted. The examples in the introduction, the comparisons in Remark 6.2 and the zero-temperature asymptotics are outside the formalization.
- **Internal Section 6 lemma numbering:** in version 2 of the paper, Remark 6.2 increments the Section 6 lemma numbers by one relative to internal Lean helper names (`lemma_6_2_*` corresponds to printed Lemma 6.3, `lemma_6_3_*` to printed Lemma 6.4, `lemma_6_4_and_6_5_*` to printed Lemmas 6.5–6.6, and `prop_6_6_*` to printed Proposition 6.7).
- The dependency audit permits only `propext`, `Classical.choice` and `Quot.sound`.

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). `CLAIM_MAP.tsv` gives one row per mapped declaration. See the corresponding signature and definitions for the full hypotheses.

## How to check it

Install the pinned Lean 4 toolchain with `elan`. Run these commands in this folder, with the toolchain's NanoDa executable on the search path.

```bash
export PATH="$(lean --print-prefix)/bin:$PATH"
./scripts/check.sh
lake comparator --config comparator.json
```

The script checks `FROZEN_STATEMENTS_SHA256SUMS`, scans the sources, builds `PerturbedThermalTriviality`, `RegistrySolution`, and `RegistryChallenge`, and checks the axiom reports of all declarations in `CLAIM_MAP.tsv` against `AUDIT.md`. `lake comparator` verifies that the library proves the exact statements in `RegistryChallenge.lean` with only the three standard axioms. The last lines are `PASS Build, source scan and mapped declaration audit.` and `Your solution is okay!` respectively.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
