<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Theorem B1 is proved given [BV05] (Bravyi and Vyalyi 2005); Theorem B2(1) is proved given [AR95] (Abdesselam and Rivasseau 1995); Theorem B2(2) assumes [AR95] and two companion/Appendix-C graded-reduction interfaces; Theorem C.1 assumes only those two interfaces (all passed as explicit typed inputs; zero custom Lean axioms).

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

This folder formalizes Theorem B1 (Theorem 5.1; we call its triviality sentence Part (a) and its contact sentence Part (b)), Theorem B2 Part (1) (Theorem 6.1(1)), and, only under two further assumed interfaces, Theorem B2 Part (2) and Theorem C.1, together with parts of Lemmas C.2, C.4, and C.5(1), `lemma_C_3_parity_even_net`, the corner-count lemma `[GoI, Lemma 2.6]`, and a concrete nontriviality witness (14 theorems in `PerturbedThermalTriviality/Paper/Statements.lean`).

- **What is compared in `RegistryChallenge.lean`:** the two core standalone research results `PerturbedThermalTriviality.theorem_B1` (Theorem 5.1 — triviality sentence Part (a) for `0 < ε < 1` and contact sentence Part (b) with `c_R` and `g₀` depending only on `R`) and `PerturbedThermalTriviality.theorem_B2_part_1` (Theorem 6.1, Part (1)). Neither assumes any proof step of the paper; they take only two classical published results as explicit typed inputs passed as theorem parameters (not formalized here), and `SideAnchoredContacts` additionally requires longitudinal separation `≥ g` along any shared side (automatic for full strips, slightly narrower for arbitrary collar subsets) and allows at most two contacts on each of the left and right sides and at most one on each of the bottom and top sides:
  - `BravyiVyalyi2005Structure`: the finite-dimensional commuting-algebra structure lemma (`[BV05]`, Bravyi & Vyalyi 2005), used in Theorem B1.
  - `AbdesselamRivasseau1995BKAR`: the BKAR forest formula and positivity of its interpolation Gram matrix (`[AR95]`, Abdesselam & Rivasseau 1995), used in Theorem B2 Part (1).
- **What is proved in the library outside `RegistryChallenge.lean`:**
  - `theorem_B2_part_2`, `theorem_B2`, and `theorem_C1` are proved conditionally given two further typed interfaces (`GoISection3CutsAndPercolation` and `GoIProp317SpectralFlowBlocking`), which encapsulate the companion QBP cut/percolation and Hastings–Wen spectral-flow 4-layer blocking stages of `[NK26]` and `[GoI, Section 3]` transferred inside `Cl⁺(Λ)` (including steps of this paper's Appendix C). The first interface is stated for every `a > 0`, `c₀ > 0`, and `0 ≤ q < 1/100` (whereas the paper needs `a` large and `c₀, q` small). Because those interfaces package companion and Appendix C reduction steps rather than deriving them in Lean from scratch, `theorem_C1`, `theorem_B2_part_2`, and `theorem_B2` are kept proved in the library and excluded from `RegistryChallenge.lean`.
  - `goI_lemma_2_6_corner_count`, `lemma_C_2_car_ce_and_lr`, `lemma_C_3_parity_even_net`, `lemma_C_4_graded_kraus`, `lemma_C_5_commuting_idempotents_gap`, `lemma_C_5_parent_path_gap`, and `witness_jointly_satisfiable` are proved with no external hypotheses. Note that the paper's Lemma C.3 (QBP cuts, thinning, and percolation) is not proved separately; `lemma_C_3_parity_even_net` proves only that there is a commuting local algebra net on the Fock space whose algebra at each `S` contains every parity-even operator supported on `S`.
- **Not formalized in Lean:** the auxiliary Gaussian state and `∗`-homomorphism `ι` in Lemma 6.3(4) (replaced by the Pfaffian dilation formula); the `c_L` bounds and `λ = 0` sandwich of Lemma 6.4(2); the separate commutator bound `(C.5)`, time-dependent generators, and complete positivity in Lemma C.2; the paper's Lemma C.3; singular-support whitening, the Kraus-stack effect-sandwich derivation, the parity-intertwining isometry of Lemma C.4(3) and its unitary extension, and the bounded-diameter preparation in Lemma C.4(1); ground-state uniqueness and parts (2)–(3) of Lemma C.5; and the in-Lean construction of the QBP cut, thinning, defect percolation, and spectral-flow blocking stages encapsulated in `GoISection3CutsAndPercolation` and `GoIProp317SpectralFlowBlocking`.
- **Internal Section 6 lemma numbering:** in version 2 of the paper, Remark 6.2 increments the Section 6 lemma numbers by one relative to internal Lean helper names (`lemma_6_2_*` corresponds to printed Lemma 6.3, `lemma_6_3_*` to printed Lemma 6.4, `lemma_6_4_and_6_5_*` to printed Lemmas 6.5–6.6, and `prop_6_6_*` to printed Proposition 6.7). In `Defs.lean` the comment on `carCondExp` cites `(C.1)`, where version 2 prints `(C.3)`; `RegistryChallenge.lean` cites `(C.3)`.
- All proofs use only Lean's three standard axioms; no custom axioms are declared.

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). `CLAIM_MAP.tsv` gives one row per theorem with its exact scope.

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
lake comparator --config comparator.json
```

The script checks `FROZEN_STATEMENTS_SHA256SUMS`, scans the sources, builds `PerturbedThermalTriviality`, `RegistrySolution`, and `RegistryChallenge`, and checks the axiom reports of all declarations in `CLAIM_MAP.tsv` against `AUDIT.md`. `lake comparator` verifies that the library proves the exact statements in `RegistryChallenge.lean` with only the three standard axioms.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
