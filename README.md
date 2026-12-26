# Weak Noncommuting Perturbations Keep 2D Commuting Spins and Free Fermions Thermally Trivial at Every Positive Temperature

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 18, 2026 UTC; This version: December 20, 2026 UTC; explicit LaTeX cross-references for cross-compiler portability)  
**Series:** Part II of three companion papers sharing one numbering  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25436816](https://doi.org/10.5281/zenodo.25436816) · [Zenodo (`v1`): 10.5281/zenodo.25371886](https://doi.org/10.5281/zenodo.25371886) · [latest version: 10.5281/zenodo.25371885](https://doi.org/10.5281/zenodo.25371885) · [Hexagon: 2612.04110](https://hexagonmath.org/2612.04110)

[Read the v2 paper](paper/2d_thermal_triviality_perturbed_spins_fermions_v2.pdf) · [v2 LaTeX source](paper/2d_thermal_triviality_perturbed_spins_fermions_v2.tex)

## Abstract

Hastings proved that every two-dimensional finite-range commuting quantum spin Hamiltonian has a thermally trivial Gibbs state at every nonzero temperature T > 0—meaning it is close in trace norm to a classical mixture of states prepared by polylogarithmic-range local quantum circuits from product states—and raised the open question of what happens for arbitrary noncommuting two-dimensional Hamiltonians. We establish unconditional all-temperature two-dimensional thermal triviality in two broad noncommuting model classes. (i) Arbitrary finite-range commuting spin Hamiltonians plus weak arbitrary noncommuting local perturbations have (polylog(n/ε), ε)-trivial Gibbs states at every T > 0 whenever the perturbation strength is below an explicit temperature-dependent threshold, with total circuit range O(log(n/ε)) at fixed temperature (Theorem B1). No spatial-mixing assumption on the reference is needed, so this covers weak noncommuting perturbations of critical and ordered two-dimensional Ising models at T ≤ T_c as well as perturbed two-dimensional toric codes on open squares. (ii) For arbitrary finite-range two-dimensional quadratic Majorana fermion Hamiltonians—including complex-hopping chiral Chern insulators and Bogoliubov–de Gennes superconductors—plus sufficiently weak arbitrary finite-range parity-even interactions, contact marginals on separated boundary strips satisfy a two-sided Loewner factorization with no condition-number loss, and the Gibbs state is fermionically (polylog(n/ε), ε)-trivial via explicit parity-even circuits (Theorem B2). For (ii) we develop a graded fermionic version of the global two-dimensional reduction theorem of a companion paper. The proved perturbation thresholds depend on the temperature and tend to zero as T → 0.

## Lean 4 Formalization

Lean 4 source: https://github.com/david44hello/paper_2d-thermal-triviality-perturbed-spins-fermions/tree/main/lean (three statements compared with `lake comparator` and checked by `nanoda 0.4.32`). The formalization covers the main theorems of version 2. Both conclusions of Theorem B1 use the finite-dimensional algebra decomposition of Bravyi and Vyalyi. Both parts of Theorem B2 use the forest formula and positivity result of Abdesselam and Rivasseau. These cited results are passed as theorem parameters. Their proofs remain outside Lean. Theorem C.1 proves the reduction under its stated contact test, which the proof of B2 supplies. The formal spin model uses a common site dimension. For varying dimensions, one can tensor each site with an auxiliary space to reach a common multiple, extend each interaction by the identity and trace out those spaces at the end. This last reduction is outside Lean. See the [checked statements and limits](lean/README.md) and [reading guide](lean/WHAT_TO_READ.md).

## License

- Manuscript (`paper/`): Copyright © 2026 Dave Goel. All rights reserved.
- Lean 4 formalization and repository documentation (`lean/` and root documentation): Copyright © 2026 Dave Goel. Licensed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE)).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2.02`** — [`timestamps/v2.02/TIMESTAMP_PROOF.md`](timestamps/v2.02/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2.02/SHA256SUMS.txt`](timestamps/v2.02/SHA256SUMS.txt) (163 files: lean/) | RFC 3161 (DigiCert): `2026-12-26 13:59:58 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-26 14:00 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 03:16:00 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980871** (`2026-12-20 03:25:21 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
