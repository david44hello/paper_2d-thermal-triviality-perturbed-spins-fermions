# Weak Noncommuting Perturbations Keep 2D Commuting Spins and Free Fermions Thermally Trivial at Every Positive Temperature

Lean 4 formalization of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25371885](https://doi.org/10.5281/zenodo.25371885)).

## What is in this repository

- `lean/`: Lean 4 (`v4.37.1`) formalization, statement comparison challenge (`RegistryChallenge.lean`), verification script, and reading guide. Start with the [README of the `lean` folder](lean/README.md).
- `LICENSE`: Apache License 2.0.

## What is proved

1. **Theorem B1 (Theorem 5.1) — Perturbed commuting 2D spin Hamiltonians.** Given the finite-dimensional commuting-algebra structure lemma (`[BV05]`) as an explicit hypothesis:
   - **Part (a):** For every inverse temperature $\beta > 0$, interaction range $R \ge 1$, reference strength $J \ge 0$, error $0 < \varepsilon < 1$, and perturbation strength $`\lambda \le \lambda_0(\beta, J, R)`$, the Gibbs state on any 2D open square is $`(C_{\mathrm{range}} L_{\mathrm{grid}}, \varepsilon)`$-thermally trivial at logarithmic range $`L_{\mathrm{grid}} = \lceil 4\cdot 10^4 R p^{-1}\log(8n/\varepsilon)\rceil`$.
   - **Part (b):** On any subset $D$ of a bounded-aspect rectangle containing 1 to 6 side-anchored contact strips at separation $`g \ge g_0`$, the unnormalized core Gibbs operator admits an operator-order corner contact decomposition with $\delta = 0$ on good terms and bad-term marginal weight $`q = C_{\mathrm{pref}} e^{-c_R g}`$ (with $`c_R`$ and $`g_0`$ depending only on $R$).
2. **Theorem B2 (Theorem 6.1) — Perturbed 2D quadratic Majorana fermions.**
   - **Part (1):** Given the BKAR forest formula (`[AR95]`) as an explicit hypothesis, for every $\beta > 0$ and every finite-range 2D quadratic Majorana Hamiltonian perturbed by weak finite-range parity-even interactions ($`\lambda \le \lambda_0(\beta, J, r, k_0)`$), for $`g \ge g_0`$ the unnormalized contact marginal satisfies the two-sided Loewner factorization $`(1 - C_0 e^{-cg})\prod_i \sigma_i \le \rho_K \le (1 + C_0 e^{-cg})\prod_i \sigma_i`$ with strictly positive parity-even $`\sigma_i`$ and no condition-number loss.
   - **Part (2) & Appendix C (Theorem C.1 and supporting lemmas):** All-temperature 2D fermionic $(\operatorname{polylog}(n/\varepsilon), \varepsilon)$-thermal triviality is proved in the library given `[AR95]` together with the companion/Appendix-C QBP cut, percolation, and spectral-flow blocking interfaces transferred to $`\mathrm{Cl}^+(\Lambda)`$. Supporting lemmas (corner counts `[GoI, Lemma 2.6]`, CAR conditional expectation, time-independent even Lieb–Robinson, `lemma_C_3_parity_even_net`, whitened filter and even purification, and commuting-idempotent spectral gap) are proved with no external hypotheses.

## What is compared

`lake comparator` checks that the library proves the exact statements in `lean/RegistryChallenge.lean`, which contains the two standalone research results `PerturbedThermalTriviality.theorem_B1` (both Parts (a) and (b)) and `PerturbedThermalTriviality.theorem_B2_part_1`. Neither compared theorem assumes any step of the paper; they take only `[BV05]` and `[AR95]` as explicit hypotheses.

## Check it

```bash
cd lean
./scripts/check.sh
lake comparator --config comparator.json
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
