# Kernel axiom audit

Lean reported dependencies for 14 distinct declarations in 14 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `PerturbedThermalTriviality.goI_lemma_2_6_corner_count` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `PerturbedThermalTriviality.lemma_C_2_car_ce_and_lr` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `PerturbedThermalTriviality.lemma_C_3_parity_even_net` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `PerturbedThermalTriviality.lemma_C_4_graded_kraus` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `PerturbedThermalTriviality.lemma_C_5_commuting_idempotents_gap` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `PerturbedThermalTriviality.lemma_C_5_parent_path_gap` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `PerturbedThermalTriviality.theorem_B1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `PerturbedThermalTriviality.theorem_B1_part_a` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `PerturbedThermalTriviality.theorem_B1_part_b` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `PerturbedThermalTriviality.theorem_B2` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `PerturbedThermalTriviality.theorem_B2_part_1` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `PerturbedThermalTriviality.theorem_B2_part_2` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `PerturbedThermalTriviality.theorem_C1` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `PerturbedThermalTriviality.witness_jointly_satisfiable` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
