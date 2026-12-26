# Reading Guide: Weak Noncommuting Perturbations Keep 2D Commuting Spins and Free Fermions Thermally Trivial at Every Positive Temperature

Theorem numbers and section references follow **version 2** of the paper *Weak Noncommuting Perturbations Keep 2D Commuting Spins and Free Fermions Thermally Trivial at Every Positive Temperature*.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## 1. Architecture of the Library

All public definitions and typed external/companion hypotheses live in a single file:

- `PerturbedThermalTriviality/Defs.lean`: 2D lattice geometry (`Site`, `openRect`, `openSquare`, `l1Dist`, `linfDist`, `SideAnchoredContacts`), finite-dimensional matrix and Loewner order primitives (`opNorm`, `traceNorm`, `matExp`, `loewnerLe`, `gibbsUnnorm`, `gibbsState`), spin models and circuits (`CommutingPerturbedSpinHam`, `HCore`, `b1Lambda0`, `b1ParamA`, `SpinCircuitLayer`, `IsSpinThermallyTrivial`, `SatisfiesSpinCornerOrder`), Jordan–Wigner Majorana Clifford algebra (`ClOp`, `majorana`, `parityOp`, `IsParityEven`, `majoranaMonomial`, `IsFermSupportedOn`, `embedFerm`, `restrictFermOp`, `fermPartialTrace`, `carCondExp`, `QuadraticMajoranaHam`, `FermCircuitLayer`, `IsFermThermallyTrivial`, `LocalEvenFermHam`, `SatisfiesFermContactLoewner`), and the four named typed hypotheses (`BravyiVyalyi2005Structure`, `AbdesselamRivasseau1995BKAR`, `GoISection3CutsAndPercolation`, `GoIProp317SpectralFlowBlocking`).

All 14 headline statements are assembled in:

- `PerturbedThermalTriviality/Paper/Statements.lean`: formal theorem statements for version 2 of the paper (with exact scope differences documented in Section 3 below), wired directly to the proof modules below.

The compared subset submitted for `lake comparator` is:

- `RegistryChallenge.lean`: self-contained definitions (copied from `Defs.lean` in the same order, updating only the `carCondExp` equation comment from `(C.1)` to `(C.3)`, importing Mathlib only) and the two compared main theorems `PerturbedThermalTriviality.theorem_B1` and `PerturbedThermalTriviality.theorem_B2_part_1` with open proofs.
- `RegistrySolution.lean`: imports `PerturbedThermalTriviality`.
- `comparator.json`: configures `lake comparator` with `enable_nanoda: true` and `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`.

## 2. Proof Modules

1. **Geometry and Matrix Foundations**
   - `Proofs/CornerGeometry.lean`: proves `goI_lemma_2_6_corner_count_proof` (`[GoI, Lemma 2.6]`, eq. `(2.6)`), giving uniform `O(s²)`, `O(s³)`, and `O(r²)` corner neighborhood and pair counts independent of `H_side`, `Lx`, `Ly`, `g`.
   - `Proofs/MatrixBasics.lean`: spectral/Loewner helpers, `lemma_C_4_part1_F_sandwich`, and `lemma_C_5_commuting_idempotents_gap_proof` (exact commuting-idempotent identity and uniform spectral gap `ℋ² ≥ ℋ/2`).
   - `Proofs/MajoranaCAR.lean`: Jordan–Wigner Majorana relations (`majorana_isHermitian`, `majorana_sq`, `majorana_anticomm`, `majorana_isUnitary`), total parity operator, monomial trace orthogonality, Fourier expansion (`clOp_monomial_expansion`), Lemma C.2(1) (`lemma_C_2_part1_disjoint_even_comm`), Lemma C.2(2) (`lemma_C_2_part2_carCondExp`), Lemma C.3 (`lemma_C_3_parity_even_net_proof`), quadratic commutator `[H₀, γ_a] = -i (A₀ γ)_a`, and positivity/parity of `fermPartialTrace`.

2. **Theorem B1 (Theorem 5.1): Perturbed Commuting 2D Spin Hamiltonians**
   - `Proofs/B1_Polymer.lean`: `ℓ∞` ball and rooted connected animal counts (`card_linfBall_le`, `card_connected_rooted_le`), symmetric Dyson polymer expansion (`b1_dyson_polymer_activities`), and positive-weight noncommutative polymer engine with deletion-ratio bounds and tail inequality `(5.2)` (`b1_polymer_expansion_engine_exact`).
   - `Proofs/B1_Common.lean`: commuting factor decomposition (`C_P` and unassigned `e^{-β h_Y}`) and iterated multi-algebra `[BV05]` decomposition (`bv05_multi_commuting_algebras`).
   - `Proofs/B1_PartB.lean`: Section 5.2 (`theorem_B1_part_b_proof`), using strict `ℓ∞`-Voronoi cells, `CornerGeometry`, polymer tail `(5.2)`, and `[BV05]` contact-collar decomposition (`δ = 0`).
   - `Proofs/B1_GridGeom.lean`, `Proofs/B1_CircuitSynth.lean`, `Proofs/B1_WordTriviality.lean`, `Proofs/B1_PartA.lean`: Section 5.3 (`theorem_B1_part_a_proof`), implementing the Hastings logarithmic grid, MGF spoiling bound, large-polymer discard, deletion splitting, 2-Lipschitz horizontal deformation, 2-cell `[BV05]` decomposition, and 9-layer circuit synthesis (8 King-graph edge-colored 2-cell layers + 1 cell-unitary layer).
   - `Proofs/B1_Main.lean`: umbrella exporting `theorem_B1_part_a_proof`, `theorem_B1_part_b_proof`, and `theorem_B1_proof`.

3. **Theorem B2 (Theorem 6.1): Perturbed 2D Quadratic Majorana Fermions**
   - `Proofs/B2_Dilation.lean`: Section 6.2 (`quadOp_conj_majorana`, Gaudin KMS `gaussian_wick_theorem`, `twoAtanhMat_props`, `exists_gaussian_state_of_twoPoint`, `lemma_6_2_gaussian_stinespring_dilation`, and duplicated-field Pfaffian bound `‖pfaffianList (t ⊗ C) L‖ ≤ 1`).
   - `Proofs/B2_CombesThomas.lean`: Section 6.3 matrix analysis (`schur_test_opNorm`, `opNorm_submatrix_le`, `combes_thomas_resolvent_decay`, `duhamel_exp_product_sub_one`, `principal_log_entry_l1_bound`).
   - `Proofs/B2_Peeling.lean`: Section 6.5 (`prop_6_6_part2_hadamard_half_conj` via Hadamard's Three-Lines theorem, `prop_6_6_part4_peeling_similarity` with no condition-number loss, and `prop_6_6_peeling_engine` conjugated deletion-ratio induction and exponential decay `φ̃(d)`).
   - `Proofs/B2_Decay.lean`, `Proofs/B2_Lemma63.lean`, `Proofs/B2_PfaffianBKAR.lean`, `Proofs/B2_DysonStinespring.lean`, `Proofs/B2_PolymerTreeBound.lean`, `Proofs/B2_PolymerSplit.lean`, `Proofs/B2_PolymerRecursion.lean`, `Proofs/B2_Lemma64_65.lean`, `Proofs/B2_PolymerBKAR.lean`: Sections 6.3–6.4 (`lemma_6_3_spin_lift_loewner` and `lemma_6_4_and_6_5_polymer_bkar`), assembling the Spin-lift intertwiner `L = c_L exp(quadOp Y)` with corner `ℓ₁` bound and the Hermitian parity-even restricted partition operator with duplicated-field BKAR polymer gas `(6.4)`–`(6.5)`.
   - `Proofs/B2_Main.lean`: Section 6.5 (`theorem_B2_part_1_proof` and `theorem_B2_part_2_proof`), proving the two-sided Loewner contact factorization `(6.2)` with no condition-number loss and feeding it into Theorem C.1.

4. **Appendix C: Graded 2D Reduction Engine**
   - `Proofs/C_FilterAndPurify.lean`: Lemma C.4(2) (`lemma_C_4_part2_whitened_filter`) and Lemma C.4(3) (`lemma_C_4_part3_even_purification`).
   - `Proofs/C_GradedEngine.lean`: Lemma C.2(3) (`lemma_C_2_part3_even_lr`), Lemma C.5(1) applied to `parentPathHam` (`lemma_C_5_parent_path_gap_proof`), and conditional assembly of Theorem C.1 (`theorem_C1_proof`).

## 3. Named Typed Hypotheses and Scope Notes

Every external or companion result is an explicit hypothesis parameter (never a custom Lean axiom):

1. **`BravyiVyalyi2005Structure`** (used by `theorem_B1`, `theorem_B1_part_a`, `theorem_B1_part_b`): finite-dimensional commuting `*`-subalgebra block decomposition (`[BV05]`, Bravyi & Vyalyi, *Quantum Information and Computation* 5(3):187–215, 2005, Lemma 8).
2. **`AbdesselamRivasseau1995BKAR`** (used by `theorem_B2_part_1`, `theorem_B2_part_2`, `theorem_B2`): BKAR forest interpolation formula and PSD property of the forest Gram matrix `bkarGramMatrix` (`[AR95]`, Abdesselam & Rivasseau, *Lecture Notes in Physics* 446, 1995, Theorem III.1).
3. **`GoISection3CutsAndPercolation`** (used only by `theorem_C1`, `theorem_B2_part_2`, `theorem_B2`; **not** used by `theorem_B1` or `theorem_B2_part_1`): encapsulates the companion QBP cut, thinning, and defect percolation reduction of `[NK26]` and `[GoI, Lemmas 3.2–3.8]` transferred to `Cl⁺(Λ)` together with the graded Kraus polar-decomposition resource/filter outputs of Appendix C (Lemmas C.3–C.4).
4. **`GoIProp317SpectralFlowBlocking`** (used only by `theorem_C1`, `theorem_B2_part_2`, `theorem_B2`; **not** used by `theorem_B1` or `theorem_B2_part_1`): encapsulates Hastings–Wen Gaussian spectral flow localized via `carCondExp` and 4-layer transverse blocking (`[GoI, Proposition 3.17]`, transferred in Appendix C Lemma C.5(2)–(3)) preparing the exact physical state `wordPostTarget word postLayers` from the gapped parent path `parentPathHam word (wordResourceProj word) s`.

### Exact Scope Divergences vs. Paper Prose

- **Side-anchored contacts (`SideAnchoredContacts`)**: follows `[GoI, Lemma 2.6]` with 1 to 6 nonempty contacts (at most two each on left/right and one each on bottom/top), thickness `≤ C_K g`, pairwise `ℓ¹`-separation `≥ g`, and longitudinal separation `≥ g` along any shared side (`hSameSide`). For full collar strips of thickness `t_K` this agrees with pairwise `ℓ¹`-separation `≥ g`, while for arbitrary collar subsets `hSameSide` is slightly narrower.
- **Theorem B1 (`theorem_B1`)**: printed Theorem 5.1 has no part labels (we call its triviality sentence Part (a) and its contact sentence Part (b)); Part (a) takes `0 < ε < 1` with universal `C_range`, and Part (b) holds for any subset `D ⊆ openRect Lx Ly` containing the contacts with `c_R` and `g₀` depending only on `R`.
- **Internal Section 6 lemma numbering**: in version 2 of the paper, Remark 6.2 increments the Section 6 lemma numbers by one relative to internal Lean helper names (`lemma_6_2_*` = Lemma 6.3, `lemma_6_3_*` = Lemma 6.4, `lemma_6_4_and_6_5_*` = Lemmas 6.5–6.6, `prop_6_6_*` = Proposition 6.7). In `Defs.lean` the comment on `carCondExp` cites `(C.1)`, where version 2 prints `(C.3)`; `RegistryChallenge.lean` cites `(C.3)`.
- **Compared subset vs. full library**: `RegistryChallenge.lean` compares `theorem_B1` and `theorem_B2_part_1` only. `theorem_C1`, `theorem_B2_part_2`, `theorem_B2`, parts of Lemmas C.2, C.4, and C.5(1), `lemma_C_3_parity_even_net`, and `[GoI, Lemma 2.6]` are proved in `PerturbedThermalTriviality/Paper/Statements.lean` and audited by `PrintAxioms.lean` and `scripts/check.sh`, but are omitted from `RegistryChallenge.lean` because `theorem_C1` and `theorem_B2_part_2` rest on the companion/Appendix-C reduction interfaces (`GoISection3CutsAndPercolation`, stated for every `a > 0, c₀ > 0, 0 ≤ q < 1/100`, and `GoIProp317SpectralFlowBlocking`) and the lemmas are supporting results.
- **Lemma C.2(3)**: `lemma_C_2_car_ce_and_lr` proves the even Lieb–Robinson commutator and CAR conditional-expectation bound for time-independent finite-range parity-even generators `K` (`U = exp(i u K)`), whereas the paper statement also allows time-dependent `K(t)`.
- **Lemma C.4(2)–(3)**: `lemma_C_4_graded_kraus` proves the perturbation sandwich, parity-evenness and `‖T_vu - 1‖ ≤ ε_loc` of the whitened filter assuming full-space `G₀.PosDef` and the good-effect sandwich as hypotheses, and globally parity-even purification of any parity-even density matrix; singular-support pseudoinverse whitening and the Kraus-stack derivation of the effect sandwich are not formalized separately.
- **Theorem C.1**: `theorem_C1` quantifies the Case (a) contact Loewner hypothesis over every admissible side-anchored rectangle `openRect Lx Ly ⊆ openSquare L` and every subset `D ⊆ openRect Lx Ly` containing its contacts (which `theorem_B2_part_2` discharges directly via zero-padded core Hamiltonians).

## 4. Verification Checkers

- **Lean 4 kernel (`v4.37.1`)**: verifies all definitions, proofs, and `#print axioms` reports (`PrintAxioms.lean`, `scripts/check.sh`).
- **`lake comparator`**: verifies that `RegistrySolution` proves the exact statements of `RegistryChallenge` with only `propext`, `Classical.choice`, and `Quot.sound`.
- **`nanoda`**: independent external Lean kernel run alongside `lake comparator` (`enable_nanoda: true` in `comparator.json`) to cross-check the exported proof terms independently of Lean's own kernel.
