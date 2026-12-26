-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.CornerGeometry
public import PerturbedThermalTriviality.Proofs.MatrixBasics
public import PerturbedThermalTriviality.Proofs.MajoranaCAR
public import PerturbedThermalTriviality.Proofs.C_FilterAndPurify
public import PerturbedThermalTriviality.Proofs.C_GradedEngine
public import PerturbedThermalTriviality.Proofs.B1_Main
public import PerturbedThermalTriviality.Proofs.B2_Main

/-!
# Formal statements of the main theorems and lemmas

This file collects the exact formal statements corresponding to:
- `[GoI, Lemma 2.6]`: Corner neighborhood and pair count (`goI_lemma_2_6_corner_count`).
- **Theorem B1 (Theorem 5.1)**: Perturbed commuting 2D spin Hamiltonians
  (`theorem_B1_part_a`, `theorem_B1_part_b`, `theorem_B1`).
- **Theorem B2 (Theorem 6.1)**: Perturbed 2D quadratic Majorana fermions
  (`theorem_B2_part_1`, `theorem_B2_part_2`, `theorem_B2`).
- **Appendix C (Theorem C.1 and Lemmas C.2–C.5)**: Graded 2D reduction engine on `Cl⁺(Λ)`
  (`lemma_C_2_car_ce_and_lr`, `lemma_C_3_parity_even_net`, `lemma_C_4_graded_kraus`,
  `lemma_C_5_commuting_idempotents_gap`, `theorem_C1`).
- **Nontriviality witness**: Concrete joint satisfiability of the hypotheses on a finite
  2D open square (`witness_jointly_satisfiable`).

Every theorem comment names all hypotheses of its statement. All cited external or
companion results appear as explicit typed hypotheses (`BravyiVyalyi2005Structure`,
`AbdesselamRivasseau1995BKAR`, `GoISection3CutsAndPercolation`,
`GoIProp317SpectralFlowBlocking`); no custom foundational postulates are declared.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-! ## Auxiliary Lemma: Corner Neighborhood and Pair Count (`[GoI, Lemma 2.6]`) -/

/-- **Corner Neighborhood and Pair Count (`[GoI, Lemma 2.6]`, eq. `(2.6)`).**
For any side-anchored boundary contact strips `K₁, …, K_p` of thickness `t_K ≤ C_K g`
at pairwise `ℓ¹`-separation `≥ g` on `[1, Lx] × [1, Ly]` of bounded aspect ratio `C_asp`
(with `0 < Lx, Ly, g, H_side, C_K`, `1 ≤ C_asp`, `1 ≤ p ≤ 6`), there exists a constant
`C_geom > 0` depending only on `(C_K, C_asp)`—independent of `H_side`, `Lx`, `Ly`, `g`—such
that for every distinct `i ≠ j` and every `s ≥ g`:
1. `|{x ∈ K_i : ∃ y ∈ K_j, l1Dist x y ≤ s}| ≤ C_geom * s²`;
2. `|{(x, y) ∈ K_i × K_j : l1Dist x y = s}| ≤ C_geom * s³`;
3. For every `r : ℕ` with `g ≤ 2 * r`,
   `|{x ∈ openRect Lx Ly : ∃ i ≠ j, (∃ y ∈ K_i, l1Dist x y ≤ r) ∧ (∃ z ∈ K_j, l1Dist x z ≤ r)}| ≤ C_geom * r²`. -/
theorem goI_lemma_2_6_corner_count
    (C_K C_asp : ℝ) (hCK : 0 < C_K) (hCasp : 1 ≤ C_asp) :
    ∃ C_geom : ℝ, 0 < C_geom ∧
      ∀ (Lx Ly g : ℕ) (H_side : ℝ)
        (C : SideAnchoredContacts Lx Ly g H_side C_K C_asp),
        (∀ (i j : Fin C.p), i ≠ j → ∀ (s : ℕ), g ≤ s →
          (((C.K i).filter fun x => ∃ y ∈ C.K j, l1Dist x y ≤ s).card : ℝ) ≤
            C_geom * (s : ℝ) ^ 2) ∧
        (∀ (i j : Fin C.p), i ≠ j → ∀ (s : ℕ), g ≤ s →
          ((((C.K i) ×ˢ (C.K j)).filter fun xy => l1Dist xy.1 xy.2 = s).card : ℝ) ≤
            C_geom * (s : ℝ) ^ 3) ∧
        (∀ (r : ℕ), g ≤ 2 * r →
          (((openRect Lx Ly).filter fun x =>
              ∃ i j : Fin C.p, i ≠ j ∧
                (∃ y ∈ C.K i, l1Dist x y ≤ r) ∧
                (∃ z ∈ C.K j, l1Dist x z ≤ r)).card : ℝ) ≤
            C_geom * (r : ℝ) ^ 2) :=
  goI_lemma_2_6_corner_count_proof C_K C_asp hCK hCasp

/-! ## Theorem B1 (Theorem 5.1): Perturbed Commuting 2D Spin Hamiltonians -/

/-- **Theorem B1 (Theorem 5.1), Part (a): Logarithmic-range thermal triviality.**
Given `[BV05]` (`BravyiVyalyi2005Structure`), there exists a universal constant `C_range > 0`
such that for any open square `openSquare L_box` (`0 < L_box`), local dimension `d ≥ 1`,
interaction range `R ≥ 1`, reference strength `J ≥ 0`, inverse temperature `β > 0`,
error tolerance `0 < ε < 1`, perturbation strength `0 ≤ lam ≤ b1Lambda0 β J R`, and any
`sys : CommutingPerturbedSpinHam (openSquare L_box) d R J lam`, the Gibbs state
`gibbsState β sys.H` is `(C_range * L_grid, ε)`-trivial, where
`p = exp(-2 β J (13 R)²)` and `L_grid = ⌈4·10⁴ R p⁻¹ log(8 n / ε)⌉`. -/
theorem theorem_B1_part_a
    (hBV : BravyiVyalyi2005Structure) :
    ∃ C_range : ℝ, 0 < C_range ∧
      ∀ (L_box d R : ℕ) (β J lam ε : ℝ)
        (sys : CommutingPerturbedSpinHam (openSquare L_box) d R J lam),
        0 < L_box → 0 < β → 0 < ε → ε < 1 → lam ≤ b1Lambda0 β J R →
        let n : ℕ := (openSquare L_box).card
        let p_del : ℝ := Real.exp (-2 * β * J * ((13 * R : ℕ) : ℝ) ^ 2)
        let L_grid : ℕ := Nat.ceil (40000 * (R : ℝ) * p_del⁻¹ * Real.log (8 * (n : ℝ) / ε))
        IsSpinThermallyTrivial (openSquare L_box) d (C_range * (L_grid : ℝ)) ε
          (gibbsState β sys.H) :=
  theorem_B1_part_a_proof hBV

/-- **Theorem B1 (Theorem 5.1), Part (b): Operator-order corner contact factorization (`δ = 0`).**
Given `[BV05]` (`BravyiVyalyi2005Structure`), for every integer range `R ≥ 1` there exist a
decay rate `c_R > 0` and threshold `g₀ : ℕ` depending only on `R`, and for every fixed
contact-geometry bounds `C_K > 0`, `C_asp ≥ 1` there exists `C_pref > 0` depending only on
`(R, C_K, C_asp)`, such that on any rectangle `openRect Lx Ly` and any subset
`D ⊆ openRect Lx Ly` containing 1 to 6 nonempty side-anchored contact strips
`C : SideAnchoredContacts Lx Ly g H_side C_K C_asp` (thickness `≤ C_K g`, pairwise `ℓ¹`
separation `≥ g`, same-side longitudinal separation `≥ g`) with `g ≥ g₀`, for every `d ≥ 1`,
`β > 0`, `J ≥ 0`, `0 ≤ lam ≤ b1Lambda0 β J R`, and `sys : CommutingPerturbedSpinHam (openRect Lx Ly) d R J lam`,
the core Gibbs operator `gibbsUnnorm β (sys.HCore D)` satisfies `SatisfiesSpinCornerOrder`
(`δ = 0` exact product marginals on good terms, bad-term marginal weight `q = C_pref * exp(-c_R * g)`). -/
theorem theorem_B1_part_b
    (hBV : BravyiVyalyi2005Structure)
    (R : ℕ) (hR : 1 ≤ R) :
    ∃ (c_R : ℝ) (g₀ : ℕ), 0 < c_R ∧
      ∀ (C_K C_asp : ℝ), 0 < C_K → 1 ≤ C_asp →
        ∃ (C_pref : ℝ), 0 < C_pref ∧
          ∀ (Lx Ly g d : ℕ) (H_side β J lam : ℝ)
            (C : SideAnchoredContacts Lx Ly g H_side C_K C_asp)
            (D : Finset Site) (_hD : D ⊆ openRect Lx Ly)
            (hKi : ∀ i : Fin C.p, C.K i ⊆ D)
            (sys : CommutingPerturbedSpinHam (openRect Lx Ly) d R J lam),
            g₀ ≤ g → 0 < β → lam ≤ b1Lambda0 β J R →
            SatisfiesSpinCornerOrder hKi (C_pref * Real.exp (-c_R * (g : ℝ)))
              (gibbsUnnorm β (sys.HCore D)) :=
  theorem_B1_part_b_proof hBV R hR

/-- **Theorem B1 (Theorem 5.1, combined).**
Given `[BV05]` (`BravyiVyalyi2005Structure`), both Parts (a) and (b) hold simultaneously
under all stated hypotheses (with `c_R` and `g₀` depending only on `R`, and `C_pref`
depending only on `(R, C_K, C_asp)`). -/
theorem theorem_B1
    (hBV : BravyiVyalyi2005Structure) :
    (∃ C_range : ℝ, 0 < C_range ∧
      ∀ (L_box d R : ℕ) (β J lam ε : ℝ)
        (sys : CommutingPerturbedSpinHam (openSquare L_box) d R J lam),
        0 < L_box → 0 < β → 0 < ε → ε < 1 → lam ≤ b1Lambda0 β J R →
        let n : ℕ := (openSquare L_box).card
        let p_del : ℝ := Real.exp (-2 * β * J * ((13 * R : ℕ) : ℝ) ^ 2)
        let L_grid : ℕ := Nat.ceil (40000 * (R : ℝ) * p_del⁻¹ * Real.log (8 * (n : ℝ) / ε))
        IsSpinThermallyTrivial (openSquare L_box) d (C_range * (L_grid : ℝ)) ε
          (gibbsState β sys.H)) ∧
    (∀ (R : ℕ), 1 ≤ R →
      ∃ (c_R : ℝ) (g₀ : ℕ), 0 < c_R ∧
        ∀ (C_K C_asp : ℝ), 0 < C_K → 1 ≤ C_asp →
          ∃ (C_pref : ℝ), 0 < C_pref ∧
            ∀ (Lx Ly g d : ℕ) (H_side β J lam : ℝ)
              (C : SideAnchoredContacts Lx Ly g H_side C_K C_asp)
              (D : Finset Site) (_hD : D ⊆ openRect Lx Ly)
              (hKi : ∀ i : Fin C.p, C.K i ⊆ D)
              (sys : CommutingPerturbedSpinHam (openRect Lx Ly) d R J lam),
              g₀ ≤ g → 0 < β → lam ≤ b1Lambda0 β J R →
              SatisfiesSpinCornerOrder hKi (C_pref * Real.exp (-c_R * (g : ℝ)))
                (gibbsUnnorm β (sys.HCore D))) :=
  ⟨theorem_B1_part_a hBV, fun R hR =>
    theorem_B1_part_b hBV R hR⟩

/-! ## Appendix C (Lemmas C.2–C.5 and Theorem C.1): Graded 2D Reduction Engine -/

/-- **Lemma C.2: Parity-Even Commutativity, CAR Conditional Expectation, and Even Lieb--Robinson.**
For any finite lattice `Λ` with `k₀ ≥ 1` (`m₀ = 2 k₀` Majorana modes per site):
1. Any two parity-even operators supported on disjoint subsets `A, B ⊆ Λ` commute identically.
2. For any `S ⊆ Λ`, `carCondExp S` maps `Cl⁺(Λ)` into `Cl⁺(S)`, is unital, Hermiticity-preserving,
   operator-norm-contractive (`opNorm (carCondExp S X) ≤ opNorm X`), satisfies
   `carCondExp S₁ (carCondExp S₂ X) = carCondExp (S₁ ∩ S₂) X`, and obeys the commutator bound
   `opNorm (X - carCondExp S X) ≤ sup_{I ⊆ modes(Λ \ S)} opNorm (X * γ_I - γ_I * X)`.
3. For any **time-independent** finite-range parity-even generator `K = ∑_{α} K_α ∈ Cl⁺(Λ)`
   with overlap bound `χ ≥ 0`, evolution time `u : ℝ`, parity-even seed `O ∈ Cl⁺(S₀)`, and
   exterior subset `Λ \ S` at interaction-graph distance `≥ l_S` from `S₀`, the evolved
   operator `O(u) = e^{i u K} O e^{-i u K}` satisfies
   `opNorm (O(u) - carCondExp S (O(u))) ≤ 2 * opNorm O * exp (2 * e * χ * |u| - l_S)`. -/
theorem lemma_C_2_car_ce_and_lr
    (Λ : Finset Site) (k₀ : ℕ) (_hk₀ : 1 ≤ k₀) :
    (∀ (A B : Finset Site) (X Y : ClOp Λ k₀),
      Disjoint A B → IsFermSupportedOn A X → IsParityEven X →
      IsFermSupportedOn B Y → IsParityEven Y → X * Y = Y * X) ∧
    (∀ (S S₁ S₂ : Finset Site) (X : ClOp Λ k₀),
      IsParityEven X →
      carCondExp S (1 : ClOp Λ k₀) = 1 ∧
      IsParityEven (carCondExp S X) ∧
      IsFermSupportedOn S (carCondExp S X) ∧
      (X.IsHermitian → (carCondExp S X).IsHermitian) ∧
      opNorm (carCondExp S X) ≤ opNorm X ∧
      carCondExp S₁ (carCondExp S₂ X) = carCondExp (S₁ ∩ S₂) X ∧
      ∃ I ∈ (modesOf Λ k₀ (Λ \ S)).powerset,
        opNorm (X - carCondExp S X) ≤
          opNorm (X * majoranaMonomial I - majoranaMonomial I * X)) ∧
    (∀ (r : ℕ) (J χ u : ℝ) (S₀ S : Finset Site) (l_S : ℕ)
      (K : LocalEvenFermHam Λ k₀ r J) (O : ClOp Λ k₀),
      0 ≤ χ → IsFermSupportedOn S₀ O → IsParityEven O →
      (∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X S₀), opNorm (K.h X) ≤ χ) →
      (∀ Y ∈ Λ.powerset, K.h Y ≠ 0 →
        ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y), opNorm (K.h X) ≤ χ) →
      (∀ k < l_S, ∀ x ∈ Λ \ S, ¬ K.InteractReachable S₀ k x) →
      let U : ClOp Λ k₀ := matExp ((Complex.I * (u : ℂ)) • K.H)
      let Ou : ClOp Λ k₀ := Uᴴ * O * U
      opNorm (Ou - carCondExp S Ou) ≤
        2 * opNorm O * Real.exp (2 * Real.exp 1 * χ * |u| - (l_S : ℝ))) :=
  ⟨fun A B X Y hdisj hA hAe hB hBe =>
      lemma_C_2_part1_disjoint_even_comm A B X Y hdisj hA hAe hB hBe,
   fun S S₁ S₂ X hX => lemma_C_2_part2_carCondExp S S₁ S₂ X hX,
   fun _ _ _ _ _ _ _ K O hχ hOs hOe hOvl0 hOvl hDist =>
      lemma_C_2_part3_even_lr K O hχ hOs hOe hOvl0 hOvl hDist⟩

/-- **Lemma C.3: Parity-Even Local Algebra Net.**
For any finite lattice `Λ` and `k₀ ≥ 1`, the parity-even subalgebras `Cl⁺(S)` (`S ⊆ Λ`)
equipped with `carCondExp` form a `CommutingLocalAlgebraNet Λ` on `FockBasis Λ k₀`. -/
theorem lemma_C_3_parity_even_net
    (Λ : Finset Site) (k₀ : ℕ) (hk₀ : 1 ≤ k₀) :
    ∃ net : CommutingLocalAlgebraNet Λ,
      net.Basis = FockBasis Λ k₀ ∧
      ∀ (S : Finset Site) (X : ClOp Λ k₀),
        IsFermSupportedOn S X ∧ IsParityEven X →
        ∃ h : net.Basis = FockBasis Λ k₀, net.inAlg S (h ▸ X) :=
  lemma_C_3_parity_even_net_proof Λ k₀ hk₀

/-- **Lemma C.4: Graded Kraus Filter Bounds and Globally Parity-Even Purification.**
For any finite lattice `Λ` (`k₀ ≥ 1`):
1. If `F = (1 + E) * F₀` with `E, F₀ ∈ Cl⁺(Λ)` and `opNorm E ≤ 1/9`, then
   `(1 - 3 ‖E‖) • (F₀ᴴ * F₀) ≤ₗ Fᴴ * F ≤ₗ (1 + 3 ‖E‖) • (F₀ᴴ * F₀)`.
2. Assuming parity-even `G_vu, G₀ ∈ Cl⁺(Λ)` with `G_vu.PosSemidef`, full-space `G₀.PosDef`,
   `0 ≤ ε_loc < 1`, and the good-effect sandwich `(1 - ε_loc) • G₀ ≤ₗ G_vu ≤ₗ (1 + ε_loc) • G₀`,
   the whitened filter `T_vu := CFC.sqrt ((CFC.sqrt G₀)⁻¹ * G_vu * (CFC.sqrt G₀)⁻¹)` is
   parity-even and satisfies `opNorm (T_vu - 1) ≤ ε_loc`.
3. Every parity-even density matrix `ρ ∈ Cl⁺(Λ)` admits a globally parity-even purification
   on `Λ` with `k₀` ancilla pairs per site. -/
theorem lemma_C_4_graded_kraus
    (Λ : Finset Site) (k₀ : ℕ) (_hk₀ : 1 ≤ k₀) :
    (∀ (F₀ E : ClOp Λ k₀),
      IsParityEven F₀ → IsParityEven E → opNorm E ≤ (1 : ℝ) / 9 →
      let F : ClOp Λ k₀ := (1 + E) * F₀
      loewnerLe (((1 - 3 * opNorm E : ℝ) : ℂ) • (F₀ᴴ * F₀)) (Fᴴ * F) ∧
      loewnerLe (Fᴴ * F) (((1 + 3 * opNorm E : ℝ) : ℂ) • (F₀ᴴ * F₀))) ∧
    (∀ (G_vu G₀ : ClOp Λ k₀) (ε_loc : ℝ),
      IsParityEven G_vu → IsParityEven G₀ →
      G_vu.PosSemidef → G₀.PosDef → 0 ≤ ε_loc → ε_loc < 1 →
      loewnerLe (((1 - ε_loc : ℝ) : ℂ) • G₀) G_vu →
      loewnerLe G_vu (((1 + ε_loc : ℝ) : ℂ) • G₀) →
      let S₀ : ClOp Λ k₀ := CFC.sqrt G₀
      let T_vu : ClOp Λ k₀ := CFC.sqrt (S₀⁻¹ * G_vu * S₀⁻¹)
      IsParityEven T_vu ∧ opNorm (T_vu - 1) ≤ ε_loc) ∧
    (∀ (ρ : ClOp Λ k₀),
      IsDensityMat ρ → IsParityEven ρ →
      ∃ (ψ : ClOp Λ (k₀ + k₀)),
        IsDensityMat ψ ∧ IsParityEven ψ ∧ ψ * ψ = ψ ∧
        fermPartialTraceAnc (anc := k₀) ψ = ρ) :=
  ⟨fun F₀ E _ _ hE => lemma_C_4_part1_F_sandwich F₀ E hE,
   fun G_vu G₀ ε_loc hEvu hE0 hPvu hP0 hε0 hε1 hlo hhi =>
      lemma_C_4_part2_whitened_filter G_vu G₀ ε_loc hEvu hE0 hPvu hP0 hε0 hε1 hlo hhi,
   fun ρ hDens hEven => lemma_C_4_part3_even_purification ρ hDens hEven⟩

/-- **Lemma C.5(1): Commuting-Idempotent Identity and Uniform Spectral Gap `ℋ(s)² ≥ ℋ(s)/2`.**
For any finite family of commuting idempotents `D : Fin m → Matrix ι ι ℂ` (`D i * D j = D j * D i`,
`D i * D i = D i`), putting `ℋ := ∑ i, (D i)ᴴ * D i`:
1. Exact identity:
   `ℋ * ℋ = (∑ i, ∑ j, (D i * D j)ᴴ * (D i * D j)) + ∑ i, ∑ j, (D i)ᴴ * (D i * (D j)ᴴ - (D j)ᴴ * D i) * D j`.
2. If the symmetric commutator row sum obeys `∀ i, ∑ j, opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i) ≤ 1/2`,
   then `((1/2 : ℝ) : ℂ) • ℋ ≤ₗ ℋ * ℋ` (uniform spectral gap `γ₀ = 1/2`). -/
theorem lemma_C_5_commuting_idempotents_gap
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (D : Fin m → Matrix ι ι ℂ)
    (hIdem : ∀ i : Fin m, D i * D i = D i)
    (hComm : ∀ i j : Fin m, D i * D j = D j * D i) :
    let H : Matrix ι ι ℂ := ∑ i : Fin m, (D i)ᴴ * D i
    (H * H = (∑ i : Fin m, ∑ j : Fin m, (D i * D j)ᴴ * (D i * D j)) +
      ∑ i : Fin m, ∑ j : Fin m, (D i)ᴴ * (D i * (D j)ᴴ - (D j)ᴴ * D i) * D j) ∧
    ((∀ i : Fin m, ∑ j : Fin m, opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i) ≤ (1 : ℝ) / 2) →
      loewnerLe (((1 : ℝ) / 2 : ℂ) • H) (H * H)) :=
  lemma_C_5_commuting_idempotents_gap_proof D hIdem hComm

/-- **Lemma C.5(1) applied to `parentPathHam`**: Given a `RetainedPercolationWord` carrying
the graded resource/filter properties (`hResSupp`, `hResEven`, `hTileSupp`, `hTileEven`,
`hTileClose`, `hIncidence`, `hTileIncidence`) and obeying `maxDeg^3 * epsLoc ≤ 1/100`,
together with any family of orthogonal parity-even resource projectors `Q` supported on
`word.resRegion i`, the interpolating product `parentPathSim word s` is invertible and the
parent Hamiltonian `ℋ(s) = parentPathHam word Q s` is parity-even, positive semidefinite,
and satisfies the uniform spectral gap `ℋ(s)² ≥ ℋ(s)/2` for all `s ∈ [0, 1]`. -/
theorem lemma_C_5_parent_path_gap
    {Λ : Finset Site} {k₀ : ℕ}
    (word : RetainedPercolationWord Λ k₀)
    (Q : Fin word.numResources → ClOp Λ k₀)
    (hSmall : (word.maxDeg : ℝ) ^ 3 * word.epsLoc ≤ (1 : ℝ) / 100)
    (hQ : ∀ i : Fin word.numResources,
      IsParityEven (Q i) ∧ IsFermSupportedOn (word.resRegion i) (Q i) ∧
      (Q i).IsHermitian ∧ Q i * Q i = Q i)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsUnit (parentPathSim word s).det ∧
    IsParityEven (parentPathHam word Q s) ∧
    (parentPathHam word Q s).PosSemidef ∧
    loewnerLe (((1 : ℝ) / 2 : ℂ) • parentPathHam word Q s)
      (parentPathHam word Q s * parentPathHam word Q s) :=
  lemma_C_5_parent_path_gap_proof word Q hSmall hQ s hs0 hs1

/-- **Theorem C.1: Graded 2D Reduction Engine, Two-Sided Loewner Case (a) (conditional assembly).**
Given the parity-even QBP cut, thinning, percolation, and graded-Kraus stage
(`GoISection3CutsAndPercolation`) and the Hastings--Wen spectral-flow 4-layer blocking stage
for the exact physical target state `wordPostTarget` (`GoIProp317SpectralFlowBlocking`),
for any fixed `k₀ ≥ 1` (`m₀ = 2 k₀` Majorana modes per site), `r : ℕ`, `β > 0`, `J ≥ 0`,
and tile parameters `a > 0`, `c₀ > 0`, `0 ≤ q < 1/100`, there exist **uniform**
polylogarithmic circuit constants `C_poly > 0` and `deg : ℕ` (independent of `L` and `ε`)
such that for every 2D open square `openSquare L` (`0 < L`), every `0 < ε < 1/2`, and every
finite-range parity-even Hamiltonian `sys : LocalEvenFermHam (openSquare L) k₀ r J` whose
whole-term restriction `sys.HCore` satisfies `SatisfiesFermContactLoewner` (with
`b = ⌈a log ℓ⌉`, `g = b/4`, `t_K ≤ 4⌊b/100⌋`, `δ = c₀ ℓ⁻³`) on every admissible
side-anchored rectangle `openRect Lx Ly ⊆ openSquare L` and subset `D ⊆ openRect Lx Ly`
containing its contacts, the Gibbs state `gibbsState β sys.H` is fermionically
`(C_poly * (log(n/ε))^deg, ε)`-trivial. -/
theorem theorem_C1
    (hCuts : GoISection3CutsAndPercolation)
    (hFlow : GoIProp317SpectralFlowBlocking)
    (k₀ r : ℕ) (β J a c₀ q : ℝ)
    (hk₀ : 1 ≤ k₀) (hβ : 0 < β) (hJ : 0 ≤ J)
    (ha : 0 < a) (hc₀ : 0 < c₀) (hq0 : 0 ≤ q) (hq1 : q < (1 : ℝ) / 100) :
    ∃ (C_poly : ℝ) (deg : ℕ), 0 < C_poly ∧
      ∀ (L : ℕ) (ε : ℝ) (sys : LocalEvenFermHam (openSquare L) k₀ r J),
        0 < L → 0 < ε → ε < (1 : ℝ) / 2 →
        (let ℓ : ℝ := Real.log (100 * ((openSquare L).card : ℝ) / ε)
         let b : ℕ := Nat.ceil (a * Real.log ℓ)
         ∀ (Lx Ly : ℕ) (H_side : ℝ)
           (C : SideAnchoredContacts Lx Ly (b / 4) H_side 1 2)
           (D : Finset Site) (hTsub : openRect Lx Ly ⊆ openSquare L)
           (hDsubT : D ⊆ openRect Lx Ly) (hKi : ∀ i : Fin C.p, C.K i ⊆ D),
           C.t_K ≤ 4 * (b / 100) →
           SatisfiesFermContactLoewner hKi q (c₀ * ℓ ^ (-3 : ℤ))
             (gibbsUnnorm β (sys.HCore (Finset.Subset.trans hDsubT hTsub)))) →
        IsFermThermallyTrivial (openSquare L) k₀
          (C_poly * (Real.log (((openSquare L).card : ℝ) / ε)) ^ deg)
          ε (gibbsState β sys.H) :=
  theorem_C1_proof hCuts hFlow k₀ r β J a c₀ q hk₀ hβ hJ ha hc₀ hq0 hq1

/-! ## Theorem B2 (Theorem 6.1): Perturbed 2D Quadratic Majorana Fermions -/

/-- **Theorem B2 (Theorem 6.1), Part (1): Two-Sided Loewner Contact Factorization.**
Given `[AR95]` (`AbdesselamRivasseau1995BKAR`), for every `k₀ ≥ 1` (`m₀ = 2 k₀`), `r : ℕ`,
`β > 0`, `J ≥ 0`, there exist a geometry-free microscopic perturbation threshold `lam₀ > 0`
and decay rate `c > 0` (depending only on `(β, J, r, k₀)`), such that for every fixed
contact-geometry bounds `C_K > 0`, `C_asp ≥ 1`, there exist `C₀ > 0` and `g₀ : ℕ`
(independent of `H_side`, `Lx`, `Ly`, `g`) such that for any rectangle `openRect Lx Ly`
with side-anchored contacts `C : SideAnchoredContacts Lx Ly g H_side C_K C_asp` (`g ≥ g₀`)
and any `sys : QuadraticMajoranaHam (openRect Lx Ly) k₀ r J lam` with `0 ≤ lam ≤ lam₀`,
the unnormalized contact marginal `ρ_K = fermPartialTrace hK (gibbsUnnorm β sys.H)` satisfies
`(1 - C₀ e^{-c g}) ∏_i σ_i ≤ₗ ρ_K ≤ₗ (1 + C₀ e^{-c g}) ∏_i σ_i` for strictly positive
parity-even operators `σ_i > 0` supported on `C.K i`. -/
theorem theorem_B2_part_1
    (hBKAR : AbdesselamRivasseau1995BKAR)
    (k₀ r : ℕ) (β J : ℝ)
    (hk₀ : 1 ≤ k₀) (hβ : 0 < β) (hJ : 0 ≤ J) :
    ∃ (lam₀ c : ℝ), 0 < lam₀ ∧ 0 < c ∧
      ∀ (C_K C_asp : ℝ), 0 < C_K → 1 ≤ C_asp →
        ∃ (C₀ : ℝ) (g₀ : ℕ), 0 < C₀ ∧
          ∀ (Lx Ly g : ℕ) (H_side lam : ℝ)
            (C : SideAnchoredContacts Lx Ly g H_side C_K C_asp)
            (sys : QuadraticMajoranaHam (openRect Lx Ly) k₀ r J lam),
            g₀ ≤ g → lam ≤ lam₀ →
            let K : Finset Site := C.union
            have hKsub : ∀ i : Fin C.p, C.K i ⊆ K := fun i _ hx =>
              Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
            have hKsubT : K ⊆ openRect Lx Ly := Finset.biUnion_subset.mpr fun i _ => C.hSub i
            ∃ σ : (i : Fin C.p) → ClOp (C.K i) k₀,
              (∀ i : Fin C.p, (σ i).PosDef ∧ IsParityEven (σ i)) ∧
              loewnerLe
                (((1 - C₀ * Real.exp (-c * (g : ℝ)) : ℝ) : ℂ) • prodFermContacts hKsub σ)
                (fermPartialTrace hKsubT (gibbsUnnorm β sys.H)) ∧
              loewnerLe
                (fermPartialTrace hKsubT (gibbsUnnorm β sys.H))
                (((1 + C₀ * Real.exp (-c * (g : ℝ)) : ℝ) : ℂ) • prodFermContacts hKsub σ) :=
  theorem_B2_part_1_proof hBKAR k₀ r β J hk₀ hβ hJ

/-- **Theorem B2 (Theorem 6.1), Part (2): All-Temperature 2D Fermionic Thermal Triviality.**
Given `[AR95]` (`AbdesselamRivasseau1995BKAR`) and the graded reduction engine inputs
(`GoISection3CutsAndPercolation`, `GoIProp317SpectralFlowBlocking`), for every `k₀ ≥ 1`,
`r : ℕ`, `β > 0`, `J ≥ 0`, there exist a threshold `lam₀ > 0` and **uniform** polylogarithmic
circuit constants `C_poly > 0`, `deg : ℕ` (independent of `L` and `ε`) such that on any
2D open square `openSquare L` (`0 < L`), for any `0 < ε < 1/2`, `0 ≤ lam ≤ lam₀`, and
`sys : QuadraticMajoranaHam (openSquare L) k₀ r J lam`, the Gibbs state `gibbsState β sys.H`
is fermionically `(C_poly * (log(n/ε))^deg, ε)`-trivial. -/
theorem theorem_B2_part_2
    (hBKAR : AbdesselamRivasseau1995BKAR)
    (hCuts : GoISection3CutsAndPercolation)
    (hFlow : GoIProp317SpectralFlowBlocking)
    (k₀ r : ℕ) (β J : ℝ)
    (hk₀ : 1 ≤ k₀) (hβ : 0 < β) (hJ : 0 ≤ J) :
    ∃ (lam₀ C_poly : ℝ) (deg : ℕ), 0 < lam₀ ∧ 0 < C_poly ∧
      ∀ (L : ℕ) (lam ε : ℝ)
        (sys : QuadraticMajoranaHam (openSquare L) k₀ r J lam),
        0 < L → 0 < ε → ε < (1 : ℝ) / 2 → lam ≤ lam₀ →
        IsFermThermallyTrivial (openSquare L) k₀
          (C_poly * (Real.log (((openSquare L).card : ℝ) / ε)) ^ deg)
          ε (gibbsState β sys.H) :=
  theorem_B2_part_2_proof hBKAR (theorem_C1 hCuts hFlow) k₀ r β J hk₀ hβ hJ

/-- **Theorem B2 (Theorem 6.1, combined).**
Given `[AR95]`, `[NK26]`/`[GoI, Lemmas 3.2–3.8]`, and `[GoI, Proposition 3.17]`,
both Parts (1) and (2) of Theorem B2 hold under all stated hypotheses. -/
theorem theorem_B2
    (hBKAR : AbdesselamRivasseau1995BKAR)
    (hCuts : GoISection3CutsAndPercolation)
    (hFlow : GoIProp317SpectralFlowBlocking)
    (k₀ r : ℕ) (β J : ℝ)
    (hk₀ : 1 ≤ k₀) (hβ : 0 < β) (hJ : 0 ≤ J) :
    (∃ (lam₀ c : ℝ), 0 < lam₀ ∧ 0 < c ∧
      ∀ (C_K C_asp : ℝ), 0 < C_K → 1 ≤ C_asp →
        ∃ (C₀ : ℝ) (g₀ : ℕ), 0 < C₀ ∧
          ∀ (Lx Ly g : ℕ) (H_side lam : ℝ)
            (C : SideAnchoredContacts Lx Ly g H_side C_K C_asp)
            (sys : QuadraticMajoranaHam (openRect Lx Ly) k₀ r J lam),
            g₀ ≤ g → lam ≤ lam₀ →
            let K : Finset Site := C.union
            have hKsub : ∀ i : Fin C.p, C.K i ⊆ K := fun i _ hx =>
              Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
            have hKsubT : K ⊆ openRect Lx Ly := Finset.biUnion_subset.mpr fun i _ => C.hSub i
            ∃ σ : (i : Fin C.p) → ClOp (C.K i) k₀,
              (∀ i : Fin C.p, (σ i).PosDef ∧ IsParityEven (σ i)) ∧
              loewnerLe
                (((1 - C₀ * Real.exp (-c * (g : ℝ)) : ℝ) : ℂ) • prodFermContacts hKsub σ)
                (fermPartialTrace hKsubT (gibbsUnnorm β sys.H)) ∧
              loewnerLe
                (fermPartialTrace hKsubT (gibbsUnnorm β sys.H))
                (((1 + C₀ * Real.exp (-c * (g : ℝ)) : ℝ) : ℂ) • prodFermContacts hKsub σ)) ∧
    (∃ (lam₀ C_poly : ℝ) (deg : ℕ), 0 < lam₀ ∧ 0 < C_poly ∧
      ∀ (L : ℕ) (lam ε : ℝ)
        (sys : QuadraticMajoranaHam (openSquare L) k₀ r J lam),
        0 < L → 0 < ε → ε < (1 : ℝ) / 2 → lam ≤ lam₀ →
        IsFermThermallyTrivial (openSquare L) k₀
          (C_poly * (Real.log (((openSquare L).card : ℝ) / ε)) ^ deg)
          ε (gibbsState β sys.H)) :=
  ⟨theorem_B2_part_1 hBKAR k₀ r β J hk₀ hβ hJ,
   theorem_B2_part_2 hBKAR hCuts hFlow k₀ r β J hk₀ hβ hJ⟩

/-! ## Concrete Nontriviality Witness (Zero-Sorry Check of All Definitions) -/

/-- **Concrete nontriviality witness**: on the 2×2 open square `openSquare 2` with
`d = 2`, `k₀ = 1`, `R = 1`, `r = 1`, `β = 1`, `J = 1`, `lam = 0`, all concrete model
structures (`SideAnchoredContacts`, `CommutingPerturbedSpinHam`, `QuadraticMajoranaHam`,
and `LocalEvenFermHam`) are simultaneously inhabited with valid parameters. -/
theorem witness_jointly_satisfiable :
    Nonempty (SideAnchoredContacts 2 2 1 2 1 1) ∧
    Nonempty (CommutingPerturbedSpinHam (openSquare 2) 2 1 1 0) ∧
    Nonempty (QuadraticMajoranaHam (openSquare 2) 1 1 1 0) ∧
    Nonempty (LocalEvenFermHam (openSquare 2) 1 1 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨{
      p := 1
      hp_pos := le_rfl
      hp_le := by decide
      K := fun _ => {(1, 1)}
      side := fun _ => RectSide.left
      t_K := 0
      hLx := by decide
      hLy := by decide
      hg := by decide
      hH := by norm_num
      hCK := by norm_num
      hCasp := le_rfl
      htK := by norm_num
      hAspectX := by norm_num
      hAspectY := by norm_num
      hSub := fun _ => by decide
      hNonempty := fun _ => ⟨(1, 1), Finset.mem_singleton_self _⟩
      hCollar := fun _ => by decide
      hLeftCard := by decide
      hRightCard := by decide
      hBottomCard := by decide
      hTopCard := by decide
      hSep := fun i j hij => absurd (Subsingleton.elim i j) hij
      hSameSide := fun i j hij => absurd (Subsingleton.elim i j) hij
    }⟩
  · refine ⟨{
      hd := by decide
      hR := le_rfl
      hJ := by norm_num
      hlam := le_rfl
      h := fun _ => 0
      v := fun _ => 0
      h_supp := fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
      h_sub := fun _ h => absurd rfl h
      h_diam := fun _ h => absurd rfl h
      h_herm := fun _ => Matrix.isHermitian_zero
      h_comm := fun _ _ => by simp
      h_bound := fun _ _ => by simp [opNorm]
      v_supp := fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
      v_sub := fun _ h => absurd rfl h
      v_diam := fun _ h => absurd rfl h
      v_herm := fun _ => Matrix.isHermitian_zero
      v_bound := fun _ _ => by simp [opNorm]
    }⟩
  · refine ⟨{
      hk₀ := le_rfl
      hJ := by norm_num
      hlam := le_rfl
      A₀ := 0
      hSkew := by simp
      hRange := fun _ _ _ => rfl
      hNorm := by simp [opNorm]
      V_hat := fun _ => 0
      hV_herm := fun _ => Matrix.isHermitian_zero
      hV_even := fun _ => by simp [IsParityEven]
      hV_supp := fun _ => Submodule.zero_mem _
      hV_norm := fun _ => by simp [opNorm]
    }⟩
  · refine ⟨{
      hk₀ := le_rfl
      hJ := by norm_num
      h := fun _ => 0
      h_supp := fun _ => Submodule.zero_mem _
      h_sub := fun _ h => absurd rfl h
      h_diam := fun _ h => absurd rfl h
      h_herm := fun _ => Matrix.isHermitian_zero
      h_even := fun _ => by simp [IsParityEven]
      h_bound := fun _ _ => by simp [opNorm]
    }⟩

end PerturbedThermalTriviality
