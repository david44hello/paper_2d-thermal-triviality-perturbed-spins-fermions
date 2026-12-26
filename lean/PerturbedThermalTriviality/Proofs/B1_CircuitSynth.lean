-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.B1_Common
public import PerturbedThermalTriviality.Proofs.B1_GridGeom

/-!
# Spin Circuit Synthesis for Theorem B1(a)

Self-contained circuit synthesis lemmas for `IsSpinThermallyTrivial`:
1. `b1_single_gate_triviality`: Any density matrix on `Λ` is `(linfDiam Λ, 0)`-trivial
   via spectral decomposition and a single global gate (handles the small-box case `L_box < 3 L_grid`).
2. `b1_triviality_convex_mix` and `b1_triviality_of_approx`: Convex combinations of exact
   trivial states and trace-norm approximation transfer.
3. `b1_factorized_sector_triviality`: Any `[BV05]`-factorized sector density matrix
   `U_globᴴ * (⨂_e ρ_e ⊗ ⨂_c σ_c) * U_glob` on a deformed King's-graph cell partition is
   `(43 * L_grid, 0)`-trivial (8 King-color 2-site layers of diameter `≤ 5 * L_grid` plus
   1 disjoint cell layer of diameter `≤ 3 * L_grid`).
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-! ## 1. Rank-1 pure projectors and single-gate exact triviality -/

/-- Pure rank-1 projector `|v⟩⟨v|` associated to a vector `v : ι → ℂ`. -/
def rankOneProj {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => v i * star (v j)

lemma rankOneProj_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (rankOneProj v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w => ?_⟩
  · ext i j; simp [rankOneProj, Matrix.conjTranspose_apply, mul_comm]
  · have hquad : star w ⬝ᵥ (rankOneProj v *ᵥ w) =
        star (∑ i : ι, star (v i) * w i) * (∑ i : ι, star (v i) * w i) := by
      simp only [dotProduct, Matrix.mulVec, rankOneProj, Matrix.of_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hquad, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    exact complex_ofReal_nonneg_b1 (sq_nonneg _)

lemma rankOneProj_isDensityMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ℂ} (hv : star v ⬝ᵥ v = 1) : IsDensityMat (rankOneProj v) := by
  refine ⟨rankOneProj_posSemidef v, ?_⟩
  rw [Matrix.trace]
  have htr : ∑ i : ι, rankOneProj v i i = star v ⬝ᵥ v := by
    simp only [rankOneProj, Matrix.of_apply, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  exact htr.trans hv

lemma rankOneProj_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (v : ι → ℂ) :
    U * rankOneProj v * Uᴴ = rankOneProj (U *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rankOneProj, Matrix.of_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul']
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _; ring

/-- Computational basis state `|i₀⟩⟨i₀|` is a density matrix. -/
lemma basisState_isDensityMat {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    IsDensityMat (rankOneProj (Pi.single i₀ (1 : ℂ) : ι → ℂ)) := by
  apply rankOneProj_isDensityMat
  simp only [dotProduct, Pi.star_apply]
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro j _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma prodSpinAncState_basis {Λ : Finset Site} {d : ℕ} {anc : Λ → ℕ}
    (s : SpinBasisAnc Λ d anc) :
    prodSpinAncState (fun x => rankOneProj (Pi.single (s x) (1 : ℂ))) =
      rankOneProj (Pi.single s (1 : ℂ)) := by
  ext σ τ
  simp only [prodSpinAncState, rankOneProj, Matrix.of_apply]
  by_cases hστ : σ = s ∧ τ = s
  · rcases hστ with ⟨rfl, rfl⟩
    simp
  · have hR : Pi.single (M := fun _ => ℂ) s (1 : ℂ) σ * star (Pi.single (M := fun _ => ℂ) s (1 : ℂ) τ) = 0 := by
      by_cases h1 : σ = s
      · have h2 : τ ≠ s := fun h => hστ ⟨h1, h⟩
        simp [Pi.single_eq_of_ne h2]
      · simp [Pi.single_eq_of_ne h1]
    rw [hR]
    by_cases h1 : σ = s
    · have h2 : τ ≠ s := fun h => hστ ⟨h1, h⟩
      have hex : ∃ x : Λ, τ x ≠ s x := by
        by_contra h; push Not at h; exact h2 (funext h)
      obtain ⟨x, hx⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [Pi.single_eq_of_ne hx])
    · have hex : ∃ x : Λ, σ x ≠ s x := by
        by_contra h; push Not at h; exact h1 (funext h)
      obtain ⟨x, hx⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [Pi.single_eq_of_ne hx])

/-- Tracing out all ancillas from a disentangled pure state `|φ ⊗ η₀⟩⟨φ ⊗ η₀|` returns `|φ⟩⟨φ|`. -/
lemma partialTraceSpinAnc_disentangled_pure {Λ : Finset Site} {d : ℕ} {anc : Λ → ℕ}
    (φ : SpinBasis Λ d → ℂ) (η₀ : (x : Λ) → Fin (anc x)) :
    partialTraceSpinAnc
      (rankOneProj (fun s : SpinBasisAnc Λ d anc =>
        if (fun x => (s x).2) = η₀ then φ (fun x => (s x).1) else 0)) =
      rankOneProj φ := by
  ext σ τ
  simp only [partialTraceSpinAnc, rankOneProj, Matrix.of_apply]
  rw [Finset.sum_eq_single η₀]
  · simp
  · intro η _ hne; simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Single-gate exact triviality: any density matrix `ρ` on `Λ` is `(linfDiam Λ, 0)`-trivial. -/
theorem b1_single_gate_triviality {Λ : Finset Site} {d : ℕ}
    {ρ : SpinOp Λ d} (hρ : IsDensityMat ρ) :
    IsSpinThermallyTrivial Λ d (linfDiam Λ : ℝ) 0 ρ := by
  classical
  let hH := hρ.1.isHermitian
  let U : SpinOp Λ d := (hH.eigenvectorUnitary : SpinOp Λ d)
  have hU_unit : IsUnitaryMat U := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hspec : ρ = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  let m : ℕ := Fintype.card (SpinBasis Λ d)
  let e : SpinBasis Λ d ≃ Fin m := Fintype.equivFin (SpinBasis Λ d)
  let p : Fin m → ℝ := fun α => hH.eigenvalues (e.symm α)
  let anc : Fin m → Λ → ℕ := fun _ _ => 1
  let loc : (α : Fin m) → (x : Λ) → Matrix (Fin d × Fin 1) (Fin d × Fin 1) ℂ :=
    fun α x => rankOneProj (Pi.single ((e.symm α x, (0 : Fin 1))) (1 : ℂ))
  let U_anc : SpinOpAnc Λ d (fun _ => 1) :=
    Matrix.of fun σ τ => U (fun x => (σ x).1) (fun x => (τ x).1)
  have hU_anc_unit : IsUnitaryMat U_anc := by
    let e1 : SpinBasisAnc Λ d (fun _ => 1) ≃ SpinBasis Λ d :=
      { toFun := fun s x => (s x).1
        invFun := fun s x => (s x, 0)
        left_inv := fun s => funext fun x => Prod.ext rfl (Subsingleton.elim _ _)
        right_inv := fun _ => rfl }
    ext σ τ
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U_anc, Matrix.of_apply, Matrix.one_apply]
    rw [← Equiv.sum_comp e1.symm]
    have h1 := congrFun (congrFun hU_unit (e1 σ)) (e1 τ)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1
    by_cases hστ : σ = τ
    · subst hστ; simpa [e1] using h1
    · have hne : e1 σ ≠ e1 τ := fun h => hστ (e1.injective h)
      rw [if_neg hne] at h1
      rw [if_neg hστ]
      exact h1
  have hU_anc_supp : SpinAncSupportedOn Λ U_anc :=
    ⟨fun _ _ ⟨x, hx, _⟩ => False.elim (hx x.2),
     fun σ₁ τ₁ σ₂ τ₂ hIn _ => by
      have h1 : σ₁ = σ₂ := funext fun x => (hIn x x.2).1
      have h2 : τ₁ = τ₂ := funext fun x => (hIn x x.2).2
      rw [h1, h2]⟩
  let layer : SpinCircuitLayer Λ d (fun _ => 1) :=
    { diamBound := linfDiam Λ
      gates := [(Λ, U_anc)]
      hDisj := List.pairwise_singleton _ _
      hSub := fun g hg => by rw [List.mem_singleton.mp hg]
      hDiam := fun g hg => by rw [List.mem_singleton.mp hg]
      hSupp := fun g hg => by rw [List.mem_singleton.mp hg]; exact hU_anc_supp
      hUnit := fun g hg => by rw [List.mem_singleton.mp hg]; exact hU_anc_unit }
  refine ⟨m, p, anc, loc, fun _ => [layer], ?_, ?_, fun _ _ => le_rfl,
    fun α x => basisState_isDensityMat _, fun _ => by simp [spinCircuitRange, layer], ?_⟩
  · intro α; exact hρ.1.eigenvalues_nonneg (e.symm α)
  · have htr : ρ.trace = ∑ s : SpinBasis Λ d, (hH.eigenvalues s : ℂ) := by
      conv_lhs => rw [hspec]
      rw [Matrix.trace_mul_cycle, hU_unit, Matrix.one_mul, Matrix.trace_diagonal]
      simp [Function.comp_apply]
    rw [hρ.2] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at hre
    rw [← Equiv.sum_comp e.symm] at hre
    exact hre.symm
  · -- Show the mixture equals `ρ` identically, so `traceNorm (ρ - ρ) = 0`.
    have hmix : ∑ α : Fin m, (p α : ℂ) •
        partialTraceSpinAnc
          (spinCircuitUnitary [layer] * prodSpinAncState (loc α) * (spinCircuitUnitary [layer])ᴴ) = ρ := by
      have hunit_eq : spinCircuitUnitary [layer] = U_anc := by
        simp [spinCircuitUnitary, SpinCircuitLayer.unitary, layer]
      simp_rw [hunit_eq]
      have hterm : ∀ α : Fin m,
          partialTraceSpinAnc (U_anc * prodSpinAncState (loc α) * U_ancᴴ) =
            rankOneProj (U *ᵥ Pi.single (e.symm α) (1 : ℂ)) := by
        intro α
        let sα : SpinBasisAnc Λ d (fun _ => 1) := fun x => (e.symm α x, 0)
        have hloc_eq : prodSpinAncState (loc α) = rankOneProj (Pi.single sα (1 : ℂ)) :=
          prodSpinAncState_basis sα
        rw [hloc_eq, rankOneProj_conj]
        have hvec : U_anc *ᵥ Pi.single sα (1 : ℂ) =
            fun s : SpinBasisAnc Λ d (fun _ => 1) =>
              if (fun x => (s x).2) = (fun _ => (0 : Fin 1)) then
                (U *ᵥ Pi.single (e.symm α) (1 : ℂ)) (fun x => (s x).1)
              else 0 := by
          ext s
          have h0 : (fun x => (s x).2) = (fun _ => (0 : Fin 1)) := funext fun x => Subsingleton.elim _ _
          rw [if_pos h0]
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single sα, Finset.sum_eq_single (e.symm α)]
          · simp [U_anc, sα]
          · intro t _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
          · intro t _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [hvec]
        exact partialTraceSpinAnc_disentangled_pure _ (fun _ => (0 : Fin 1))
      simp_rw [hterm]
      rw [← Equiv.sum_comp e]
      conv_rhs => rw [hspec]
      ext σ τ
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, p, Equiv.symm_apply_apply,
        rankOneProj, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_mul,
        Matrix.conjTranspose_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      have hcol : ∀ s : SpinBasis Λ d, (U *ᵥ Pi.single s (1 : ℂ)) σ = U σ s := by
        intro s; simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single s]
        · simp
        · intro t _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hcol2 : ∀ s : SpinBasis Λ d, (U *ᵥ Pi.single s (1 : ℂ)) τ = U τ s := by
        intro s; simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single s]
        · simp
        · intro t _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      simp_rw [hcol, hcol2]
      apply Finset.sum_congr rfl; intro s _
      rw [Finset.sum_eq_single s]
      · simp [Matrix.diagonal_apply_eq]; ring
      · intro t _ hne; simp [Matrix.diagonal_apply_ne _ hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hmix, sub_self, traceNorm_zero_b1]

/-! ## 2. Convex combinations and trace-norm approximation transfer -/

/-- A finite convex combination of `(ℓ, 0)`-trivial states is `(ℓ, 0)`-trivial. -/
theorem b1_triviality_convex_mix {Λ : Finset Site} {d : ℕ} {ℓ : ℝ}
    {ι : Type*} [Fintype ι] (q : ι → ℝ) (ρ : ι → SpinOp Λ d)
    (hq_nn : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : ι, q i = 1)
    (htriv : ∀ i, 0 < q i → IsSpinThermallyTrivial Λ d ℓ 0 (ρ i)) :
    IsSpinThermallyTrivial Λ d ℓ 0 (∑ i : ι, (q i : ℂ) • ρ i) := by
  classical
  -- Restrict to active indices `{i // 0 < q i}`.
  let Active := {i : ι // 0 < q i}
  have hex : ∀ i : Active,
      ∃ (m : ℕ) (p : Fin m → ℝ) (anc : Fin m → Λ → ℕ)
        (loc : (α : Fin m) → (x : Λ) → Matrix (Fin d × Fin (anc α x)) (Fin d × Fin (anc α x)) ℂ)
        (layers : (α : Fin m) → List (SpinCircuitLayer Λ d (anc α))),
        (∀ α : Fin m, 0 ≤ p α) ∧
        (∑ α : Fin m, p α = 1) ∧
        (∀ α : Fin m, ∀ x : Λ, 1 ≤ anc α x) ∧
        (∀ α : Fin m, ∀ x : Λ, IsDensityMat (loc α x)) ∧
        (∀ α : Fin m, (spinCircuitRange (layers α) : ℝ) ≤ ℓ) ∧
        ρ i.1 = ∑ α : Fin m, (p α : ℂ) •
          partialTraceSpinAnc
            (spinCircuitUnitary (layers α) * prodSpinAncState (loc α) *
              (spinCircuitUnitary (layers α))ᴴ) := by
    intro i
    obtain ⟨m, p, anc, loc, layers, hp0, hpsum, hanc, hloc, hrange, htn⟩ := htriv i.1 i.2
    refine ⟨m, p, anc, loc, layers, hp0, hpsum, hanc, hloc, hrange, ?_⟩
    -- `traceNorm (ρ i - M) ≤ 0` implies `ρ i = M`!
    let M := ∑ α : Fin m, (p α : ℂ) •
      partialTraceSpinAnc
        (spinCircuitUnitary (layers α) * prodSpinAncState (loc α) *
          (spinCircuitUnitary (layers α))ᴴ)
    have hdiff0 : ρ i.1 - M = 0 := by
      have hpsd : (CFC.sqrt ((ρ i.1 - M)ᴴ * (ρ i.1 - M))).PosSemidef :=
        Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
      have htr0 : (CFC.sqrt ((ρ i.1 - M)ᴴ * (ρ i.1 - M))).trace.re = 0 :=
        le_antisymm htn (posSemidef_trace_re_nonneg hpsd)
      have hsqrt0 : CFC.sqrt ((ρ i.1 - M)ᴴ * (ρ i.1 - M)) = 0 :=
        posSemidef_eq_zero_of_trace_re_eq_zero hpsd htr0
      have hsq : (ρ i.1 - M)ᴴ * (ρ i.1 - M) = 0 := by
        have hmul := CFC.sqrt_mul_sqrt_self ((ρ i.1 - M)ᴴ * (ρ i.1 - M))
          (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self (ρ i.1 - M)))
        rw [hsqrt0, Matrix.zero_mul] at hmul
        exact hmul.symm
      ext σ τ
      have hdiag : ∑ γ : SpinBasis Λ d, ‖(ρ i.1 - M) γ τ‖ ^ 2 = 0 := by
        have h := congrFun (congrFun hsq τ) τ
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at h
        have hre := congrArg Complex.re h
        rw [Complex.re_sum, Complex.zero_re] at hre
        calc ∑ γ : SpinBasis Λ d, ‖(ρ i.1 - M) γ τ‖ ^ 2
            = ∑ γ : SpinBasis Λ d, (star ((ρ i.1 - M) γ τ) * (ρ i.1 - M) γ τ).re := by
                apply Finset.sum_congr rfl; intro γ _
                rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          _ = 0 := hre
      have h0 : ‖(ρ i.1 - M) σ τ‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun γ _ => sq_nonneg _).mp hdiag σ (Finset.mem_univ _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    exact sub_eq_zero.mp hdiff0
  choose m p anc loc layers hp0 hpsum hanc hloc hrange hEq using hex
  let Idx := Σ i : Active, Fin (m i)
  let mTot : ℕ := Fintype.card Idx
  let eIdx : Idx ≃ Fin mTot := Fintype.equivFin Idx
  refine ⟨mTot, fun u => q (eIdx.symm u).1.1 * p (eIdx.symm u).1 (eIdx.symm u).2,
    fun u => anc (eIdx.symm u).1 (eIdx.symm u).2,
    fun u => loc (eIdx.symm u).1 (eIdx.symm u).2,
    fun u => layers (eIdx.symm u).1 (eIdx.symm u).2,
    fun u => mul_nonneg (hq_nn _) (hp0 _ _), ?_,
    fun u x => hanc _ _ x, fun u x => hloc _ _ x, fun u => hrange _ _, ?_⟩
  · rw [← Equiv.sum_comp eIdx]
    have hrew : ∀ u : Idx,
        q (eIdx.symm (eIdx u)).1.1 * p (eIdx.symm (eIdx u)).1 (eIdx.symm (eIdx u)).2 = q u.1.1 * p u.1 u.2 :=
      fun u => by rw [eIdx.symm_apply_apply]
    simp_rw [hrew]
    rw [Fintype.sum_sigma]
    have hsum1 : ∑ i : Active, ∑ α : Fin (m i), q i.1 * p i α = ∑ i : Active, q i.1 := by
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.mul_sum, hpsum i, mul_one]
    rw [hsum1]
    have hact : ∑ i : Active, q i.1 = ∑ i ∈ Finset.univ.filter (fun i : ι => 0 < q i), q i := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun i : ι => 0 < q i) (by simp)]
    rw [hact]
    have hsub : ∑ i ∈ Finset.univ.filter (fun i : ι => 0 < q i), q i = ∑ i : ι, q i := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hq_nn i)
    rw [hsub, hq_sum]
  · have hmix : ∑ u : Fin mTot, ((q (eIdx.symm u).1.1 * p (eIdx.symm u).1 (eIdx.symm u).2 : ℝ) : ℂ) •
        partialTraceSpinAnc
          (spinCircuitUnitary (layers (eIdx.symm u).1 (eIdx.symm u).2) *
            prodSpinAncState (loc (eIdx.symm u).1 (eIdx.symm u).2) *
            (spinCircuitUnitary (layers (eIdx.symm u).1 (eIdx.symm u).2))ᴴ) =
        ∑ i : ι, (q i : ℂ) • ρ i := by
      rw [← Equiv.sum_comp eIdx]
      have hrew2 : ∀ u : Idx,
          ((q (eIdx.symm (eIdx u)).1.1 * p (eIdx.symm (eIdx u)).1 (eIdx.symm (eIdx u)).2 : ℝ) : ℂ) •
            partialTraceSpinAnc
              (spinCircuitUnitary (layers (eIdx.symm (eIdx u)).1 (eIdx.symm (eIdx u)).2) *
                prodSpinAncState (loc (eIdx.symm (eIdx u)).1 (eIdx.symm (eIdx u)).2) *
                (spinCircuitUnitary (layers (eIdx.symm (eIdx u)).1 (eIdx.symm (eIdx u)).2))ᴴ) =
          ((q u.1.1 * p u.1 u.2 : ℝ) : ℂ) •
            partialTraceSpinAnc
              (spinCircuitUnitary (layers u.1 u.2) *
                prodSpinAncState (loc u.1 u.2) *
                (spinCircuitUnitary (layers u.1 u.2))ᴴ) :=
        fun u => by rw [eIdx.symm_apply_apply]
      simp_rw [hrew2]
      rw [Fintype.sum_sigma]
      have h1 : ∑ i : Active, ∑ α : Fin (m i), ((q i.1 * p i α : ℝ) : ℂ) •
            partialTraceSpinAnc
              (spinCircuitUnitary (layers i α) * prodSpinAncState (loc i α) *
                (spinCircuitUnitary (layers i α))ᴴ) =
          ∑ i : Active, (q i.1 : ℂ) • ρ i.1 := by
        apply Finset.sum_congr rfl; intro i _
        simp_rw [Complex.ofReal_mul, mul_smul, ← Finset.smul_sum, ← hEq i]
      rw [h1]
      have hact : ∑ i : Active, (q i.1 : ℂ) • ρ i.1 =
          ∑ i ∈ Finset.univ.filter (fun i : ι => 0 < q i), (q i : ℂ) • ρ i :=
        (Finset.sum_subtype (Finset.univ.filter fun i : ι => 0 < q i) (by simp)
          (fun i => (q i : ℂ) • ρ i)).symm
      rw [hact]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hq0 : q i = 0 := le_antisymm hnot (hq_nn i)
      simp [hq0]
    rw [hmix, sub_self, traceNorm_zero_b1]

/-- Transfer `(ℓ, 0)`-triviality of an approximation `ρ'` to `(ℓ, ε)`-triviality of `ρ`. -/
theorem b1_triviality_of_approx {Λ : Finset Site} {d : ℕ} {ℓ ε : ℝ}
    {ρ ρ' : SpinOp Λ d}
    (htriv : IsSpinThermallyTrivial Λ d ℓ 0 ρ')
    (hdist : traceNorm (ρ - ρ') ≤ ε) :
    IsSpinThermallyTrivial Λ d ℓ ε ρ := by
  obtain ⟨m, p, anc, loc, layers, hp0, hpsum, hanc, hloc, hrange, htn⟩ := htriv
  refine ⟨m, p, anc, loc, layers, hp0, hpsum, hanc, hloc, hrange, ?_⟩
  let M := ∑ α : Fin m, (p α : ℂ) •
    partialTraceSpinAnc
      (spinCircuitUnitary (layers α) * prodSpinAncState (loc α) *
        (spinCircuitUnitary (layers α))ᴴ)
  have hEq : ρ' = M := by
    have hpsd : (CFC.sqrt ((ρ' - M)ᴴ * (ρ' - M))).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have htr0 : (CFC.sqrt ((ρ' - M)ᴴ * (ρ' - M))).trace.re = 0 :=
      le_antisymm htn (posSemidef_trace_re_nonneg hpsd)
    have hsqrt0 : CFC.sqrt ((ρ' - M)ᴴ * (ρ' - M)) = 0 :=
      posSemidef_eq_zero_of_trace_re_eq_zero hpsd htr0
    have hsq : (ρ' - M)ᴴ * (ρ' - M) = 0 := by
      have hmul := CFC.sqrt_mul_sqrt_self ((ρ' - M)ᴴ * (ρ' - M))
        (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self (ρ' - M)))
      rw [hsqrt0, Matrix.zero_mul] at hmul
      exact hmul.symm
    apply sub_eq_zero.mp; ext σ τ
    have hdiag : ∑ γ : SpinBasis Λ d, ‖(ρ' - M) γ τ‖ ^ 2 = 0 := by
      have h := congrFun (congrFun hsq τ) τ
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at h
      have hre := congrArg Complex.re h
      rw [Complex.re_sum, Complex.zero_re] at hre
      calc ∑ γ : SpinBasis Λ d, ‖(ρ' - M) γ τ‖ ^ 2
          = ∑ γ : SpinBasis Λ d, (star ((ρ' - M) γ τ) * (ρ' - M) γ τ).re := by
              apply Finset.sum_congr rfl; intro γ _
              rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        _ = 0 := hre
    have h0 : ‖(ρ' - M) σ τ‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun γ _ => sq_nonneg _).mp hdiag σ (Finset.mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  change traceNorm (ρ - M) ≤ ε
  rwa [← hEq]

/-! ## 3. 9-Layer Circuit Synthesis for a `[BV05]`-Factorized Sector State -/

set_option maxHeartbeats 800000 in
/-- Exact `(43 * L_grid, 0)`-triviality of a `[BV05]`-factorized sector density matrix
on a King's-graph partition `cell : Fin q × Fin q → Finset Site` of `Λ`.
Uses 8 King-color 2-site edge layers (diameter `≤ 5 * L_grid` each) plus 1 disjoint
cell layer (diameter `≤ 3 * L_grid`). -/
theorem b1_factorized_sector_triviality
    {Λ : Finset Site} {d q L_grid : ℕ} (hd : 0 < d)
    (cell : (Fin q × Fin q) → Finset Site)
    (hCellSub : ∀ c, cell c ⊆ Λ)
    (hCellNe : ∀ c, (cell c).Nonempty)
    (hCellDisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (cell c₁) (cell c₂))
    (hCellCover : Finset.univ.biUnion cell = Λ)
    (hCellDiam : ∀ c, linfDiam (cell c) ≤ 3 * L_grid)
    (hAdjDist : ∀ c₁ c₂, ((c₁.1.1 : ℤ) - c₂.1.1).natAbs ≤ 1 →
      ((c₁.2.1 : ℤ) - c₂.2.1).natAbs ≤ 1 →
      ∀ x ∈ cell c₁, ∀ y ∈ cell c₂, linfDist x y ≤ 5 * L_grid)
    (edges : Finset ((Fin q × Fin q) × (Fin q × Fin q)))
    (hEdgesKing : ∀ e ∈ edges, IsKingEdge e)
    (n_slot : (c : Fin q × Fin q) → (e : {e // e ∈ edges ∧ (e.1 = c ∨ e.2 = c)}) → ℕ)
    (m_slot : (Fin q × Fin q) → ℕ)
    (hn_pos : ∀ c e, 0 < n_slot c e)
    (hm_pos : ∀ c, 0 < m_slot c)
    (U_c : (c : Fin q × Fin q) → SpinOp (cell c) d)
    (hUc_unit : ∀ c, IsUnitaryMat (U_c c))
    (emb_c : (c : Fin q × Fin q) →
      (((e : {e // e ∈ edges ∧ (e.1 = c ∨ e.2 = c)}) → Fin (n_slot c e)) × Fin (m_slot c)) →
      SpinBasis (cell c) d)
    (hemb_inj : ∀ c, Function.Injective (emb_c c))
    (ρ_e : (e : {e // e ∈ edges}) →
      Matrix (Fin (n_slot e.1.1 ⟨e.1, e.2, Or.inl rfl⟩) × Fin (n_slot e.1.2 ⟨e.1, e.2, Or.inr rfl⟩))
             (Fin (n_slot e.1.1 ⟨e.1, e.2, Or.inl rfl⟩) × Fin (n_slot e.1.2 ⟨e.1, e.2, Or.inr rfl⟩)) ℂ)
    (hρe_dens : ∀ e, IsDensityMat (ρ_e e))
    (σ_c : (c : Fin q × Fin q) → Matrix (Fin (m_slot c)) (Fin (m_slot c)) ℂ)
    (hσc_dens : ∀ c, IsDensityMat (σ_c c)) :
    let U_glob : SpinOp Λ d :=
      (Finset.univ : Finset (Fin q × Fin q)).toList.foldr
        (fun c acc => embedSpinOp (hCellSub c) (U_c c) * acc) 1
    let ρ_target : SpinOp Λ d :=
      U_globᴴ *
        (Matrix.of fun s t : SpinBasis Λ d =>
          open Classical in
          if h : (∀ c, ∃ p, emb_c c p = restrictSpin (hCellSub c) s) ∧
                 (∀ c, ∃ p, emb_c c p = restrictSpin (hCellSub c) t) then
            let p1 := fun c => Classical.choose (h.1 c)
            let p2 := fun c => Classical.choose (h.2 c)
            (∏ e : {e // e ∈ edges},
              ρ_e e ((p1 e.1.1).1 ⟨e.1, e.2, Or.inl rfl⟩, (p1 e.1.2).1 ⟨e.1, e.2, Or.inr rfl⟩)
                    ((p2 e.1.1).1 ⟨e.1, e.2, Or.inl rfl⟩, (p2 e.1.2).1 ⟨e.1, e.2, Or.inr rfl⟩)) *
            (∏ c : Fin q × Fin q, σ_c c (p1 c).2 (p2 c).2)
          else 0) *
        U_glob
    IsSpinThermallyTrivial Λ d ((43 * L_grid : ℕ) : ℝ) 0 ρ_target := by
  classical
  dsimp only
  -- Step 1: Spectrally decompose every `ρ_e` and `σ_c`, reducing by `b1_triviality_convex_mix`
  -- to a single pure product state `(ψ_e)_e, (φ_c)_c`!
  let hHe := fun e => (hρe_dens e).1.isHermitian
  let hHc := fun c => (hσc_dens c).1.isHermitian
  let idxE := fun e : {e // e ∈ edges} =>
    Fin (n_slot e.1.1 ⟨e.1, e.2, Or.inl rfl⟩) × Fin (n_slot e.1.2 ⟨e.1, e.2, Or.inr rfl⟩)
  let BranchIdx := ((e : {e // e ∈ edges}) → idxE e) × ((c : Fin q × Fin q) → Fin (m_slot c))
  let q_branch : BranchIdx → ℝ := fun b =>
    (∏ e : {e // e ∈ edges}, (hHe e).eigenvalues (b.1 e)) *
    (∏ c : Fin q × Fin q, (hHc c).eigenvalues (b.2 c))
  let ψ_e : (e : {e // e ∈ edges}) → idxE e → (idxE e → ℂ) := fun e r =>
    fun x => ((hHe e).eigenvectorUnitary : Matrix (idxE e) (idxE e) ℂ) x r
  let φ_c : (c : Fin q × Fin q) → Fin (m_slot c) → (Fin (m_slot c) → ℂ) := fun c s =>
    fun x => ((hHc c).eigenvectorUnitary : Matrix (Fin (m_slot c)) (Fin (m_slot c)) ℂ) x s
  have hψ_unit : ∀ e r, star (ψ_e e r) ⬝ᵥ ψ_e e r = 1 := by
    intro e r
    have hU := Matrix.mem_unitaryGroup_iff'.mp (hHe e).eigenvectorUnitary.2
    have h1 := congrFun (congrFun hU r) r
    simpa [ψ_e, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using h1
  have hφ_unit : ∀ c s, star (φ_c c s) ⬝ᵥ φ_c c s = 1 := by
    intro c s
    have hU := Matrix.mem_unitaryGroup_iff'.mp (hHc c).eigenvectorUnitary.2
    have h1 := congrFun (congrFun hU s) s
    simpa [φ_c, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using h1
  let U_glob : SpinOp Λ d :=
    (Finset.univ : Finset (Fin q × Fin q)).toList.foldr
      (fun c acc => embedSpinOp (hCellSub c) (U_c c) * acc) 1
  -- Pure target vector `Φ_pure b : SpinBasis Λ d → ℂ` for a branch `b = (r, s)`!
  -- First define the unrotated vector `Ψ_blk b : SpinBasis Λ d → ℂ`:
  let Ψ_blk : BranchIdx → SpinBasis Λ d → ℂ := fun b s =>
    if h : ∀ c, ∃ p, emb_c c p = restrictSpin (hCellSub c) s then
      let p := fun c => Classical.choose (h c)
      (∏ e : {e // e ∈ edges}, ψ_e e (b.1 e)
        ((p e.1.1).1 ⟨e.1, e.2, Or.inl rfl⟩, (p e.1.2).1 ⟨e.1, e.2, Or.inr rfl⟩)) *
      (∏ c : Fin q × Fin q, φ_c c (b.2 c) (p c).2)
    else 0
  let ρ_pure : BranchIdx → SpinOp Λ d := fun b => rankOneProj (U_globᴴ *ᵥ Ψ_blk b)
  -- Check that `∑ b, q_branch b • ρ_pure b = ρ_target`!
  have hq_nn : ∀ b, 0 ≤ q_branch b := fun b =>
    mul_nonneg (Finset.prod_nonneg fun e _ => (hρe_dens e).1.eigenvalues_nonneg _)
      (Finset.prod_nonneg fun c _ => (hσc_dens c).1.eigenvalues_nonneg _)
  have hq_sum : ∑ b : BranchIdx, q_branch b = 1 := by
    simp only [q_branch]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h1 : ∑ f : (e : {e // e ∈ edges}) → idxE e, ∏ e, (hHe e).eigenvalues (f e) = 1 := by
      rw [← Fintype.prod_sum]
      apply Finset.prod_eq_one; intro e _
      have hspec := (hHe e).spectral_theorem
      let Ue : Matrix (idxE e) (idxE e) ℂ := ((hHe e).eigenvectorUnitary : Matrix (idxE e) (idxE e) ℂ)
      have hU : IsUnitaryMat Ue := Matrix.mem_unitaryGroup_iff'.mp (hHe e).eigenvectorUnitary.2
      have htr : (ρ_e e).trace = ∑ r : idxE e, ((hHe e).eigenvalues r : ℂ) := by
        conv_lhs => rw [show ρ_e e = Ue *
          Matrix.diagonal (RCLike.ofReal ∘ (hHe e).eigenvalues) * Ueᴴ by
            simpa [Ue, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec]
        rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
        simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
        convert rfl
      rw [(hρe_dens e).2] at htr
      have := congrArg Complex.re htr
      simpa [Complex.re_sum] using this.symm
    have h2 : ∑ g : (c : Fin q × Fin q) → Fin (m_slot c), ∏ c, (hHc c).eigenvalues (g c) = 1 := by
      rw [← Fintype.prod_sum]
      apply Finset.prod_eq_one; intro c _
      have hspec := (hHc c).spectral_theorem
      let Uc : Matrix (Fin (m_slot c)) (Fin (m_slot c)) ℂ :=
        ((hHc c).eigenvectorUnitary : Matrix (Fin (m_slot c)) (Fin (m_slot c)) ℂ)
      have hU : IsUnitaryMat Uc := Matrix.mem_unitaryGroup_iff'.mp (hHc c).eigenvectorUnitary.2
      have htr : (σ_c c).trace = ∑ s : Fin (m_slot c), ((hHc c).eigenvalues s : ℂ) := by
        conv_lhs => rw [show σ_c c = Uc *
          Matrix.diagonal (RCLike.ofReal ∘ (hHc c).eigenvalues) * Ucᴴ by
            simpa [Uc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec]
        rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
        simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      rw [(hσc_dens c).2] at htr
      have := congrArg Complex.re htr
      simpa [Complex.re_sum] using this.symm
    rw [h1, h2, mul_one]
  have hmix_eq : ∑ b : BranchIdx, (q_branch b : ℂ) • ρ_pure b =
      U_globᴴ *
        (Matrix.of fun s t : SpinBasis Λ d =>
          if h : (∀ c, ∃ p, emb_c c p = restrictSpin (hCellSub c) s) ∧
                 (∀ c, ∃ p, emb_c c p = restrictSpin (hCellSub c) t) then
            let p1 := fun c => Classical.choose (h.1 c)
            let p2 := fun c => Classical.choose (h.2 c)
            (∏ e : {e // e ∈ edges},
              ρ_e e ((p1 e.1.1).1 ⟨e.1, e.2, Or.inl rfl⟩, (p1 e.1.2).1 ⟨e.1, e.2, Or.inr rfl⟩)
                    ((p2 e.1.1).1 ⟨e.1, e.2, Or.inl rfl⟩, (p2 e.1.2).1 ⟨e.1, e.2, Or.inr rfl⟩)) *
            (∏ c : Fin q × Fin q, σ_c c (p1 c).2 (p2 c).2)
          else 0) *
        U_glob := by
    have hconj_pure : ∀ b : BranchIdx, ρ_pure b = U_globᴴ * rankOneProj (Ψ_blk b) * U_glob := by
      intro b
      simp only [ρ_pure, ← rankOneProj_conj, Matrix.conjTranspose_conjTranspose]
    have hsmul_in : ∀ b : BranchIdx,
        (q_branch b : ℂ) • ρ_pure b = U_globᴴ * ((q_branch b : ℂ) • rankOneProj (Ψ_blk b)) * U_glob := fun b => by
      rw [hconj_pure, Matrix.mul_smul, Matrix.smul_mul]
    simp_rw [hsmul_in]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    congr 2
    ext s t
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneProj, Matrix.of_apply]
    by_cases hst : (∀ c, ∃ p, emb_c c p = restrictSpin (hCellSub c) s) ∧
                   (∀ c, ∃ p, emb_c c p = restrictSpin (hCellSub c) t)
    · rw [dif_pos hst]
      have hterm : ∀ b : BranchIdx,
          (q_branch b : ℂ) * (Ψ_blk b s * star (Ψ_blk b t)) =
            (∏ e : {e // e ∈ edges}, ((hHe e).eigenvalues (b.1 e) : ℂ) *
              (ψ_e e (b.1 e) ((Classical.choose (hst.1 e.1.1)).1 ⟨e.1, e.2, Or.inl rfl⟩,
                (Classical.choose (hst.1 e.1.2)).1 ⟨e.1, e.2, Or.inr rfl⟩) *
               star (ψ_e e (b.1 e) ((Classical.choose (hst.2 e.1.1)).1 ⟨e.1, e.2, Or.inl rfl⟩,
                (Classical.choose (hst.2 e.1.2)).1 ⟨e.1, e.2, Or.inr rfl⟩)))) *
            (∏ c : Fin q × Fin q, ((hHc c).eigenvalues (b.2 c) : ℂ) *
              (φ_c c (b.2 c) (Classical.choose (hst.1 c)).2 *
               star (φ_c c (b.2 c) (Classical.choose (hst.2 c)).2))) := by
        intro b
        simp only [q_branch, Complex.ofReal_mul, Complex.ofReal_prod, Ψ_blk, dif_pos hst.1,
          dif_pos hst.2, RCLike.star_def, map_mul, map_prod]
        calc (∏ x, ((hHe x).eigenvalues (b.1 x) : ℂ)) * (∏ x, ((hHc x).eigenvalues (b.2 x) : ℂ)) *
              (((∏ x, ψ_e x (b.1 x) ((Classical.choose (hst.1 x.1.1)).1 ⟨x.1, x.2, Or.inl rfl⟩,
                 (Classical.choose (hst.1 x.1.2)).1 ⟨x.1, x.2, Or.inr rfl⟩)) *
                (∏ x, φ_c x (b.2 x) (Classical.choose (hst.1 x)).2)) *
               ((∏ x, (starRingEnd ℂ) (ψ_e x (b.1 x) ((Classical.choose (hst.2 x.1.1)).1 ⟨x.1, x.2, Or.inl rfl⟩,
                 (Classical.choose (hst.2 x.1.2)).1 ⟨x.1, x.2, Or.inr rfl⟩))) *
                (∏ x, (starRingEnd ℂ) (φ_c x (b.2 x) (Classical.choose (hst.2 x)).2))))
            = ((∏ x, ((hHe x).eigenvalues (b.1 x) : ℂ)) *
               ((∏ x, ψ_e x (b.1 x) ((Classical.choose (hst.1 x.1.1)).1 ⟨x.1, x.2, Or.inl rfl⟩,
                 (Classical.choose (hst.1 x.1.2)).1 ⟨x.1, x.2, Or.inr rfl⟩)) *
                (∏ x, (starRingEnd ℂ) (ψ_e x (b.1 x) ((Classical.choose (hst.2 x.1.1)).1 ⟨x.1, x.2, Or.inl rfl⟩,
                 (Classical.choose (hst.2 x.1.2)).1 ⟨x.1, x.2, Or.inr rfl⟩))))) *
              ((∏ x, ((hHc x).eigenvalues (b.2 x) : ℂ)) *
               ((∏ x, φ_c x (b.2 x) (Classical.choose (hst.1 x)).2) *
                (∏ x, (starRingEnd ℂ) (φ_c x (b.2 x) (Classical.choose (hst.2 x)).2)))) := by ring
          _ = _ := by
              simp only [← Finset.prod_mul_distrib]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      congr 1
      · rw [(Fintype.prod_sum fun (e : {e // e ∈ edges}) (r : idxE e) =>
            ((hHe e).eigenvalues r : ℂ) *
              (ψ_e e r ((Classical.choose (hst.1 e.1.1)).1 ⟨e.1, e.2, Or.inl rfl⟩,
                (Classical.choose (hst.1 e.1.2)).1 ⟨e.1, e.2, Or.inr rfl⟩) *
               star (ψ_e e r ((Classical.choose (hst.2 e.1.1)).1 ⟨e.1, e.2, Or.inl rfl⟩,
                (Classical.choose (hst.2 e.1.2)).1 ⟨e.1, e.2, Or.inr rfl⟩)))).symm]
        apply Finset.prod_congr rfl; intro e _
        let Ue : Matrix (idxE e) (idxE e) ℂ := ((hHe e).eigenvectorUnitary : Matrix (idxE e) (idxE e) ℂ)
        have hspec : ρ_e e = Ue *
            Matrix.diagonal (RCLike.ofReal ∘ (hHe e).eigenvalues) * Ueᴴ := by
          simpa [Ue, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using (hHe e).spectral_theorem
        conv_rhs => rw [hspec]
        simp only [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.conjTranspose_apply, ψ_e, Ue,
          Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_eq_single r]
        · simp [Matrix.diagonal_apply_eq]; ring
        · intro r' _ hne; simp [Matrix.diagonal_apply_ne _ hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [(Fintype.prod_sum fun (c : Fin q × Fin q) (r : Fin (m_slot c)) =>
            ((hHc c).eigenvalues r : ℂ) *
              (φ_c c r (Classical.choose (hst.1 c)).2 *
               star (φ_c c r (Classical.choose (hst.2 c)).2))).symm]
        apply Finset.prod_congr rfl; intro c _
        let Uc : Matrix (Fin (m_slot c)) (Fin (m_slot c)) ℂ :=
          ((hHc c).eigenvectorUnitary : Matrix (Fin (m_slot c)) (Fin (m_slot c)) ℂ)
        have hspec : σ_c c = Uc *
            Matrix.diagonal (RCLike.ofReal ∘ (hHc c).eigenvalues) * Ucᴴ := by
          simpa [Uc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using (hHc c).spectral_theorem
        conv_rhs => rw [hspec]
        simp only [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.conjTranspose_apply, φ_c, Uc,
          Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_eq_single r]
        · simp [Matrix.diagonal_apply_eq]; ring
        · intro r' _ hne; simp [Matrix.diagonal_apply_ne _ hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [dif_neg hst]
      apply Finset.sum_eq_zero; intro b _
      have h0 : Ψ_blk b s * star (Ψ_blk b t) = 0 := by
        by_cases hs : ∀ c, ∃ p, emb_c c p = restrictSpin (hCellSub c) s
        · have ht : ¬ ∀ c, ∃ p, emb_c c p = restrictSpin (hCellSub c) t := fun ht => hst ⟨hs, ht⟩
          dsimp only [Ψ_blk]; rw [dif_neg ht, star_zero, mul_zero]
        · dsimp only [Ψ_blk]; rw [dif_neg hs, zero_mul]
      rw [h0, mul_zero]
  rw [← hmix_eq]
  apply b1_triviality_convex_mix q_branch ρ_pure hq_nn hq_sum
  intro b _
  -- Step 2: Prepare the SINGLE pure product state `ρ_pure b = rankOneProj (U_globᴴ *ᵥ Ψ_blk b)`
  -- using 8 King-color 2-site layers + 1 disjoint cell layer (total range `≤ 43 * L_grid`)!
  -- Choose one representative site `rep c ∈ cell c` for each cell `c`.
  let rep : (Fin q × Fin q) → Site := fun c => Classical.choose (hCellNe c)
  have hrep_mem : ∀ c, rep c ∈ cell c := fun c => Classical.choose_spec (hCellNe c)
  have hrep_sub : ∀ c, rep c ∈ Λ := fun c => hCellSub c (hrep_mem c)
  have hrep_inj : Function.Injective rep := by
    intro c₁ c₂ heq
    by_contra hne
    exact (Finset.disjoint_left.mp (hCellDisj c₁ c₂ hne)) (hrep_mem c₁) (heq ▸ hrep_mem c₂)
  -- Virtual ancilla type at cell `c`: `SlotType c := (e : Inc c) → Fin (n_slot c e)`.
  let Inc : (Fin q × Fin q) → Type := fun c => {e // e ∈ edges ∧ (e.1 = c ∨ e.2 = c)}
  let SlotType : (Fin q × Fin q) → Type := fun c => (e : Inc c) → Fin (n_slot c e)
  let slotEquiv : (c : Fin q × Fin q) → SlotType c ≃ Fin (Fintype.card (SlotType c)) :=
    fun c => Fintype.equivFin (SlotType c)
  have hslot_pos : ∀ c, 1 ≤ Fintype.card (SlotType c) := fun c => by
    haveI : Nonempty (SlotType c) := ⟨fun e => ⟨0, hn_pos c e⟩⟩
    exact Fintype.card_pos
  -- Ancilla dimension at each site `x : Λ`:
  let anc : Λ → ℕ := fun x =>
    if h : ∃ c : Fin q × Fin q, rep c = x.1 then
      Fintype.card (SlotType (Classical.choose h))
    else 1
  have hanc_rep : ∀ c, anc ⟨rep c, hrep_sub c⟩ = Fintype.card (SlotType c) := by
    intro c
    have hex : ∃ c' : Fin q × Fin q, rep c' = rep c := ⟨c, rfl⟩
    simp only [anc, dif_pos hex]
    have hch : Classical.choose hex = c := hrep_inj (Classical.choose_spec hex)
    rw [hch]
  have hanc_pos : ∀ x : Λ, 1 ≤ anc x := by
    intro x
    by_cases h : ∃ c : Fin q × Fin q, rep c = x.1
    · simp only [anc, dif_pos h]; exact hslot_pos _
    · simp only [anc, dif_neg h]; exact le_rfl
  -- Canonical zero slot `slot0 c : SlotType c` and its Fin image `anc0 x : Fin (anc x)`.
  let slot0 : (c : Fin q × Fin q) → SlotType c := fun c e => ⟨0, hn_pos c e⟩
  let toAnc : (c : Fin q × Fin q) → SlotType c ≃ Fin (anc ⟨rep c, hrep_sub c⟩) :=
    fun c => (slotEquiv c).trans (finCongr (hanc_rep c).symm)
  have hcast_rep_val : ∀ (c₁ c₂ : Fin q × Fin q) (hc : c₁ = c₂)
      (pf : Fin (anc ⟨rep c₁, hrep_sub c₁⟩) = Fin (anc ⟨rep c₂, hrep_sub c₂⟩))
      (f : (c : Fin q × Fin q) → SlotType c),
      cast pf (toAnc c₁ (f c₁)) = toAnc c₂ (f c₂) := by
    rintro c₁ _ rfl pf f; rfl
  let anc0 : (x : Λ) → Fin (anc x) := fun x =>
    if h : ∃ c : Fin q × Fin q, rep c = x.1 then
      cast (congrArg Fin (congrArg anc (Subtype.ext (Classical.choose_spec h))))
        (toAnc (Classical.choose h) (slot0 (Classical.choose h)))
    else ⟨0, by simp only [anc, dif_neg h]; norm_num⟩
  have hanc0_rep : ∀ c, anc0 ⟨rep c, hrep_sub c⟩ = toAnc c (slot0 c) := by
    intro c
    have hex : ∃ c' : Fin q × Fin q, rep c' = rep c := ⟨c, rfl⟩
    simp only [anc0, dif_pos hex]
    have hch : Classical.choose hex = c := hrep_inj (Classical.choose_spec hex)
    exact hcast_rep_val (Classical.choose hex) c hch _ slot0
  -- Initial local product state `|0_d, anc0 x⟩⟨0_d, anc0 x|`!
  let s0_anc : SpinBasisAnc Λ d anc := fun x => (⟨0, hd⟩, anc0 x)
  let loc : (x : Λ) → Matrix (Fin d × Fin (anc x)) (Fin d × Fin (anc x)) ℂ :=
    fun x => rankOneProj (Pi.single (s0_anc x) (1 : ℂ))
  -- Step 2a: Construct Stage 1 edge unitaries `V_e : SpinOpAnc Λ d anc` supported on `{rep e.1, rep e.2}`!
  -- For each edge `e = (c₁, c₂) ∈ edges`, note `c₁ ≠ c₂` (since `cellLt c₁ c₂`).
  have hedge_ne : ∀ e ∈ edges, e.1 ≠ e.2 := by
    intro e he hEq
    rcases (hEdgesKing e he).1 with h | ⟨_, h⟩ <;> simp [hEq] at h
  -- Unitary `u_e` on `idxE e` mapping `(0, 0) ↦ ψ_e e (b.1 e)`.
  have hu_e_ex : ∀ e : {e // e ∈ edges},
      ∃ u : Matrix (idxE e) (idxE e) ℂ,
        IsUnitaryMat u ∧
        u *ᵥ Pi.single ((⟨0, hn_pos _ _⟩, ⟨0, hn_pos _ _⟩) : idxE e) (1 : ℂ) = ψ_e e (b.1 e) := by
    intro e
    let zero_e : idxE e := (⟨0, hn_pos _ _⟩, ⟨0, hn_pos _ _⟩)
    obtain ⟨u, hu_unit, hu_map⟩ := exists_unitary_extending_isometry (ι := idxE e) (κ := Fin 1)
      (fun _ => Pi.single zero_e (1 : ℂ)) (fun _ => ψ_e e (b.1 e))
      (fun a b' => by
        have hab : a = b' := Subsingleton.elim a b'
        subst hab; simp only [↓reduceIte, dotProduct, Pi.star_apply]
        rw [Finset.sum_eq_single zero_e]
        · simp
        · intro x _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact False.elim (h (Finset.mem_univ _)))
      (fun a b' => by
        have hab : a = b' := Subsingleton.elim a b'
        subst hab; simp only [↓reduceIte]; exact hψ_unit e (b.1 e))
    exact ⟨u, hu_unit, hu_map 0⟩
  choose u_e hu_e_unit hu_e_map using hu_e_ex
  -- Lift `u_e` to `V_e : SpinOpAnc Λ d anc` acting ONLY on the `e`-slot of `anc (rep e.1)` and `anc (rep e.2)`!
  let edgePair : (e : {e // e ∈ edges}) → SpinBasisAnc Λ d anc → idxE e := fun e σ =>
    (((toAnc e.1.1).symm (σ ⟨rep e.1.1, hrep_sub e.1.1⟩).2) ⟨e.1, e.2, Or.inl rfl⟩,
     ((toAnc e.1.2).symm (σ ⟨rep e.1.2, hrep_sub e.1.2⟩).2) ⟨e.1, e.2, Or.inr rfl⟩)
  let edgeAgreeRest : (e : {e // e ∈ edges}) → SpinBasisAnc Λ d anc → SpinBasisAnc Λ d anc → Prop :=
    fun e σ τ =>
      (∀ x : Λ, (σ x).1 = (τ x).1) ∧
      (∀ x : Λ, x.1 ≠ rep e.1.1 → x.1 ≠ rep e.1.2 → (σ x).2 = (τ x).2) ∧
      (∀ e' : Inc e.1.1, e'.1 ≠ e.1 →
        (toAnc e.1.1).symm (σ ⟨rep e.1.1, hrep_sub e.1.1⟩).2 e' =
          (toAnc e.1.1).symm (τ ⟨rep e.1.1, hrep_sub e.1.1⟩).2 e') ∧
      (∀ e' : Inc e.1.2, e'.1 ≠ e.1 →
        (toAnc e.1.2).symm (σ ⟨rep e.1.2, hrep_sub e.1.2⟩).2 e' =
          (toAnc e.1.2).symm (τ ⟨rep e.1.2, hrep_sub e.1.2⟩).2 e')
  let V_e : (e : {e // e ∈ edges}) → SpinOpAnc Λ d anc := fun e =>
    Matrix.of fun σ τ => if edgeAgreeRest e σ τ then u_e e (edgePair e σ) (edgePair e τ) else 0
  -- Helper: updating the `e`-slot of `σ` to `ab : idxE e`!
  let updEdge : (e : {e // e ∈ edges}) → SpinBasisAnc Λ d anc → idxE e → SpinBasisAnc Λ d anc :=
    fun e σ ab x =>
      if h1 : x.1 = rep e.1.1 then
        ((σ x).1, cast (congrArg Fin (by rw [show x = ⟨rep e.1.1, hrep_sub e.1.1⟩ from Subtype.ext h1]))
          (toAnc e.1.1 (Function.update ((toAnc e.1.1).symm (σ ⟨rep e.1.1, hrep_sub e.1.1⟩).2)
            ⟨e.1, e.2, Or.inl rfl⟩ ab.1)))
      else if h2 : x.1 = rep e.1.2 then
        ((σ x).1, cast (congrArg Fin (by rw [show x = ⟨rep e.1.2, hrep_sub e.1.2⟩ from Subtype.ext h2]))
          (toAnc e.1.2 (Function.update ((toAnc e.1.2).symm (σ ⟨rep e.1.2, hrep_sub e.1.2⟩).2)
            ⟨e.1, e.2, Or.inr rfl⟩ ab.2)))
      else σ x
  have hupd_eq_iff : ∀ (e : {e // e ∈ edges}) (σ τ : SpinBasisAnc Λ d anc),
      edgeAgreeRest e σ τ ↔ τ = updEdge e σ (edgePair e τ) := by
    intro e σ τ
    have hrep_ne : rep e.1.1 ≠ rep e.1.2 := fun h => hedge_ne e.1 e.2 (hrep_inj h)
    constructor
    · rintro ⟨hphys, hother, hslot1, hslot2⟩
      funext x
      by_cases h1 : x.1 = rep e.1.1
      · have hx : x = ⟨rep e.1.1, hrep_sub e.1.1⟩ := Subtype.ext h1
        subst hx
        simp only [updEdge, ↓reduceDIte, cast_eq]
        refine Prod.ext (hphys ⟨rep e.1.1, hrep_sub e.1.1⟩).symm ?_
        apply (toAnc e.1.1).symm.injective
        rw [Equiv.symm_apply_apply]
        funext e'
        by_cases he' : e'.1 = e.1
        · have heq : e' = ⟨e.1, e.2, Or.inl rfl⟩ := Subtype.ext he'
          subst heq; simp [edgePair]
        · simp [Function.update_of_ne (fun h : e' = ⟨e.1, e.2, Or.inl rfl⟩ => he' (congrArg Subtype.val h)), (hslot1 e' he').symm]
      · by_cases h2 : x.1 = rep e.1.2
        · have hx : x = ⟨rep e.1.2, hrep_sub e.1.2⟩ := Subtype.ext h2
          subst hx
          simp only [updEdge, h1, ↓reduceDIte, cast_eq]
          refine Prod.ext (hphys ⟨rep e.1.2, hrep_sub e.1.2⟩).symm ?_
          apply (toAnc e.1.2).symm.injective
          rw [Equiv.symm_apply_apply]
          funext e'
          by_cases he' : e'.1 = e.1
          · have heq : e' = ⟨e.1, e.2, Or.inr rfl⟩ := Subtype.ext he'
            subst heq; simp [edgePair]
          · simp [Function.update_of_ne (fun h : e' = ⟨e.1, e.2, Or.inr rfl⟩ => he' (congrArg Subtype.val h)), (hslot2 e' he').symm]
        · simp only [updEdge, h1, h2, ↓reduceDIte]
          exact Prod.ext (hphys x).symm (hother x h1 h2).symm
    · intro hτ
      refine ⟨fun x => ?_, fun x h1 h2 => ?_, fun e' he' => ?_, fun e' he' => ?_⟩
      · conv_rhs => rw [hτ]
        simp only [updEdge]; split_ifs <;> rfl
      · conv_rhs => rw [hτ]
        simp only [updEdge, h1, h2, ↓reduceDIte]
      · conv_rhs => rw [hτ]
        simp only [updEdge, ↓reduceDIte, cast_eq, Equiv.symm_apply_apply]
        exact (Function.update_of_ne (fun h : e' = ⟨e.1, e.2, Or.inl rfl⟩ => he' (congrArg Subtype.val h)) _ _).symm
      · conv_rhs => rw [hτ]
        simp only [updEdge, hrep_ne.symm, ↓reduceDIte, cast_eq, Equiv.symm_apply_apply]
        exact (Function.update_of_ne (fun h : e' = ⟨e.1, e.2, Or.inr rfl⟩ => he' (congrArg Subtype.val h)) _ _).symm
  have hupd_pair : ∀ (e : {e // e ∈ edges}) (σ : SpinBasisAnc Λ d anc) (ab : idxE e),
      edgePair e (updEdge e σ ab) = ab := by
    intro e σ ⟨a, b'⟩
    have hrep_ne : rep e.1.1 ≠ rep e.1.2 := fun h => hedge_ne e.1 e.2 (hrep_inj h)
    ext
    · simp [edgePair, updEdge]
    · simp [edgePair, updEdge, hrep_ne.symm]
  have hupd_agree : ∀ (e : {e // e ∈ edges}) (σ : SpinBasisAnc Λ d anc) (ab : idxE e),
      edgeAgreeRest e σ (updEdge e σ ab) := fun e σ ab =>
    (hupd_eq_iff e σ (updEdge e σ ab)).mpr (by rw [hupd_pair])
  have hupd_symm : ∀ (e : {e // e ∈ edges}) (σ τ : SpinBasisAnc Λ d anc),
      edgeAgreeRest e σ τ → edgeAgreeRest e τ σ := by
    rintro e σ τ ⟨h1, h2, h3, h4⟩
    exact ⟨fun x => (h1 x).symm, fun x a b' => (h2 x a b').symm,
      fun e' h => (h3 e' h).symm, fun e' h => (h4 e' h).symm⟩
  have hupd_trans : ∀ (e : {e // e ∈ edges}) (σ η τ : SpinBasisAnc Λ d anc),
      edgeAgreeRest e σ η → edgeAgreeRest e η τ → edgeAgreeRest e σ τ := by
    rintro e σ η τ ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    exact ⟨fun x => (a1 x).trans (b1 x), fun x h1 h2 => (a2 x h1 h2).trans (b2 x h1 h2),
      fun e' h => (a3 e' h).trans (b3 e' h), fun e' h => (a4 e' h).trans (b4 e' h)⟩
  have hVe_unit : ∀ e : {e // e ∈ edges}, IsUnitaryMat (V_e e) := by
    intro e
    ext σ τ
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V_e, Matrix.of_apply, Matrix.one_apply]
    by_cases hagr : edgeAgreeRest e σ τ
    · -- Sum over `η = updEdge e σ ab` (`ab : idxE e`).
      have hinj : Function.Injective (updEdge e σ) := fun ab₁ ab₂ h => by
        rw [← hupd_pair e σ ab₁, ← hupd_pair e σ ab₂, h]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (updEdge e σ)))]
      · rw [Finset.sum_image (fun x _ y _ h => hinj h)]
        have hsum : ∑ ab : idxE e,
            star (if edgeAgreeRest e (updEdge e σ ab) σ then u_e e (edgePair e (updEdge e σ ab)) (edgePair e σ) else 0) *
            (if edgeAgreeRest e (updEdge e σ ab) τ then u_e e (edgePair e (updEdge e σ ab)) (edgePair e τ) else 0) =
            ∑ ab : idxE e, star (u_e e ab (edgePair e σ)) * u_e e ab (edgePair e τ) := by
          apply Finset.sum_congr rfl; intro ab _
          have ha1 : edgeAgreeRest e (updEdge e σ ab) σ := hupd_symm e _ _ (hupd_agree e σ ab)
          have ha2 : edgeAgreeRest e (updEdge e σ ab) τ := hupd_trans e _ _ _ ha1 hagr
          rw [if_pos ha1, if_pos ha2, hupd_pair]
        rw [hsum]
        have hu := congrFun (congrFun (hu_e_unit e) (edgePair e σ)) (edgePair e τ)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hu
        rw [hu]
        have hiff : edgePair e σ = edgePair e τ ↔ σ = τ := by
          constructor
          · intro hp
            have h1 := (hupd_eq_iff e σ τ).mp hagr
            have h2 := (hupd_eq_iff e σ σ).mp ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
            rw [h1, ← hp, ← h2]
          · intro h; rw [h]
        by_cases hστ : σ = τ
        · rw [if_pos (hiff.mpr hστ), if_pos hστ]
        · rw [if_neg (mt hiff.mp hστ), if_neg hστ]
      · intro η _ hnot
        have hna : ¬ edgeAgreeRest e η σ := by
          intro h; apply hnot
          exact Finset.mem_image.mpr ⟨edgePair e η, Finset.mem_univ _,
            ((hupd_eq_iff e σ η).mp (hupd_symm e η σ h)).symm⟩
        rw [if_neg hna, star_zero, zero_mul]
    · have hne : σ ≠ τ := fun h => hagr (h ▸ ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
      rw [if_neg hne]
      apply Finset.sum_eq_zero; intro η _
      by_cases h1 : edgeAgreeRest e η σ
      · have h2 : ¬ edgeAgreeRest e η τ := fun h2 => hagr (hupd_trans e σ η τ (hupd_symm e η σ h1) h2)
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, star_zero, zero_mul]
  have hVe_supp : ∀ e : {e // e ∈ edges}, SpinAncSupportedOn ({rep e.1.1, rep e.1.2} : Finset Site) (V_e e) := by
    intro e
    constructor
    · intro σ τ ⟨x, hx, hne⟩
      have h1 : x.1 ≠ rep e.1.1 := fun h => hx (by simp [h])
      have h2 : x.1 ≠ rep e.1.2 := fun h => hx (by simp [h])
      have hna : ¬ edgeAgreeRest e σ τ := fun hagr =>
        hne (Prod.ext (hagr.1 x) (hagr.2.1 x h1 h2))
      simp [V_e, hna]
    · intro σ₁ τ₁ σ₂ τ₂ hIn hOut
      simp only [V_e, Matrix.of_apply]
      have hrep1 := hIn ⟨rep e.1.1, hrep_sub e.1.1⟩ (by simp)
      have hrep2 := hIn ⟨rep e.1.2, hrep_sub e.1.2⟩ (by simp)
      have hp1 : edgePair e σ₁ = edgePair e σ₂ := by simp [edgePair, hrep1.1, hrep2.1]
      have hp2 : edgePair e τ₁ = edgePair e τ₂ := by simp [edgePair, hrep1.2, hrep2.2]
      have hagr_iff : edgeAgreeRest e σ₁ τ₁ ↔ edgeAgreeRest e σ₂ τ₂ := by
        constructor <;> rintro ⟨ha, hb, hc, hd'⟩ <;> refine ⟨fun x => ?_, fun x hx1 hx2 => ?_, ?_, ?_⟩
        · by_cases hx : (x : Site) ∈ ({rep e.1.1, rep e.1.2} : Finset Site)
          · have ⟨h1, h2⟩ := hIn x hx; rw [← h1, ← h2]; exact ha x
          · exact congrArg Prod.fst (hOut x hx).2
        · have hx : (x : Site) ∉ ({rep e.1.1, rep e.1.2} : Finset Site) := by simp [hx1, hx2]
          exact congrArg Prod.snd (hOut x hx).2
        · intro e' he'; rw [← hrep1.1, ← hrep1.2]; exact hc e' he'
        · intro e' he'; rw [← hrep2.1, ← hrep2.2]; exact hd' e' he'
        · by_cases hx : (x : Site) ∈ ({rep e.1.1, rep e.1.2} : Finset Site)
          · have ⟨h1, h2⟩ := hIn x hx; rw [h1, h2]; exact ha x
          · exact congrArg Prod.fst (hOut x hx).1
        · have hx : (x : Site) ∉ ({rep e.1.1, rep e.1.2} : Finset Site) := by simp [hx1, hx2]
          exact congrArg Prod.snd (hOut x hx).1
        · intro e' he'; rw [hrep1.1, hrep1.2]; exact hc e' he'
        · intro e' he'; rw [hrep2.1, hrep2.2]; exact hd' e' he'
      by_cases h1 : edgeAgreeRest e σ₁ τ₁
      · rw [if_pos h1, if_pos (hagr_iff.mp h1), hp1, hp2]
      · rw [if_neg h1, if_neg (mt hagr_iff.mpr h1)]
  -- Build the 8 Stage-1 layers (one per color `col : Fin 8`)!
  let edgeListOfColor : Fin 8 → List {e // e ∈ edges} := fun col =>
    (edges.attach.filter fun e => kingEdgeColor e.1 = col).toList
  let stage1Layer : Fin 8 → SpinCircuitLayer Λ d anc := fun col =>
    { diamBound := 5 * L_grid
      gates := (edgeListOfColor col).map fun e => ({rep e.1.1, rep e.1.2}, V_e e)
      hDisj := by
        rw [List.pairwise_map]
        have hnod : (edgeListOfColor col).Nodup := Finset.nodup_toList _
        refine hnod.imp_of_mem fun {e₁ e₂} he₁ he₂ hne => ?_
        have hm1 := Finset.mem_filter.mp (Finset.mem_toList.mp he₁)
        have hm2 := Finset.mem_filter.mp (Finset.mem_toList.mp he₂)
        have hne_val : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
        obtain ⟨h11, h12, h21, h22⟩ := kingEdgeColor_disjoint (hEdgesKing e₁.1 e₁.2)
          (hEdgesKing e₂.1 e₂.2) (hm1.2.trans hm2.2.symm) hne_val
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · exact h11 (hrep_inj h)
        · exact h12 (hrep_inj h)
        · exact h21 (hrep_inj h)
        · exact h22 (hrep_inj h)
      hSub := fun g hg => by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hg
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact hrep_sub _
      hDiam := fun g hg => by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hg
        rw [linfDiam_le_iff]
        intro x hx y hy
        have hk := hEdgesKing e.1 e.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · simp [linfDist_self_b1]
        · exact hAdjDist e.1.1 e.1.2 hk.2.1 hk.2.2 _ (hrep_mem _) _ (hrep_mem _)
        · rw [linfDist_symm_b1]
          exact hAdjDist e.1.1 e.1.2 hk.2.1 hk.2.2 _ (hrep_mem _) _ (hrep_mem _)
        · simp [linfDist_self_b1]
      hSupp := fun g hg => by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hg; exact hVe_supp e
      hUnit := fun g hg => by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hg; exact hVe_unit e }
  -- Step 2b: Construct Stage 2 cell unitaries `W_c : SpinOpAnc Λ d anc` supported on `cell c`!
  -- On each cell `c`, define local basis `CellAnc c := SpinBasisAnc (cell c) d (fun x => anc ⟨x.1, hCellSub c x.2⟩)`.
  let ancCell : (c : Fin q × Fin q) → (cell c) → ℕ := fun c x => anc ⟨x.1, hCellSub c x.2⟩
  let u_cell : (c : Fin q × Fin q) → SlotType c → (SpinBasisAnc (cell c) d (ancCell c) → ℂ) :=
    fun c v =>
      let s_v : SpinBasisAnc (cell c) d (ancCell c) := fun x =>
        if h : x.1 = rep c then
          (⟨0, hd⟩, cast (congrArg Fin (by simp only [ancCell]; rw [show (⟨x.1, hCellSub c x.2⟩ : Λ) = ⟨rep c, hrep_sub c⟩ from Subtype.ext h]))
            (toAnc c v))
        else (⟨0, hd⟩, anc0 ⟨x.1, hCellSub c x.2⟩)
      Pi.single s_v (1 : ℂ)
  let v_cell : (c : Fin q × Fin q) → SlotType c → (SpinBasisAnc (cell c) d (ancCell c) → ℂ) :=
    fun c v s =>
      if (fun x : cell c => (s x).2) = (fun x : cell c => anc0 ⟨x.1, hCellSub c x.2⟩) then
        ∑ g : Fin (m_slot c), φ_c c (b.2 c) g *
          (U_c c)ᴴ (fun x => (s x).1) (emb_c c (v, g))
      else 0
  have hW_loc_ex : ∀ c : Fin q × Fin q,
      ∃ W : SpinOpAnc (cell c) d (ancCell c),
        IsUnitaryMat W ∧ ∀ v : SlotType c, W *ᵥ u_cell c v = v_cell c v := by
    intro c
    apply exists_unitary_extending_isometry (u_cell c) (v_cell c)
    · -- Orthonormality of `u_cell c`: distinct `v₁ ≠ v₂` give distinct `s_{v₁} ≠ s_{v₂}`!
      intro v₁ v₂
      let mkBase : SlotType c → SpinBasisAnc (cell c) d (ancCell c) := fun a x =>
        if h : x.1 = rep c then
          (⟨0, hd⟩, cast (congrArg Fin (congrArg anc (Subtype.ext h.symm))) (toAnc c a))
        else (⟨0, hd⟩, anc0 ⟨x.1, hCellSub c x.2⟩)
      have hs_inj : Function.Injective mkBase := by
        intro a b' heq
        have h1 := congrFun heq ⟨rep c, hrep_mem c⟩
        simp only [mkBase, ↓reduceDIte, cast_eq, Prod.mk.injEq, true_and] at h1
        exact (toAnc c).injective h1
      have hu_eq : ∀ a : SlotType c, u_cell c a = Pi.single (mkBase a) (1 : ℂ) := by
        intro a; rfl
      simp only [hu_eq, dotProduct, Pi.star_apply]
      by_cases h12 : v₁ = v₂
      · subst h12; rw [if_pos rfl]
        rw [Finset.sum_eq_single (mkBase v₁)]
        · simp
        · intro x _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [if_neg h12]
        apply Finset.sum_eq_zero; intro x _
        by_cases hx : x = mkBase v₁
        · have hne : x ≠ mkBase v₂ := fun h => h12 (hs_inj (hx.symm.trans h))
          simp [Pi.single_eq_of_ne hne]
        · simp [Pi.single_eq_of_ne hx]
    · -- Orthonormality of `v_cell c`: `U_c c` is unitary, `emb_c c` is injective, `φ_c c (b.2 c)` is unit!
      intro v₁ v₂
      let eCA : SpinBasisAnc (cell c) d (ancCell c) ≃
          SpinBasis (cell c) d × ((x : cell c) → Fin (ancCell c x)) :=
        { toFun := fun s => (fun x => (s x).1, fun x => (s x).2)
          invFun := fun p x => (p.1 x, p.2 x)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      simp only [dotProduct, Pi.star_apply, v_cell]
      rw [← Equiv.sum_comp eCA.symm, Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single (fun x : cell c => anc0 ⟨x.1, hCellSub c x.2⟩)]
      · simp only [eCA, Equiv.coe_fn_symm_mk, ↓reduceIte, star_sum, star_mul']
        have hU_UU' : U_c c * (U_c c)ᴴ = 1 := isUnitaryMat_mul_conjTranspose (hUc_unit c)
        have hinner : ∑ σ : SpinBasis (cell c) d,
            (∑ g₁ : Fin (m_slot c), star (φ_c c (b.2 c) g₁) * star ((U_c c)ᴴ σ (emb_c c (v₁, g₁)))) *
            (∑ g₂ : Fin (m_slot c), φ_c c (b.2 c) g₂ * (U_c c)ᴴ σ (emb_c c (v₂, g₂))) =
            ∑ g₁ : Fin (m_slot c), ∑ g₂ : Fin (m_slot c),
              star (φ_c c (b.2 c) g₁) * φ_c c (b.2 c) g₂ *
                (if v₁ = v₂ ∧ g₁ = g₂ then (1 : ℂ) else 0) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro g₁ _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro g₂ _
          have hcol : ∑ σ : SpinBasis (cell c) d,
              star ((U_c c)ᴴ σ (emb_c c (v₁, g₁))) * (U_c c)ᴴ σ (emb_c c (v₂, g₂)) =
              if v₁ = v₂ ∧ g₁ = g₂ then 1 else 0 := by
            have h1 := congrFun (congrFun hU_UU' (emb_c c (v₁, g₁))) (emb_c c (v₂, g₂))
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1
            have heq : (∑ σ : SpinBasis (cell c) d,
                star ((U_c c)ᴴ σ (emb_c c (v₁, g₁))) * (U_c c)ᴴ σ (emb_c c (v₂, g₂))) =
                (∑ σ : SpinBasis (cell c) d, U_c c (emb_c c (v₁, g₁)) σ * star (U_c c (emb_c c (v₂, g₂)) σ)) := by
              apply Finset.sum_congr rfl; intro σ _
              simp [Matrix.conjTranspose_apply]
            rw [heq, h1]
            have hiff : emb_c c (v₁, g₁) = emb_c c (v₂, g₂) ↔ v₁ = v₂ ∧ g₁ = g₂ := by
              rw [(hemb_inj c).eq_iff, Prod.mk.injEq]
            by_cases hc : v₁ = v₂ ∧ g₁ = g₂
            · rw [if_pos (hiff.mpr hc), if_pos hc]
            · rw [if_neg (mt hiff.mp hc), if_neg hc]
          calc ∑ σ : SpinBasis (cell c) d,
                star (φ_c c (b.2 c) g₁) * star ((U_c c)ᴴ σ (emb_c c (v₁, g₁))) *
                  (φ_c c (b.2 c) g₂ * (U_c c)ᴴ σ (emb_c c (v₂, g₂)))
              = star (φ_c c (b.2 c) g₁) * φ_c c (b.2 c) g₂ *
                  ∑ σ : SpinBasis (cell c) d,
                    star ((U_c c)ᴴ σ (emb_c c (v₁, g₁))) * (U_c c)ᴴ σ (emb_c c (v₂, g₂)) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _; ring
            _ = star (φ_c c (b.2 c) g₁) * φ_c c (b.2 c) g₂ * (if v₁ = v₂ ∧ g₁ = g₂ then 1 else 0) := by
                rw [hcol]
        rw [hinner]
        by_cases h12 : v₁ = v₂
        · subst h12; rw [if_pos rfl]
          have hdiag : ∑ g₁ : Fin (m_slot c), ∑ g₂ : Fin (m_slot c),
              star (φ_c c (b.2 c) g₁) * φ_c c (b.2 c) g₂ * (if v₁ = v₁ ∧ g₁ = g₂ then (1 : ℂ) else 0) =
              star (φ_c c (b.2 c)) ⬝ᵥ φ_c c (b.2 c) := by
            simp only [dotProduct, Pi.star_apply]
            apply Finset.sum_congr rfl; intro g₁ _
            rw [Finset.sum_eq_single g₁]
            · simp
            · intro g₂ _ hne; simp [Ne.symm hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          rw [hdiag, hφ_unit c (b.2 c)]
        · rw [if_neg h12]
          apply Finset.sum_eq_zero; intro g₁ _
          apply Finset.sum_eq_zero; intro g₂ _
          simp [h12]
      · intro η _ hne
        apply Finset.sum_eq_zero; intro σ _
        simp [eCA, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
  choose W_loc hW_loc_unit hW_loc_map using hW_loc_ex
  -- Embed `W_loc c` into `SpinOpAnc Λ d anc` (supported on `cell c`)!
  let embedAnc : (c : Fin q × Fin q) → SpinOpAnc (cell c) d (ancCell c) → SpinOpAnc Λ d anc :=
    fun c M => Matrix.of fun σ τ =>
      if ∀ x : Λ, (x : Site) ∉ cell c → σ x = τ x then
        M (fun x => σ ⟨x.1, hCellSub c x.2⟩) (fun x => τ ⟨x.1, hCellSub c x.2⟩)
      else 0
  let W_c : (c : Fin q × Fin q) → SpinOpAnc Λ d anc := fun c => embedAnc c (W_loc c)
  have hWc_supp : ∀ c, SpinAncSupportedOn (cell c) (W_c c) := by
    intro c
    constructor
    · intro σ τ ⟨x, hx, hne⟩
      simp only [W_c, embedAnc, Matrix.of_apply]
      rw [if_neg (by push Not; exact ⟨x, hx, hne⟩)]
    · intro σ₁ τ₁ σ₂ τ₂ hIn hOut
      simp only [W_c, embedAnc, Matrix.of_apply]
      have h1 : ∀ x : Λ, (x : Site) ∉ cell c → σ₁ x = τ₁ x := fun x hx => (hOut x hx).1
      have h2 : ∀ x : Λ, (x : Site) ∉ cell c → σ₂ x = τ₂ x := fun x hx => (hOut x hx).2
      rw [if_pos h1, if_pos h2]
      congr 1
      · funext x; exact (hIn ⟨x.1, hCellSub c x.2⟩ x.2).1
      · funext x; exact (hIn ⟨x.1, hCellSub c x.2⟩ x.2).2
  have hWc_unit : ∀ c, IsUnitaryMat (W_c c) := by
    intro c
    -- Split `SpinBasisAnc Λ d anc ≃ SpinBasisAnc (cell c) d (ancCell c) × SpinBasisAnc (Λ \ cell c) d ...`
    let eSp : SpinBasisAnc Λ d anc ≃
        SpinBasisAnc (cell c) d (ancCell c) × ((x : ↥(Λ \ cell c)) → Fin d × Fin (anc ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)) :=
      { toFun := fun σ => (fun x => σ ⟨x.1, hCellSub c x.2⟩, fun x => σ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)
        invFun := fun p x =>
          if hx : (x : Site) ∈ cell c then p.1 ⟨x.1, hx⟩
          else p.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
        left_inv := fun σ => funext fun x => by by_cases hx : (x : Site) ∈ cell c <;> simp [hx]
        right_inv := fun ⟨a, b'⟩ => Prod.ext
          (funext fun x => by simp [x.2])
          (funext fun x => by have hx : x.1 ∉ cell c := (Finset.mem_sdiff.mp x.2).2; simp [hx]) }
    ext σ τ
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W_c, embedAnc, Matrix.of_apply, Matrix.one_apply]
    rw [← Equiv.sum_comp eSp.symm, Fintype.sum_prod_type]
    by_cases hOut : ∀ x : Λ, (x : Site) ∉ cell c → σ x = τ x
    · rw [Finset.sum_comm, Finset.sum_eq_single (eSp σ).2]
      · have hsum : ∑ a : SpinBasisAnc (cell c) d (ancCell c),
            star (if ∀ x : Λ, (x : Site) ∉ cell c → eSp.symm (a, (eSp σ).2) x = σ x then
              W_loc c (fun x => eSp.symm (a, (eSp σ).2) ⟨x.1, hCellSub c x.2⟩) (fun x => σ ⟨x.1, hCellSub c x.2⟩) else 0) *
            (if ∀ x : Λ, (x : Site) ∉ cell c → eSp.symm (a, (eSp σ).2) x = τ x then
              W_loc c (fun x => eSp.symm (a, (eSp σ).2) ⟨x.1, hCellSub c x.2⟩) (fun x => τ ⟨x.1, hCellSub c x.2⟩) else 0) =
            ∑ a : SpinBasisAnc (cell c) d (ancCell c),
              star (W_loc c a (eSp σ).1) * W_loc c a (eSp τ).1 := by
          apply Finset.sum_congr rfl; intro a _
          have h1 : ∀ x : Λ, (x : Site) ∉ cell c → eSp.symm (a, (eSp σ).2) x = σ x := by
            intro x hx; simp [eSp, hx]
          have h2 : ∀ x : Λ, (x : Site) ∉ cell c → eSp.symm (a, (eSp σ).2) x = τ x := by
            intro x hx; simp [eSp, hx, hOut x hx]
          have ha : (fun x : cell c => eSp.symm (a, (eSp σ).2) ⟨x.1, hCellSub c x.2⟩) = a :=
            funext fun x => by simp [eSp, x.2]
          rw [if_pos h1, if_pos h2, ha]; rfl
        rw [hsum]
        have hu := congrFun (congrFun (hW_loc_unit c) (eSp σ).1) (eSp τ).1
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hu
        rw [hu]
        have hiff : (eSp σ).1 = (eSp τ).1 ↔ σ = τ := by
          constructor
          · intro h1; funext x
            by_cases hx : (x : Site) ∈ cell c
            · exact congrFun h1 ⟨x.1, hx⟩
            · exact hOut x hx
          · intro h; rw [h]
        by_cases hστ : σ = τ
        · rw [if_pos (hiff.mpr hστ), if_pos hστ]
        · rw [if_neg (mt hiff.mp hστ), if_neg hστ]
      · intro η _ hne
        apply Finset.sum_eq_zero; intro a _
        have hex : ∃ x : ↥(Λ \ cell c), η x ≠ (eSp σ).2 x := by
          by_contra h; push Not at h; exact hne (funext h)
        obtain ⟨⟨x, hx⟩, hxe⟩ := hex
        have hxNC : x ∉ cell c := (Finset.mem_sdiff.mp hx).2
        have hnot : ¬ ∀ y : Λ, (y : Site) ∉ cell c → eSp.symm (a, η) y = σ y := by
          intro hall
          have := hall ⟨x, (Finset.mem_sdiff.mp hx).1⟩ hxNC
          simp only [eSp, Equiv.coe_fn_symm_mk, hxNC, ↓reduceDIte] at this
          exact hxe this
        rw [if_neg hnot, star_zero, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · have hne : σ ≠ τ := fun h => hOut (by subst h; intro _ _; rfl)
      rw [if_neg hne]
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro η _
      by_cases h1 : ∀ x : Λ, (x : Site) ∉ cell c → eSp.symm (a, η) x = σ x
      · have h2 : ¬ ∀ x : Λ, (x : Site) ∉ cell c → eSp.symm (a, η) x = τ x := fun h2 =>
          hOut fun x hx => (h1 x hx).symm.trans (h2 x hx)
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, star_zero, zero_mul]
  -- Build the single Stage-2 layer!
  let stage2Layer : SpinCircuitLayer Λ d anc :=
    { diamBound := 3 * L_grid
      gates := (Finset.univ : Finset (Fin q × Fin q)).toList.map fun c => (cell c, W_c c)
      hDisj := by
        rw [List.pairwise_map]
        exact (Finset.nodup_toList _).imp_of_mem fun _ _ hne => hCellDisj _ _ hne
      hSub := fun g hg => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg; exact hCellSub c
      hDiam := fun g hg => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg; exact hCellDiam c
      hSupp := fun g hg => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg; exact hWc_supp c
      hUnit := fun g hg => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg; exact hWc_unit c }
  -- Combine into 9 layers: `layers := [stage2Layer] ++ (List.finRange 8).map stage1Layer`!
  let layers : List (SpinCircuitLayer Λ d anc) :=
    stage2Layer :: (List.finRange 8).map stage1Layer
  have hrange : (spinCircuitRange layers : ℝ) ≤ ((43 * L_grid : ℕ) : ℝ) := by
    have hnat : spinCircuitRange layers = 43 * L_grid := by
      simp only [spinCircuitRange, layers, List.map_cons, List.sum_cons, List.map_map,
        stage2Layer, stage1Layer]
      have h8 : ((List.finRange 8).map (fun _ : Fin 8 => 5 * L_grid)).sum = 40 * L_grid := by
        simp [List.map_const', List.sum_replicate]
        ring
      change 3 * L_grid + ((List.finRange 8).map (fun _ : Fin 8 => 5 * L_grid)).sum = 43 * L_grid
      rw [h8]; ring
    exact_mod_cast hnat.le
  -- Step 3: Verify the circuit output equals `ρ_pure b` identically!
  -- Define the intermediate Stage-1 state vector `χ_stage1 : SpinBasisAnc Λ d anc → ℂ`:
  let isStage1Cfg : SpinBasisAnc Λ d anc → Prop := fun σ =>
    (∀ x : Λ, (σ x).1 = ⟨0, hd⟩) ∧
    (∀ x : Λ, (∀ c, x.1 ≠ rep c) → (σ x).2 = anc0 x)
  let χ_stage1 : SpinBasisAnc Λ d anc → ℂ := fun σ =>
    if isStage1Cfg σ then
      ∏ e : {e // e ∈ edges}, ψ_e e (b.1 e) (edgePair e σ)
    else 0
  -- Stage 1 unitary maps `Pi.single s0_anc 1` to `χ_stage1`!
  have hStage1_action :
      (spinCircuitUnitary ((List.finRange 8).map stage1Layer)) *ᵥ Pi.single s0_anc (1 : ℂ) = χ_stage1 := by
    -- Flatten all Stage-1 gates into a nodup list `allEdges` containing every `e : {e // e ∈ edges}` once!
    let allEdges : List {e // e ∈ edges} := ((List.finRange 8).map edgeListOfColor).flatten
    have hallEdges_nodup : allEdges.Nodup := by
      rw [List.nodup_flatten]
      refine ⟨fun l hl => ?_, ?_⟩
      · obtain ⟨col, _, rfl⟩ := List.mem_map.mp hl; exact Finset.nodup_toList _
      · rw [List.pairwise_map]
        exact (List.nodup_finRange 8).imp_of_mem fun {c₁ c₂} _ _ hne => by
          intro e he1 he2
          have h1 := (Finset.mem_filter.mp (Finset.mem_toList.mp he1)).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_toList.mp he2)).2
          exact hne (h1.symm.trans h2)
    have hallEdges_mem : ∀ e : {e // e ∈ edges}, e ∈ allEdges := by
      intro e
      rw [List.mem_flatten]
      refine ⟨edgeListOfColor (kingEdgeColor e.1), List.mem_map.mpr ⟨kingEdgeColor e.1, List.mem_finRange _, rfl⟩, ?_⟩
      exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_attach _ e, rfl⟩)
    have hU1_eq : spinCircuitUnitary ((List.finRange 8).map stage1Layer) =
        allEdges.foldr (fun e acc => V_e e * acc) 1 := by
      -- `foldr` over lists of layers equals `foldr` over their flattened gate list!
      have hflat : ∀ (ls : List (List {e // e ∈ edges})),
          ls.foldr (fun l acc => (l.foldr (fun e acc' => V_e e * acc') 1) * acc) 1 =
            ls.flatten.foldr (fun e acc => V_e e * acc) 1 := by
        intro ls; induction ls with
        | nil => rfl
        | cons l ls' ih =>
          simp only [List.foldr_cons, List.flatten_cons, List.foldr_append, ← ih]
          clear ih
          induction l with
          | nil => simp
          | cons e es ih' => simp only [List.foldr_cons, Matrix.mul_assoc, ih']
      have hlayer : ∀ col : Fin 8,
          (stage1Layer col).unitary = (edgeListOfColor col).foldr (fun e acc => V_e e * acc) 1 := by
        intro col
        simp only [SpinCircuitLayer.unitary, stage1Layer, List.foldr_map]
      simp only [spinCircuitUnitary, List.foldr_map, hlayer]
      simpa only [allEdges, List.foldr_map] using hflat ((List.finRange 8).map edgeListOfColor)
    rw [hU1_eq]
    -- Prove by induction on `l : List {e // e ∈ edges}` (with `l.Nodup`):
    -- `(l.foldr (fun e acc => V_e e * acc) 1) *ᵥ Pi.single s0_anc 1` equals:
    -- `if isStage1Cfg σ ∧ (∀ e ∉ l, edgePair e σ = (0, 0)) then (l.map fun e => ψ_e e (b.1 e) (edgePair e σ)).prod else 0`!
    have hind : ∀ l : List {e // e ∈ edges}, l.Nodup →
        (l.foldr (fun e acc => V_e e * acc) 1) *ᵥ Pi.single s0_anc (1 : ℂ) =
          fun σ =>
            if isStage1Cfg σ ∧ (∀ e : {e // e ∈ edges}, e ∉ l →
                edgePair e σ = (⟨0, hn_pos _ _⟩, ⟨0, hn_pos _ _⟩)) then
              (l.map fun e => ψ_e e (b.1 e) (edgePair e σ)).prod
            else 0 := by
      intro l
      induction l with
      | nil =>
        intro _
        ext σ
        simp only [List.foldr_nil, Matrix.one_mulVec, List.map_nil, List.prod_nil,
          List.not_mem_nil, not_false_eq_true, forall_const]
        have hiff : σ = s0_anc ↔ (isStage1Cfg σ ∧
            ∀ e : {e // e ∈ edges}, edgePair e σ = (⟨0, hn_pos _ _⟩, ⟨0, hn_pos _ _⟩)) := by
          constructor
          · rintro rfl
            refine ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, fun e => ?_⟩
            simp [edgePair, s0_anc, hanc0_rep, slot0]
          · rintro ⟨⟨hphys, hrest⟩, hall⟩
            funext x
            apply Prod.ext (hphys x)
            by_cases hex : ∃ c, rep c = x.1
            · obtain ⟨c, hc⟩ := hex
              have hx : x = ⟨rep c, hrep_sub c⟩ := Subtype.ext hc.symm
              subst hx
              rw [show (s0_anc ⟨rep c, hrep_sub c⟩).2 = toAnc c (slot0 c) from hanc0_rep c]
              apply (toAnc c).symm.injective
              rw [Equiv.symm_apply_apply]
              funext ⟨e, he, hor⟩
              rcases hor with rfl | rfl
              · exact congrArg Prod.fst (hall ⟨e, he⟩)
              · exact congrArg Prod.snd (hall ⟨e, he⟩)
            · push Not at hex
              exact hrest x fun c => fun h => hex c h.symm
        by_cases h : σ = s0_anc
        · subst h; rw [Pi.single_eq_same, if_pos (hiff.mp rfl)]
        · rw [Pi.single_eq_of_ne h, if_neg (mt hiff.mpr h)]
      | cons e es ih =>
        intro hnod
        obtain ⟨he_not, hes_nod⟩ := List.nodup_cons.mp hnod
        simp only [List.foldr_cons]
        rw [← Matrix.mulVec_mulVec, ih hes_nod]
        ext σ
        simp only [Matrix.mulVec, dotProduct, V_e, Matrix.of_apply, List.map_cons, List.prod_cons]
        -- Only `τ = updEdge e σ ab` (`ab : idxE e`) satisfy `edgeAgreeRest e σ τ`!
        let zero_e : idxE e := (⟨0, hn_pos _ _⟩, ⟨0, hn_pos _ _⟩)
        let τ₀ : SpinBasisAnc Λ d anc := updEdge e σ zero_e
        -- Note `τ` must ALSO satisfy `edgePair e τ = zero_e` (since `e ∉ es`), so ONLY `τ = τ₀` survives!
        rw [Finset.sum_eq_single τ₀]
        · rw [if_pos (hupd_agree e σ zero_e)]
          have hpair_zero : edgePair e τ₀ = zero_e := hupd_pair e σ zero_e
          have hu_val : u_e e (edgePair e σ) zero_e = ψ_e e (b.1 e) (edgePair e σ) := by
            have hm0 : u_e e *ᵥ Pi.single zero_e (1 : ℂ) = ψ_e e (b.1 e) := hu_e_map e
            have hm := congrFun hm0 (edgePair e σ)
            simp only [Matrix.mulVec, dotProduct] at hm
            rw [Finset.sum_eq_single zero_e] at hm
            · simpa using hm
            · intro ab _ hne; simp [Pi.single_eq_of_ne hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          -- Check equivalence of the side conditions on `τ₀` vs `σ`!
          have hcond_iff : (isStage1Cfg τ₀ ∧ ∀ e' : {e // e ∈ edges}, e' ∉ es →
                edgePair e' τ₀ = (⟨0, hn_pos _ _⟩, ⟨0, hn_pos _ _⟩)) ↔
              (isStage1Cfg σ ∧ ∀ e' : {e // e ∈ edges}, e' ∉ e :: es →
                edgePair e' σ = (⟨0, hn_pos _ _⟩, ⟨0, hn_pos _ _⟩)) := by
            have hagr := hupd_agree e σ zero_e
            have hpair_other : ∀ e' : {e // e ∈ edges}, e' ≠ e → edgePair e' τ₀ = edgePair e' σ := by
              intro e' hne
              have hne_val : e'.1 ≠ e.1 := fun h => hne (Subtype.ext h)
              have hslot : ∀ c (hinc : e'.1 ∈ edges ∧ (e'.1.1 = c ∨ e'.1.2 = c)),
                  (toAnc c).symm (τ₀ ⟨rep c, hrep_sub c⟩).2 ⟨e'.1, hinc⟩ =
                    (toAnc c).symm (σ ⟨rep c, hrep_sub c⟩).2 ⟨e'.1, hinc⟩ := by
                intro c hinc
                by_cases h1 : c = e.1.1
                · subst h1; exact (hagr.2.2.1 ⟨e'.1, hinc⟩ hne_val).symm
                · by_cases h2 : c = e.1.2
                  · subst h2; exact (hagr.2.2.2 ⟨e'.1, hinc⟩ hne_val).symm
                  · have hr1 : rep c ≠ rep e.1.1 := fun h => h1 (hrep_inj h)
                    have hr2 : rep c ≠ rep e.1.2 := fun h => h2 (hrep_inj h)
                    rw [← hagr.2.1 ⟨rep c, hrep_sub c⟩ hr1 hr2]
              exact Prod.ext (hslot e'.1.1 ⟨e'.2, Or.inl rfl⟩) (hslot e'.1.2 ⟨e'.2, Or.inr rfl⟩)
            have hst_iff : isStage1Cfg τ₀ ↔ isStage1Cfg σ := by
              constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun x => ?_, fun x hall => ?_⟩
              · rw [hagr.1 x]; exact h1 x
              · rw [hagr.2.1 x (hall e.1.1) (hall e.1.2)]; exact h2 x hall
              · rw [← hagr.1 x]; exact h1 x
              · rw [← hagr.2.1 x (hall e.1.1) (hall e.1.2)]; exact h2 x hall
            rw [hst_iff]
            constructor
            · rintro ⟨hs, hall⟩
              refine ⟨hs, fun e' he' => ?_⟩
              have hne : e' ≠ e := fun h => he' (h ▸ List.mem_cons_self ..)
              rw [← hpair_other e' hne]
              exact hall e' (fun h => he' (List.mem_cons_of_mem e h))
            · rintro ⟨hs, hall⟩
              refine ⟨hs, fun e' he' => ?_⟩
              by_cases hne : e' = e
              · subst hne; exact hpair_zero
              · rw [hpair_other e' hne]
                exact hall e' (by simp [hne, he'])
          have hprod_eq : (es.map fun e' => ψ_e e' (b.1 e') (edgePair e' τ₀)) =
              (es.map fun e' => ψ_e e' (b.1 e') (edgePair e' σ)) := by
            apply List.map_congr_left
            intro e' he'
            have hne : e' ≠ e := fun h => he_not (h ▸ he')
            have hne_val : e'.1 ≠ e.1 := fun h => hne (Subtype.ext h)
            have hagr := hupd_agree e σ zero_e
            have hslot : ∀ c (hinc : e'.1 ∈ edges ∧ (e'.1.1 = c ∨ e'.1.2 = c)),
                (toAnc c).symm (τ₀ ⟨rep c, hrep_sub c⟩).2 ⟨e'.1, hinc⟩ =
                  (toAnc c).symm (σ ⟨rep c, hrep_sub c⟩).2 ⟨e'.1, hinc⟩ := by
              intro c hinc
              by_cases h1 : c = e.1.1
              · subst h1; exact (hagr.2.2.1 ⟨e'.1, hinc⟩ hne_val).symm
              · by_cases h2 : c = e.1.2
                · subst h2; exact (hagr.2.2.2 ⟨e'.1, hinc⟩ hne_val).symm
                · have hr1 : rep c ≠ rep e.1.1 := fun h => h1 (hrep_inj h)
                  have hr2 : rep c ≠ rep e.1.2 := fun h => h2 (hrep_inj h)
                  rw [← hagr.2.1 ⟨rep c, hrep_sub c⟩ hr1 hr2]
            have hp : edgePair e' τ₀ = edgePair e' σ :=
              Prod.ext (hslot e'.1.1 ⟨e'.2, Or.inl rfl⟩) (hslot e'.1.2 ⟨e'.2, Or.inr rfl⟩)
            rw [hp]
          rw [hpair_zero, hu_val]
          by_cases hc : isStage1Cfg σ ∧ ∀ e' : {e // e ∈ edges}, e' ∉ e :: es →
              edgePair e' σ = (⟨0, hn_pos _ _⟩, ⟨0, hn_pos _ _⟩)
          · rw [if_pos (hcond_iff.mpr hc), if_pos hc, hprod_eq]
          · rw [if_neg (mt hcond_iff.mp hc), if_neg hc, mul_zero]
        · intro τ _ hne
          by_cases hagr : edgeAgreeRest e σ τ
          · have hpair_ne : edgePair e τ ≠ zero_e := by
              intro hp; apply hne
              rw [(hupd_eq_iff e σ τ).mp hagr, hp]
            have hnot : ¬ (isStage1Cfg τ ∧ ∀ e' : {e // e ∈ edges}, e' ∉ es →
                edgePair e' τ = (⟨0, hn_pos _ _⟩, ⟨0, hn_pos _ _⟩)) := fun h =>
              hpair_ne (h.2 e he_not)
            rw [if_neg hnot, mul_zero]
          · rw [if_neg hagr, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hind allEdges hallEdges_nodup]
    ext σ
    have hno : ∀ e : {e // e ∈ edges}, e ∉ allEdges →
        edgePair e σ = (⟨0, hn_pos _ _⟩, ⟨0, hn_pos _ _⟩) := fun e he => False.elim (he (hallEdges_mem e))
    by_cases h : isStage1Cfg σ
    · dsimp only [χ_stage1]
      rw [if_pos ⟨h, hno⟩, if_pos h]
      have hperm : allEdges.Perm (Finset.univ : Finset {e // e ∈ edges}).toList :=
        (List.perm_ext_iff_of_nodup hallEdges_nodup (Finset.nodup_toList _)).mpr
          fun e => ⟨fun _ => Finset.mem_toList.mpr (Finset.mem_univ e), fun _ => hallEdges_mem e⟩
      rw [(hperm.map _).prod_eq, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    · dsimp only [χ_stage1]
      rw [if_neg (fun hc => h hc.1), if_neg h]
  -- Stage 2 unitary (`stage2Layer.unitary = ∏_c W_c`) maps `χ_stage1` to `(U_globᴴ *ᵥ Ψ_blk b) ⊗ |anc0⟩`!
  have hStage2_action :
      stage2Layer.unitary *ᵥ χ_stage1 =
        fun s : SpinBasisAnc Λ d anc =>
          if (fun x => (s x).2) = anc0 then (U_globᴴ *ᵥ Ψ_blk b) (fun x => (s x).1) else 0 := by
    -- Express `χ_stage1` as a sum over all slot assignments `v : (c : Fin q × Fin q) → SlotType c`!
    let mkCfg : ((c : Fin q × Fin q) → SlotType c) → SpinBasisAnc Λ d anc := fun v x =>
      if h : ∃ c : Fin q × Fin q, rep c = x.1 then
        (⟨0, hd⟩, cast (congrArg Fin (congrArg anc (Subtype.ext (Classical.choose_spec h))))
          (toAnc (Classical.choose h) (v (Classical.choose h))))
      else (⟨0, hd⟩, anc0 x)
    have hmkCfg_inj : Function.Injective mkCfg := by
      intro v₁ v₂ heq
      funext c
      have h1 := congrFun heq ⟨rep c, hrep_sub c⟩
      have hex : ∃ c' : Fin q × Fin q, rep c' = rep c := ⟨c, rfl⟩
      have hch : Classical.choose hex = c := hrep_inj (Classical.choose_spec hex)
      simp only [mkCfg, dif_pos hex, Prod.mk.injEq, true_and] at h1
      rw [hcast_rep_val (Classical.choose hex) c hch _ v₁,
          hcast_rep_val (Classical.choose hex) c hch _ v₂] at h1
      exact (toAnc c).injective h1
    have hmkCfg_pair : ∀ (v : (c : Fin q × Fin q) → SlotType c) (e : {e // e ∈ edges}),
        edgePair e (mkCfg v) = (v e.1.1 ⟨e.1, e.2, Or.inl rfl⟩, v e.1.2 ⟨e.1, e.2, Or.inr rfl⟩) := by
      intro v e
      have hslot : ∀ c, (toAnc c).symm (mkCfg v ⟨rep c, hrep_sub c⟩).2 = v c := by
        intro c
        have hex : ∃ c' : Fin q × Fin q, rep c' = rep c := ⟨c, rfl⟩
        have hch : Classical.choose hex = c := hrep_inj (Classical.choose_spec hex)
        simp only [mkCfg, dif_pos hex]
        rw [hcast_rep_val (Classical.choose hex) c hch _ v, Equiv.symm_apply_apply]
      simp [edgePair, hslot]
    have hχ_expand : χ_stage1 =
        ∑ v : (c : Fin q × Fin q) → SlotType c,
          (∏ e : {e // e ∈ edges}, ψ_e e (b.1 e) (v e.1.1 ⟨e.1, e.2, Or.inl rfl⟩, v e.1.2 ⟨e.1, e.2, Or.inr rfl⟩)) •
            Pi.single (mkCfg v) (1 : ℂ) := by
      ext σ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, χ_stage1]
      by_cases hst : isStage1Cfg σ
      · rw [if_pos hst]
        let vσ : (c : Fin q × Fin q) → SlotType c := fun c =>
          (toAnc c).symm (σ ⟨rep c, hrep_sub c⟩).2
        have hσ_eq : σ = mkCfg vσ := by
          funext x
          by_cases hex : ∃ c, rep c = x.1
          · obtain ⟨c, hc⟩ := hex
            have hx : x = ⟨rep c, hrep_sub c⟩ := Subtype.ext hc.symm
            subst hx
            have hex' : ∃ c', rep c' = rep c := ⟨c, rfl⟩
            have hch : Classical.choose hex' = c := hrep_inj (Classical.choose_spec hex')
            simp only [mkCfg, dif_pos hex']
            rw [hcast_rep_val (Classical.choose hex') c hch _ vσ]
            exact Prod.ext (hst.1 _) (by simp [vσ])
          · push Not at hex
            have hex' : ¬ ∃ c, rep c = x.1 := fun ⟨c, hc⟩ => hex c hc
            simp only [mkCfg, dif_neg hex']
            exact Prod.ext (hst.1 x) (hst.2 x fun c hc => hex c hc.symm)
        rw [Finset.sum_eq_single vσ]
        · rw [hσ_eq, Pi.single_eq_same, mul_one]
          simp_rw [hmkCfg_pair]
        · intro v _ hne
          have hne_cfg : σ ≠ mkCfg v := fun h => hne (hmkCfg_inj (hσ_eq.symm.trans h)).symm
          rw [Pi.single_eq_of_ne hne_cfg, mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [if_neg hst]
        symm
        apply Finset.sum_eq_zero; intro v _
        have hne : σ ≠ mkCfg v := by
          intro h; apply hst; subst h
          refine ⟨fun x => by simp only [mkCfg]; split_ifs <;> rfl,
            fun x hall => by
              have hno : ¬ ∃ c, rep c = x.1 := fun ⟨c, hc⟩ => hall c hc.symm
              dsimp only [mkCfg]
              rw [dif_neg hno]⟩
        rw [Pi.single_eq_of_ne hne, mul_zero]
    -- Compute `stage2Layer.unitary *ᵥ Pi.single (mkCfg v) 1` cell-by-cell!
    have hW_on_cfg : ∀ v : (c : Fin q × Fin q) → SlotType c,
        stage2Layer.unitary *ᵥ Pi.single (mkCfg v) (1 : ℂ) =
          fun s : SpinBasisAnc Λ d anc =>
            if (fun x => (s x).2) = anc0 then
              ∏ c : Fin q × Fin q,
                ∑ g : Fin (m_slot c), φ_c c (b.2 c) g *
                  (U_c c)ᴴ (fun x => (s ⟨x.1, hCellSub c x.2⟩).1) (emb_c c (v c, g))
            else 0 := by
      intro v
      -- Induct over a nodup list `l : List (Fin q × Fin q)` of cells!
      have hW_list : ∀ l : List (Fin q × Fin q), l.Nodup →
          (l.foldr (fun c acc => W_c c * acc) 1) *ᵥ Pi.single (mkCfg v) (1 : ℂ) =
            fun s : SpinBasisAnc Λ d anc =>
              if (∀ x : Λ, (∀ c ∈ l, (x : Site) ∉ cell c) → s x = mkCfg v x) ∧
                 (∀ c ∈ l, ∀ x : cell c, (s ⟨x.1, hCellSub c x.2⟩).2 = anc0 ⟨x.1, hCellSub c x.2⟩) then
                (l.map fun c => ∑ g : Fin (m_slot c), φ_c c (b.2 c) g *
                  (U_c c)ᴴ (fun x => (s ⟨x.1, hCellSub c x.2⟩).1) (emb_c c (v c, g))).prod
              else 0 := by
        intro l
        induction l with
        | nil =>
          intro _
          ext s
          simp only [List.foldr_nil, Matrix.one_mulVec, List.map_nil, List.prod_nil,
            List.not_mem_nil, IsEmpty.forall_iff, implies_true, forall_const, and_true]
          by_cases hs : s = mkCfg v
          · subst hs; rw [Pi.single_eq_same, if_pos (fun _ => rfl)]
          · rw [Pi.single_eq_of_ne hs, if_neg (fun h => hs (funext h))]
        | cons c cs ih =>
          intro hnod
          obtain ⟨hc_not, hcs_nod⟩ := List.nodup_cons.mp hnod
          simp only [List.foldr_cons]
          rw [← Matrix.mulVec_mulVec, ih hcs_nod]
          ext s
          simp only [Matrix.mulVec, dotProduct, W_c, embedAnc, Matrix.of_apply, List.map_cons, List.prod_cons]
          -- Only `t` agreeing with `s` outside `cell c` and agreeing with `mkCfg v` on `cell c` contributes!
          let t₀ : SpinBasisAnc Λ d anc := fun x =>
            if (x : Site) ∈ cell c then mkCfg v x else s x
          rw [Finset.sum_eq_single t₀]
          · have hOut_st : ∀ x : Λ, (x : Site) ∉ cell c → s x = t₀ x := fun x hx => by simp [t₀, hx]
            rw [if_pos hOut_st]
            -- Evaluate `W_loc c (restrict s) (restrict t₀) = v_cell c (v c) (restrict s)`!
            have ht₀_eq : (fun x : cell c => t₀ ⟨x.1, hCellSub c x.2⟩) =
                (fun x : cell c =>
                  if h : x.1 = rep c then
                    (⟨0, hd⟩, cast (congrArg Fin (congrArg anc (Subtype.ext h.symm)))
                      (toAnc c (v c)))
                  else (⟨0, hd⟩, anc0 ⟨x.1, hCellSub c x.2⟩)) := by
              funext x
              simp only [t₀, x.2, ↓reduceIte, mkCfg]
              by_cases hrx : x.1 = rep c
              · have hex : ∃ c', rep c' = x.1 := ⟨c, hrx.symm⟩
                have hch : Classical.choose hex = c := hrep_inj ((Classical.choose_spec hex).trans hrx)
                rw [dif_pos hex, dif_pos hrx]
                have hcast_x : ∀ (c₁ c₂ : Fin q × Fin q) (hc : c₁ = c₂)
                    (p1 : Fin (anc ⟨rep c₁, hrep_sub c₁⟩) = Fin (anc ⟨x.1, hCellSub c x.2⟩))
                    (p2 : Fin (anc ⟨rep c₂, hrep_sub c₂⟩) = Fin (anc ⟨x.1, hCellSub c x.2⟩)),
                    cast p1 (toAnc c₁ (v c₁)) = cast p2 (toAnc c₂ (v c₂)) := by
                  rintro c₁ _ rfl p1 p2; rfl
                exact congrArg (Prod.mk (⟨0, hd⟩ : Fin d)) (hcast_x _ _ hch _ _)
              · have hno : ¬ ∃ c', rep c' = x.1 := fun ⟨c', hc'⟩ =>
                  if hcc' : c' = c then hrx (hcc' ▸ hc').symm
                  else (Finset.disjoint_left.mp (hCellDisj c' c hcc')) (hrep_mem c') (hc'.symm ▸ x.2)
                rw [dif_neg hno, dif_neg hrx]
            have hW_val : W_loc c (fun x => s ⟨x.1, hCellSub c x.2⟩) (fun x => t₀ ⟨x.1, hCellSub c x.2⟩) =
                v_cell c (v c) (fun x => s ⟨x.1, hCellSub c x.2⟩) := by
              have hm := congrFun (hW_loc_map c (v c)) (fun x => s ⟨x.1, hCellSub c x.2⟩)
              simp only [Matrix.mulVec, dotProduct, u_cell] at hm
              rw [Finset.sum_eq_single (fun x : cell c => t₀ ⟨x.1, hCellSub c x.2⟩)] at hm
              · rw [← ht₀_eq] at hm; simpa using hm
              · intro z _ hne; rw [← ht₀_eq]; simp [Pi.single_eq_of_ne hne]
              · intro h; exact False.elim (h (Finset.mem_univ _))
            rw [hW_val]
            simp only [v_cell]
            -- Combine the conditions on `c` and `cs`!
            have hcs_eq : ∀ c' ∈ cs, (fun x : cell c' => t₀ ⟨x.1, hCellSub c' x.2⟩) =
                (fun x : cell c' => s ⟨x.1, hCellSub c' x.2⟩) := by
              intro c' hc'
              funext x
              have hxnc : x.1 ∉ cell c := Finset.disjoint_right.mp
                (hCellDisj c c' fun h => hc_not (h ▸ hc')) x.2
              simp [t₀, hxnc]
            have hcond_iff :
                ((fun x : cell c => (s ⟨x.1, hCellSub c x.2⟩).2) = (fun x : cell c => anc0 ⟨x.1, hCellSub c x.2⟩) ∧
                 ((∀ x : Λ, (∀ c' ∈ cs, (x : Site) ∉ cell c') → t₀ x = mkCfg v x) ∧
                  (∀ c' ∈ cs, ∀ x : cell c', (t₀ ⟨x.1, hCellSub c' x.2⟩).2 = anc0 ⟨x.1, hCellSub c' x.2⟩))) ↔
                ((∀ x : Λ, (∀ c' ∈ c :: cs, (x : Site) ∉ cell c') → s x = mkCfg v x) ∧
                 (∀ c' ∈ c :: cs, ∀ x : cell c', (s ⟨x.1, hCellSub c' x.2⟩).2 = anc0 ⟨x.1, hCellSub c' x.2⟩)) := by
              constructor
              · rintro ⟨hc_anc, h1, h2⟩
                refine ⟨fun x hall => ?_, fun c' hc' x => ?_⟩
                · have hxnc : (x : Site) ∉ cell c := hall c (List.mem_cons_self ..)
                  simpa [t₀, hxnc] using h1 x (fun c' hc' => hall c' (List.mem_cons_of_mem c hc'))
                · rcases List.mem_cons.mp hc' with rfl | hc''
                  · exact congrFun hc_anc x
                  · have hxnc : x.1 ∉ cell c := Finset.disjoint_right.mp
                      (hCellDisj c c' fun h => hc_not (h ▸ hc'')) x.2
                    simpa [t₀, hxnc] using h2 c' hc'' x
              · rintro ⟨h1, h2⟩
                refine ⟨funext fun x => h2 c (List.mem_cons_self ..) x, fun x hall => ?_, fun c' hc' x => ?_⟩
                · by_cases hxc : (x : Site) ∈ cell c
                  · simp [t₀, hxc]
                  · simp only [t₀, hxc, ↓reduceIte]
                    exact h1 x fun c' hc' => by
                      rcases List.mem_cons.mp hc' with rfl | hc''
                      · exact hxc
                      · exact hall c' hc''
                · have hxnc : x.1 ∉ cell c := Finset.disjoint_right.mp
                    (hCellDisj c c' fun h => hc_not (h ▸ hc')) x.2
                  simpa [t₀, hxnc] using h2 c' (List.mem_cons_of_mem c hc') x
            by_cases hc_all : (∀ x : Λ, (∀ c' ∈ c :: cs, (x : Site) ∉ cell c') → s x = mkCfg v x) ∧
                (∀ c' ∈ c :: cs, ∀ x : cell c', (s ⟨x.1, hCellSub c' x.2⟩).2 = anc0 ⟨x.1, hCellSub c' x.2⟩)
            · obtain ⟨ha, hb⟩ := hcond_iff.mpr hc_all
              rw [if_pos ha, if_pos hb, if_pos hc_all]
              congr 1
              apply congrArg List.prod
              apply List.map_congr_left
              intro c' hc'
              have hx := hcs_eq c' hc'
              apply Finset.sum_congr rfl; intro g _
              congr 2; funext x; exact congrArg Prod.fst (congrFun hx x)
            · rw [if_neg hc_all]
              by_cases ha : (fun x : cell c => (s ⟨x.1, hCellSub c x.2⟩).2) =
                  (fun x : cell c => anc0 ⟨x.1, hCellSub c x.2⟩)
              · rw [if_pos ha]
                have hnb : ¬ ((∀ x : Λ, (∀ c' ∈ cs, (x : Site) ∉ cell c') → t₀ x = mkCfg v x) ∧
                    (∀ c' ∈ cs, ∀ x : cell c', (t₀ ⟨x.1, hCellSub c' x.2⟩).2 = anc0 ⟨x.1, hCellSub c' x.2⟩)) :=
                  fun hb => hc_all (hcond_iff.mp ⟨ha, hb⟩)
                rw [if_neg hnb, mul_zero]
              · rw [if_neg ha, zero_mul]
          · intro t _ hne
            by_cases hOut : ∀ x : Λ, (x : Site) ∉ cell c → s x = t x
            · have hex : ∃ x : Λ, (x : Site) ∈ cell c ∧ t x ≠ mkCfg v x := by
                by_contra hall; push Not at hall
                apply hne; funext x
                by_cases hxc : (x : Site) ∈ cell c
                · simp [t₀, hxc, hall x hxc]
                · simp [t₀, hxc, (hOut x hxc).symm]
              obtain ⟨x, hxc, htx⟩ := hex
              have hno : ∀ c' ∈ cs, (x : Site) ∉ cell c' := fun c' hc' =>
                Finset.disjoint_left.mp (hCellDisj c c' fun h => hc_not (h ▸ hc')) hxc
              have hnot : ¬ ((∀ y : Λ, (∀ c' ∈ cs, (y : Site) ∉ cell c') → t y = mkCfg v y) ∧
                  (∀ c' ∈ cs, ∀ y : cell c', (t ⟨y.1, hCellSub c' y.2⟩).2 = anc0 ⟨y.1, hCellSub c' y.2⟩)) :=
                fun h => htx (h.1 x hno)
              rw [if_neg hnot, mul_zero]
            · rw [if_neg hOut, zero_mul]
          · intro h; exact False.elim (h (Finset.mem_univ _))
      have hU2_eq : stage2Layer.unitary =
          (Finset.univ : Finset (Fin q × Fin q)).toList.foldr (fun c acc => W_c c * acc) 1 := by
        simp only [SpinCircuitLayer.unitary, stage2Layer, List.foldr_map]
      rw [hU2_eq, hW_list _ (Finset.nodup_toList _)]
      ext s
      have hall_cover : ∀ x : Λ, ∃ c, (x : Site) ∈ cell c := fun x => by
        have hx : (x : Site) ∈ Finset.univ.biUnion cell := hCellCover.symm ▸ x.2
        obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.mp hx
        exact ⟨c, hxc⟩
      have hcond_iff :
          ((∀ x : Λ, (∀ c ∈ (Finset.univ : Finset (Fin q × Fin q)).toList, (x : Site) ∉ cell c) → s x = mkCfg v x) ∧
           (∀ c ∈ (Finset.univ : Finset (Fin q × Fin q)).toList, ∀ x : cell c,
             (s ⟨x.1, hCellSub c x.2⟩).2 = anc0 ⟨x.1, hCellSub c x.2⟩)) ↔
          (fun x => (s x).2) = anc0 := by
        constructor
        · rintro ⟨_, h2⟩
          funext x
          obtain ⟨c, hxc⟩ := hall_cover x
          exact h2 c (Finset.mem_toList.mpr (Finset.mem_univ c)) ⟨x.1, hxc⟩
        · intro h
          refine ⟨fun x hno => ?_, fun c _ x => congrFun h ⟨x.1, hCellSub c x.2⟩⟩
          obtain ⟨c, hxc⟩ := hall_cover x
          exact False.elim (hno c (Finset.mem_toList.mpr (Finset.mem_univ c)) hxc)
      by_cases hanc_eq : (fun x => (s x).2) = anc0
      · rw [if_pos (hcond_iff.mpr hanc_eq), if_pos hanc_eq, ← Multiset.prod_coe,
          ← Multiset.map_coe, Finset.coe_toList]; rfl
      · rw [if_neg (mt hcond_iff.mp hanc_eq), if_neg hanc_eq]
    -- Now combine `hχ_expand` and `hW_on_cfg` and compare with `U_globᴴ *ᵥ Ψ_blk b`!
    rw [hχ_expand, Matrix.mulVec_sum]
    ext s
    simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hW_on_cfg]
    by_cases hanc_eq : (fun x => (s x).2) = anc0
    · rw [if_pos hanc_eq]
      simp_rw [if_pos hanc_eq]
      -- Compute `(U_globᴴ *ᵥ Ψ_blk b) σ` explicitly by cell factorization of `U_globᴴ`!
      set σ : SpinBasis Λ d := fun x => (s x).1
      have hUglob_apply : ∀ (α β : SpinBasis Λ d),
          U_globᴴ α β = ∏ c : Fin q × Fin q,
            (U_c c)ᴴ (restrictSpin (hCellSub c) α) (restrictSpin (hCellSub c) β) := by
        intro α β
        have hUglob_conj : U_globᴴ =
            (Finset.univ : Finset (Fin q × Fin q)).toList.foldr
              (fun c acc => embedSpinOp (hCellSub c) (U_c c)ᴴ * acc) 1 := by
          have hgen : ∀ l : List (Fin q × Fin q), l.Nodup →
              (l.foldr (fun c acc => embedSpinOp (hCellSub c) (U_c c) * acc) 1)ᴴ =
                l.foldr (fun c acc => embedSpinOp (hCellSub c) (U_c c)ᴴ * acc) 1 := by
            intro l; induction l with
            | nil => intro _; exact Matrix.conjTranspose_one
            | cons c cs ih =>
              intro hnod
              obtain ⟨hc_not, hcs_nod⟩ := List.nodup_cons.mp hnod
              simp only [List.foldr_cons, Matrix.conjTranspose_mul, ih hcs_nod, embedSpinOp_conjTranspose]
              exact (foldr_mul_comm_left_b1 (fun c' => embedSpinOp (hCellSub c') (U_c c')ᴴ) cs _
                (fun c' hc' => spinSupportedOn_comm_b1 (embedSpinOp_supported _ _) (embedSpinOp_supported _ _)
                  (hCellDisj c c' fun h => hc_not (h ▸ hc')))).symm
          exact hgen _ (Finset.nodup_toList _)
        rw [hUglob_conj]
        -- Use `prodSpinContacts_apply_of_partition` (reindexing `Fin q × Fin q` via `Fintype.equivFin`)!
        let eC : (Fin q × Fin q) ≃ Fin (Fintype.card (Fin q × Fin q)) := Fintype.equivFin _
        have hperm : (Finset.univ : Finset (Fin q × Fin q)).toList.Perm
            ((List.finRange (Fintype.card (Fin q × Fin q))).map eC.symm) :=
          (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
            ((List.nodup_finRange _).map eC.symm.injective)).mpr fun c => by
              simp only [Finset.mem_toList, Finset.mem_univ, List.mem_map, List.mem_finRange,
                true_and, true_iff]
              exact ⟨eC c, eC.symm_apply_apply c⟩
        rw [foldr_mul_perm_b1 (fun c => embedSpinOp (hCellSub c) (U_c c)ᴴ) hperm
          (fun c₁ _ c₂ _ => by
            by_cases h12 : c₁ = c₂
            · subst h12; rfl
            · exact spinSupportedOn_comm_b1 (embedSpinOp_supported _ _) (embedSpinOp_supported _ _)
                (hCellDisj c₁ c₂ h12))]
        rw [List.foldr_map]
        have hpart := prodSpinContacts_apply_of_partition
          (K := Λ) (Ki := fun i => cell (eC.symm i))
          (fun i => hCellSub (eC.symm i))
          (by rw [← hCellCover]; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
              exact ⟨fun ⟨c, hc⟩ => ⟨eC c, by simpa using hc⟩, fun ⟨i, hi⟩ => ⟨eC.symm i, hi⟩⟩)
          (fun i j hij => hCellDisj _ _ fun h => hij (eC.symm.injective h))
          (fun i => (U_c (eC.symm i))ᴴ) α β
        rw [prodSpinContacts] at hpart
        rw [hpart, ← Equiv.prod_comp eC]
        apply Finset.prod_congr rfl; intro c _
        have haux_c : ∀ (c₁ c₂ : Fin q × Fin q) (hc : c₁ = c₂),
            (U_c c₁)ᴴ (restrictSpin (hCellSub c₁) α) (restrictSpin (hCellSub c₁) β) =
              (U_c c₂)ᴴ (restrictSpin (hCellSub c₂) α) (restrictSpin (hCellSub c₂) β) := by
          rintro c₁ _ rfl; rfl
        exact haux_c (eC.symm (eC c)) c (eC.symm_apply_apply c)
      -- Evaluate `(U_globᴴ *ᵥ Ψ_blk b) σ` by summing over `v, g`!
      simp only [Matrix.mulVec, dotProduct]
      -- Every `τ` with `Ψ_blk b τ ≠ 0` is uniquely `mkPhys v g` for `v : ∀ c, SlotType c`, `g : ∀ c, Fin (m_slot c)`!
      let mkPhys : ((c : Fin q × Fin q) → SlotType c) → ((c : Fin q × Fin q) → Fin (m_slot c)) → SpinBasis Λ d :=
        fun v g x =>
          have hex : ∃ c, (x : Site) ∈ cell c := by
            have hx : (x : Site) ∈ Finset.univ.biUnion cell := hCellCover.symm ▸ x.2
            obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.mp hx; exact ⟨c, hxc⟩
          emb_c (Classical.choose hex) (v (Classical.choose hex), g (Classical.choose hex))
            ⟨x.1, Classical.choose_spec hex⟩
      have hmkPhys_res : ∀ v g c, restrictSpin (hCellSub c) (mkPhys v g) = emb_c c (v c, g c) := by
        intro v g c
        funext ⟨x, hxc⟩
        simp only [restrictSpin, mkPhys]
        have hex : ∃ c', x ∈ cell c' := ⟨c, hxc⟩
        have hch : Classical.choose hex = c := by
          by_contra hne
          exact (Finset.disjoint_left.mp (hCellDisj _ _ hne)) (Classical.choose_spec hex) hxc
        generalize_proofs hp1
        revert hp1; rw [hch]; intro hp1; rfl
      have hmkPhys_inj : Function.Injective (fun vg : (((c : Fin q × Fin q) → SlotType c) ×
          ((c : Fin q × Fin q) → Fin (m_slot c))) => mkPhys vg.1 vg.2) := by
        intro ⟨v₁, g₁⟩ ⟨v₂, g₂⟩ heq
        dsimp only at heq
        have hcell : ∀ c, (v₁ c, g₁ c) = (v₂ c, g₂ c) := fun c => by
          apply hemb_inj c
          rw [← hmkPhys_res v₁ g₁ c, ← hmkPhys_res v₂ g₂ c, heq]
        exact Prod.ext (funext fun c => congrArg Prod.fst (hcell c))
          (funext fun c => congrArg Prod.snd (hcell c))
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun vg :
          (((c : Fin q × Fin q) → SlotType c) × ((c : Fin q × Fin q) → Fin (m_slot c))) => mkPhys vg.1 vg.2))]
      · rw [Finset.sum_image (fun x _ y _ h => hmkPhys_inj h), Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro v _
        have hΨ_mk : ∀ g : (c : Fin q × Fin q) → Fin (m_slot c),
            Ψ_blk b (mkPhys v g) =
              (∏ e : {e // e ∈ edges}, ψ_e e (b.1 e) (v e.1.1 ⟨e.1, e.2, Or.inl rfl⟩, v e.1.2 ⟨e.1, e.2, Or.inr rfl⟩)) *
              (∏ c : Fin q × Fin q, φ_c c (b.2 c) (g c)) := by
          intro g
          have hex : ∀ c, ∃ p, emb_c c p = restrictSpin (hCellSub c) (mkPhys v g) :=
            fun c => ⟨(v c, g c), (hmkPhys_res v g c).symm⟩
          simp only [Ψ_blk, dif_pos hex]
          have hch : ∀ c, Classical.choose (hex c) = (v c, g c) := fun c =>
            hemb_inj c ((Classical.choose_spec (hex c)).trans (hmkPhys_res v g c))
          simp_rw [hch]
        simp_rw [hUglob_apply, hmkPhys_res, hΨ_mk]
        calc ∑ g : (c : Fin q × Fin q) → Fin (m_slot c),
              (∏ c : Fin q × Fin q, (U_c c)ᴴ (restrictSpin (hCellSub c) σ) (emb_c c (v c, g c))) *
                ((∏ e : {e // e ∈ edges}, ψ_e e (b.1 e) (v e.1.1 ⟨e.1, e.2, Or.inl rfl⟩, v e.1.2 ⟨e.1, e.2, Or.inr rfl⟩)) *
                 (∏ c : Fin q × Fin q, φ_c c (b.2 c) (g c)))
            = (∏ e : {e // e ∈ edges}, ψ_e e (b.1 e) (v e.1.1 ⟨e.1, e.2, Or.inl rfl⟩, v e.1.2 ⟨e.1, e.2, Or.inr rfl⟩)) *
              ∑ g : (c : Fin q × Fin q) → Fin (m_slot c),
                ∏ c : Fin q × Fin q, φ_c c (b.2 c) (g c) * (U_c c)ᴴ (restrictSpin (hCellSub c) σ) (emb_c c (v c, g c)) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro g _
              rw [mul_left_comm]
              congr 1
              rw [← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl; intro c _; ring
          _ = (∏ e : {e // e ∈ edges}, ψ_e e (b.1 e) (v e.1.1 ⟨e.1, e.2, Or.inl rfl⟩, v e.1.2 ⟨e.1, e.2, Or.inr rfl⟩)) *
              ∏ c : Fin q × Fin q, ∑ g : Fin (m_slot c),
                φ_c c (b.2 c) g * (U_c c)ᴴ (fun x => (s ⟨x.1, hCellSub c x.2⟩).1) (emb_c c (v c, g)) := by
              congr 1
              exact (Fintype.prod_sum fun c g =>
                φ_c c (b.2 c) g * (U_c c)ᴴ (restrictSpin (hCellSub c) σ) (emb_c c (v c, g))).symm
      · intro τ _ hnot
        have hno : ¬ ∀ c, ∃ p, emb_c c p = restrictSpin (hCellSub c) τ := by
          intro hall; apply hnot
          refine Finset.mem_image.mpr ⟨(fun c => (Classical.choose (hall c)).1,
            fun c => (Classical.choose (hall c)).2), Finset.mem_univ _, ?_⟩
          funext x
          have hex : ∃ c, (x : Site) ∈ cell c := by
            have hx : (x : Site) ∈ Finset.univ.biUnion cell := hCellCover.symm ▸ x.2
            obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.mp hx; exact ⟨c, hxc⟩
          obtain ⟨c, hxc⟩ := hex
          have h1 := congrFun (hmkPhys_res (fun c => (Classical.choose (hall c)).1)
            (fun c => (Classical.choose (hall c)).2) c) ⟨x.1, hxc⟩
          have h2 := congrFun (Classical.choose_spec (hall c)) ⟨x.1, hxc⟩
          simpa [restrictSpin] using h1.trans h2
        dsimp only [Ψ_blk]
        rw [dif_neg hno, mul_zero]
    · rw [if_neg hanc_eq]
      apply Finset.sum_eq_zero; intro v _; simp [hanc_eq]
  -- Finish `IsSpinThermallyTrivial` with `m = 1`, `p = 1`, `layers`!
  refine ⟨1, fun _ => 1, fun _ => anc, fun _ => loc, fun _ => layers,
    fun _ => zero_le_one, by simp, fun _ x => hanc_pos x,
    fun _ x => basisState_isDensityMat _, fun _ => hrange, ?_⟩
  have hU_tot : spinCircuitUnitary layers *ᵥ Pi.single s0_anc (1 : ℂ) =
      fun s : SpinBasisAnc Λ d anc =>
        if (fun x => (s x).2) = anc0 then (U_globᴴ *ᵥ Ψ_blk b) (fun x => (s x).1) else 0 := by
    simp only [layers, spinCircuitUnitary, List.foldr_cons]
    rw [← Matrix.mulVec_mulVec]
    change stage2Layer.unitary *ᵥ (spinCircuitUnitary ((List.finRange 8).map stage1Layer) *ᵥ Pi.single s0_anc 1) = _
    rw [hStage1_action, hStage2_action]
  have hout : partialTraceSpinAnc
      (spinCircuitUnitary layers * prodSpinAncState loc * (spinCircuitUnitary layers)ᴴ) = ρ_pure b := by
    rw [prodSpinAncState_basis s0_anc, rankOneProj_conj, hU_tot]
    exact partialTraceSpinAnc_disentangled_pure (U_globᴴ *ᵥ Ψ_blk b) anc0
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Complex.ofReal_one,
    one_smul, hout, sub_self, traceNorm_zero_b1, le_refl]

end PerturbedThermalTriviality
