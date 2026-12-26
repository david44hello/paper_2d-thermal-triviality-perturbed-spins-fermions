-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.MatrixBasics
public import PerturbedThermalTriviality.Proofs.CornerGeometry
public import PerturbedThermalTriviality.Proofs.MajoranaCAR
public import PerturbedThermalTriviality.Proofs.B2_CombesThomas
public import PerturbedThermalTriviality.Proofs.B2_Dilation
public import PerturbedThermalTriviality.Proofs.B2_Peeling
public import PerturbedThermalTriviality.Proofs.B2_PolymerBKAR
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 6.5 (Theorem B2 / Theorem 6.1): Perturbed 2D Quadratic Majorana Fermions

Proves both parts of Theorem B2 (Theorem 6.1):
1. `theorem_B2_part_1_proof`: Two-sided Loewner contact factorization
   `(1 - C₀ e^{-c g}) ∏_i σ_i ≤ₗ ρ_K ≤ₗ (1 + C₀ e^{-c g}) ∏_i σ_i`
   with strictly positive parity-even contact factors `σ_i > 0` on `C.K i`, by combining:
   - Lemma 6.3 (`lemma_6_3_spin_lift_loewner`),
   - Lemmas 6.4–6.5 (`lemma_6_4_and_6_5_polymer_bkar`),
   - Proposition 6.6 (`prop_6_6_peeling_engine`, `prop_6_6_part2_hadamard_half_conj`,
     `prop_6_6_part4_peeling_similarity`), and
   - `[GoI, Lemma 2.6]` (`goI_lemma_2_6_corner_count_proof`).
2. `theorem_B2_part_2_proof`: All-temperature 2D fermionic `(C_poly (log(n/ε))^deg, ε)`-thermal
   triviality by casting `QuadraticMajoranaHam` as a `LocalEvenFermHam` of range `2 r`,
   identifying notched core restrictions with zero-padded `QuadraticMajoranaHam`s, and feeding
   Part (1) into Theorem C.1.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-! ## Section 1: Matrix, Loewner, and Exponential Helpers -/

private lemma opNorm_le_of_euclidean_b2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : EuclideanSpace ℂ ι, ‖(Matrix.toEuclideanLin A) x‖ ≤ c * ‖x‖) :
    opNorm A ≤ c := by
  change ‖A‖ ≤ c
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc h

private lemma opNorm_zero_le_one_b2 {ι : Type*} [Fintype ι] [DecidableEq ι] :
    opNorm (0 : Matrix ι ι ℂ) ≤ 1 := by
  simp [opNorm]

private lemma opNorm_one_le_b2 {ι : Type*} [Fintype ι] [DecidableEq ι] :
    opNorm (1 : Matrix ι ι ℂ) ≤ 1 := by
  apply opNorm_le_of_euclidean_b2 (1 : Matrix ι ι ℂ) zero_le_one
  intro x
  have hx : (Matrix.toEuclideanLin (1 : Matrix ι ι ℂ)) x = x := by
    ext i
    change ((1 : Matrix ι ι ℂ) *ᵥ (WithLp.equiv 2 (ι → ℂ) x)) i = x i
    simp
  rw [hx, one_mul]

private lemma opNorm_unitary_le_one_b2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitaryMat U) :
    opNorm U ≤ 1 := by
  apply opNorm_le_of_euclidean_b2 U zero_le_one
  intro x
  rw [one_mul]
  let v : ι → ℂ := WithLp.equiv 2 (ι → ℂ) x
  have hsq : ‖(Matrix.toEuclideanLin U) x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hL : ‖(Matrix.toEuclideanLin U) x‖ ^ 2 = ∑ i : ι, ‖(U *ᵥ v) i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    have hx : ‖x‖ ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    have hcomplex : ((∑ i : ι, ‖(U *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) = ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = ∑ i : ι, ((‖(U *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def]
        apply Finset.sum_congr rfl; intro i _; rw [Complex.conj_mul']; push_cast; rfl
      have h2 : star v ⬝ᵥ v = ∑ i : ι, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def]
        apply Finset.sum_congr rfl; intro i _; rw [Complex.conj_mul']; push_cast; rfl
      have h3 : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
        have h' : star v ⬝ᵥ ((Uᴴ * U) *ᵥ v) = star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
        rw [← h', hU, Matrix.one_mulVec]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2, h3]
    rw [hL, hx]; exact Complex.ofReal_injective hcomplex
  nlinarith [norm_nonneg ((Matrix.toEuclideanLin U) x), norm_nonneg x]

private lemma parityOp_sq_b2 {Λ : Finset Site} {k₀ : ℕ} :
    parityOp (Λ := Λ) (k₀ := k₀) * parityOp = 1 := by
  by_cases hne : Nonempty (MajoranaIdx Λ k₀)
  · exact (parityOp_props (Classical.arbitrary _)).2.1
  · ext σ τ
    simp only [parityOp, Matrix.mul_apply, Matrix.one_apply]
    have hemp : (Finset.univ : Finset (FermPairIdx Λ k₀)) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun p _ => hne ⟨(p, 0)⟩
    simp [hemp]

private lemma parityOp_isHermitian_b2 {Λ : Finset Site} {k₀ : ℕ} :
    (parityOp (Λ := Λ) (k₀ := k₀)).IsHermitian := by
  by_cases hne : Nonempty (MajoranaIdx Λ k₀)
  · exact (parityOp_props (Classical.arbitrary _)).1
  · ext σ τ
    simp only [Matrix.conjTranspose_apply, parityOp]
    have hemp : (Finset.univ : Finset (FermPairIdx Λ k₀)) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun p _ => hne ⟨(p, 0)⟩
    simp only [hemp, Finset.prod_empty]
    by_cases h : σ = τ
    · subst h; simp
    · simp [h, Ne.symm h]

private lemma isParityEven_one_b2 {Λ : Finset Site} {k₀ : ℕ} :
    IsParityEven (1 : ClOp Λ k₀) := by
  simp [IsParityEven]

private lemma isParityEven_mul_b2 {Λ : Finset Site} {k₀ : ℕ}
    {A B : ClOp Λ k₀} (hA : IsParityEven A) (hB : IsParityEven B) :
    IsParityEven (A * B) := by
  unfold IsParityEven at *
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc]

private lemma isParityEven_add_b2 {Λ : Finset Site} {k₀ : ℕ}
    {A B : ClOp Λ k₀} (hA : IsParityEven A) (hB : IsParityEven B) :
    IsParityEven (A + B) := by
  unfold IsParityEven at *
  rw [Matrix.mul_add, Matrix.add_mul, hA, hB]

private lemma isParityEven_smul_b2 {Λ : Finset Site} {k₀ : ℕ}
    (c : ℂ) {A : ClOp Λ k₀} (hA : IsParityEven A) :
    IsParityEven (c • A) := by
  unfold IsParityEven at *
  rw [Matrix.mul_smul, Matrix.smul_mul, hA]

private lemma isParityEven_sum_b2 {Λ : Finset Site} {k₀ : ℕ} {α : Type*}
    (s : Finset α) (f : α → ClOp Λ k₀) (hf : ∀ i ∈ s, IsParityEven (f i)) :
    IsParityEven (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsParityEven]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isParityEven_add_b2 (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isParityEven_cfc_sqrt_b2 {Λ : Finset Site} {k₀ : ℕ}
    {A : ClOp Λ k₀} (_hA : A.PosSemidef) (hE : IsParityEven A) :
    IsParityEven (CFC.sqrt A) := by
  have hc : Commute (CFC.sqrt A) (parityOp (Λ := Λ) (k₀ := k₀)) := by
    rw [CFC.sqrt_eq_cfc]
    exact Commute.cfc_nnreal (Commute.symm hE) NNReal.sqrt
  exact hc.symm.eq

private lemma majoranaLe_props_b2 {Λ : Finset Site} {k₀ : ℕ} :
    (∀ a : MajoranaIdx Λ k₀, majoranaLe a a) ∧
    (∀ {a b c : MajoranaIdx Λ k₀}, majoranaLe a b → majoranaLe b c → majoranaLe a c) ∧
    (∀ {a b : MajoranaIdx Λ k₀}, majoranaLe a b → majoranaLe b a → a = b) ∧
    (∀ a b : MajoranaIdx Λ k₀, majoranaLe a b ∨ majoranaLe b a) := by
  have hsite_irrefl : ∀ x : Site, ¬ siteLt x x := fun x => by simp [siteLt]
  have hsite_asymm : ∀ {x y : Site}, siteLt x y → ¬ siteLt y x := by
    intro x y h
    rcases h with h | ⟨h1, h2⟩
    · rintro (h' | ⟨h1', _⟩) <;> omega
    · rintro (h' | ⟨_, h2'⟩) <;> omega
  have hsite_trans : ∀ {x y z : Site}, siteLt x y → siteLt y z → siteLt x z := by
    intro x y z h1 h2
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
    · left; omega
    · left; omega
    · left; omega
    · right; exact ⟨by omega, by omega⟩
  have hsite_tri : ∀ x y : Site, siteLt x y ∨ x = y ∨ siteLt y x := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    rcases lt_trichotomy x1 y1 with h1 | rfl | h1
    · left; left; exact h1
    · rcases lt_trichotomy x2 y2 with h2 | rfl | h2
      · left; right; exact ⟨rfl, h2⟩
      · right; left; rfl
      · right; right; right; exact ⟨rfl, h2⟩
    · right; right; left; exact h1
  have hpair_irrefl : ∀ p : FermPairIdx Λ k₀, ¬ fermPairLt p p := by
    intro p; rintro (h | ⟨_, h⟩)
    · exact hsite_irrefl _ h
    · exact lt_irrefl _ h
  have hpair_asymm : ∀ {p q : FermPairIdx Λ k₀}, fermPairLt p q → ¬ fermPairLt q p := by
    intro p q h
    rcases h with h | ⟨h1, h2⟩
    · rintro (h' | ⟨h1', _⟩)
      · exact hsite_asymm h h'
      · rw [h1'] at h; exact hsite_irrefl _ h
    · rintro (h' | ⟨_, h2'⟩)
      · rw [h1] at h'; exact hsite_irrefl _ h'
      · exact lt_asymm h2 h2'
  have hpair_trans : ∀ {p q r : FermPairIdx Λ k₀}, fermPairLt p q → fermPairLt q r → fermPairLt p r := by
    intro p q r h1 h2
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
    · left; exact hsite_trans h1 h2
    · left; rw [← h2a]; exact h1
    · left; rw [h1a]; exact h2
    · right; exact ⟨h1a.trans h2a, lt_trans h1b h2b⟩
  have hpair_tri : ∀ p q : FermPairIdx Λ k₀, fermPairLt p q ∨ p = q ∨ fermPairLt q p := by
    intro p q
    rcases hsite_tri p.1.1 q.1.1 with h | h | h
    · left; left; exact h
    · have hpq1 : p.1 = q.1 := Subtype.ext h
      rcases lt_trichotomy p.2 q.2 with h2 | h2 | h2
      · left; right; exact ⟨hpq1, h2⟩
      · right; left; exact Prod.ext hpq1 h2
      · right; right; right; exact ⟨hpq1.symm, h2⟩
    · right; right; left; exact h
  refine ⟨fun a => Or.inl rfl, ?_, ?_, ?_⟩
  · intro a b c h1 h2
    rcases h1 with rfl | h1 | ⟨h1a, h1b⟩
    · exact h2
    · rcases h2 with rfl | h2 | ⟨h2a, _⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inl (hpair_trans h1 h2))
      · exact Or.inr (Or.inl (by rwa [← h2a]))
    · rcases h2 with rfl | h2 | ⟨h2a, h2b⟩
      · exact Or.inr (Or.inr ⟨h1a, h1b⟩)
      · exact Or.inr (Or.inl (by rwa [h1a]))
      · exact Or.inr (Or.inr ⟨h1a.trans h2a, lt_trans h1b h2b⟩)
  · intro a b h1 h2
    rcases h1 with rfl | h1 | ⟨h1a, h1b⟩
    · rfl
    · rcases h2 with rfl | h2 | ⟨h2a, _⟩
      · rfl
      · exact absurd h2 (hpair_asymm h1)
      · rw [h2a] at h1; exact absurd h1 (hpair_irrefl _)
    · rcases h2 with rfl | h2 | ⟨_, h2b⟩
      · rfl
      · rw [h1a] at h2; exact absurd h2 (hpair_irrefl _)
      · exact absurd h2b (lt_asymm h1b)
  · intro a b
    rcases hpair_tri a.1 b.1 with h | h | h
    · left; exact Or.inr (Or.inl h)
    · rcases lt_trichotomy a.2 b.2 with h2 | h2 | h2
      · left; exact Or.inr (Or.inr ⟨h, h2⟩)
      · left; exact Or.inl (Prod.ext h h2)
      · right; exact Or.inr (Or.inr ⟨h.symm, h2⟩)
    · right; exact Or.inr (Or.inl h)

private lemma posDef_mul_inv_self_b2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 := by
  have hu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  exact ⟨Matrix.mul_nonsing_inv A hu, Matrix.nonsing_inv_mul A hu⟩

private lemma posDef_sqrt_props_b2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    (CFC.sqrt A).IsHermitian ∧
    CFC.sqrt A * CFC.sqrt A = A ∧
    (CFC.sqrt A).PosDef ∧
    CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 ∧
    (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 ∧
    (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
  let S := CFC.sqrt A
  have hnn : (0 : Matrix ι ι ℂ) ≤ A := hA.posSemidef.nonneg
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_herm : S.IsHermitian := hS_psd.isHermitian
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hnn
  have hS_unit : IsUnit S := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
    have hdet_mul : S.det * S.det = A.det := by rw [← Matrix.det_mul, hS_sq]
    exact isUnit_of_mul_isUnit_left (hdet_mul.symm ▸ hdetA)
  have hS_pd : S.PosDef := hS_psd.posDef_iff_isUnit.mpr hS_unit
  obtain ⟨hS_ri, hS_li⟩ := posDef_mul_inv_self_b2 hS_pd
  obtain ⟨hA_ri, _⟩ := posDef_mul_inv_self_b2 hA
  have hinv_sq : S⁻¹ * S⁻¹ = A⁻¹ := by
    have hmul : (S⁻¹ * S⁻¹) * A = 1 := by
      calc (S⁻¹ * S⁻¹) * A = S⁻¹ * S⁻¹ * (S * S) := by rw [hS_sq]
        _ = S⁻¹ * (S⁻¹ * S) * S := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hS_li, Matrix.mul_one, hS_li]
    calc S⁻¹ * S⁻¹
        = (S⁻¹ * S⁻¹) * (A * A⁻¹) := by rw [hA_ri, Matrix.mul_one]
      _ = ((S⁻¹ * S⁻¹) * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ := by rw [hmul, Matrix.one_mul]
  exact ⟨hS_herm, hS_sq, hS_pd, hS_ri, hS_li, hinv_sq⟩

private lemma posDef_smul_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) • A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · change ((c : ℂ) • A)ᴴ = (c : ℂ) • A
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, hA.isHermitian.eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hv_pos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hv
    rw [Complex.pos_iff] at hv_pos ⊢
    refine ⟨?_, ?_⟩
    · rw [Complex.mul_re, ← hv_pos.2, mul_zero, sub_zero]
      exact mul_pos hc hv_pos.1
    · rw [Complex.mul_im, ← hv_pos.2, mul_zero, zero_add, Complex.ofReal_im, zero_mul]

private lemma posDef_conj_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A S : Matrix ι ι ℂ} (hA : A.PosDef) (hS : IsUnit S.det) :
    (Sᴴ * A * S).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · change (Sᴴ * A * S)ᴴ = Sᴴ * A * S
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA.isHermitian.eq,
      Matrix.mul_assoc]
  · have hSv_ne : S *ᵥ v ≠ 0 := by
      intro h0
      apply hv
      have : S⁻¹ *ᵥ (S *ᵥ v) = v := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hS, Matrix.one_mulVec]
      rw [h0, Matrix.mulVec_zero] at this
      exact this.symm
    have hquad : star v ⬝ᵥ ((Sᴴ * A * S) *ᵥ v) = star (S *ᵥ v) ⬝ᵥ (A *ᵥ (S *ᵥ v)) := by
      calc star v ⬝ᵥ ((Sᴴ * A * S) *ᵥ v)
          = star v ⬝ᵥ (Sᴴ *ᵥ (A *ᵥ (S *ᵥ v))) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (star v ᵥ* Sᴴ) ⬝ᵥ (A *ᵥ (S *ᵥ v)) := Matrix.dotProduct_mulVec _ _ _
        _ = star (S *ᵥ v) ⬝ᵥ (A *ᵥ (S *ᵥ v)) := by rw [Matrix.vecMul_conjTranspose, star_star]
    rw [hquad]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hSv_ne

private lemma posDef_mul_of_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) (hComm : A * B = B * A) :
    (A * B).PosDef := by
  obtain ⟨hSA_herm, hSA_sq, hSA_pd, _, _, _⟩ := posDef_sqrt_props_b2 hA
  have hCommS : CFC.sqrt A * B = B * CFC.sqrt A := by
    have hc : Commute (CFC.sqrt A) B := by
      rw [CFC.sqrt_eq_cfc]
      exact Commute.cfc_nnreal hComm NNReal.sqrt
    exact hc.eq
  have heq : A * B = (CFC.sqrt A)ᴴ * B * CFC.sqrt A := by
    rw [hSA_herm.eq, Matrix.mul_assoc, ← hCommS, ← Matrix.mul_assoc, hSA_sq]
  rw [heq]
  exact posDef_conj_unit hB ((Matrix.isUnit_iff_isUnit_det _).mp hSA_pd.isUnit)

private lemma loewnerLe_smul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hAB : loewnerLe A B) {c : ℝ} (hc : 0 ≤ c) :
    loewnerLe ((c : ℂ) • A) ((c : ℂ) • B) := by
  unfold loewnerLe at *
  rw [← smul_sub]
  exact hAB.smul (Complex.nonneg_iff.mpr ⟨hc, rfl⟩)

private lemma loewnerLe_smul_self_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    loewnerLe ((c₁ : ℂ) • A) ((c₂ : ℂ) • A) := by
  unfold loewnerLe
  rw [← sub_smul]
  have hsc : ((c₂ : ℂ) - (c₁ : ℂ)) = ((c₂ - c₁ : ℝ) : ℂ) := by push_cast; rfl
  rw [hsc]
  exact hA.smul (Complex.nonneg_iff.mpr ⟨by simp; linarith, rfl⟩)

private lemma loewnerLe_mul_posDef_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q A B : Matrix ι ι ℂ} (hQ : Q.PosDef)
    (hQA : Q * A = A * Q) (hQB : Q * B = B * Q) (hAB : loewnerLe A B) :
    loewnerLe (Q * A) (Q * B) := by
  obtain ⟨hSQ_herm, hSQ_sq, _, _, _, _⟩ := posDef_sqrt_props_b2 hQ
  have hSQA : CFC.sqrt Q * A = A * CFC.sqrt Q := by
    have hc : Commute (CFC.sqrt Q) A := by
      rw [CFC.sqrt_eq_cfc]; exact Commute.cfc_nnreal hQA NNReal.sqrt
    exact hc.eq
  have hSQB : CFC.sqrt Q * B = B * CFC.sqrt Q := by
    have hc : Commute (CFC.sqrt Q) B := by
      rw [CFC.sqrt_eq_cfc]; exact Commute.cfc_nnreal hQB NNReal.sqrt
    exact hc.eq
  have h1 := loewnerLe_conj hAB (CFC.sqrt Q)
  rw [hSQ_herm.eq] at h1
  have hA' : CFC.sqrt Q * A * CFC.sqrt Q = Q * A := by
    rw [Matrix.mul_assoc, ← hSQA, ← Matrix.mul_assoc, hSQ_sq]
  have hB' : CFC.sqrt Q * B * CFC.sqrt Q = Q * B := by
    rw [Matrix.mul_assoc, ← hSQB, ← Matrix.mul_assoc, hSQ_sq]
  rwa [hA', hB'] at h1

private lemma posDef_trace_pos_b2 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    0 < A.trace.re ∧ A.trace.im = 0 := by
  have hdiag : ∀ i : ι, 0 < (A i i).re ∧ (A i i).im = 0 := by
    intro i
    have he : (Pi.single i (1 : ℂ) : ι → ℂ) ≠ 0 := by
      intro h0; have := congrFun h0 i; simp at this
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 he
    have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single i (1 : ℂ)) = A i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hval, Complex.pos_iff] at hpos
    exact ⟨hpos.1, hpos.2.symm⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨?_, ?_⟩
  · simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    exact lt_of_lt_of_le (hdiag i₀).1
      (Finset.single_le_sum (f := fun i => (A i i).re) (fun i _ => le_of_lt (hdiag i).1)
        (Finset.mem_univ i₀))
  · simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ => (hdiag i).2

private lemma opNorm_pow_le_b2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : ∀ k : ℕ, opNorm (M ^ k) ≤ (opNorm M) ^ k
  | 0 => by simpa [pow_zero] using (opNorm_one_le_b2 (ι := ι))
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact le_trans (opNorm_mul_le (M ^ k) M)
      (mul_le_mul_of_nonneg_right (opNorm_pow_le_b2 M k) (opNorm_nonneg M))

private lemma opNorm_matExp_sub_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    opNorm (matExp M - 1) ≤ Real.exp (opNorm M) - 1 := by
  have hsum_M : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • M ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) M
  have hsum_R : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * (opNorm M) ^ k) := by
    simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial (opNorm M)
  have hexp_M : matExp M = 1 + ∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹) • M ^ (k + 1) := by
    unfold matExp
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    rw [hsum_M.tsum_eq_zero_add]
    simp
  have hexp_R : Real.exp (opNorm M) =
      1 + ∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) * (opNorm M) ^ (k + 1) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    dsimp only
    simp_rw [smul_eq_mul]
    rw [hsum_R.tsum_eq_zero_add]
    simp
  have hsub_M : matExp M - 1 = ∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹) • M ^ (k + 1) := by
    rw [hexp_M]; abel
  have hsub_R : Real.exp (opNorm M) - 1 =
      ∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) * (opNorm M) ^ (k + 1) := by
    rw [hexp_R]; ring
  rw [hsub_M, hsub_R]
  have hsum_shift_R : Summable (fun k : ℕ => (((k + 1).factorial : ℝ)⁻¹) * (opNorm M) ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr hsum_R
  have hterm : ∀ k : ℕ,
      ‖(((k + 1).factorial : ℂ)⁻¹) • M ^ (k + 1)‖ ≤
      (((k + 1).factorial : ℝ)⁻¹) * (opNorm M) ^ (k + 1) := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (opNorm_pow_le_b2 M (k + 1)) (by positivity)
  have hsum_norm : Summable (fun k : ℕ => ‖(((k + 1).factorial : ℂ)⁻¹) • M ^ (k + 1)‖) :=
    hsum_shift_R.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  calc opNorm (∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹) • M ^ (k + 1))
      ≤ ∑' k : ℕ, ‖(((k + 1).factorial : ℂ)⁻¹) • M ^ (k + 1)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) * (opNorm M) ^ (k + 1) :=
        hsum_norm.tsum_le_tsum hterm hsum_shift_R

private lemma real_exp_sub_one_le_three_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 3 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have h2 : (1 - x) * Real.exp x ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos x))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    exact hmul
  have hexp_le : Real.exp x ≤ 3 := by
    calc Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx1
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  nlinarith

private lemma matExp_conj_inv_b2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S X : Matrix ι ι ℂ} (_hS_ri : S * S⁻¹ = 1) (hS_li : S⁻¹ * S = 1) :
    S⁻¹ * matExp X * S = matExp (S⁻¹ * X * S) := by
  have hU : IsUnit S⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have h1 : S⁻¹.det * S.det = 1 := by rw [← Matrix.det_mul, hS_li, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)
  have hinv : (S⁻¹)⁻¹ = S := by
    have hdet := (Matrix.isUnit_iff_isUnit_det S⁻¹).mp hU
    calc (S⁻¹)⁻¹ = (S⁻¹)⁻¹ * (S⁻¹ * S) := by rw [hS_li, Matrix.mul_one]
      _ = ((S⁻¹)⁻¹ * S⁻¹) * S := by simp only [Matrix.mul_assoc]
      _ = S := by rw [Matrix.nonsing_inv_mul S⁻¹ hdet, Matrix.one_mul]
  unfold matExp
  have h := Matrix.exp_conj S⁻¹ X hU
  rw [hinv] at h
  exact h.symm

private lemma opNorm_inv_le_of_sub_one_b2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} {r : ℝ} (hr : r < 1)
    (hAB : A * B = 1) (hsub : opNorm (A - 1) ≤ r) :
    opNorm B ≤ (1 - r)⁻¹ := by
  have hB : B = 1 - (A - 1) * B := by
    rw [Matrix.sub_mul, Matrix.one_mul, hAB]; abel
  have hle : opNorm B ≤ 1 + r * opNorm B := by
    calc opNorm B = ‖(1 : Matrix ι ι ℂ) - (A - 1) * B‖ := by rw [← hB]; rfl
      _ ≤ opNorm (1 : Matrix ι ι ℂ) + opNorm ((A - 1) * B) := norm_sub_le _ _
      _ ≤ 1 + opNorm (A - 1) * opNorm B := add_le_add opNorm_one_le_b2 (opNorm_mul_le _ _)
      _ ≤ 1 + r * opNorm B :=
          add_le_add (le_refl 1) (mul_le_mul_of_nonneg_right hsub (opNorm_nonneg _))
  have h1r : 0 < 1 - r := by linarith
  have hmul : (1 - r) * opNorm B ≤ 1 := by linarith
  have hres := (le_inv_mul_iff₀ h1r).mpr hmul
  rwa [mul_one] at hres

private lemma opNorm_le_one_add_of_sub_one_b2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {r : ℝ} (h : opNorm (A - 1) ≤ r) :
    opNorm A ≤ 1 + r := by
  have hA : A = 1 + (A - 1) := by abel
  calc opNorm A = ‖(1 : Matrix ι ι ℂ) + (A - 1)‖ := by rw [← hA]; rfl
    _ ≤ opNorm (1 : Matrix ι ι ℂ) + opNorm (A - 1) := norm_add_le _ _
    _ ≤ 1 + r := add_le_add opNorm_one_le_b2 h

private lemma opNorm_majorana_le_one {Λ : Finset Site} {k₀ : ℕ} (a : MajoranaIdx Λ k₀) :
    opNorm (majorana a) ≤ 1 :=
  opNorm_unitary_le_one_b2 (majorana_isUnitary a)

private lemma smul_one_inv_b2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℂ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℂ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℂ) := by
  have hmul : (c • (1 : Matrix ι ι ℂ)) * (c⁻¹ • (1 : Matrix ι ι ℂ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.mul_one]
  have hdet : IsUnit (c • (1 : Matrix ι ι ℂ)).det := by
    have h1 : (c • (1 : Matrix ι ι ℂ)).det * (c⁻¹ • (1 : Matrix ι ι ℂ)).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)
  calc (c • (1 : Matrix ι ι ℂ))⁻¹
      = (c • (1 : Matrix ι ι ℂ))⁻¹ * ((c • (1 : Matrix ι ι ℂ)) * (c⁻¹ • (1 : Matrix ι ι ℂ))) := by
        rw [hmul, Matrix.mul_one]
    _ = ((c • (1 : Matrix ι ι ℂ))⁻¹ * (c • (1 : Matrix ι ι ℂ))) * (c⁻¹ • (1 : Matrix ι ι ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = c⁻¹ • (1 : Matrix ι ι ℂ) := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

private lemma opNorm_quadOp_conj_le {Λ : Finset Site} {k₀ : ℕ}
    {S : ClOp Λ k₀} (hS_ri : S * S⁻¹ = 1)
    (hConj : ∀ u : MajoranaIdx Λ k₀, opNorm (S⁻¹ * majorana u * S) ≤ (4 : ℝ) / 3)
    (Y : Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ) :
    opNorm (S⁻¹ * quadOp Y * S) ≤
      ((4 : ℝ) / 9) * ∑ u : MajoranaIdx Λ k₀, ∑ v : MajoranaIdx Λ k₀, ‖Y u v‖ := by
  have hexp : S⁻¹ * quadOp Y * S =
      ((1 : ℂ) / 4) • ∑ u : MajoranaIdx Λ k₀, ∑ v : MajoranaIdx Λ k₀,
        Y u v • ((S⁻¹ * majorana u * S) * (S⁻¹ * majorana v * S)) := by
    unfold quadOp
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl; intro u _
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl; intro v _
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc S⁻¹ * (majorana u * majorana v) * S
        = S⁻¹ * majorana u * (S * S⁻¹) * majorana v * S := by
          rw [hS_ri, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (S⁻¹ * majorana u * S) * (S⁻¹ * majorana v * S) := by simp only [Matrix.mul_assoc]
  rw [hexp]
  change ‖((1 : ℂ) / 4) • _‖ ≤ _
  rw [norm_smul]
  have h14 : ‖(1 : ℂ) / 4‖ = (1 : ℝ) / 4 := by norm_num
  rw [h14]
  have hsum : ‖∑ u : MajoranaIdx Λ k₀, ∑ v : MajoranaIdx Λ k₀,
        Y u v • ((S⁻¹ * majorana u * S) * (S⁻¹ * majorana v * S))‖ ≤
      ((16 : ℝ) / 9) * ∑ u : MajoranaIdx Λ k₀, ∑ v : MajoranaIdx Λ k₀, ‖Y u v‖ := by
    calc ‖∑ u : MajoranaIdx Λ k₀, ∑ v : MajoranaIdx Λ k₀,
            Y u v • ((S⁻¹ * majorana u * S) * (S⁻¹ * majorana v * S))‖
        ≤ ∑ u : MajoranaIdx Λ k₀, ‖∑ v : MajoranaIdx Λ k₀,
            Y u v • ((S⁻¹ * majorana u * S) * (S⁻¹ * majorana v * S))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ u : MajoranaIdx Λ k₀, ∑ v : MajoranaIdx Λ k₀,
            ‖Y u v • ((S⁻¹ * majorana u * S) * (S⁻¹ * majorana v * S))‖ :=
          Finset.sum_le_sum fun u _ => norm_sum_le _ _
      _ ≤ ∑ u : MajoranaIdx Λ k₀, ∑ v : MajoranaIdx Λ k₀, ((16 : ℝ) / 9) * ‖Y u v‖ := by
          apply Finset.sum_le_sum; intro u _
          apply Finset.sum_le_sum; intro v _
          rw [norm_smul]
          have hprod : opNorm ((S⁻¹ * majorana u * S) * (S⁻¹ * majorana v * S)) ≤ (16 : ℝ) / 9 := by
            calc opNorm ((S⁻¹ * majorana u * S) * (S⁻¹ * majorana v * S))
                ≤ opNorm (S⁻¹ * majorana u * S) * opNorm (S⁻¹ * majorana v * S) := opNorm_mul_le _ _
              _ ≤ ((4 : ℝ) / 3) * ((4 : ℝ) / 3) :=
                  mul_le_mul (hConj u) (hConj v) (opNorm_nonneg _) (by norm_num)
              _ = (16 : ℝ) / 9 := by norm_num
          change ‖Y u v‖ * opNorm ((S⁻¹ * majorana u * S) * (S⁻¹ * majorana v * S)) ≤ _
          calc ‖Y u v‖ * opNorm ((S⁻¹ * majorana u * S) * (S⁻¹ * majorana v * S))
              ≤ ‖Y u v‖ * ((16 : ℝ) / 9) := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
            _ = ((16 : ℝ) / 9) * ‖Y u v‖ := mul_comm _ _
      _ = ((16 : ℝ) / 9) * ∑ u : MajoranaIdx Λ k₀, ∑ v : MajoranaIdx Λ k₀, ‖Y u v‖ := by
          simp_rw [← Finset.mul_sum]
  calc ((1 : ℝ) / 4) * ‖∑ u, ∑ v, Y u v • ((S⁻¹ * majorana u * S) * (S⁻¹ * majorana v * S))‖
      ≤ ((1 : ℝ) / 4) * (((16 : ℝ) / 9) * ∑ u, ∑ v, ‖Y u v‖) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = ((4 : ℝ) / 9) * ∑ u, ∑ v, ‖Y u v‖ := by ring

private lemma quadHam_H0_isHermitian {Λ : Finset Site} {k₀ r : ℕ} {J lam : ℝ}
    (sys : QuadraticMajoranaHam Λ k₀ r J lam) :
    sys.H0.IsHermitian := by
  change sys.H0ᴴ = sys.H0
  unfold QuadraticMajoranaHam.H0
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hI : star (Complex.I / 4) = -(Complex.I / 4) := by simp [neg_div]
  rw [hI, neg_smul, ← smul_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    (majorana_isHermitian _).eq, RCLike.star_def, Complex.conj_ofReal]
  simp_rw [← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  have hskew : sys.A₀ a b = -sys.A₀ b a := by
    have := congrFun (congrFun sys.hSkew b) a
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  rw [hskew]; push_cast; rw [neg_smul, neg_neg]

private lemma gibbsUnnorm_posDef_of_herm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (gibbsUnnorm β H).PosDef := by
  have hneg : ((-β : ℂ) • H).IsHermitian := by
    change ((-β : ℂ) • H)ᴴ = (-β : ℂ) • H
    rw [Matrix.conjTranspose_smul, RCLike.star_def, map_neg, Complex.conj_ofReal, hH.eq]
  -- Spectral theorem on `(-β : ℂ) • H`
  let U : Matrix ι ι ℂ := (hneg.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hneg.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hneg.eigenvectorUnitary
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one
      (by rw [← Matrix.det_mul, hUU', Matrix.det_one]))
  have hU_inv : U⁻¹ = Uᴴ := by
    have hu := (Matrix.isUnit_iff_isUnit_det U).mp hU_unit
    calc U⁻¹ = U⁻¹ * (U * Uᴴ) := by rw [hUU', Matrix.mul_one]
      _ = (U⁻¹ * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = Uᴴ := by rw [Matrix.nonsing_inv_mul U hu, Matrix.one_mul]
  have hspec : (-β : ℂ) • H = U * Matrix.diagonal (fun i => (hneg.eigenvalues i : ℂ)) * U⁻¹ := by
    rw [hU_inv]
    have hs := hneg.spectral_theorem
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      Complex.coe_algebraMap] using hs
  have hexp : gibbsUnnorm β H =
      U * Matrix.diagonal (fun i => (Real.exp (hneg.eigenvalues i) : ℂ)) * Uᴴ := by
    unfold gibbsUnnorm matExp
    conv_lhs => rw [hspec]
    rw [Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, hU_inv]
    congr 2; ext i j
    simp only [Matrix.diagonal_apply]
    split_ifs
    · have hev := NormedSpace.map_exp (Pi.evalRingHom (fun _ : ι => ℂ) i) (continuous_apply i)
        (fun k => (hneg.eigenvalues k : ℂ))
      change (Pi.evalRingHom (fun _ : ι => ℂ) i) (NormedSpace.exp fun k => (hneg.eigenvalues k : ℂ)) = _
      rw [hev]
      simp only [Pi.evalRingHom_apply, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
    · rfl
  rw [hexp]
  have hD_pd : (Matrix.diagonal (fun i => (Real.exp (hneg.eigenvalues i) : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; exact Complex.pos_iff.mpr ⟨Real.exp_pos _, rfl⟩
  have hU'_det : IsUnit Uᴴ.det := by
    have h1 : Uᴴ.det * U.det = 1 := by rw [← Matrix.det_mul, hUU, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)
  have hpd := posDef_conj_unit hD_pd hU'_det
  rwa [Matrix.conjTranspose_conjTranspose] at hpd

/-! ## Section 2: Algebraic Toolkit for `embedFerm`, `restrictFermOp`, and `fermPartialTrace` -/

private lemma liftMode_injective_b2 {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) :
    Function.Injective (liftMode (k₀ := k₀) hS) := by
  intro a b h
  rcases a with ⟨⟨⟨x, hx⟩, i⟩, s⟩
  rcases b with ⟨⟨⟨y, hy⟩, j⟩, t⟩
  simp only [liftMode, Prod.mk.injEq, Subtype.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
  rfl

private lemma liftMode_majoranaLe_iff_b2 {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (a b : MajoranaIdx S k₀) :
    majoranaLe (liftMode hS a) (liftMode hS b) ↔ majoranaLe a b := by
  rcases a with ⟨⟨⟨ax, hax⟩, ai⟩, as⟩
  rcases b with ⟨⟨⟨bx, hbx⟩, bi⟩, bs⟩
  simp only [majoranaLe, fermPairLt, liftMode, Prod.mk.injEq, Subtype.mk.injEq]

private lemma eq_of_perm_of_pairwise_majoranaLe_b2 {Λ : Finset Site} {k₀ : ℕ}
    {l₁ l₂ : List (MajoranaIdx Λ k₀)} (hp : l₁.Perm l₂)
    (h₁ : l₁.Pairwise majoranaLe) (h₂ : l₂.Pairwise majoranaLe) : l₁ = l₂ := by
  have hle_props := majoranaLe_props_b2 (Λ := Λ) (k₀ := k₀)
  induction l₁ generalizing l₂ with
  | nil => exact List.Perm.nil_eq hp
  | cons a t₁ ih =>
    cases l₂ with
    | nil => cases List.Perm.nil_eq hp.symm
    | cons b t₂ =>
      have hab : majoranaLe a b := by
        rcases List.mem_cons.mp (hp.mem_iff.mpr List.mem_cons_self) with rfl | hb'
        · exact hle_props.1 _
        · exact (List.pairwise_cons.mp h₁).1 b hb'
      have hba : majoranaLe b a := by
        rcases List.mem_cons.mp (hp.mem_iff.mp List.mem_cons_self) with rfl | ha'
        · exact hle_props.1 _
        · exact (List.pairwise_cons.mp h₂).1 a ha'
      have heq : a = b := hle_props.2.2.1 hab hba
      subst heq
      congr 1
      exact ih hp.cons_inv (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2

private lemma majoranaOrderedList_perm_b2 {Λ : Finset Site} {k₀ : ℕ}
    (I : Finset (MajoranaIdx Λ k₀)) :
    (majoranaOrderedList I).Perm I.toList :=
  List.mergeSort_perm _ _

private lemma majoranaOrderedList_nodup_b2 {Λ : Finset Site} {k₀ : ℕ}
    (I : Finset (MajoranaIdx Λ k₀)) :
    (majoranaOrderedList I).Nodup :=
  (majoranaOrderedList_perm_b2 I).nodup_iff.mpr I.nodup_toList

private lemma majoranaOrderedList_pairwise_b2 {Λ : Finset Site} {k₀ : ℕ}
    (I : Finset (MajoranaIdx Λ k₀)) :
    (majoranaOrderedList I).Pairwise majoranaLe := by
  have hle := majoranaLe_props_b2 (Λ := Λ) (k₀ := k₀)
  have h := List.pairwise_mergeSort
    (le := fun a b : MajoranaIdx Λ k₀ => decide (majoranaLe a b))
    (fun a b c h1 h2 => decide_eq_true (hle.2.1 (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hle.2.2.2 a b)
    I.toList
  exact h.imp fun h' => of_decide_eq_true h'

private lemma majoranaOrderedList_liftModes_b2 {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (I : Finset (MajoranaIdx S k₀)) :
    majoranaOrderedList (liftModes hS I) = (majoranaOrderedList I).map (liftMode hS) := by
  apply eq_of_perm_of_pairwise_majoranaLe_b2
  · refine (majoranaOrderedList_perm_b2 (liftModes hS I)).trans ?_
    refine List.Perm.trans ?_ ((majoranaOrderedList_perm_b2 I).symm.map (liftMode hS))
    rw [List.perm_ext_iff_of_nodup (liftModes hS I).nodup_toList
      (I.nodup_toList.map (liftMode_injective_b2 hS))]
    intro x; simp [liftModes]
  · exact majoranaOrderedList_pairwise_b2 (liftModes hS I)
  · exact (majoranaOrderedList_pairwise_b2 I).map (liftMode hS)
      (fun _ _ h => (liftMode_majoranaLe_iff_b2 hS _ _).mpr h)

private lemma embedFerm_majoranaMonomial_b2m {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (I : Finset (MajoranaIdx S k₀)) :
    embedFerm hS (majoranaMonomial I) = majoranaMonomial (liftModes hS I) := by
  unfold embedFerm
  rw [Finset.sum_eq_single I]
  · rw [majoranaMonomial_trace_ortho]; simp only [↓reduceIte, smul_smul]
    have hne : (2 : ℂ) ^ (k₀ * S.card) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [inv_mul_cancel₀ hne, one_smul]
  · intro J _ hne
    rw [majoranaMonomial_trace_ortho]; simp only [hne, ↓reduceIte, zero_smul]
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ I)) h

private lemma embedFerm_zero {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) :
    embedFerm hS (0 : ClOp S k₀) = 0 := by
  simp [embedFerm]

private lemma embedFerm_add_b2m {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) (A B : ClOp S k₀) :
    embedFerm hS (A + B) = embedFerm hS A + embedFerm hS B := by
  simp only [embedFerm, Matrix.mul_add, Matrix.trace_add, add_smul, Finset.sum_add_distrib,
    smul_add]

private lemma embedFerm_smul_b2m {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) (c : ℂ) (A : ClOp S k₀) :
    embedFerm hS (c • A) = c • embedFerm hS A := by
  unfold embedFerm
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  rw [smul_comm]

private lemma embedFerm_sum_b2m {Λ S : Finset Site} {k₀ : ℕ} {α : Type*}
    (hS : S ⊆ Λ) (s : Finset α) (f : α → ClOp S k₀) :
    embedFerm hS (∑ i ∈ s, f i) = ∑ i ∈ s, embedFerm hS (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [embedFerm_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, embedFerm_add_b2m, ih]

private lemma embedFerm_one_b2m {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) :
    embedFerm hS (1 : ClOp S k₀) = 1 := by
  have h1 : (1 : ClOp S k₀) = majoranaMonomial (∅ : Finset (MajoranaIdx S k₀)) := by
    simp [majoranaMonomial, majoranaOrderedList]
  have h2 : (1 : ClOp Λ k₀) = majoranaMonomial (∅ : Finset (MajoranaIdx Λ k₀)) := by
    simp [majoranaMonomial, majoranaOrderedList]
  rw [h1, embedFerm_majoranaMonomial_b2m, show liftModes hS ∅ = ∅ from Finset.image_empty _, ← h2]

private lemma embedFerm_majorana_b2m {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (a : MajoranaIdx S k₀) :
    embedFerm hS (majorana a) = majorana (liftMode hS a) := by
  have h1 : majorana a = majoranaMonomial ({a} : Finset (MajoranaIdx S k₀)) := by
    simp [majoranaMonomial, majoranaOrderedList]
  have h2 : majorana (liftMode hS a) =
      majoranaMonomial ({liftMode hS a} : Finset (MajoranaIdx Λ k₀)) := by
    simp [majoranaMonomial, majoranaOrderedList]
  have himg : liftModes hS {a} = {liftMode hS a} := Finset.image_singleton (liftMode hS) a
  rw [h1, embedFerm_majoranaMonomial_b2m, himg, ← h2]

private def insertSign {Λ : Finset Site} {k₀ : ℕ}
    (a : MajoranaIdx Λ k₀) (I : Finset (MajoranaIdx Λ k₀)) : ℂ :=
  (-1 : ℂ) ^ (I.filter fun b => majoranaLe b a ∧ b ≠ a).card

private lemma majorana_mul_ne_b2 {Λ : Finset Site} {k₀ : ℕ}
    {a b : MajoranaIdx Λ k₀} (h : a ≠ b) :
    majorana a * majorana b = -(majorana b * majorana a) := by
  have hanti := majorana_anticomm a b
  simp only [h, ↓reduceIte] at hanti
  exact eq_neg_of_add_eq_zero_left hanti

private lemma majorana_mul_listProd_sorted {Λ : Finset Site} {k₀ : ℕ}
    (a : MajoranaIdx Λ k₀) :
    ∀ (L : List (MajoranaIdx Λ k₀)),
      L.Nodup → L.Pairwise majoranaLe →
      majorana a * L.foldr (fun x acc => majorana x * acc) 1 =
        insertSign a L.toFinset • majoranaMonomial (symmDiff L.toFinset {a}) := by
  have hle := majoranaLe_props_b2 (Λ := Λ) (k₀ := k₀)
  intro L
  induction L with
  | nil =>
    intro _ _
    have hsd : symmDiff (∅ : Finset (MajoranaIdx Λ k₀)) {a} = {a} := by
      ext x; simp [Finset.mem_symmDiff]
    simp only [List.foldr_nil, Matrix.mul_one, List.toFinset_nil, hsd, insertSign,
      Finset.filter_empty, Finset.card_empty, pow_zero, one_smul]
    simp [majoranaMonomial, majoranaOrderedList]
  | cons b t ih =>
    intro hnd hpw
    rcases List.nodup_cons.mp hnd with ⟨hbt, hndt⟩
    rcases List.pairwise_cons.mp hpw with ⟨hb_le, hpwt⟩
    have hlt_all : ∀ x ∈ t, majoranaLe b x ∧ b ≠ x := fun x hx =>
      ⟨hb_le x hx, fun h => hbt (h ▸ hx)⟩
    rcases hle.2.2.2 a b with hab | hba
    · by_cases heq : a = b
      · subst heq
        have hsd : symmDiff (List.toFinset (a :: t)) {a} = t.toFinset := by
          ext x
          simp only [Finset.mem_symmDiff, List.toFinset_cons, Finset.mem_insert,
            Finset.mem_singleton, List.mem_toFinset]
          by_cases hx : x = a
          · subst hx; simp [hbt]
          · simp [hx]
        have hfilt : ((a :: t).toFinset.filter fun x => majoranaLe x a ∧ x ≠ a) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx
          simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hx
          rintro ⟨hxa, hne⟩
          rcases hx with rfl | hxt
          · exact hne rfl
          · exact hne (hle.2.2.1 hxa (hb_le x hxt))
        have hmt : majoranaMonomial t.toFinset = t.foldr (fun x acc => majorana x * acc) 1 := by
          unfold majoranaMonomial
          congr 1
          apply eq_of_perm_of_pairwise_majoranaLe_b2 _ (majoranaOrderedList_pairwise_b2 _) hpwt
          refine (majoranaOrderedList_perm_b2 _).trans ?_
          rw [List.perm_ext_iff_of_nodup t.toFinset.nodup_toList hndt]
          intro x; simp
        simp only [List.foldr_cons, ← Matrix.mul_assoc, majorana_sq, Matrix.one_mul, hsd,
          insertSign, hfilt, Finset.card_empty, pow_zero, one_smul, hmt]
      · -- a < b < t
        have hsd : symmDiff (List.toFinset (b :: t)) {a} = (a :: b :: t).toFinset := by
          ext x
          simp only [Finset.mem_symmDiff, List.toFinset_cons, Finset.mem_insert,
            Finset.mem_singleton, List.mem_toFinset]
          have hat : a ∉ t := fun h => heq (hle.2.2.1 hab (hb_le a h))
          by_cases hx : x = a
          · subst hx; simp [heq, hat]
          · simp [hx]
        have hfilt : ((b :: t).toFinset.filter fun x => majoranaLe x a ∧ x ≠ a) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx
          simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hx
          rintro ⟨hxa, hne⟩
          rcases hx with rfl | hxt
          · exact heq (hle.2.2.1 hab hxa)
          · exact heq (hle.2.2.1 hab (hle.2.1 (hb_le x hxt) hxa))
        have hpw_abt : (a :: b :: t).Pairwise majoranaLe := by
          rw [List.pairwise_cons]
          refine ⟨fun x hx => ?_, hpw⟩
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact hab
          · exact hle.2.1 hab (hb_le x hxt)
        have hnd_abt : (a :: b :: t).Nodup := by
          rw [List.nodup_cons]
          refine ⟨fun h => ?_, hnd⟩
          rcases List.mem_cons.mp h with rfl | hxt
          · exact heq rfl
          · exact heq (hle.2.2.1 hab (hb_le a hxt))
        have hmt : majoranaMonomial (a :: b :: t).toFinset =
            (a :: b :: t).foldr (fun x acc => majorana x * acc) 1 := by
          unfold majoranaMonomial
          congr 1
          apply eq_of_perm_of_pairwise_majoranaLe_b2 _ (majoranaOrderedList_pairwise_b2 _) hpw_abt
          refine (majoranaOrderedList_perm_b2 _).trans ?_
          rw [List.perm_ext_iff_of_nodup (a :: b :: t).toFinset.nodup_toList hnd_abt]
          intro x; simp
        simp only [hsd, insertSign, hfilt, Finset.card_empty, pow_zero, one_smul, hmt,
          List.foldr_cons]
    · by_cases heq : b = a
      · subst heq
        -- same as a = b
        have hsd : symmDiff (List.toFinset (b :: t)) {b} = t.toFinset := by
          ext x
          simp only [Finset.mem_symmDiff, List.toFinset_cons, Finset.mem_insert,
            Finset.mem_singleton, List.mem_toFinset]
          by_cases hx : x = b
          · subst hx; simp [hbt]
          · simp [hx]
        have hfilt : ((b :: t).toFinset.filter fun x => majoranaLe x b ∧ x ≠ b) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx
          simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hx
          rintro ⟨hxb, hne⟩
          rcases hx with rfl | hxt
          · exact hne rfl
          · exact hne (hle.2.2.1 hxb (hb_le x hxt))
        have hmt : majoranaMonomial t.toFinset = t.foldr (fun x acc => majorana x * acc) 1 := by
          unfold majoranaMonomial
          congr 1
          apply eq_of_perm_of_pairwise_majoranaLe_b2 _ (majoranaOrderedList_pairwise_b2 _) hpwt
          refine (majoranaOrderedList_perm_b2 _).trans ?_
          rw [List.perm_ext_iff_of_nodup t.toFinset.nodup_toList hndt]
          intro x; simp
        simp only [List.foldr_cons, ← Matrix.mul_assoc, majorana_sq, Matrix.one_mul, hsd,
          insertSign, hfilt, Finset.card_empty, pow_zero, one_smul, hmt]
      · -- b < a
        have hab_ne : a ≠ b := Ne.symm heq
        have hsd : symmDiff (b :: t).toFinset {a} = insert b (symmDiff t.toFinset {a}) := by
          ext x
          simp only [Finset.mem_symmDiff, List.toFinset_cons, Finset.mem_insert,
            Finset.mem_singleton, List.mem_toFinset]
          by_cases hx : x = b
          · subst hx; simp [heq, hbt]
          · simp [hx]
        have hfilt_eq : ((b :: t).toFinset.filter fun x => majoranaLe x a ∧ x ≠ a) =
            insert b (t.toFinset.filter fun x => majoranaLe x a ∧ x ≠ a) := by
          ext x
          simp only [Finset.mem_filter, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
          constructor
          · rintro ⟨rfl | hxt, hcond⟩
            · left; rfl
            · right; exact ⟨hxt, hcond⟩
          · rintro (rfl | ⟨hxt, hcond⟩)
            · exact ⟨Or.inl rfl, hba, heq⟩
            · exact ⟨Or.inr hxt, hcond⟩
        have hb_not_filt : b ∉ t.toFinset.filter (fun x => majoranaLe x a ∧ x ≠ a) := by
          simp [hbt]
        have hord_cons : majoranaOrderedList (insert b (symmDiff t.toFinset {a})) =
            b :: majoranaOrderedList (symmDiff t.toFinset {a}) := by
          have hb_not_sd : b ∉ symmDiff t.toFinset {a} := by
            simp [Finset.mem_symmDiff, hbt, heq]
          have hpw_rhs : (b :: majoranaOrderedList (symmDiff t.toFinset {a})).Pairwise majoranaLe := by
            rw [List.pairwise_cons]
            refine ⟨fun x hx => ?_, majoranaOrderedList_pairwise_b2 _⟩
            have hxsd : x ∈ symmDiff t.toFinset {a} := by
              rw [← Finset.mem_toList, ← (majoranaOrderedList_perm_b2 _).mem_iff]
              exact hx
            rcases Finset.mem_symmDiff.mp hxsd with ⟨hxt, _⟩ | ⟨hxa, _⟩
            · exact hb_le x (List.mem_toFinset.mp hxt)
            · rw [Finset.mem_singleton.mp hxa]; exact hba
          apply eq_of_perm_of_pairwise_majoranaLe_b2 _ (majoranaOrderedList_pairwise_b2 _) hpw_rhs
          refine (majoranaOrderedList_perm_b2 _).trans ?_
          refine List.Perm.trans ?_ (List.Perm.cons b (majoranaOrderedList_perm_b2 _).symm)
          rw [List.perm_ext_iff_of_nodup (insert b (symmDiff t.toFinset {a})).nodup_toList
            (List.nodup_cons.mpr ⟨by simp [hb_not_sd], (symmDiff t.toFinset {a}).nodup_toList⟩)]
          intro x; simp
        simp only [List.foldr_cons]
        calc majorana a * (majorana b * t.foldr (fun x acc => majorana x * acc) 1)
            = (majorana a * majorana b) * t.foldr (fun x acc => majorana x * acc) 1 := by
              simp only [Matrix.mul_assoc]
          _ = -(majorana b * (majorana a * t.foldr (fun x acc => majorana x * acc) 1)) := by
              rw [majorana_mul_ne_b2 hab_ne, Matrix.neg_mul, Matrix.mul_assoc]
          _ = -(majorana b * (insertSign a t.toFinset • majoranaMonomial (symmDiff t.toFinset {a}))) := by
              rw [ih hndt hpwt]
          _ = (-insertSign a t.toFinset) • (majorana b * majoranaMonomial (symmDiff t.toFinset {a})) := by
              rw [Matrix.mul_smul, neg_smul]
          _ = insertSign a (b :: t).toFinset • majoranaMonomial (symmDiff (b :: t).toFinset {a}) := by
              rw [hsd]
              have hmono_eq : majoranaMonomial (insert b (symmDiff t.toFinset {a})) =
                  majorana b * majoranaMonomial (symmDiff t.toFinset {a}) := by
                unfold majoranaMonomial
                rw [hord_cons, List.foldr_cons]
              rw [hmono_eq]
              congr 1
              simp only [insertSign, hfilt_eq, Finset.card_insert_of_notMem hb_not_filt, pow_succ]
              ring

private lemma majorana_mul_monomial_exact {Λ : Finset Site} {k₀ : ℕ}
    (a : MajoranaIdx Λ k₀) (I : Finset (MajoranaIdx Λ k₀)) :
    majorana a * majoranaMonomial I =
      insertSign a I • majoranaMonomial (symmDiff I {a}) := by
  have htoFin : (majoranaOrderedList I).toFinset = I := by
    ext x
    rw [List.mem_toFinset, (majoranaOrderedList_perm_b2 I).mem_iff, Finset.mem_toList]
  have h := majorana_mul_listProd_sorted a (majoranaOrderedList I)
    (majoranaOrderedList_nodup_b2 I) (majoranaOrderedList_pairwise_b2 I)
  rwa [htoFin] at h

private lemma insertSign_liftModes {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (a : MajoranaIdx S k₀) (I : Finset (MajoranaIdx S k₀)) :
    insertSign (liftMode hS a) (liftModes hS I) = insertSign a I := by
  unfold insertSign
  congr 1
  have hfilt : (liftModes hS I).filter (fun b => majoranaLe b (liftMode hS a) ∧ b ≠ liftMode hS a) =
      (I.filter (fun b => majoranaLe b a ∧ b ≠ a)).image (liftMode hS) := by
    ext x
    simp only [liftModes, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨b, hbI, rfl⟩, hle, hne⟩
      refine ⟨b, ⟨hbI, (liftMode_majoranaLe_iff_b2 hS b a).mp hle,
        fun h => hne (congrArg (liftMode hS) h)⟩, rfl⟩
    · rintro ⟨b, ⟨hbI, hle, hne⟩, rfl⟩
      exact ⟨⟨b, hbI, rfl⟩, (liftMode_majoranaLe_iff_b2 hS b a).mpr hle,
        fun h => hne (liftMode_injective_b2 hS h)⟩
  rw [hfilt, Finset.card_image_of_injective _ (liftMode_injective_b2 hS)]

private lemma liftModes_symmDiff_singleton {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (I : Finset (MajoranaIdx S k₀)) (a : MajoranaIdx S k₀) :
    liftModes hS (symmDiff I {a}) = symmDiff (liftModes hS I) {liftMode hS a} := by
  ext x
  simp only [liftModes, Finset.mem_image, Finset.mem_symmDiff, Finset.mem_singleton]
  constructor
  · rintro ⟨b, ⟨hbI, hba⟩ | ⟨rfl, hba⟩, rfl⟩
    · left; exact ⟨⟨b, hbI, rfl⟩, fun h => hba (liftMode_injective_b2 hS h)⟩
    · right; exact ⟨rfl, fun ⟨c, hcI, hc⟩ => hba (liftMode_injective_b2 hS hc ▸ hcI)⟩
  · rintro (⟨⟨b, hbI, rfl⟩, hne⟩ | ⟨rfl, hnot⟩)
    · exact ⟨b, Or.inl ⟨hbI, fun h => hne (congrArg (liftMode hS) h)⟩, rfl⟩
    · exact ⟨a, Or.inr ⟨rfl, fun haI => hnot ⟨a, haI, rfl⟩⟩, rfl⟩

private lemma embedFerm_mul_monomial_left {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (a : MajoranaIdx S k₀) (I : Finset (MajoranaIdx S k₀)) :
    embedFerm hS (majorana a * majoranaMonomial I) =
      majorana (liftMode hS a) * embedFerm hS (majoranaMonomial I) := by
  rw [majorana_mul_monomial_exact, embedFerm_smul_b2m, embedFerm_majoranaMonomial_b2m,
    embedFerm_majoranaMonomial_b2m, majorana_mul_monomial_exact, insertSign_liftModes,
    liftModes_symmDiff_singleton]

private lemma embedFerm_mul_monomial {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (I J : Finset (MajoranaIdx S k₀)) :
    embedFerm hS (majoranaMonomial I * majoranaMonomial J) =
      embedFerm hS (majoranaMonomial I) * embedFerm hS (majoranaMonomial J) := by
  have hmul : ∀ (a : MajoranaIdx S k₀) (X : ClOp S k₀),
      embedFerm hS (majorana a * X) = majorana (liftMode hS a) * embedFerm hS X := by
    intro a X
    conv_lhs => rw [clOp_monomial_expansion X]
    conv_rhs => rw [clOp_monomial_expansion X]
    rw [Matrix.mul_smul, embedFerm_smul_b2m, embedFerm_smul_b2m, Matrix.mul_smul]
    congr 1
    rw [Matrix.mul_sum, embedFerm_sum_b2m, embedFerm_sum_b2m, Matrix.mul_sum]
    apply Finset.sum_congr rfl; intro K _
    rw [Matrix.mul_smul, embedFerm_smul_b2m, embedFerm_smul_b2m, Matrix.mul_smul,
      embedFerm_mul_monomial_left]
  rw [embedFerm_majoranaMonomial_b2m hS I]
  unfold majoranaMonomial
  rw [majoranaOrderedList_liftModes_b2 hS I]
  generalize majoranaOrderedList I = L
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.foldr_cons, Matrix.mul_assoc]
    rw [hmul, ih]

private lemma embedFerm_mul_b2m {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) (A B : ClOp S k₀) :
    embedFerm hS (A * B) = embedFerm hS A * embedFerm hS B := by
  conv_lhs => rw [clOp_monomial_expansion A, clOp_monomial_expansion B]
  conv_rhs => rw [clOp_monomial_expansion A, clOp_monomial_expansion B]
  rw [Matrix.smul_mul, Matrix.mul_smul, embedFerm_smul_b2m, embedFerm_smul_b2m,
    embedFerm_smul_b2m, embedFerm_smul_b2m, Matrix.smul_mul, Matrix.mul_smul]
  congr 2
  rw [Matrix.sum_mul, embedFerm_sum_b2m, embedFerm_sum_b2m, Matrix.sum_mul]
  apply Finset.sum_congr rfl; intro I _
  rw [Matrix.mul_sum, embedFerm_sum_b2m, embedFerm_sum_b2m, Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro J _
  rw [Matrix.smul_mul, Matrix.mul_smul, embedFerm_smul_b2m, embedFerm_smul_b2m,
    embedFerm_smul_b2m, embedFerm_smul_b2m, Matrix.smul_mul, Matrix.mul_smul, embedFerm_mul_monomial]

private lemma embedFerm_conjTranspose {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) (A : ClOp S k₀) :
    embedFerm hS Aᴴ = (embedFerm hS A)ᴴ := by
  have hmono : ∀ I : Finset (MajoranaIdx S k₀),
      embedFerm hS (majoranaMonomial I)ᴴ = (embedFerm hS (majoranaMonomial I))ᴴ := by
    intro I
    rw [embedFerm_majoranaMonomial_b2m]
    unfold majoranaMonomial
    rw [majoranaOrderedList_liftModes_b2 hS I]
    generalize majoranaOrderedList I = L
    induction L with
    | nil => simp [embedFerm_one_b2m]
    | cons a t ih =>
      simp only [List.map_cons, List.foldr_cons, Matrix.conjTranspose_mul,
        (majorana_isHermitian _).eq, embedFerm_mul_b2m, embedFerm_majorana_b2m, ih]
  have hA := clOp_monomial_expansion A
  nth_rw 1 [hA]
  nth_rw 2 [hA]
  rw [Matrix.conjTranspose_smul, embedFerm_smul_b2m, embedFerm_smul_b2m, Matrix.conjTranspose_smul]
  apply congrArg (star (((2 : ℂ) ^ (k₀ * S.card))⁻¹) • ·)
  have hsum_h : ∀ (s : Finset (Finset (MajoranaIdx S k₀))) (f : Finset (MajoranaIdx S k₀) → ClOp S k₀),
      (∀ I ∈ s, embedFerm hS (f I)ᴴ = (embedFerm hS (f I))ᴴ) →
      embedFerm hS (∑ I ∈ s, f I)ᴴ = (embedFerm hS (∑ I ∈ s, f I))ᴴ := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp [embedFerm_zero]
    | insert I s hIs ih =>
      simp only [Finset.sum_insert hIs, Matrix.conjTranspose_add, embedFerm_add_b2m]
      rw [hf I (Finset.mem_insert_self I s), ih (fun J hJ => hf J (Finset.mem_insert_of_mem hJ))]
  apply hsum_h
  intro I _
  rw [Matrix.conjTranspose_smul, embedFerm_smul_b2m, embedFerm_smul_b2m, Matrix.conjTranspose_smul, hmono]

private lemma embedFerm_posSemidef {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    {A : ClOp S k₀} (hA : A.PosSemidef) :
    (embedFerm hS A).PosSemidef := by
  let B := CFC.sqrt A
  have hB_psd : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hA_eq : A = Bᴴ * B := by
    rw [hB_psd.isHermitian.eq]
    exact (CFC.sqrt_mul_sqrt_self A hA.nonneg).symm
  rw [hA_eq, embedFerm_mul_b2m, embedFerm_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma embedFerm_posDef {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    {A : ClOp S k₀} (hA : A.PosDef) :
    (embedFerm hS A).PosDef := by
  have hpsd := embedFerm_posSemidef hS hA.posSemidef
  obtain ⟨hri, _⟩ := posDef_mul_inv_self_b2 hA
  have hunit : IsUnit (embedFerm hS A) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hmul : (embedFerm hS A).det * (embedFerm hS A⁻¹).det = 1 := by
      rw [← Matrix.det_mul, ← embedFerm_mul_b2m, hri, embedFerm_one_b2m, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hmul)
  exact hpsd.posDef_iff_isUnit.mpr hunit

private lemma embedFerm_isFermSupportedOn_b2m {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (A : ClOp S k₀) :
    IsFermSupportedOn S (embedFerm hS A) := by
  unfold embedFerm IsFermSupportedOn
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro I _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  have hsub : liftModes hS I ⊆ modesOf Λ k₀ S := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨b, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.1.1.2⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨liftModes hS I, Finset.mem_powerset.mpr hsub, rfl⟩)

private lemma embedFerm_isParityEven_b2m {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    {A : ClOp S k₀} (hE : IsParityEven A) :
    IsParityEven (embedFerm hS A) := by
  have hodd_zero : ∀ I : Finset (MajoranaIdx S k₀), Odd I.card →
      ((majoranaMonomial I)ᴴ * A).trace = 0 := by
    intro I hodd
    have hP2 : parityOp (Λ := S) (k₀ := k₀) * parityOp = 1 := parityOp_sq_b2
    have hPherm : (parityOp (Λ := S) (k₀ := k₀)).IsHermitian := parityOp_isHermitian_b2
    have h1 : parityOp * ((majoranaMonomial I)ᴴ * A) * parityOp =
        -((majoranaMonomial I)ᴴ * A) := by
      have hconj : parityOp * ((majoranaMonomial I)ᴴ * A) * parityOp =
          (parityOp * majoranaMonomial I * parityOp)ᴴ * (parityOp * A * parityOp) := by
        simp only [Matrix.conjTranspose_mul, hPherm.eq, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc parityOp parityOp, hP2, Matrix.one_mul]
      have hPA : parityOp * A * parityOp = A := by
        rw [hE, Matrix.mul_assoc, hP2, Matrix.mul_one]
      rw [hconj, parityOp_conj_monomial I, hPA, Matrix.conjTranspose_smul, hodd.neg_one_pow,
        star_neg, star_one, neg_one_smul, Matrix.neg_mul]
    have htr : ((majoranaMonomial I)ᴴ * A).trace = -((majoranaMonomial I)ᴴ * A).trace := by
      calc ((majoranaMonomial I)ᴴ * A).trace
          = ((parityOp * parityOp) * ((majoranaMonomial I)ᴴ * A)).trace := by
            rw [hP2, Matrix.one_mul]
        _ = (parityOp * ((majoranaMonomial I)ᴴ * A) * parityOp).trace := by
            rw [Matrix.mul_assoc parityOp parityOp, Matrix.trace_mul_comm]
        _ = (-((majoranaMonomial I)ᴴ * A)).trace := by rw [h1]
        _ = -((majoranaMonomial I)ᴴ * A).trace := Matrix.trace_neg _
    have h2 : (2 : ℂ) * ((majoranaMonomial I)ᴴ * A).trace = 0 := by linear_combination htr
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  unfold embedFerm
  apply isParityEven_smul_b2
  apply isParityEven_sum_b2
  intro I _
  by_cases hev : Even I.card
  · apply isParityEven_smul_b2
    have hev' : Even (liftModes hS I).card := by
      rwa [liftModes, Finset.card_image_of_injective _ (liftMode_injective_b2 hS)]
    have hP2 : parityOp (Λ := Λ) (k₀ := k₀) * parityOp = 1 := parityOp_sq_b2
    have hconj := parityOp_conj_monomial (liftModes hS I)
    rw [hev'.neg_one_pow, one_smul] at hconj
    unfold IsParityEven
    calc parityOp * majoranaMonomial (liftModes hS I)
        = (parityOp * majoranaMonomial (liftModes hS I) * parityOp) * parityOp := by
          rw [Matrix.mul_assoc, hP2, Matrix.mul_one]
      _ = majoranaMonomial (liftModes hS I) * parityOp := by rw [hconj]
  · rw [hodd_zero I (Nat.not_even_iff_odd.mp hev), zero_smul]
    simp [IsParityEven]

private lemma embedFerm_cfc_sqrt {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    {A : ClOp S k₀} (hA : A.PosSemidef) :
    embedFerm hS (CFC.sqrt A) = CFC.sqrt (embedFerm hS A) := by
  have hS_psd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hE_psd : (embedFerm hS (CFC.sqrt A)).PosSemidef := embedFerm_posSemidef hS hS_psd
  have hsq : embedFerm hS (CFC.sqrt A) * embedFerm hS (CFC.sqrt A) = embedFerm hS A := by
    rw [← embedFerm_mul_b2m, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  rw [← hsq, CFC.sqrt_mul_self (embedFerm hS (CFC.sqrt A)) hE_psd.nonneg]

private lemma embedFerm_matExp_b2m {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) (A : ClOp S k₀) :
    embedFerm hS (matExp A) = matExp (embedFerm hS A) := by
  let φL : ClOp S k₀ →ₗ[ℂ] ClOp Λ k₀ :=
    { toFun := embedFerm hS
      map_add' := embedFerm_add_b2m hS
      map_smul' := embedFerm_smul_b2m hS }
  let φCLM : ClOp S k₀ →L[ℂ] ClOp Λ k₀ := φL.toContinuousLinearMap
  have hpow : ∀ k : ℕ, embedFerm hS (A ^ k) = (embedFerm hS A) ^ k := by
    intro k; induction k with
    | zero => simp [embedFerm_one_b2m]
    | succ k ih => rw [pow_succ, pow_succ, embedFerm_mul_b2m, ih]
  have hsumA : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) A
  unfold matExp
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  dsimp only
  change φCLM (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • A ^ n) = _
  rw [φCLM.map_tsum hsumA]
  refine tsum_congr fun n => ?_
  change embedFerm hS (((n.factorial : ℂ)⁻¹) • A ^ n) = _
  rw [embedFerm_smul_b2m, hpow]

private lemma restrictFermOp_eq_smul_fermPartialTrace {Λ S : Finset Site} {k₀ : ℕ}
    (hS : S ⊆ Λ) (X : ClOp Λ k₀) :
    restrictFermOp hS X = ((2 : ℂ) ^ (k₀ * (Λ \ S).card))⁻¹ • fermPartialTrace hS X := by
  unfold restrictFermOp fermPartialTrace
  rw [smul_smul]
  congr 1
  have hcard : (Λ \ S).card + S.card = Λ.card := Finset.card_sdiff_add_card_eq_card hS
  rw [← mul_inv, ← pow_add, ← mul_add, hcard]

private lemma restrictFermOp_embedFerm {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (A : ClOp S k₀) :
    restrictFermOp hS (embedFerm hS A) = A := by
  have hneS : (2 : ℂ) ^ (k₀ * S.card) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hneL : (2 : ℂ) ^ (k₀ * Λ.card) ≠ 0 := pow_ne_zero _ (by norm_num)
  conv_rhs => rw [clOp_monomial_expansion A]
  unfold restrictFermOp
  rw [Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro I _
  rw [smul_smul, smul_smul]
  congr 1
  unfold embedFerm
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single I]
  · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      majoranaMonomial_trace_ortho]
    simp only [↓reduceIte]
    field_simp [hneS, hneL]
  · intro J _ hJI
    have hne : liftModes hS I ≠ liftModes hS J := by
      intro heq
      apply hJI
      ext a
      have := congrArg (fun T => liftMode hS a ∈ T) heq
      simp only [liftModes, Finset.mem_image] at this
      constructor
      · intro ha; obtain ⟨b, hb, hba⟩ := this.mpr ⟨a, ha, rfl⟩
        exact liftMode_injective_b2 hS hba ▸ hb
      · intro ha; obtain ⟨b, hb, hba⟩ := this.mp ⟨a, ha, rfl⟩
        exact liftMode_injective_b2 hS hba ▸ hb
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, majoranaMonomial_trace_ortho]
    simp only [hne, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ I)) h

private lemma isFermSupportedOn_trace_zero_b2 {Λ : Finset Site} {k₀ : ℕ}
    {S : Finset Site} {X : ClOp Λ k₀} (hSX : IsFermSupportedOn S X)
    {I : Finset (MajoranaIdx Λ k₀)} (hI : ¬ I ⊆ modesOf Λ k₀ S) :
    ((majoranaMonomial I)ᴴ * X).trace = 0 := by
  unfold IsFermSupportedOn at hSX
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hSX
  · intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨J, hJ, rfl⟩
    have hIJ : I ≠ J := fun heq => hI (heq ▸ Finset.mem_powerset.mp hJ)
    simp only [majoranaMonomial_trace_ortho, hIJ, ↓reduceIte]
  · simp
  · intro x y _ _ hx hy; rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
  · intro c x _ hx; rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

private lemma embedFerm_restrictFermOp {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    {X : ClOp Λ k₀} (hSupp : IsFermSupportedOn S X) :
    embedFerm hS (restrictFermOp hS X) = X := by
  have hneS : (2 : ℂ) ^ (k₀ * S.card) ≠ 0 := pow_ne_zero _ (by norm_num)
  conv_rhs => rw [clOp_monomial_expansion X]
  unfold embedFerm restrictFermOp
  have hinner : ∀ I ∈ (Finset.univ : Finset (MajoranaIdx S k₀)).powerset,
      ((majoranaMonomial I)ᴴ *
        (((2 : ℂ) ^ (k₀ * Λ.card))⁻¹ •
          ∑ J ∈ (Finset.univ : Finset (MajoranaIdx S k₀)).powerset,
            ((majoranaMonomial (liftModes hS J))ᴴ * X).trace • majoranaMonomial J)).trace =
      ((2 : ℂ) ^ (k₀ * Λ.card))⁻¹ * ((2 : ℂ) ^ (k₀ * S.card)) *
        ((majoranaMonomial (liftModes hS I))ᴴ * X).trace := by
    intro I hI
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single I]
    · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        majoranaMonomial_trace_ortho]
      simp only [↓reduceIte]
      ring
    · intro J _ hne
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, majoranaMonomial_trace_ortho]
      simp only [Ne.symm hne, ↓reduceIte, mul_zero]
    · intro h; exact absurd hI h
  rw [Finset.sum_congr rfl (fun I hI => by rw [hinner I hI])]
  have hpull : ((2 : ℂ) ^ (k₀ * S.card))⁻¹ •
      ∑ I ∈ (Finset.univ : Finset (MajoranaIdx S k₀)).powerset,
        (((2 : ℂ) ^ (k₀ * Λ.card))⁻¹ * (2 : ℂ) ^ (k₀ * S.card) *
          ((majoranaMonomial (liftModes hS I))ᴴ * X).trace) • majoranaMonomial (liftModes hS I) =
      ((2 : ℂ) ^ (k₀ * Λ.card))⁻¹ •
        ∑ I ∈ (Finset.univ : Finset (MajoranaIdx S k₀)).powerset,
          ((majoranaMonomial (liftModes hS I))ᴴ * X).trace • majoranaMonomial (liftModes hS I) := by
    rw [Finset.smul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro I _
    rw [smul_smul, smul_smul]
    congr 1; field_simp [hneS]
  rw [hpull]
  congr 1
  symm
  rw [← Finset.sum_subset (Finset.powerset_mono.mpr (Finset.subset_univ (modesOf Λ k₀ S)))]
  · symm
    refine Finset.sum_nbij (fun I => liftModes hS I) ?_ ?_ ?_ ?_
    · intro I _
      rw [Finset.mem_powerset]
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨b, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.1.1.2⟩
    · intro I _ J _ heq
      ext a
      have := congrArg (fun T => liftMode hS a ∈ T) heq
      simp only [liftModes, Finset.mem_image] at this
      constructor
      · intro ha; obtain ⟨b, hb, hba⟩ := this.mp ⟨a, ha, rfl⟩
        exact liftMode_injective_b2 hS hba ▸ hb
      · intro ha; obtain ⟨b, hb, hba⟩ := this.mpr ⟨a, ha, rfl⟩
        exact liftMode_injective_b2 hS hba ▸ hb
    · intro K hK
      have hKsub : K ⊆ modesOf Λ k₀ S := Finset.mem_powerset.mp hK
      let I : Finset (MajoranaIdx S k₀) :=
        Finset.univ.filter fun b => liftMode hS b ∈ K
      refine ⟨I, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      ext a
      simp only [liftModes, I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨b, hbK, rfl⟩; exact hbK
      · intro haK
        have haS : (a.1.1 : Site) ∈ S := (Finset.mem_filter.mp (hKsub haK)).2
        rcases a with ⟨⟨⟨ax, hax⟩, ai⟩, as⟩
        exact ⟨((⟨ax, haS⟩, ai), as), haK, rfl⟩
    · intro I _; rfl
  · intro K _ hK
    rw [Finset.mem_powerset] at hK
    rw [isFermSupportedOn_trace_zero_b2 hSupp hK, zero_smul]

private lemma restrictFermOp_posSemidef {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    {X : ClOp Λ k₀} (hX : X.PosSemidef) :
    (restrictFermOp hS X).PosSemidef := by
  rw [restrictFermOp_eq_smul_fermPartialTrace]
  have h1 := (fermPartialTrace_posSemidef_and_even hS X).1 hX
  let r : ℝ := ((2 : ℝ) ^ (k₀ * (Λ \ S).card))⁻¹
  have hsc : ((2 : ℂ) ^ (k₀ * (Λ \ S).card))⁻¹ = (r : ℂ) := by
    simp only [r, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
  have hpos : 0 < r := inv_pos.mpr (pow_pos (by norm_num) _)
  rw [hsc]
  exact h1.smul (Complex.nonneg_iff.mpr ⟨le_of_lt hpos, rfl⟩)

private lemma restrictFermOp_posDef {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    {X : ClOp Λ k₀} (hX : X.PosDef) :
    (restrictFermOp hS X).PosDef := by
  rw [restrictFermOp_eq_smul_fermPartialTrace]
  have h1 := (fermPartialTrace_posSemidef_and_even hS X).2.1 hX
  let r : ℝ := ((2 : ℝ) ^ (k₀ * (Λ \ S).card))⁻¹
  have hsc : ((2 : ℂ) ^ (k₀ * (Λ \ S).card))⁻¹ = (r : ℂ) := by
    simp only [r, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
  have hpos : 0 < r := inv_pos.mpr (pow_pos (by norm_num) _)
  rw [hsc]
  exact posDef_smul_pos h1 hpos

private lemma restrictFermOp_isParityEven {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    {X : ClOp Λ k₀} (hE : IsParityEven X) :
    IsParityEven (restrictFermOp hS X) := by
  rw [restrictFermOp_eq_smul_fermPartialTrace]
  exact isParityEven_smul_b2 _ ((fermPartialTrace_posSemidef_and_even hS X).2.2 hE)

private lemma restrictFermOp_isHermitian {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    {X : ClOp Λ k₀} (hH : X.IsHermitian) :
    (restrictFermOp hS X).IsHermitian := by
  have hpos := hermitian_loewner_bounds hH
  have h1 : (X + ((opNorm X : ℝ) : ℂ) • (1 : ClOp Λ k₀)).PosSemidef := by
    have := hpos.1
    unfold loewnerLe at this
    rwa [show (-opNorm X : ℝ) = -(opNorm X) from rfl, Complex.ofReal_neg, neg_smul, sub_neg_eq_add] at this
  have hr1 : (restrictFermOp hS (X + ((opNorm X : ℝ) : ℂ) • (1 : ClOp Λ k₀))).IsHermitian :=
    (restrictFermOp_posSemidef hS h1).isHermitian
  have hlin : restrictFermOp hS (X + ((opNorm X : ℝ) : ℂ) • (1 : ClOp Λ k₀)) =
      restrictFermOp hS X + ((opNorm X : ℝ) : ℂ) • (1 : ClOp S k₀) := by
    have hadd : ∀ A B : ClOp Λ k₀, restrictFermOp hS (A + B) = restrictFermOp hS A + restrictFermOp hS B := by
      intro A B; simp only [restrictFermOp, Matrix.mul_add, Matrix.trace_add, add_smul,
        Finset.sum_add_distrib, smul_add]
    have hsmul : ∀ (c : ℂ) (A : ClOp Λ k₀), restrictFermOp hS (c • A) = c • restrictFermOp hS A := by
      intro c A; unfold restrictFermOp
      simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      rw [smul_comm]
    have hone : restrictFermOp hS (1 : ClOp Λ k₀) = 1 := by
      rw [← embedFerm_one_b2m hS, restrictFermOp_embedFerm]
    rw [hadd, hsmul, hone]
  rw [hlin] at hr1
  have heq : restrictFermOp hS X =
      (restrictFermOp hS X + ((opNorm X : ℝ) : ℂ) • (1 : ClOp S k₀)) -
      ((opNorm X : ℝ) : ℂ) • (1 : ClOp S k₀) := by abel
  rw [heq]
  change ((restrictFermOp hS X + ((opNorm X : ℝ) : ℂ) • (1 : ClOp S k₀)) -
      ((opNorm X : ℝ) : ℂ) • (1 : ClOp S k₀))ᴴ = _
  rw [Matrix.conjTranspose_sub, hr1.eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    RCLike.star_def, Complex.conj_ofReal]

private lemma opNorm_le_of_conjTranspose_mul_loewner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : loewnerLe (Aᴴ * A) (((C ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))) :
    opNorm A ≤ C := by
  apply opNorm_le_of_euclidean_b2 A hC
  intro x
  let v : ι → ℂ := WithLp.equiv 2 (ι → ℂ) x
  have hquad : 0 ≤ (star v ⬝ᵥ ((((C ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Aᴴ * A) *ᵥ v)).re :=
    h.re_dotProduct_nonneg v
  have h1 : (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)).re = ‖(Matrix.toEuclideanLin A) x‖ ^ 2 := by
    have haa : star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    rw [haa]
    have hnorm : ((‖(Matrix.toEuclideanLin A) x‖ ^ 2 : ℝ) : ℂ) = star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Complex.conj_mul']; push_cast; rfl
    rw [← hnorm, Complex.ofReal_re]
  have h2 : (star v ⬝ᵥ ((1 : Matrix ι ι ℂ) *ᵥ v)).re = ‖x‖ ^ 2 := by
    have hnorm : ((‖x‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Complex.conj_mul']; push_cast; rfl
    rw [Matrix.one_mulVec, ← hnorm, Complex.ofReal_re]
  have h3 : (star v ⬝ᵥ ((((C ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Aᴴ * A) *ᵥ v)).re =
      C ^ 2 * ‖x‖ ^ 2 - ‖(Matrix.toEuclideanLin A) x‖ ^ 2 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      h1, h2]
  rw [h3] at hquad
  have hsq : ‖(Matrix.toEuclideanLin A) x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [mul_pow]; linarith
  nlinarith [norm_nonneg ((Matrix.toEuclideanLin A) x), mul_nonneg hC (norm_nonneg x)]

private lemma opNorm_le_opNorm_embedFerm {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (A : ClOp S k₀) :
    opNorm A ≤ opNorm (embedFerm hS A) := by
  have hpsd_E : ((embedFerm hS A)ᴴ * embedFerm hS A).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self _
  have hnorm_sq : opNorm ((embedFerm hS A)ᴴ * embedFerm hS A) ≤ (opNorm (embedFerm hS A)) ^ 2 := by
    calc opNorm ((embedFerm hS A)ᴴ * embedFerm hS A)
        ≤ opNorm (embedFerm hS A)ᴴ * opNorm (embedFerm hS A) := opNorm_mul_le _ _
      _ = (opNorm (embedFerm hS A)) ^ 2 := by rw [opNorm_conjTranspose, sq]
  have hle_E : loewnerLe ((embedFerm hS A)ᴴ * embedFerm hS A)
      (((opNorm (embedFerm hS A) ^ 2 : ℝ) : ℂ) • (1 : ClOp Λ k₀)) :=
    loewnerLe_trans (hermitian_loewner_bounds hpsd_E.isHermitian).2
      (loewnerLe_smul_self_mono Matrix.PosSemidef.one hnorm_sq)
  have hdiff_psd : ((((opNorm (embedFerm hS A) ^ 2 : ℝ) : ℂ) • (1 : ClOp Λ k₀)) -
      (embedFerm hS A)ᴴ * embedFerm hS A).PosSemidef := hle_E
  have hrest := restrictFermOp_posSemidef hS hdiff_psd
  have hsub_eq : restrictFermOp hS ((((opNorm (embedFerm hS A) ^ 2 : ℝ) : ℂ) • (1 : ClOp Λ k₀)) -
      (embedFerm hS A)ᴴ * embedFerm hS A) =
      (((opNorm (embedFerm hS A) ^ 2 : ℝ) : ℂ) • (1 : ClOp S k₀)) - Aᴴ * A := by
    have hsub : ∀ X Y : ClOp Λ k₀, restrictFermOp hS (X - Y) = restrictFermOp hS X - restrictFermOp hS Y := by
      intro X Y; simp only [restrictFermOp, Matrix.mul_sub, Matrix.trace_sub, sub_smul,
        Finset.sum_sub_distrib, smul_sub]
    have hsmul : ∀ (c : ℂ) (X : ClOp Λ k₀), restrictFermOp hS (c • X) = c • restrictFermOp hS X := by
      intro c X; unfold restrictFermOp
      simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      rw [smul_comm]
    rw [hsub, hsmul, ← embedFerm_conjTranspose, ← embedFerm_mul_b2m, restrictFermOp_embedFerm,
      ← embedFerm_one_b2m hS, restrictFermOp_embedFerm]
  rw [hsub_eq] at hrest
  exact opNorm_le_of_conjTranspose_mul_loewner (opNorm_nonneg _) hrest

private lemma opNorm_restrictFermOp_le_of_supp {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    {X : ClOp Λ k₀} (hSupp : IsFermSupportedOn S X) :
    opNorm (restrictFermOp hS X) ≤ opNorm X := by
  have h := opNorm_le_opNorm_embedFerm hS (restrictFermOp hS X)
  rwa [embedFerm_restrictFermOp hS hSupp] at h

private lemma embedFerm_comp {Λ T S : Finset Site} {k₀ : ℕ} (hST : S ⊆ T) (hTΛ : T ⊆ Λ)
    (A : ClOp S k₀) :
    embedFerm hTΛ (embedFerm hST A) = embedFerm (hST.trans hTΛ) A := by
  conv_lhs => rw [clOp_monomial_expansion A]
  conv_rhs => rw [clOp_monomial_expansion A]
  simp only [embedFerm_smul_b2m, embedFerm_sum_b2m, embedFerm_majoranaMonomial_b2m]
  congr 1; apply Finset.sum_congr rfl; intro I _; congr 2
  ext a
  simp only [liftModes, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨b, hbI, rfl⟩, rfl⟩; exact ⟨b, hbI, rfl⟩
  · rintro ⟨b, hbI, rfl⟩; exact ⟨liftMode hST b, ⟨b, hbI, rfl⟩, rfl⟩

private lemma fermPartialTrace_embedFerm {T D K : Finset Site} {k₀ : ℕ}
    (hKD : K ⊆ D) (hDT : D ⊆ T) (W : ClOp D k₀) :
    fermPartialTrace (hKD.trans hDT) (embedFerm hDT W) =
      ((2 : ℂ) ^ (k₀ * (T \ D).card)) • fermPartialTrace hKD W := by
  have hneD : (2 : ℂ) ^ (k₀ * D.card) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hcard : D.card + (T \ D).card = T.card := by
    have := Finset.card_sdiff_add_card_eq_card hDT; omega
  unfold fermPartialTrace
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro I _
  rw [smul_smul]
  congr 1
  have hlift_eq : liftModes (hKD.trans hDT) I = liftModes hDT (liftModes hKD I) := by
    ext a; simp only [liftModes, Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact ⟨liftMode hKD b, ⟨b, hb, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨b, hb, rfl⟩
  rw [hlift_eq]
  unfold embedFerm
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum,
    Finset.sum_eq_single (liftModes hKD I)]
  · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      majoranaMonomial_trace_ortho]
    simp only [↓reduceIte]
    have hpow : (2 : ℂ) ^ (k₀ * T.card) = (2 : ℂ) ^ (k₀ * D.card) * (2 : ℂ) ^ (k₀ * (T \ D).card) := by
      rw [← pow_add, ← mul_add, hcard]
    rw [hpow]
    field_simp [hneD]
  · intro J _ hne
    have hne' : liftModes hDT (liftModes hKD I) ≠ liftModes hDT J := by
      intro heq
      apply hne
      ext a
      have hmem : liftMode hDT a ∈ (liftModes hKD I).image (liftMode hDT) ↔
          liftMode hDT a ∈ J.image (liftMode hDT) := by
        change liftMode hDT a ∈ liftModes hDT (liftModes hKD I) ↔ liftMode hDT a ∈ liftModes hDT J
        rw [heq]
      simp only [Finset.mem_image] at hmem
      constructor
      · intro ha; obtain ⟨b, hb, hba⟩ := hmem.mpr ⟨a, ha, rfl⟩
        exact liftMode_injective_b2 hDT hba ▸ hb
      · intro ha; obtain ⟨b, hb, hba⟩ := hmem.mp ⟨a, ha, rfl⟩
        exact liftMode_injective_b2 hDT hba ▸ hb
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, majoranaMonomial_trace_ortho]
    simp only [hne', ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ _)) h

private lemma isFermSupportedOn_mono_b2m {Λ : Finset Site} {k₀ : ℕ}
    {S₁ S₂ : Finset Site} (hSub : S₁ ⊆ S₂) {X : ClOp Λ k₀} (hX : IsFermSupportedOn S₁ X) :
    IsFermSupportedOn S₂ X := by
  unfold IsFermSupportedOn at hX ⊢
  refine Submodule.span_mono ?_ hX
  intro x hx
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨I, hI, rfl⟩
  have hIsub : I ⊆ modesOf Λ k₀ S₂ := fun a ha =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSub (Finset.mem_filter.mp (Finset.mem_powerset.mp hI ha)).2⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨I, Finset.mem_powerset.mpr hIsub, rfl⟩)

private lemma isFermSupportedOn_mul_b2m {Λ : Finset Site} {k₀ : ℕ}
    {S : Finset Site} (hS : S ⊆ Λ) {X Y : ClOp Λ k₀}
    (hX : IsFermSupportedOn S X) (hY : IsFermSupportedOn S Y) :
    IsFermSupportedOn S (X * Y) := by
  rw [← embedFerm_restrictFermOp hS hX, ← embedFerm_restrictFermOp hS hY, ← embedFerm_mul_b2m]
  exact embedFerm_isFermSupportedOn_b2m hS _

private lemma prodFermContacts_smul_at {K : Finset Site} {p k₀ : ℕ} {Ki : Fin p → Finset Site}
    (hKi : ∀ i : Fin p, Ki i ⊆ K) (f : (i : Fin p) → ClOp (Ki i) k₀)
    (i₀ : Fin p) (c : ℂ) :
    prodFermContacts hKi (fun i => if i = i₀ then c • f i else f i) =
      c • prodFermContacts hKi f := by
  have hpull : ∀ (L : List (Fin p)), L.Nodup → i₀ ∈ L →
      L.foldr (fun i acc => embedFerm (hKi i) (if i = i₀ then c • f i else f i) * acc) 1 =
        c • L.foldr (fun i acc => embedFerm (hKi i) (f i) * acc) 1 := by
    intro L
    induction L with
    | nil => intro _ h; simp at h
    | cons i t ih =>
      intro hnd hmem
      rcases List.nodup_cons.mp hnd with ⟨hit, hndt⟩
      rcases List.mem_cons.mp hmem with rfl | hmemt
      · have ht_eq : ∀ (s : List (Fin p)), i₀ ∉ s →
            s.foldr (fun j acc => embedFerm (hKi j) (if j = i₀ then c • f j else f j) * acc) 1 =
              s.foldr (fun j acc => embedFerm (hKi j) (f j) * acc) 1 := by
          intro s
          induction s with
          | nil => intro _; simp only [List.foldr_nil]
          | cons j r ihr =>
            intro hnot
            have hji : j ≠ i₀ := fun h => hnot (h ▸ List.mem_cons_self)
            have hir : i₀ ∉ r := fun h => hnot (List.mem_cons_of_mem j h)
            simp only [List.foldr_cons, hji, ↓reduceIte, ihr hir]
        simp only [List.foldr_cons, ↓reduceIte, embedFerm_smul_b2m, Matrix.smul_mul, ht_eq t hit]
      · have hii₀ : i ≠ i₀ := fun h => hit (h ▸ hmemt)
        simp only [List.foldr_cons, hii₀, ↓reduceIte, ih hndt hmemt, Matrix.mul_smul]
  exact hpull (List.finRange p) (List.nodup_finRange p) (List.mem_finRange i₀)

/-! ## Section 3: Peeling Tail Sum, Telescoping Product, and Part (1) Proof -/

private lemma sum_sq_exp_tail_le {c₂ c : ℝ} (hc₂ : 0 < c₂) (hc : c ≤ c₂ / 4)
    (g D_max : ℕ) :
    ∑ s ∈ Finset.Icc g D_max, (s : ℝ) ^ 2 * Real.exp (-c₂ * (s : ℝ) / 2) ≤
      ((128 / c₂ ^ 2) * (1 - Real.exp (-(c₂ / 8)))⁻¹) * Real.exp (-c * (g : ℝ)) := by
  have hq_lt : Real.exp (-(c₂ / 8)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q_pos : 0 < 1 - Real.exp (-(c₂ / 8)) := by linarith
  have hterm : ∀ s ∈ Finset.Icc g D_max,
      (s : ℝ) ^ 2 * Real.exp (-c₂ * (s : ℝ) / 2) ≤
      (128 / c₂ ^ 2) * Real.exp (-c * (g : ℝ)) * (Real.exp (-(c₂ / 8))) ^ s := by
    intro s hs
    have hgs : (g : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hs).1
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    let u : ℝ := (c₂ / 8) * (s : ℝ)
    have hu0 : 0 ≤ u := by positivity
    have hsum3 : u ^ 2 / 2 ≤ Real.exp u := by
      have h := Real.sum_le_exp_of_nonneg hu0 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hu_bound : (s : ℝ) ^ 2 * Real.exp (-u) ≤ 128 / c₂ ^ 2 := by
      have h1 : u ^ 2 / 2 * Real.exp (-u) ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_right hsum3 (le_of_lt (Real.exp_pos (-u)))
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
        exact hm
      have hu2 : u ^ 2 / 2 = (c₂ ^ 2 / 128) * (s : ℝ) ^ 2 := by simp only [u]; ring
      rw [hu2] at h1
      have hc2_pos : 0 < c₂ ^ 2 := sq_pos_of_pos hc₂
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 128 / c₂ ^ 2 by positivity)
      have hcancel : (128 / c₂ ^ 2) * ((c₂ ^ 2 / 128) * (s : ℝ) ^ 2 * Real.exp (-u)) =
          (s : ℝ) ^ 2 * Real.exp (-u) := by field_simp [ne_of_gt hc2_pos]
      linarith
    have hsplit_exp : Real.exp (-c₂ * (s : ℝ) / 2) =
        Real.exp (-u) * Real.exp (-(c₂ / 4) * (s : ℝ)) * Real.exp (-u) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; simp only [u]; ring
    have hdecay : Real.exp (-(c₂ / 4) * (s : ℝ)) ≤ Real.exp (-c * (g : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hg0 : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
      nlinarith
    have hpow_u : Real.exp (-u) = (Real.exp (-(c₂ / 8))) ^ s := by
      rw [← Real.exp_natCast_mul]; congr 1; simp only [u]; ring
    rw [hsplit_exp, ← mul_assoc, ← mul_assoc]
    nth_rw 2 [hpow_u]
    have hprod1 : (s : ℝ) ^ 2 * Real.exp (-u) * Real.exp (-(c₂ / 4) * (s : ℝ)) ≤
        (128 / c₂ ^ 2) * Real.exp (-c * (g : ℝ)) :=
      mul_le_mul hu_bound hdecay (le_of_lt (Real.exp_pos _)) (by positivity)
    exact mul_le_mul_of_nonneg_right hprod1 (by positivity)
  calc ∑ s ∈ Finset.Icc g D_max, (s : ℝ) ^ 2 * Real.exp (-c₂ * (s : ℝ) / 2)
      ≤ ∑ s ∈ Finset.Icc g D_max,
          (128 / c₂ ^ 2) * Real.exp (-c * (g : ℝ)) * (Real.exp (-(c₂ / 8))) ^ s :=
        Finset.sum_le_sum hterm
    _ = ((128 / c₂ ^ 2) * Real.exp (-c * (g : ℝ))) *
        ∑ s ∈ Finset.Icc g D_max, (Real.exp (-(c₂ / 8))) ^ s := by
        rw [← Finset.mul_sum]
    _ ≤ ((128 / c₂ ^ 2) * Real.exp (-c * (g : ℝ))) *
        ∑ s ∈ Finset.range (D_max + 1), (Real.exp (-(c₂ / 8))) ^ s := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro s hs
          rw [Finset.mem_range]
          have := (Finset.mem_Icc.mp hs).2
          omega
        · intro s _ _; positivity
    _ ≤ ((128 / c₂ ^ 2) * Real.exp (-c * (g : ℝ))) * (1 - Real.exp (-(c₂ / 8)))⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [geom_sum_eq (ne_of_lt hq_lt)]
        have hrew : ((Real.exp (-(c₂ / 8))) ^ (D_max + 1) - 1) / (Real.exp (-(c₂ / 8)) - 1) =
            (1 - (Real.exp (-(c₂ / 8))) ^ (D_max + 1)) / (1 - Real.exp (-(c₂ / 8))) := by
          have hne : 1 - Real.exp (-(c₂ / 8)) ≠ 0 := ne_of_gt h1q_pos
          have hne' : Real.exp (-(c₂ / 8)) - 1 ≠ 0 := by linarith
          field_simp [hne, hne']; ring
        rw [hrew, div_eq_mul_inv]
        have h1 : 1 - (Real.exp (-(c₂ / 8))) ^ (D_max + 1) ≤ 1 := by
          have : 0 ≤ (Real.exp (-(c₂ / 8))) ^ (D_max + 1) := by positivity
          linarith
        simpa using mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (le_of_lt h1q_pos))
    _ = ((128 / c₂ ^ 2) * (1 - Real.exp (-(c₂ / 8)))⁻¹) * Real.exp (-c * (g : ℝ)) := by ring

private lemma peel_telescoping_bound {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (Y : Finset α → Matrix ι ι ℂ) (a : α → ℝ) (ha : ∀ w, 0 ≤ a w)
    (hEmpty : Y ∅ = 1)
    (W_full : Finset α)
    (hStep : ∀ S ⊆ W_full, ∀ w ∈ W_full, w ∉ S →
      ∃ E : Matrix ι ι ℂ, Y (insert w S) = (1 + E) * Y S ∧ opNorm E ≤ a w) :
    opNorm (Y W_full - 1) ≤ Real.exp (∑ w ∈ W_full, a w) - 1 := by
  have hInd : ∀ S : Finset α, S ⊆ W_full →
      opNorm (Y S - 1) ≤ Real.exp (∑ w ∈ S, a w) - 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      rw [hEmpty, sub_self, Finset.sum_empty, Real.exp_zero, sub_self]
      simp [opNorm]
    | @insert w S hwS ih =>
      intro hSub
      have hSsub : S ⊆ W_full := Finset.Subset.trans (Finset.subset_insert w S) hSub
      have hwW : w ∈ W_full := hSub (Finset.mem_insert_self w S)
      have hih := ih hSsub
      obtain ⟨E, hY', hE⟩ := hStep S hSsub w hwW hwS
      have hY_le : opNorm (Y S) ≤ Real.exp (∑ u ∈ S, a u) := by
        have h1 := opNorm_le_one_add_of_sub_one_b2 hih
        linarith
      have hdecomp : Y (insert w S) - 1 = (Y S - 1) + E * Y S := by
        rw [hY', Matrix.add_mul, Matrix.one_mul]; abel
      rw [hdecomp, Finset.sum_insert hwS, Real.exp_add]
      have h1 : opNorm ((Y S - 1) + E * Y S) ≤ opNorm (Y S - 1) + opNorm E * opNorm (Y S) :=
        le_trans (norm_add_le _ _) (add_le_add (le_refl _) (opNorm_mul_le _ _))
      have h2 : opNorm E * opNorm (Y S) ≤ a w * Real.exp (∑ u ∈ S, a u) :=
        mul_le_mul hE hY_le (opNorm_nonneg _) (ha w)
      have h3 : (1 + a w) * Real.exp (∑ u ∈ S, a u) ≤
          Real.exp (a w) * Real.exp (∑ u ∈ S, a u) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (a w)])
          (le_of_lt (Real.exp_pos _))
      linarith
  exact hInd W_full (Finset.Subset.refl _)

set_option maxHeartbeats 1600000 in
/-- **Theorem B2 (Theorem 6.1), Part (1): Two-Sided Loewner Contact Factorization.** -/
theorem theorem_B2_part_1_proof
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
                (((1 + C₀ * Real.exp (-c * (g : ℝ)) : ℝ) : ℂ) • prodFermContacts hKsub σ) := by
  obtain ⟨c₁, hc₁, h63⟩ := lemma_6_3_spin_lift_loewner k₀ r β J hk₀ hβ hJ
  obtain ⟨C₂, c₂, lam₀, hC₂, hc₂, hlam₀, hSmall1, h64⟩ :=
    lemma_6_4_and_6_5_polymer_bkar hBKAR k₀ r β J hk₀ hβ hJ
  let c : ℝ := min c₁ (c₂ / 4)
  have hc : 0 < c := lt_min hc₁ (by positivity)
  have hc_le1 : c ≤ c₁ := min_le_left _ _
  have hc_le2 : c ≤ c₂ / 4 := min_le_right _ _
  refine ⟨lam₀, c, hlam₀, hc, ?_⟩
  intro C_K C_asp hCK hCasp
  obtain ⟨C₁, g₀₁, hC₁, h63'⟩ := h63 C_K C_asp hCK hCasp
  obtain ⟨C_geom, hC_geom, hGeom⟩ := goI_lemma_2_6_corner_count_proof C_K C_asp hCK hCasp
  -- Geometry-dependent constants
  have h1q_pos : 0 < 1 - Real.exp (-(c₂ / 8)) := by
    have : Real.exp (-(c₂ / 8)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  let C_tail : ℝ := (128 / c₂ ^ 2) * (1 - Real.exp (-(c₂ / 8)))⁻¹
  let C_peel_sum : ℝ := 8 * (k₀ : ℝ) * C_geom * C_tail
  let C_e : ℝ := 3 * C_peel_sum
  let C_peel : ℝ := 10 * C_e
  let C_L : ℝ := ((4 : ℝ) / 3) * C₁
  let C₀ : ℝ := 2 * (C_peel + 3 * C_L)
  have hC_tail_pos : 0 < C_tail := by positivity
  have hC_peel_sum_pos : 0 < C_peel_sum := by
    have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (by omega : 0 < k₀)
    positivity
  have hC_e_pos : 0 < C_e := by positivity
  have hC_peel_pos : 0 < C_peel := by positivity
  have hC_L_pos : 0 < C_L := by positivity
  have hC₀_pos : 0 < C₀ := by positivity
  -- Threshold g₀ ensuring all smallness bounds hold
  let B_big : ℝ := max (12 * C_e) (max (36 * C_L) (max (2 * C_peel) (6 * C_L)))
  let g₀ : ℕ := max g₀₁ (Nat.ceil (Real.log (max 1 B_big) / c) + 1)
  refine ⟨C₀, g₀, hC₀_pos, ?_⟩
  intro Lx Ly g H_side lam C sys hg hlam
  let T : Finset Site := openRect Lx Ly
  let K : Finset Site := C.union
  have hKsub : ∀ i : Fin C.p, C.K i ⊆ K := fun i _ hx =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
  have hKsubT : K ⊆ T := Finset.biUnion_subset.mpr fun i _ => C.hSub i
  have hg₁ : g₀₁ ≤ g := le_trans (le_max_left _ _) hg
  have hB_exp : B_big * Real.exp (-c * (g : ℝ)) ≤ 1 := by
    have hg_ceil : Real.log (max 1 B_big) / c ≤ (g : ℝ) := by
      have h1 : Nat.ceil (Real.log (max 1 B_big) / c) ≤ g := by
        have := le_trans (le_max_right g₀₁ _) hg; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hmul : Real.log (max 1 B_big) ≤ c * (g : ℝ) := by
      have := mul_le_mul_of_nonneg_left hg_ceil (le_of_lt hc)
      rwa [mul_div_cancel₀ _ (ne_of_gt hc)] at this
    have hexp : Real.exp (-c * (g : ℝ)) ≤ (max 1 B_big)⁻¹ := by
      rw [show -c * (g : ℝ) = -(c * (g : ℝ)) from by ring, Real.exp_neg]
      rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 B_big))]
      exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hmul)
    calc B_big * Real.exp (-c * (g : ℝ))
        ≤ (max 1 B_big) * (max 1 B_big)⁻¹ :=
          mul_le_mul (le_max_right 1 B_big) hexp (le_of_lt (Real.exp_pos _))
            (le_trans zero_le_one (le_max_left 1 B_big))
      _ = 1 := mul_inv_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 B_big)))
  -- Extract Lemma 6.3 data
  obtain ⟨hρK₀_pd, hρK₀_even, hρi_props, hρprod_pd, hρprod_even, c_L, Y_mat, hc_L_pos, hL_eq, hY_l1⟩ :=
    h63' Lx Ly g H_side lam C sys hg₁
  let ρ₀_full : ClOp T k₀ := gibbsState β sys.H0
  let ρK₀ : ClOp K k₀ := fermPartialTrace hKsubT ρ₀_full
  let ρ_i : (i : Fin C.p) → ClOp (C.K i) k₀ := fun i => fermPartialTrace (C.hSub i) ρ₀_full
  let ρ_prod : ClOp K k₀ := prodFermContacts hKsub ρ_i
  -- Extract Lemmas 6.4-6.5 data and run Proposition 6.6 peeling engine
  obtain ⟨Z, Kact, hZ0, hZ_empty, hZ_cont, hZ_herm, hZ_even, hZ_supp, hZ_comm_mode,
      hZ_scalar, hZ_rec, hK_comm, hK_bound, hK_majorant, hFull_id⟩ :=
    h64 T K hKsubT lam sys hlam
  have hlam_mem : lam ∈ Set.Icc 0 lam₀ := ⟨sys.hlam, hlam⟩
  obtain ⟨hZ_pd, hTw_bound, hTw_decay⟩ :=
    prop_6_6_peeling_engine C₂ c₂ lam₀ hC₂ hc₂ hlam₀ hSmall1 Z Kact
      hZ0 hZ_empty hZ_cont hZ_herm hZ_even hZ_rec hK_comm hK_bound hK_majorant lam hlam_mem
  have hC₂lam_lt : C₂ * lam < (1 : ℝ) / 4 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlam (le_of_lt hC₂)) hSmall1
  -- Label decomposition: bulk U_T and contact mode sets M i
  let U_T : Finset (B2Label T K k₀) := Finset.univ.image Sum.inl
  let M : Fin C.p → Finset (B2Label T K k₀) := fun i => (modesOf K k₀ (C.K i)).image Sum.inr
  -- Contact strips are pairwise disjoint
  have hK_disj : ∀ i j : Fin C.p, i ≠ j → Disjoint (C.K i) (C.K j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hsep := C.hSep i j hij x hxi x hxj
    have h0 : l1Dist x x = 0 := by simp [l1Dist]
    have := C.hg; omega
  have hM_disj : ∀ i j : Fin C.p, i ≠ j → Disjoint (M i) (M j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro w hwi hwj
    rcases Finset.mem_image.mp hwi with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hwj with ⟨v, hv, heq⟩
    have huv : u = v := Sum.inr.inj heq.symm
    subst huv
    exact Finset.disjoint_left.mp (hK_disj i j hij)
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hUT_disj_M : ∀ i : Fin C.p, Disjoint U_T (M i) := by
    intro i
    rw [Finset.disjoint_left]
    intro w hwT hwM
    rcases Finset.mem_image.mp hwT with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hwM with ⟨u, _, h⟩
    cases h
  -- Bulk scalar c_empty > 0
  have hUT_no_mode : ∀ u : MajoranaIdx K k₀, Sum.inr u ∉ U_T := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, _, h⟩
    cases h
  obtain ⟨c_empty, hc_empty_eq⟩ := hZ_scalar lam hlam_mem U_T hUT_no_mode
  have hc_empty_pos : 0 < c_empty := by
    have hpd := hZ_pd U_T
    rw [hc_empty_eq] at hpd
    let σ₀ : FockBasis K k₀ := fun _ => false
    have he : (Pi.single σ₀ (1 : ℂ) : FockBasis K k₀ → ℂ) ≠ 0 := by
      intro h0; have := congrFun h0 σ₀; simp at this
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 he
    have hval : star (Pi.single σ₀ (1 : ℂ)) ⬝ᵥ (((c_empty : ℂ) • (1 : ClOp K k₀)) *ᵥ Pi.single σ₀ (1 : ℂ)) =
        (c_empty : ℂ) := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hval, Complex.pos_iff] at hpos
    exact hpos.1
  -- Support of Z lam (U_T ∪ S.biUnion M) is S.biUnion C.K
  have hZ_supp_contacts : ∀ S : Finset (Fin C.p),
      IsFermSupportedOn (S.biUnion C.K) (Z lam (U_T ∪ S.biUnion M)) := by
    intro S
    apply hZ_supp lam hlam_mem
    intro u hu
    rcases Finset.mem_union.mp hu with huT | huM
    · exact absurd huT (hUT_no_mode u)
    · rcases Finset.mem_biUnion.mp huM with ⟨i, hiS, hui⟩
      rcases Finset.mem_image.mp hui with ⟨v, hv, heq⟩
      have huv : u = v := Sum.inr.inj heq.symm
      subst huv
      exact Finset.mem_biUnion.mpr ⟨i, hiS, (Finset.mem_filter.mp hv).2⟩
  -- Single-contact peeling bound
  let e_g : ℝ := C_e * Real.exp (-c * (g : ℝ))
  have he_g_nonneg : 0 ≤ e_g := by positivity
  have he_g_le_12 : e_g ≤ (1 : ℝ) / 12 := by
    have h1 : 12 * C_e ≤ B_big := le_max_left _ _
    have h2 : 12 * e_g ≤ B_big * Real.exp (-c * (g : ℝ)) := by
      change 12 * (C_e * Real.exp (-c * (g : ℝ))) ≤ _
      have : 12 * (C_e * Real.exp (-c * (g : ℝ))) = (12 * C_e) * Real.exp (-c * (g : ℝ)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
    linarith
  have hPeel_single : ∀ (i : Fin C.p) (R : Finset (Fin C.p)),
      i ∉ R → R.Nonempty →
      let Q := Z lam (U_T ∪ M i)
      let B := ((c_empty : ℂ)⁻¹) • Z lam (U_T ∪ R.biUnion M)
      let P := Z lam (U_T ∪ (insert i R).biUnion M)
      loewnerLe (((1 - e_g : ℝ) : ℂ) • (Q * B)) P ∧
      loewnerLe P (((1 + e_g : ℝ) : ℂ) • (Q * B)) := by
    intro i R hiR hRne Q B P
    let U_rest : Finset (B2Label T K k₀) := U_T ∪ R.biUnion M
    have hQ_pd : Q.PosDef := hZ_pd _
    have hP_pd : P.PosDef := hZ_pd _
    have hB_pd : B.PosDef := by
      have hsc : ((c_empty : ℂ)⁻¹) = ((c_empty⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [show B = ((c_empty : ℂ)⁻¹) • Z lam U_rest from rfl, hsc]
      exact posDef_smul_pos (hZ_pd U_rest) (inv_pos.mpr hc_empty_pos)
    have hQ_supp : IsFermSupportedOn (C.K i) Q := by
      have := hZ_supp_contacts {i}
      simpa using this
    have hB_supp : IsFermSupportedOn (R.biUnion C.K) B := by
      exact Submodule.smul_mem _ _ (hZ_supp_contacts R)
    have hQ_even : IsParityEven Q := hZ_even lam hlam_mem _
    have hB_even : IsParityEven B := isParityEven_smul_b2 _ (hZ_even lam hlam_mem _)
    have hDisj_iR : Disjoint (C.K i) (R.biUnion C.K) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hjR
      exact hK_disj i j (fun h => hiR (h ▸ hjR))
    have hComm_QB : Q * B = B * Q :=
      lemma_C_2_part1_disjoint_even_comm _ _ Q B hDisj_iR hQ_supp hQ_even hB_supp hB_even
    -- Apply prop_6_6_part4_peeling_similarity after bounding opNorm (Q⁻¹ * P * B⁻¹ - 1)
    apply prop_6_6_part4_peeling_similarity Q B P e_g hQ_pd hB_pd hP_pd hComm_QB
    -- Define Y(W) = (Z lam (U_T ∪ W))⁻¹ * Z lam (U_rest ∪ W) * B⁻¹ for W ⊆ M i
    let Y_fn : Finset (B2Label T K k₀) → ClOp K k₀ := fun W =>
      (Z lam (U_T ∪ W))⁻¹ * Z lam (U_rest ∪ W) * B⁻¹
    let a_fn : B2Label T K k₀ → ℝ := fun w =>
      ((2 : ℝ) / 3) * Real.exp (-c₂ * (b2DistToSet w (R.biUnion M) : ℝ) / 2)
    have hY_empty : Y_fn ∅ = 1 := by
      simp only [Y_fn, Finset.union_empty, hc_empty_eq]
      have hsc_inv : ((c_empty : ℂ) • (1 : ClOp K k₀))⁻¹ = ((c_empty : ℂ)⁻¹) • (1 : ClOp K k₀) :=
        smul_one_inv_b2 (by exact_mod_cast ne_of_gt hc_empty_pos)
      rw [hsc_inv, Matrix.smul_mul, Matrix.one_mul]
      exact (posDef_mul_inv_self_b2 hB_pd).1
    have hY_final : Y_fn (M i) = Q⁻¹ * P * B⁻¹ := by
      have hU_eq : U_rest ∪ M i = U_T ∪ (insert i R).biUnion M := by
        simp only [U_rest, Finset.biUnion_insert]
        rw [Finset.union_assoc, Finset.union_comm (R.biUnion M) (M i)]
      simp only [Y_fn, Q, P, hU_eq]
    have hRM_ne : (R.biUnion M).Nonempty := by
      obtain ⟨j, hjR⟩ := hRne
      obtain ⟨x, hx⟩ := C.hNonempty j
      have hxK : x ∈ K := hKsub j hx
      let u : MajoranaIdx K k₀ := ((⟨x, hxK⟩, ⟨0, hk₀⟩), 0)
      have huM : Sum.inr u ∈ M j :=
        Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      exact ⟨Sum.inr u, Finset.mem_biUnion.mpr ⟨j, hjR, huM⟩⟩
    have hStep : ∀ S ⊆ M i, ∀ w ∈ M i, w ∉ S →
        ∃ E : ClOp K k₀, Y_fn (insert w S) = (1 + E) * Y_fn S ∧ opNorm E ≤ a_fn w := by
      intro S hSMi w hwMi hwS
      let V' := U_T ∪ insert w S
      let U' := U_rest ∪ insert w S
      have hwUT : w ∉ U_T := fun h => Finset.disjoint_left.mp (hUT_disj_M i) h hwMi
      have hwRM : w ∉ R.biUnion M := by
        intro h
        rcases Finset.mem_biUnion.mp h with ⟨j, hjR, hwMj⟩
        exact Finset.disjoint_left.mp (hM_disj i j (fun h => hiR (h ▸ hjR))) hwMi hwMj
      have hwUrest : w ∉ U_rest := fun h =>
        (Finset.mem_union.mp h).elim hwUT hwRM
      have hV'_erase : V'.erase w = U_T ∪ S := by
        ext x; simp only [V', Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ⟨hxw, hxT | rfl | hxS⟩
          · exact Or.inl hxT
          · exact absurd rfl hxw
          · exact Or.inr hxS
        · rintro (hxT | hxS)
          · exact ⟨fun h => hwUT (h ▸ hxT), Or.inl hxT⟩
          · exact ⟨fun h => hwS (h ▸ hxS), Or.inr (Or.inr hxS)⟩
      have hU'_erase : U'.erase w = U_rest ∪ S := by
        ext x; simp only [U', Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ⟨hxw, hxR | rfl | hxS⟩
          · exact Or.inl hxR
          · exact absurd rfl hxw
          · exact Or.inr hxS
        · rintro (hxR | hxS)
          · exact ⟨fun h => hwUrest (h ▸ hxR), Or.inl hxR⟩
          · exact ⟨fun h => hwS (h ▸ hxS), Or.inr (Or.inr hxS)⟩
      have hVU : V' ⊆ U' := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxT | hxS
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxT)
        · exact Finset.mem_union_right _ hxS
      have hwV' : w ∈ V' := Finset.mem_union_right _ (Finset.mem_insert_self w S)
      have hUV_sdiff : U' \ V' = R.biUnion M := by
        ext x
        simp only [U', V', U_rest, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ⟨(hxT | hxRM) | (rfl | hxS), hnot⟩
          · exact absurd (Or.inl hxT) hnot
          · exact hxRM
          · exact absurd (Or.inr (Or.inl rfl)) hnot
          · exact absurd (Or.inr (Or.inr hxS)) hnot
        · intro hxRM
          refine ⟨Or.inl (Or.inr hxRM), ?_⟩
          rintro (hxT | rfl | hxS)
          · rcases Finset.mem_biUnion.mp hxRM with ⟨j, _, hxj⟩
            exact Finset.disjoint_left.mp (hUT_disj_M j) hxT hxj
          · exact hwRM hxRM
          · rcases Finset.mem_biUnion.mp hxRM with ⟨j, hjR, hxj⟩
            exact Finset.disjoint_left.mp (hM_disj i j (fun h => hiR (h ▸ hjR))) (hSMi hxS) hxj
      let Q0 := Z lam (U_T ∪ S)
      let Q1 := Z lam V'
      let P0 := Z lam (U_rest ∪ S)
      let P1 := Z lam U'
      obtain ⟨hQ0_ri, hQ0_li⟩ := posDef_mul_inv_self_b2 (hZ_pd (U_T ∪ S))
      obtain ⟨hQ1_ri, hQ1_li⟩ := posDef_mul_inv_self_b2 (hZ_pd V')
      obtain ⟨hP0_ri, hP0_li⟩ := posDef_mul_inv_self_b2 (hZ_pd (U_rest ∪ S))
      let Tbase := Q0⁻¹ * Q1
      let Tbase_inv := Q1⁻¹ * Q0
      let Tw := Q0⁻¹ * (P1 * P0⁻¹) * Q0
      let E := Tbase_inv * (Tw - Tbase)
      have hTbase_inv_ri : Tbase * Tbase_inv = 1 := by
        calc (Q0⁻¹ * Q1) * (Q1⁻¹ * Q0)
            = Q0⁻¹ * (Q1 * Q1⁻¹) * Q0 := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hQ1_ri, Matrix.mul_one, hQ0_li]
      have hE_eq : 1 + E = Q1⁻¹ * P1 * P0⁻¹ * Q0 := by
        have h1 : Tbase_inv * Tbase = 1 := by
          calc (Q1⁻¹ * Q0) * (Q0⁻¹ * Q1)
              = Q1⁻¹ * (Q0 * Q0⁻¹) * Q1 := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hQ0_ri, Matrix.mul_one, hQ1_li]
        have h2 : Tbase_inv * Tw = Q1⁻¹ * P1 * P0⁻¹ * Q0 := by
          calc (Q1⁻¹ * Q0) * (Q0⁻¹ * (P1 * P0⁻¹) * Q0)
              = Q1⁻¹ * (Q0 * Q0⁻¹) * P1 * P0⁻¹ * Q0 := by simp only [Matrix.mul_assoc]
            _ = Q1⁻¹ * P1 * P0⁻¹ * Q0 := by rw [hQ0_ri, Matrix.mul_one]
        simp only [E, Matrix.mul_sub, h1, h2]
        abel
      refine ⟨E, ?_, ?_⟩
      · rw [hE_eq]
        change Q1⁻¹ * P1 * B⁻¹ = (Q1⁻¹ * P1 * P0⁻¹ * Q0) * (Q0⁻¹ * P0 * B⁻¹)
        symm
        calc (Q1⁻¹ * P1 * P0⁻¹ * Q0) * (Q0⁻¹ * P0 * B⁻¹)
            = Q1⁻¹ * P1 * P0⁻¹ * (Q0 * Q0⁻¹) * P0 * B⁻¹ := by simp only [Matrix.mul_assoc]
          _ = Q1⁻¹ * P1 * (P0⁻¹ * P0) * B⁻¹ := by rw [hQ0_ri, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Q1⁻¹ * P1 * B⁻¹ := by rw [hP0_li, Matrix.mul_one]
      · -- Bound opNorm E ≤ opNorm Tbase_inv * opNorm (Tw - Tbase) ≤ (4/3) * 2 C₂ lam exp(-c₂ d/2) ≤ a_fn w
        have hTb_sub : opNorm (Tbase - 1) ≤ C₂ * lam := by
          have h := hTw_bound V' V' w (Finset.Subset.refl _) hwV'
          rw [hV'_erase] at h
          have heq : Q0⁻¹ * (Q1 * Q0⁻¹) * Q0 = Tbase := by
            calc Q0⁻¹ * (Q1 * Q0⁻¹) * Q0 = Q0⁻¹ * Q1 * (Q0⁻¹ * Q0) := by simp only [Matrix.mul_assoc]
              _ = Tbase := by rw [hQ0_li, Matrix.mul_one]
          simpa only [Q0, Q1, heq] using h
        have hTb_inv_le : opNorm Tbase_inv ≤ (4 : ℝ) / 3 := by
          have h1 := opNorm_inv_le_of_sub_one_b2 (by linarith) hTbase_inv_ri hTb_sub
          have h2 : (1 - C₂ * lam)⁻¹ ≤ ((3 : ℝ) / 4)⁻¹ :=
            (inv_le_inv₀ (by linarith) (by norm_num)).mpr (by linarith)
          linarith [show ((3 : ℝ) / 4)⁻¹ = (4 : ℝ) / 3 by norm_num]
        have hdist_all : ∀ u ∈ U' \ V',
            b2DistToSet w (R.biUnion M) ≤ l1Dist (b2LabelSite w) (b2LabelSite u) := by
          intro u hu
          rw [hUV_sdiff] at hu
          simp only [b2DistToSet, hRM_ne, ↓reduceDIte]
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu)
        have hdiff_le : opNorm (Tw - Tbase) ≤
            2 * C₂ * lam * Real.exp (-c₂ * (b2DistToSet w (R.biUnion M) : ℝ) / 2) := by
          have h := hTw_decay U' V' w (b2DistToSet w (R.biUnion M)) hVU hwV' hdist_all
          rw [hV'_erase, hU'_erase] at h
          exact h
        calc opNorm E
            ≤ opNorm Tbase_inv * opNorm (Tw - Tbase) := opNorm_mul_le _ _
          _ ≤ ((4 : ℝ) / 3) * (2 * C₂ * lam * Real.exp (-c₂ * (b2DistToSet w (R.biUnion M) : ℝ) / 2)) :=
              mul_le_mul hTb_inv_le hdiff_le (opNorm_nonneg _) (by norm_num)
          _ = ((8 : ℝ) / 3) * (C₂ * lam) * Real.exp (-c₂ * (b2DistToSet w (R.biUnion M) : ℝ) / 2) := by ring
          _ ≤ ((8 : ℝ) / 3) * ((1 : ℝ) / 4) * Real.exp (-c₂ * (b2DistToSet w (R.biUnion M) : ℝ) / 2) := by
              have hexp0 : 0 ≤ Real.exp (-c₂ * (b2DistToSet w (R.biUnion M) : ℝ) / 2) :=
                le_of_lt (Real.exp_pos _)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_of_lt hC₂lam_lt) (by norm_num)) hexp0
          _ = a_fn w := by simp only [a_fn]; ring
    -- Bound the sum ∑ w ∈ M i, a_fn w using CornerGeometry
    have hSum_a : ∑ w ∈ M i, a_fn w ≤ C_peel_sum * Real.exp (-c * (g : ℝ)) := by
      -- Express b2DistToSet w (R.biUnion M) purely in terms of site x = b2LabelSite w
      let R_sites : Finset Site := R.biUnion C.K
      have hRs_ne : R_sites.Nonempty := by
        obtain ⟨j, hjR⟩ := hRne
        obtain ⟨y, hy⟩ := C.hNonempty j
        exact ⟨y, Finset.mem_biUnion.mpr ⟨j, hjR, hy⟩⟩
      let siteDist : Site → ℕ := fun x =>
        (R_sites.image fun y => l1Dist x y).min' (hRs_ne.image _)
      have hdist_eq : ∀ w ∈ M i, b2DistToSet w (R.biUnion M) = siteDist (b2LabelSite w) := by
        intro w _
        simp only [b2DistToSet, hRM_ne, ↓reduceDIte, siteDist]
        congr 1
        ext d
        simp only [Finset.mem_image, Finset.mem_biUnion, R_sites]
        constructor
        · rintro ⟨v, ⟨j, hjR, hvMj⟩, rfl⟩
          rcases Finset.mem_image.mp hvMj with ⟨u, hu, rfl⟩
          exact ⟨u.1.1.1, ⟨j, hjR, (Finset.mem_filter.mp hu).2⟩, rfl⟩
        · rintro ⟨y, ⟨j, hjR, hyj⟩, rfl⟩
          let u : MajoranaIdx K k₀ := ((⟨y, hKsub j hyj⟩, ⟨0, hk₀⟩), 0)
          have huM : Sum.inr u ∈ M j :=
            Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyj⟩, rfl⟩
          exact ⟨Sum.inr u, ⟨j, hjR, huM⟩, rfl⟩
      -- Each site x ∈ C.K i has 2*k₀ modes in M i
      have hsum_sites : ∑ w ∈ M i, a_fn w =
          (2 * (k₀ : ℝ)) * ∑ x ∈ C.K i, ((2 : ℝ) / 3) * Real.exp (-c₂ * (siteDist x : ℝ) / 2) := by
        have hrew : ∑ w ∈ M i, a_fn w =
            ∑ w ∈ M i, ((2 : ℝ) / 3) * Real.exp (-c₂ * (siteDist (b2LabelSite w) : ℝ) / 2) := by
          apply Finset.sum_congr rfl; intro w hw
          simp only [a_fn, hdist_eq w hw]
        rw [hrew]
        rw [← Finset.sum_fiberwise_of_maps_to (g := b2LabelSite) (t := C.K i)]
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x hx
          have hfib_card : ((M i).filter (fun w => b2LabelSite w = x)).card = 2 * k₀ := by
            let f : Fin k₀ × Fin 2 → B2Label T K k₀ := fun p =>
              Sum.inr ((⟨x, hKsub i hx⟩, p.1), p.2)
            have hfib_eq : (M i).filter (fun w => b2LabelSite w = x) = Finset.univ.image f := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, M,
                modesOf, f]
              constructor
              · rintro ⟨⟨u, hu, rfl⟩, hsite⟩
                rcases u with ⟨⟨⟨ux, hux⟩, ui⟩, us⟩
                simp only [b2LabelSite] at hsite
                subst hsite
                exact ⟨(ui, us), rfl⟩
              · rintro ⟨⟨ui, us⟩, rfl⟩
                exact ⟨⟨((⟨x, hKsub i hx⟩, ui), us), hx, rfl⟩, rfl⟩
            rw [hfib_eq, Finset.card_image_of_injective]
            · simp [mul_comm]
            · intro p q hpq
              have h1 := Sum.inr.inj hpq
              rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
              simp only [Prod.mk.injEq] at h1
              exact Prod.ext h1.1.2 h1.2
          have hconst : ∑ w ∈ (M i).filter (fun w => b2LabelSite w = x),
              ((2 : ℝ) / 3) * Real.exp (-c₂ * (siteDist (b2LabelSite w) : ℝ) / 2) =
              ∑ _w ∈ (M i).filter (fun w => b2LabelSite w = x),
                ((2 : ℝ) / 3) * Real.exp (-c₂ * (siteDist x : ℝ) / 2) := by
            apply Finset.sum_congr rfl; intro w hw
            rw [(Finset.mem_filter.mp hw).2]
          rw [hconst, Finset.sum_const, nsmul_eq_mul, hfib_card]
          push_cast; ring
        · intro w hw
          rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
          exact (Finset.mem_filter.mp hu).2
      -- Group sites x ∈ C.K i by s = siteDist x ∈ [g, D_max]
      let D_max : ℕ := (C.K i).sup siteDist
      have hdist_ge_g : ∀ x ∈ C.K i, g ≤ siteDist x := by
        intro x hx
        have hmem := Finset.min'_mem (R_sites.image fun y => l1Dist x y) (hRs_ne.image _)
        rcases Finset.mem_image.mp hmem with ⟨y, hyR, hdy⟩
        rcases Finset.mem_biUnion.mp hyR with ⟨j, hjR, hyj⟩
        change g ≤ (R_sites.image fun y => l1Dist x y).min' _
        rw [← hdy]
        exact C.hSep i j (fun h => hiR (h ▸ hjR)) x hx y hyj
      have hdist_le_max : ∀ x ∈ C.K i, siteDist x ≤ D_max := fun x hx =>
        Finset.le_sup (f := siteDist) hx
      have hfib_s : ∀ s ∈ Finset.Icc g D_max,
          (((C.K i).filter (fun x => siteDist x = s)).card : ℝ) ≤ 6 * C_geom * (s : ℝ) ^ 2 := by
        intro s hs
        have hgs : g ≤ s := (Finset.mem_Icc.mp hs).1
        have hsub : (C.K i).filter (fun x => siteDist x = s) ⊆
            R.biUnion (fun j => (C.K i).filter (fun x => ∃ y ∈ C.K j, l1Dist x y ≤ s)) := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxi, hdx⟩
          have hmem := Finset.min'_mem (R_sites.image fun y => l1Dist x y) (hRs_ne.image _)
          rcases Finset.mem_image.mp hmem with ⟨y, hyR, hdy⟩
          rcases Finset.mem_biUnion.mp hyR with ⟨j, hjR, hyj⟩
          refine Finset.mem_biUnion.mpr ⟨j, hjR, Finset.mem_filter.mpr ⟨hxi, y, hyj, ?_⟩⟩
          have : l1Dist x y = siteDist x := hdy
          omega
        have hcard_le : (((C.K i).filter (fun x => siteDist x = s)).card : ℝ) ≤
            ∑ j ∈ R, (((C.K i).filter (fun x => ∃ y ∈ C.K j, l1Dist x y ≤ s)).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
        have hR_le6 : (R.card : ℝ) ≤ 6 := by
          have h1 : R.card ≤ C.p := le_trans (Finset.card_le_univ R) (by simp)
          exact_mod_cast le_trans h1 C.hp_le
        calc (((C.K i).filter (fun x => siteDist x = s)).card : ℝ)
            ≤ ∑ j ∈ R, (((C.K i).filter (fun x => ∃ y ∈ C.K j, l1Dist x y ≤ s)).card : ℝ) := hcard_le
          _ ≤ ∑ _j ∈ R, (C_geom * (s : ℝ) ^ 2) := by
              apply Finset.sum_le_sum; intro j hjR
              exact (hGeom Lx Ly g H_side C).1 i j (fun h => hiR (h ▸ hjR)) s hgs
          _ = (R.card : ℝ) * (C_geom * (s : ℝ) ^ 2) := by simp
          _ ≤ 6 * (C_geom * (s : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hR_le6 (by positivity)
          _ = 6 * C_geom * (s : ℝ) ^ 2 := by ring
      rw [hsum_sites]
      have hgroup : ∑ x ∈ C.K i, ((2 : ℝ) / 3) * Real.exp (-c₂ * (siteDist x : ℝ) / 2) =
          ∑ s ∈ Finset.Icc g D_max,
            (((C.K i).filter (fun x => siteDist x = s)).card : ℝ) *
              (((2 : ℝ) / 3) * Real.exp (-c₂ * (s : ℝ) / 2)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := siteDist) (t := Finset.Icc g D_max)]
        · apply Finset.sum_congr rfl; intro s _
          have hc_eq : ∑ x ∈ (C.K i).filter (fun x => siteDist x = s),
              ((2 : ℝ) / 3) * Real.exp (-c₂ * (siteDist x : ℝ) / 2) =
              ∑ _x ∈ (C.K i).filter (fun x => siteDist x = s),
                ((2 : ℝ) / 3) * Real.exp (-c₂ * (s : ℝ) / 2) := by
            apply Finset.sum_congr rfl; intro x hx
            rw [(Finset.mem_filter.mp hx).2]
          rw [hc_eq, Finset.sum_const, nsmul_eq_mul]
        · intro x hx
          exact Finset.mem_Icc.mpr ⟨hdist_ge_g x hx, hdist_le_max x hx⟩
      rw [hgroup]
      have hsum_bound : ∑ s ∈ Finset.Icc g D_max,
          (((C.K i).filter (fun x => siteDist x = s)).card : ℝ) *
            (((2 : ℝ) / 3) * Real.exp (-c₂ * (s : ℝ) / 2)) ≤
          4 * C_geom * C_tail * Real.exp (-c * (g : ℝ)) := by
        calc ∑ s ∈ Finset.Icc g D_max,
              (((C.K i).filter (fun x => siteDist x = s)).card : ℝ) *
                (((2 : ℝ) / 3) * Real.exp (-c₂ * (s : ℝ) / 2))
            ≤ ∑ s ∈ Finset.Icc g D_max,
                (6 * C_geom * (s : ℝ) ^ 2) * (((2 : ℝ) / 3) * Real.exp (-c₂ * (s : ℝ) / 2)) := by
              apply Finset.sum_le_sum; intro s hs
              exact mul_le_mul_of_nonneg_right (hfib_s s hs) (by positivity)
          _ = (4 * C_geom) * ∑ s ∈ Finset.Icc g D_max, (s : ℝ) ^ 2 * Real.exp (-c₂ * (s : ℝ) / 2) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro s _; ring
          _ ≤ (4 * C_geom) * (C_tail * Real.exp (-c * (g : ℝ))) :=
              mul_le_mul_of_nonneg_left (sum_sq_exp_tail_le hc₂ hc_le2 g D_max) (by positivity)
          _ = 4 * C_geom * C_tail * Real.exp (-c * (g : ℝ)) := by ring
      calc (2 * (k₀ : ℝ)) * ∑ s ∈ Finset.Icc g D_max,
            (((C.K i).filter (fun x => siteDist x = s)).card : ℝ) *
              (((2 : ℝ) / 3) * Real.exp (-c₂ * (s : ℝ) / 2))
          ≤ (2 * (k₀ : ℝ)) * (4 * C_geom * C_tail * Real.exp (-c * (g : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_bound (by positivity)
        _ = C_peel_sum * Real.exp (-c * (g : ℝ)) := by simp only [C_peel_sum]; ring
    -- Apply peel_telescoping_bound
    have htele := peel_telescoping_bound Y_fn a_fn (fun w => by simp only [a_fn]; positivity)
      hY_empty (M i) hStep
    rw [hY_final] at htele
    have hsum_le1 : ∑ w ∈ M i, a_fn w ≤ 1 := by
      have h1 : C_peel_sum * Real.exp (-c * (g : ℝ)) ≤ e_g := by
        simp only [e_g, C_e]
        have hexp0 := le_of_lt (Real.exp_pos (-c * (g : ℝ)))
        nlinarith only [hC_peel_sum_pos, hexp0]
      linarith
    have hsum_nn : 0 ≤ ∑ w ∈ M i, a_fn w := Finset.sum_nonneg fun w _ => by simp only [a_fn]; positivity
    calc opNorm (Q⁻¹ * P * B⁻¹ - 1)
        ≤ Real.exp (∑ w ∈ M i, a_fn w) - 1 := htele
      _ ≤ 3 * ∑ w ∈ M i, a_fn w := real_exp_sub_one_le_three_mul hsum_nn hsum_le1
      _ ≤ 3 * (C_peel_sum * Real.exp (-c * (g : ℝ))) := by linarith
      _ = e_g := by simp only [e_g, C_e]; ring
  -- Iterate peeling across any nodup nonempty list of contacts
  let Z_c : Fin C.p → ClOp K k₀ := fun i => Z lam (U_T ∪ M i)
  have hZc_pd : ∀ i : Fin C.p, (Z_c i).PosDef := fun i => hZ_pd _
  have hZc_even : ∀ i : Fin C.p, IsParityEven (Z_c i) := fun i => hZ_even lam hlam_mem _
  have hZc_supp : ∀ i : Fin C.p, IsFermSupportedOn (C.K i) (Z_c i) := fun i => by
    have := hZ_supp_contacts {i}; simpa using this
  have hZc_comm : ∀ i j : Fin C.p, Z_c i * Z_c j = Z_c j * Z_c i := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · exact lemma_C_2_part1_disjoint_even_comm _ _ _ _ (hK_disj i j hij)
        (hZc_supp i) (hZc_even i) (hZc_supp j) (hZc_even j)
  have hFold_props : ∀ (L : List (Fin C.p)),
      let P_L := L.foldr (fun i acc => Z_c i * acc) 1
      P_L.PosDef ∧ IsParityEven P_L ∧ IsFermSupportedOn (L.toFinset.biUnion C.K) P_L := by
    intro L
    induction L with
    | nil =>
      refine ⟨Matrix.PosDef.one, isParityEven_one_b2, ?_⟩
      unfold IsFermSupportedOn
      apply Submodule.subset_span
      have h1 : (1 : ClOp K k₀) = majoranaMonomial (∅ : Finset (MajoranaIdx K k₀)) := by
        simp [majoranaMonomial, majoranaOrderedList]
      rw [h1]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset _, rfl⟩)
    | cons i t ih =>
      rcases ih with ⟨ih_pd, ih_even, ih_supp⟩
      simp only [List.foldr_cons, List.toFinset_cons, Finset.biUnion_insert]
      have hcomm_it : Z_c i * t.foldr (fun j acc => Z_c j * acc) 1 =
          t.foldr (fun j acc => Z_c j * acc) 1 * Z_c i := by
        clear ih_pd ih_even ih_supp
        induction t with
        | nil => simp
        | cons j s ihs =>
          simp only [List.foldr_cons]
          calc Z_c i * (Z_c j * s.foldr (fun k acc => Z_c k * acc) 1)
              = (Z_c i * Z_c j) * s.foldr (fun k acc => Z_c k * acc) 1 := by simp only [Matrix.mul_assoc]
            _ = Z_c j * (Z_c i * s.foldr (fun k acc => Z_c k * acc) 1) := by
                rw [hZc_comm i j]; simp only [Matrix.mul_assoc]
            _ = Z_c j * (s.foldr (fun k acc => Z_c k * acc) 1 * Z_c i) := by rw [ihs]
            _ = (Z_c j * s.foldr (fun k acc => Z_c k * acc) 1) * Z_c i := by simp only [Matrix.mul_assoc]
      refine ⟨posDef_mul_of_comm (hZc_pd i) ih_pd hcomm_it,
        isParityEven_mul_b2 (hZc_even i) ih_even, ?_⟩
      have hsub_union : C.K i ∪ t.toFinset.biUnion C.K ⊆ K :=
        Finset.union_subset (hKsub i) (Finset.biUnion_subset.mpr fun j _ => hKsub j)
      exact isFermSupportedOn_mul_b2m hsub_union
        (isFermSupportedOn_mono_b2m Finset.subset_union_left (hZc_supp i))
        (isFermSupportedOn_mono_b2m Finset.subset_union_right ih_supp)
  have hPeel_iter : ∀ (L : List (Fin C.p)), L.Nodup → L ≠ [] →
      let A_L := (((c_empty : ℝ) ^ (1 - (L.length : ℤ)) : ℝ) : ℂ) •
        L.foldr (fun i acc => Z_c i * acc) 1
      let P_L := Z lam (U_T ∪ L.toFinset.biUnion M)
      loewnerLe ((((1 - e_g) ^ (L.length - 1) : ℝ) : ℂ) • A_L) P_L ∧
      loewnerLe P_L ((((1 + e_g) ^ (L.length - 1) : ℝ) : ℂ) • A_L) := by
    intro L
    induction L with
    | nil => intro _ hne; exact absurd rfl hne
    | cons i t ih =>
      intro hnd _
      rcases List.nodup_cons.mp hnd with ⟨hit, hndt⟩
      cases t with
      | nil =>
        have hto : ([i] : List (Fin C.p)).toFinset = {i} := by simp
        have hsing : ({i} : Finset (Fin C.p)).biUnion M = M i := by ext w; simp
        have hlen1 : ([i] : List (Fin C.p)).length = 1 := rfl
        dsimp only
        rw [hlen1, hto, hsing]
        simp only [Nat.sub_self, pow_zero, Complex.ofReal_one, one_smul, Nat.cast_one, sub_self,
          zpow_zero, List.foldr_cons, List.foldr_nil, Matrix.mul_one]
        exact ⟨loewnerLe_refl (Z_c i), loewnerLe_refl (Z_c i)⟩
      | cons j s =>
        have ht_ne : (j :: s) ≠ [] := List.cons_ne_nil _ _
        obtain ⟨ih_lo, ih_hi⟩ := ih hndt ht_ne
        have hiR : i ∉ (j :: s).toFinset := by simpa using hit
        have hRne : (j :: s).toFinset.Nonempty := ⟨j, by simp⟩
        obtain ⟨hsingle_lo, hsingle_hi⟩ := hPeel_single i (j :: s).toFinset hiR hRne
        -- Commutation of Z_c i with A_t and Z lam (U_T ∪ R.biUnion M)
        have hDisj_iR : Disjoint (C.K i) ((j :: s).toFinset.biUnion C.K) := by
          rw [Finset.disjoint_biUnion_right]
          intro k hk; exact hK_disj i k (fun h => hiR (h ▸ hk))
        have hAt_supp : IsFermSupportedOn ((j :: s).toFinset.biUnion C.K)
            ((((c_empty : ℝ) ^ (1 - ((j :: s).length : ℤ)) : ℝ) : ℂ) •
              (j :: s).foldr (fun k acc => Z_c k * acc) 1) :=
          Submodule.smul_mem _ _ (hFold_props (j :: s)).2.2
        have hAt_even : IsParityEven
            ((((c_empty : ℝ) ^ (1 - ((j :: s).length : ℤ)) : ℝ) : ℂ) •
              (j :: s).foldr (fun k acc => Z_c k * acc) 1) :=
          isParityEven_smul_b2 _ (hFold_props (j :: s)).2.1
        have hComm_At : Z_c i *
            ((((c_empty : ℝ) ^ (1 - ((j :: s).length : ℤ)) : ℝ) : ℂ) •
              (j :: s).foldr (fun k acc => Z_c k * acc) 1) =
            ((((c_empty : ℝ) ^ (1 - ((j :: s).length : ℤ)) : ℝ) : ℂ) •
              (j :: s).foldr (fun k acc => Z_c k * acc) 1) * Z_c i :=
          lemma_C_2_part1_disjoint_even_comm _ _ _ _ hDisj_iR (hZc_supp i) (hZc_even i)
            hAt_supp hAt_even
        have hComm_Zt : Z_c i * Z lam (U_T ∪ (j :: s).toFinset.biUnion M) =
            Z lam (U_T ∪ (j :: s).toFinset.biUnion M) * Z_c i :=
          lemma_C_2_part1_disjoint_even_comm _ _ _ _ hDisj_iR (hZc_supp i) (hZc_even i)
            (hZ_supp_contacts _) (hZ_even lam hlam_mem _)
        have hc_inv_pos : 0 ≤ c_empty⁻¹ := inv_nonneg.mpr (le_of_lt hc_empty_pos)
        have h1eg_nn : 0 ≤ 1 - e_g := by linarith
        have h1eg_pos : 0 ≤ 1 + e_g := by linarith
        -- Algebra for combining c_empty exponents and A_{i::t}
        have hA_step : ((c_empty : ℂ)⁻¹) •
            (Z_c i * ((((c_empty : ℝ) ^ (1 - ((j :: s).length : ℤ)) : ℝ) : ℂ) •
              (j :: s).foldr (fun k acc => Z_c k * acc) 1)) =
            (((c_empty : ℝ) ^ (1 - ((i :: j :: s).length : ℤ)) : ℝ) : ℂ) •
              (i :: j :: s).foldr (fun k acc => Z_c k * acc) 1 := by
          simp only [List.foldr_cons, Matrix.mul_smul, smul_smul]
          congr 1
          have hpow : c_empty⁻¹ * c_empty ^ (1 - ((j :: s).length : ℤ)) =
              c_empty ^ (1 - ((i :: j :: s).length : ℤ)) := by
            have heq_exp : (1 - ((i :: j :: s).length : ℤ)) = (1 - ((j :: s).length : ℤ)) - 1 := by
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; omega
            rw [heq_exp, zpow_sub_one₀ (ne_of_gt hc_empty_pos), mul_comm]
          exact_mod_cast hpow
        have hlen_eq : (i :: j :: s).length - 1 = ((j :: s).length - 1) + 1 := by
          simp only [List.length_cons]; omega
        -- Multiply ih_lo and ih_hi by (1 ± e_g) * c_empty⁻¹ * Z_c i
        have hlo1 : loewnerLe
            (Z_c i * ((((1 - e_g) ^ ((j :: s).length - 1) : ℝ) : ℂ) •
              ((((c_empty : ℝ) ^ (1 - ((j :: s).length : ℤ)) : ℝ) : ℂ) •
                (j :: s).foldr (fun k acc => Z_c k * acc) 1)))
            (Z_c i * Z lam (U_T ∪ (j :: s).toFinset.biUnion M)) := by
          apply loewnerLe_mul_posDef_comm (hZc_pd i) _ hComm_Zt ih_lo
          rw [Matrix.mul_smul, Matrix.smul_mul, hComm_At]
        have hhi1 : loewnerLe
            (Z_c i * Z lam (U_T ∪ (j :: s).toFinset.biUnion M))
            (Z_c i * ((((1 + e_g) ^ ((j :: s).length - 1) : ℝ) : ℂ) •
              ((((c_empty : ℝ) ^ (1 - ((j :: s).length : ℤ)) : ℝ) : ℂ) •
                (j :: s).foldr (fun k acc => Z_c k * acc) 1))) := by
          apply loewnerLe_mul_posDef_comm (hZc_pd i) hComm_Zt _ ih_hi
          rw [Matrix.mul_smul, Matrix.smul_mul, hComm_At]
        have hlo2 := loewnerLe_smul_nonneg (loewnerLe_smul_nonneg hlo1 hc_inv_pos) h1eg_nn
        have hhi2 := loewnerLe_smul_nonneg (loewnerLe_smul_nonneg hhi1 hc_inv_pos) h1eg_pos
        dsimp only
        rw [List.toFinset_cons]
        constructor
        · refine loewnerLe_trans ?_ hsingle_lo
          have hsc_lhs : (((1 - e_g) ^ ((i :: j :: s).length - 1) : ℝ) : ℂ) •
              ((((c_empty : ℝ) ^ (1 - ((i :: j :: s).length : ℤ)) : ℝ) : ℂ) •
                (i :: j :: s).foldr (fun k acc => Z_c k * acc) 1) =
              ((1 - e_g : ℝ) : ℂ) • ((c_empty⁻¹ : ℝ) : ℂ) •
                (Z_c i * ((((1 - e_g) ^ ((j :: s).length - 1) : ℝ) : ℂ) •
                  ((((c_empty : ℝ) ^ (1 - ((j :: s).length : ℤ)) : ℝ) : ℂ) •
                    (j :: s).foldr (fun k acc => Z_c k * acc) 1))) := by
            rw [← hA_step, hlen_eq, pow_succ']
            simp only [Matrix.mul_smul, smul_smul, Complex.ofReal_inv]
            apply congrArg (· • (Z_c i * (j :: s).foldr (fun k acc => Z_c k * acc) 1))
            push_cast; ring
          have hsc_rhs : ((1 - e_g : ℝ) : ℂ) • ((c_empty⁻¹ : ℝ) : ℂ) •
              (Z_c i * Z lam (U_T ∪ (j :: s).toFinset.biUnion M)) =
              ((1 - e_g : ℝ) : ℂ) • (Z_c i * (((c_empty : ℂ)⁻¹) • Z lam (U_T ∪ (j :: s).toFinset.biUnion M))) := by
            simp only [Matrix.mul_smul, Complex.ofReal_inv]
          rw [hsc_lhs, ← hsc_rhs]
          exact hlo2
        · refine loewnerLe_trans hsingle_hi ?_
          have hsc_rhs : (((1 + e_g) ^ ((i :: j :: s).length - 1) : ℝ) : ℂ) •
              ((((c_empty : ℝ) ^ (1 - ((i :: j :: s).length : ℤ)) : ℝ) : ℂ) •
                (i :: j :: s).foldr (fun k acc => Z_c k * acc) 1) =
              ((1 + e_g : ℝ) : ℂ) • ((c_empty⁻¹ : ℝ) : ℂ) •
                (Z_c i * ((((1 + e_g) ^ ((j :: s).length - 1) : ℝ) : ℂ) •
                  ((((c_empty : ℝ) ^ (1 - ((j :: s).length : ℤ)) : ℝ) : ℂ) •
                    (j :: s).foldr (fun k acc => Z_c k * acc) 1))) := by
            rw [← hA_step, hlen_eq, pow_succ']
            simp only [Matrix.mul_smul, smul_smul, Complex.ofReal_inv]
            apply congrArg (· • (Z_c i * (j :: s).foldr (fun k acc => Z_c k * acc) 1))
            push_cast; ring
          have hsc_lhs : ((1 + e_g : ℝ) : ℂ) • ((c_empty⁻¹ : ℝ) : ℂ) •
              (Z_c i * Z lam (U_T ∪ (j :: s).toFinset.biUnion M)) =
              ((1 + e_g : ℝ) : ℂ) • (Z_c i * (((c_empty : ℂ)⁻¹) • Z lam (U_T ∪ (j :: s).toFinset.biUnion M))) := by
            simp only [Matrix.mul_smul, Complex.ofReal_inv]
          rw [hsc_rhs, ← hsc_lhs]
          exact hhi2
  -- Specialize hPeel_iter to List.finRange C.p
  have hfin_ne : List.finRange C.p ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_finRange, List.length_nil] at this
    have := C.hp_pos; omega
  have hU_univ : U_T ∪ (List.finRange C.p).toFinset.biUnion M = Finset.univ := by
    ext w
    simp only [Finset.mem_univ, iff_true, Finset.mem_union, Finset.mem_biUnion,
      List.mem_toFinset, List.mem_finRange, true_and]
    cases w with
    | inl x => left; exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    | inr u =>
      right
      rcases Finset.mem_biUnion.mp u.1.1.2 with ⟨i, _, hui⟩
      exact ⟨i, Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩, rfl⟩⟩
  let A : ClOp K k₀ := (((c_empty : ℝ) ^ (1 - (C.p : ℤ)) : ℝ) : ℂ) •
    (List.finRange C.p).foldr (fun i acc => Z_c i * acc) 1
  have hA_pd : A.PosDef :=
    posDef_smul_pos (hFold_props (List.finRange C.p)).1 (zpow_pos hc_empty_pos _)
  obtain ⟨hPeel_lo_raw, hPeel_hi_raw⟩ := hPeel_iter (List.finRange C.p) (List.nodup_finRange C.p) hfin_ne
  rw [List.length_finRange, hU_univ] at hPeel_lo_raw hPeel_hi_raw
  let e_peel : ℝ := C_peel * Real.exp (-c * (g : ℝ))
  have he_peel_eq : e_peel = 10 * e_g := by simp only [e_peel, C_peel, e_g]; ring
  have hpow_lo : 1 - e_peel ≤ (1 - e_g) ^ (C.p - 1) := by
    have hk : C.p - 1 ≤ 5 := by have := C.hp_le; omega
    have h1 : 1 - ((C.p - 1 : ℕ) : ℝ) * e_g ≤ (1 - e_g) ^ (C.p - 1) := by
      have hbern := one_add_mul_le_pow (a := -e_g) (by linarith) (C.p - 1)
      rw [← sub_eq_add_neg] at hbern
      linarith
    have h2 : ((C.p - 1 : ℕ) : ℝ) ≤ 10 := by exact_mod_cast le_trans hk (by decide)
    rw [he_peel_eq]
    nlinarith only [h1, h2, he_g_nonneg]
  have hpow_hi : (1 + e_g) ^ (C.p - 1) ≤ 1 + e_peel := by
    have hk : C.p - 1 ≤ 5 := by have := C.hp_le; omega
    have h1 : (1 + e_g) ^ (C.p - 1) ≤ (1 + e_g) ^ 5 :=
      pow_le_pow_right₀ (by linarith) hk
    have h2 : (1 + e_g) ^ 5 ≤ 1 + 10 * e_g := by
      have hsq : e_g ^ 2 ≤ e_g / 12 := by nlinarith only [he_g_nonneg, he_g_le_12]
      have hcu : e_g ^ 3 ≤ e_g / 12 := by nlinarith only [he_g_nonneg, he_g_le_12, hsq]
      have h4 : e_g ^ 4 ≤ e_g / 12 := by nlinarith only [he_g_nonneg, he_g_le_12, hcu]
      have h5 : e_g ^ 5 ≤ e_g / 12 := by nlinarith only [he_g_nonneg, he_g_le_12, h4]
      have hexp5 : (1 + e_g) ^ 5 = 1 + 5 * e_g + 10 * e_g ^ 2 + 10 * e_g ^ 3 + 5 * e_g ^ 4 + e_g ^ 5 := by ring
      linarith
    rw [he_peel_eq]; linarith
  have hPeel_lo : loewnerLe (((1 - e_peel : ℝ) : ℂ) • A) (Z lam Finset.univ) :=
    loewnerLe_trans (loewnerLe_smul_self_mono hA_pd.posSemidef hpow_lo) hPeel_lo_raw
  have hPeel_hi : loewnerLe (Z lam Finset.univ) (((1 + e_peel : ℝ) : ℂ) • A) :=
    loewnerLe_trans hPeel_hi_raw (loewnerLe_smul_self_mono hA_pd.posSemidef hpow_hi)
  -- Step 1.5: Half-conjugation bound ‖(CFC.sqrt A)⁻¹ * majorana u * CFC.sqrt A‖ ≤ 4/3
  have hZc_comm_fold : ∀ (a : Fin C.p) (L : List (Fin C.p)),
      Z_c a * L.foldr (fun k acc => Z_c k * acc) 1 =
        L.foldr (fun k acc => Z_c k * acc) 1 * Z_c a := by
    intro a L
    induction L with
    | nil => simp
    | cons k s ihs =>
      simp only [List.foldr_cons]
      calc Z_c a * (Z_c k * s.foldr (fun m acc => Z_c m * acc) 1)
          = (Z_c a * Z_c k) * s.foldr (fun m acc => Z_c m * acc) 1 := by simp only [Matrix.mul_assoc]
        _ = Z_c k * (Z_c a * s.foldr (fun m acc => Z_c m * acc) 1) := by
            rw [hZc_comm a k]; simp only [Matrix.mul_assoc]
        _ = Z_c k * (s.foldr (fun m acc => Z_c m * acc) 1 * Z_c a) := by rw [ihs]
        _ = (Z_c k * s.foldr (fun m acc => Z_c m * acc) 1) * Z_c a := by simp only [Matrix.mul_assoc]
  have hHalf_conj : ∀ u : MajoranaIdx K k₀,
      opNorm ((CFC.sqrt A)⁻¹ * majorana u * CFC.sqrt A) ≤ (4 : ℝ) / 3 := by
    intro u
    apply prop_6_6_part2_hadamard_half_conj A (majorana u) hA_pd (majorana_isUnitary u)
    rcases Finset.mem_biUnion.mp u.1.1.2 with ⟨i₀, _, hui₀⟩
    -- Factor A = Z_c i₀ * R_rest where R_rest commutes with Z_c i₀ and majorana u
    have hsplit_fold : ∀ (L : List (Fin C.p)), L.Nodup → i₀ ∈ L →
        ∃ R_L : ClOp K k₀, R_L.PosDef ∧
          Z_c i₀ * R_L = R_L * Z_c i₀ ∧
          R_L * majorana u = majorana u * R_L ∧
          L.foldr (fun j acc => Z_c j * acc) 1 = Z_c i₀ * R_L := by
      intro L
      induction L with
      | nil => intro _ h; simp at h
      | cons j t ih =>
        intro hnd hmem
        rcases List.nodup_cons.mp hnd with ⟨hjt, hndt⟩
        rcases List.mem_cons.mp hmem with rfl | hit
        · refine ⟨t.foldr (fun k acc => Z_c k * acc) 1, (hFold_props t).1,
            hZc_comm_fold i₀ t, ?_, rfl⟩
          have hnot_in_t : ∀ k ∈ t, Sum.inr u ∉ U_T ∪ M k := by
            intro k hk huin
            rcases Finset.mem_union.mp huin with huT | huMk
            · exact hUT_no_mode u huT
            · rcases Finset.mem_image.mp huMk with ⟨v, hv, heq⟩
              have huv : u = v := Sum.inr.inj heq.symm
              subst huv
              exact Finset.disjoint_left.mp (hK_disj i₀ k (fun h => hjt (h ▸ hk)))
                hui₀ (Finset.mem_filter.mp hv).2
          clear ih hjt hndt hnd hmem
          induction t with
          | nil => simp
          | cons k s ihs =>
            simp only [List.foldr_cons]
            have hk := hZ_comm_mode lam hlam_mem (U_T ∪ M k) u (hnot_in_t k List.mem_cons_self)
            have hs := ihs (fun m hm => hnot_in_t m (List.mem_cons_of_mem k hm))
            calc (Z_c k * s.foldr (fun m acc => Z_c m * acc) 1) * majorana u
                = Z_c k * (s.foldr (fun m acc => Z_c m * acc) 1 * majorana u) := by simp only [Matrix.mul_assoc]
              _ = Z_c k * (majorana u * s.foldr (fun m acc => Z_c m * acc) 1) := by rw [hs]
              _ = (Z_c k * majorana u) * s.foldr (fun m acc => Z_c m * acc) 1 := by simp only [Matrix.mul_assoc]
              _ = (majorana u * Z_c k) * s.foldr (fun m acc => Z_c m * acc) 1 := by rw [hk]
              _ = majorana u * (Z_c k * s.foldr (fun m acc => Z_c m * acc) 1) := by simp only [Matrix.mul_assoc]
        · obtain ⟨R_t, hRt_pd, hRt_commZ, hRt_commU, hRt_eq⟩ := ih hndt hit
          have hji₀ : j ≠ i₀ := fun h => hjt (h ▸ hit)
          have hu_not_j : Sum.inr u ∉ U_T ∪ M j := by
            intro huin
            rcases Finset.mem_union.mp huin with huT | huMj
            · exact hUT_no_mode u huT
            · rcases Finset.mem_image.mp huMj with ⟨v, hv, heq⟩
              have huv : u = v := Sum.inr.inj heq.symm
              subst huv
              exact Finset.disjoint_left.mp (hK_disj j i₀ hji₀)
                (Finset.mem_filter.mp hv).2 hui₀
          have hZj_commU : Z_c j * majorana u = majorana u * Z_c j :=
            hZ_comm_mode lam hlam_mem (U_T ∪ M j) u hu_not_j
          have hZj_commRt : Z_c j * R_t = R_t * Z_c j := by
            have hZj_comm_t : Z_c j * (Z_c i₀ * R_t) = (Z_c i₀ * R_t) * Z_c j := by
              rw [← hRt_eq]
              exact hZc_comm_fold j t
            obtain ⟨_, hZi_li⟩ := posDef_mul_inv_self_b2 (hZc_pd i₀)
            calc Z_c j * R_t = (Z_c i₀)⁻¹ * (Z_c i₀ * (Z_c j * R_t)) := by
                  rw [← Matrix.mul_assoc, hZi_li, Matrix.one_mul]
              _ = (Z_c i₀)⁻¹ * (Z_c j * (Z_c i₀ * R_t)) := by
                  rw [← Matrix.mul_assoc (Z_c i₀), ← hZc_comm j i₀, Matrix.mul_assoc]
              _ = (Z_c i₀)⁻¹ * ((Z_c i₀ * R_t) * Z_c j) := by rw [hZj_comm_t]
              _ = ((Z_c i₀)⁻¹ * Z_c i₀) * R_t * Z_c j := by simp only [Matrix.mul_assoc]
              _ = R_t * Z_c j := by rw [hZi_li, Matrix.one_mul]
          refine ⟨Z_c j * R_t, posDef_mul_of_comm (hZc_pd j) hRt_pd hZj_commRt, ?_, ?_, ?_⟩
          · calc Z_c i₀ * (Z_c j * R_t) = (Z_c i₀ * Z_c j) * R_t := by simp only [Matrix.mul_assoc]
              _ = Z_c j * (Z_c i₀ * R_t) := by rw [hZc_comm i₀ j]; simp only [Matrix.mul_assoc]
              _ = (Z_c j * R_t) * Z_c i₀ := by rw [hRt_commZ]; simp only [Matrix.mul_assoc]
          · calc (Z_c j * R_t) * majorana u = Z_c j * (R_t * majorana u) := by simp only [Matrix.mul_assoc]
              _ = (Z_c j * majorana u) * R_t := by rw [hRt_commU]; simp only [Matrix.mul_assoc]
              _ = majorana u * (Z_c j * R_t) := by rw [hZj_commU]; simp only [Matrix.mul_assoc]
          · simp only [List.foldr_cons, hRt_eq]
            calc Z_c j * (Z_c i₀ * R_t) = (Z_c j * Z_c i₀) * R_t := by simp only [Matrix.mul_assoc]
              _ = Z_c i₀ * (Z_c j * R_t) := by rw [hZc_comm j i₀]; simp only [Matrix.mul_assoc]
    obtain ⟨R₀, hR₀_pd, hR₀_commZ, hR₀_commU, hR₀_eq⟩ :=
      hsplit_fold (List.finRange C.p) (List.nodup_finRange C.p) (List.mem_finRange i₀)
    let R_rest : ClOp K k₀ := (((c_empty : ℝ) ^ (1 - (C.p : ℤ)) : ℝ) : ℂ) • R₀
    have hR_pd : R_rest.PosDef := posDef_smul_pos hR₀_pd (zpow_pos hc_empty_pos _)
    have hA_eq_ZR : A = Z_c i₀ * R_rest := by
      simp only [A, R_rest, hR₀_eq, Matrix.mul_smul]
    have hR_commZ : Z_c i₀ * R_rest = R_rest * Z_c i₀ := by
      simp only [R_rest, Matrix.mul_smul, Matrix.smul_mul, hR₀_commZ]
    have hR_commU : R_rest * majorana u = majorana u * R_rest := by
      simp only [R_rest, Matrix.mul_smul, Matrix.smul_mul, hR₀_commU]
    obtain ⟨hA_ri, hA_li⟩ := posDef_mul_inv_self_b2 hA_pd
    obtain ⟨hZi_ri, hZi_li⟩ := posDef_mul_inv_self_b2 (hZc_pd i₀)
    obtain ⟨hR_ri, hR_li⟩ := posDef_mul_inv_self_b2 hR_pd
    have hA_inv : A⁻¹ = (Z_c i₀)⁻¹ * R_rest⁻¹ := by
      have hmul : ((Z_c i₀)⁻¹ * R_rest⁻¹) * A = 1 := by
        rw [hA_eq_ZR, hR_commZ]
        calc ((Z_c i₀)⁻¹ * R_rest⁻¹) * (R_rest * Z_c i₀)
            = (Z_c i₀)⁻¹ * (R_rest⁻¹ * R_rest) * Z_c i₀ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hR_li, Matrix.mul_one, hZi_li]
      calc A⁻¹ = (((Z_c i₀)⁻¹ * R_rest⁻¹) * A) * A⁻¹ := by rw [hmul, Matrix.one_mul]
        _ = (Z_c i₀)⁻¹ * R_rest⁻¹ := by rw [Matrix.mul_assoc, hA_ri, Matrix.mul_one]
    have hConj_reduce : A⁻¹ * majorana u * A = (Z_c i₀)⁻¹ * majorana u * Z_c i₀ := by
      rw [hA_inv, hA_eq_ZR, hR_commZ]
      calc (Z_c i₀)⁻¹ * R_rest⁻¹ * majorana u * (R_rest * Z_c i₀)
          = (Z_c i₀)⁻¹ * R_rest⁻¹ * (majorana u * R_rest) * Z_c i₀ := by simp only [Matrix.mul_assoc]
        _ = (Z_c i₀)⁻¹ * (R_rest⁻¹ * R_rest) * majorana u * Z_c i₀ := by
            rw [← hR_commU]; simp only [Matrix.mul_assoc]
        _ = (Z_c i₀)⁻¹ * majorana u * Z_c i₀ := by rw [hR_li, Matrix.mul_one]
    -- Now reduce Z_c i₀ = Z' * B_u where Z' = Z lam ((U_T ∪ M i₀).erase (Sum.inr u))
    let U₀ : Finset (B2Label T K k₀) := U_T ∪ M i₀
    let w_u : B2Label T K k₀ := Sum.inr u
    have hwu_mem : w_u ∈ U₀ :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui₀⟩, rfl⟩)
    let Z' := Z lam (U₀.erase w_u)
    have hZ'_pd : Z'.PosDef := hZ_pd _
    obtain ⟨hZ'_ri, hZ'_li⟩ := posDef_mul_inv_self_b2 hZ'_pd
    have hZ'_commU : Z' * majorana u = majorana u * Z' :=
      hZ_comm_mode lam hlam_mem (U₀.erase w_u) u (Finset.notMem_erase w_u U₀)
    let B_u := Z'⁻¹ * Z_c i₀
    let B_u_inv := (Z_c i₀)⁻¹ * Z'
    have hBu_ri : B_u * B_u_inv = 1 := by
      calc (Z'⁻¹ * Z_c i₀) * ((Z_c i₀)⁻¹ * Z')
          = Z'⁻¹ * (Z_c i₀ * (Z_c i₀)⁻¹) * Z' := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hZi_ri, Matrix.mul_one, hZ'_li]
    have hConj_Bu : (Z_c i₀)⁻¹ * majorana u * Z_c i₀ = B_u_inv * majorana u * B_u := by
      calc (Z_c i₀)⁻¹ * majorana u * Z_c i₀
          = (Z_c i₀)⁻¹ * (Z' * Z'⁻¹) * majorana u * Z_c i₀ := by rw [hZ'_ri, Matrix.mul_one]
        _ = B_u_inv * (Z'⁻¹ * majorana u) * Z_c i₀ := by simp only [B_u_inv, Matrix.mul_assoc]
        _ = B_u_inv * majorana u * B_u := by
            have hZ'i_commU : Z'⁻¹ * majorana u = majorana u * Z'⁻¹ := by
              calc Z'⁻¹ * majorana u = Z'⁻¹ * majorana u * (Z' * Z'⁻¹) := by rw [hZ'_ri, Matrix.mul_one]
                _ = Z'⁻¹ * (majorana u * Z') * Z'⁻¹ := by simp only [Matrix.mul_assoc]
                _ = Z'⁻¹ * (Z' * majorana u) * Z'⁻¹ := by rw [← hZ'_commU]
                _ = (Z'⁻¹ * Z') * majorana u * Z'⁻¹ := by simp only [Matrix.mul_assoc]
                _ = majorana u * Z'⁻¹ := by rw [hZ'_li, Matrix.one_mul]
            rw [hZ'i_commU]; simp only [B_u, Matrix.mul_assoc]
    have hBu_sub : opNorm (B_u - 1) ≤ C₂ * lam := by
      have h := hTw_bound U₀ U₀ w_u (Finset.Subset.refl _) hwu_mem
      have heq : Z'⁻¹ * (Z_c i₀ * Z'⁻¹) * Z' = B_u := by
        calc Z'⁻¹ * (Z_c i₀ * Z'⁻¹) * Z' = Z'⁻¹ * Z_c i₀ * (Z'⁻¹ * Z') := by simp only [Matrix.mul_assoc]
          _ = B_u := by rw [hZ'_li, Matrix.mul_one]
      simpa only [Z', Z_c, U₀, heq] using h
    have hBu_norm : opNorm B_u ≤ (4 : ℝ) / 3 := by
      have h1 := opNorm_le_one_add_of_sub_one_b2 hBu_sub
      linarith
    have hBu_inv_norm : opNorm B_u_inv ≤ (4 : ℝ) / 3 := by
      have h1 := opNorm_inv_le_of_sub_one_b2 (by linarith) hBu_ri hBu_sub
      have h2 : (1 - C₂ * lam)⁻¹ ≤ ((3 : ℝ) / 4)⁻¹ :=
        (inv_le_inv₀ (by linarith) (by norm_num)).mpr (by linarith)
      linarith [show ((3 : ℝ) / 4)⁻¹ = (4 : ℝ) / 3 by norm_num]
    rw [hConj_reduce, hConj_Bu]
    have hprod1 : opNorm B_u_inv * opNorm (majorana u) ≤ ((4 : ℝ) / 3) * 1 :=
      mul_le_mul hBu_inv_norm (opNorm_majorana_le_one u) (opNorm_nonneg _) (by norm_num)
    calc opNorm (B_u_inv * majorana u * B_u)
        ≤ opNorm (B_u_inv * majorana u) * opNorm B_u := opNorm_mul_le _ _
      _ ≤ (opNorm B_u_inv * opNorm (majorana u)) * opNorm B_u :=
          mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
      _ ≤ (((4 : ℝ) / 3) * 1) * ((4 : ℝ) / 3) :=
          mul_le_mul hprod1 hBu_norm (opNorm_nonneg _) (by norm_num)
      _ = (16 : ℝ) / 9 := by norm_num
  -- Step 1.6: Restoration using L = (CFC.sqrt ρ_prod)⁻¹ * CFC.sqrt ρK₀ = c_L • matExp (quadOp Y_mat)
  obtain ⟨hSA_herm, hSA_sq, hSA_pd, hSA_ri, hSA_li, _⟩ := posDef_sqrt_props_b2 hA_pd
  let S_A := CFC.sqrt A
  let Q_Y := S_A⁻¹ * quadOp Y_mat * S_A
  let E_L := matExp Q_Y - 1
  have hQY_norm : opNorm Q_Y ≤ ((4 : ℝ) / 9) * C₁ * Real.exp (-c * (g : ℝ)) := by
    have h1 := opNorm_quadOp_conj_le hSA_ri hHalf_conj Y_mat
    have hexp_le : Real.exp (-c₁ * (g : ℝ)) ≤ Real.exp (-c * (g : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hg0 : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
      exact mul_le_mul_of_nonneg_right (neg_le_neg hc_le1) hg0
    calc opNorm Q_Y
        ≤ ((4 : ℝ) / 9) * ∑ u, ∑ v, ‖Y_mat u v‖ := h1
      _ ≤ ((4 : ℝ) / 9) * (C₁ * Real.exp (-c₁ * (g : ℝ))) :=
          mul_le_mul_of_nonneg_left hY_l1 (by norm_num)
      _ ≤ ((4 : ℝ) / 9) * (C₁ * Real.exp (-c * (g : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (le_of_lt hC₁)) (by norm_num)
      _ = ((4 : ℝ) / 9) * C₁ * Real.exp (-c * (g : ℝ)) := by ring
  let e_L : ℝ := C_L * Real.exp (-c * (g : ℝ))
  have he_L_le_ninth : e_L ≤ (1 : ℝ) / 9 := by
    have h1 : 36 * C_L ≤ B_big := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : 36 * e_L ≤ B_big * Real.exp (-c * (g : ℝ)) := by
      have : 36 * e_L = (36 * C_L) * Real.exp (-c * (g : ℝ)) := by simp only [e_L]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
    linarith
  have hQY_le1 : opNorm Q_Y ≤ 1 := by
    have : ((4 : ℝ) / 9) * C₁ * Real.exp (-c * (g : ℝ)) = e_L / 3 := by simp only [e_L, C_L]; ring
    linarith
  have hEL_norm : opNorm E_L ≤ e_L := by
    calc opNorm E_L
        ≤ Real.exp (opNorm Q_Y) - 1 := opNorm_matExp_sub_one_le Q_Y
      _ ≤ 3 * opNorm Q_Y := real_exp_sub_one_le_three_mul (opNorm_nonneg _) hQY_le1
      _ ≤ 3 * (((4 : ℝ) / 9) * C₁ * Real.exp (-c * (g : ℝ))) := by linarith
      _ = e_L := by simp only [e_L, C_L]; ring
  have hRest_loewner :
      loewnerLe (((1 - 3 * e_L : ℝ) : ℂ) • A) (matExp (quadOp Y_mat) * A * (matExp (quadOp Y_mat))ᴴ) ∧
      loewnerLe (matExp (quadOp Y_mat) * A * (matExp (quadOp Y_mat))ᴴ) (((1 + 3 * e_L : ℝ) : ℂ) • A) := by
    have hconj_exp : S_A⁻¹ * matExp (quadOp Y_mat) * S_A = 1 + E_L := by
      rw [matExp_conj_inv_b2 hSA_ri hSA_li]
      simp only [E_L, Q_Y]; abel
    have hmul_SA : matExp (quadOp Y_mat) * S_A = S_A * (1 + E_L) := by
      calc matExp (quadOp Y_mat) * S_A
          = (S_A * S_A⁻¹) * matExp (quadOp Y_mat) * S_A := by rw [hSA_ri, Matrix.one_mul]
        _ = S_A * (S_A⁻¹ * matExp (quadOp Y_mat) * S_A) := by simp only [Matrix.mul_assoc]
        _ = S_A * (1 + E_L) := by rw [hconj_exp]
    have hSA_herm' : S_Aᴴ = S_A := hSA_herm.eq
    have hSA_sq' : S_A * S_A = A := hSA_sq
    have hF_eq : (1 + E_Lᴴ) * S_A = S_A * (matExp (quadOp Y_mat))ᴴ := by
      have h := congrArg Matrix.conjTranspose hmul_SA
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        hSA_herm'] at h
      exact h.symm
    have hELH_norm : opNorm E_Lᴴ ≤ (1 : ℝ) / 9 := by
      rw [opNorm_conjTranspose]; exact le_trans hEL_norm he_L_le_ninth
    obtain ⟨hs_lo, hs_hi⟩ := lemma_C_4_part1_F_sandwich S_A E_Lᴴ hELH_norm
    rw [hF_eq, opNorm_conjTranspose] at hs_lo hs_hi
    have hF_sq : (S_A * (matExp (quadOp Y_mat))ᴴ)ᴴ * (S_A * (matExp (quadOp Y_mat))ᴴ) =
        matExp (quadOp Y_mat) * A * (matExp (quadOp Y_mat))ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSA_herm',
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S_A S_A, hSA_sq']
    have hSA_sq'' : S_Aᴴ * S_A = A := by rw [hSA_herm', hSA_sq']
    rw [hF_sq, hSA_sq''] at hs_lo hs_hi
    exact ⟨loewnerLe_trans (loewnerLe_smul_self_mono hA_pd.posSemidef (by linarith)) hs_lo,
      loewnerLe_trans hs_hi (loewnerLe_smul_self_mono hA_pd.posSemidef (by linarith))⟩
  -- Step 1.7: Combine Peeling + Restoration + Conjugation by CFC.sqrt ρ_prod
  obtain ⟨hSK₀_herm, hSK₀_sq, _, _, _, _⟩ := posDef_sqrt_props_b2 hρK₀_pd
  obtain ⟨hSprod_herm, hSprod_sq, hSprod_pd, hSprod_ri, hSprod_li, _⟩ :=
    posDef_sqrt_props_b2 hρprod_pd
  have hSK₀_herm' : (CFC.sqrt ρK₀)ᴴ = CFC.sqrt ρK₀ := hSK₀_herm.eq
  have hSprod_herm' : (CFC.sqrt ρ_prod)ᴴ = CFC.sqrt ρ_prod := hSprod_herm.eq
  have hSK₀_eq : CFC.sqrt ρK₀ = (c_L : ℂ) • (CFC.sqrt ρ_prod * matExp (quadOp Y_mat)) := by
    calc CFC.sqrt ρK₀
        = (CFC.sqrt ρ_prod * (CFC.sqrt ρ_prod)⁻¹) * CFC.sqrt ρK₀ := by rw [hSprod_ri, Matrix.one_mul]
      _ = CFC.sqrt ρ_prod * ((CFC.sqrt ρ_prod)⁻¹ * CFC.sqrt ρK₀) := by simp only [Matrix.mul_assoc]
      _ = CFC.sqrt ρ_prod * ((c_L : ℂ) • matExp (quadOp Y_mat)) := by rw [hL_eq]
      _ = (c_L : ℂ) • (CFC.sqrt ρ_prod * matExp (quadOp Y_mat)) := Matrix.mul_smul _ _ _
  have hSK₀_conj_A : CFC.sqrt ρK₀ * A * CFC.sqrt ρK₀ =
      ((c_L ^ 2 : ℝ) : ℂ) • (CFC.sqrt ρ_prod * (matExp (quadOp Y_mat) * A * (matExp (quadOp Y_mat))ᴴ) *
        CFC.sqrt ρ_prod) := by
    have hSK₀_R : CFC.sqrt ρK₀ = (c_L : ℂ) • ((matExp (quadOp Y_mat))ᴴ * CFC.sqrt ρ_prod) := by
      have h := congrArg Matrix.conjTranspose hSK₀_eq
      rw [hSK₀_herm', Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_mul, hSprod_herm'] at h
      exact h
    conv_lhs => arg 1; arg 1; rw [hSK₀_eq]
    conv_lhs => arg 2; rw [hSK₀_R]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    apply congrArg (· • _)
    push_cast; ring
  -- Conjugate peeling bounds by CFC.sqrt ρK₀
  have hPeel_conj_lo := loewnerLe_conj hPeel_lo (CFC.sqrt ρK₀)
  have hPeel_conj_hi := loewnerLe_conj hPeel_hi (CFC.sqrt ρK₀)
  rw [hSK₀_herm', Matrix.mul_smul, Matrix.smul_mul] at hPeel_conj_lo hPeel_conj_hi
  rw [hSK₀_conj_A] at hPeel_conj_lo hPeel_conj_hi
  -- Conjugate restoration bounds by CFC.sqrt ρ_prod
  let M_core : ClOp K k₀ := CFC.sqrt ρ_prod * A * CFC.sqrt ρ_prod
  have hRest_conj_lo : loewnerLe (((1 - 3 * e_L : ℝ) : ℂ) • M_core)
      (CFC.sqrt ρ_prod * (matExp (quadOp Y_mat) * A * (matExp (quadOp Y_mat))ᴴ) * CFC.sqrt ρ_prod) := by
    have h := loewnerLe_conj hRest_loewner.1 (CFC.sqrt ρ_prod)
    rw [hSprod_herm', Matrix.mul_smul (CFC.sqrt ρ_prod) (((1 - 3 * e_L : ℝ) : ℂ)) A,
      Matrix.smul_mul] at h
    exact h
  have hRest_conj_hi : loewnerLe
      (CFC.sqrt ρ_prod * (matExp (quadOp Y_mat) * A * (matExp (quadOp Y_mat))ᴴ) * CFC.sqrt ρ_prod)
      (((1 + 3 * e_L : ℝ) : ℂ) • M_core) := by
    have h := loewnerLe_conj hRest_loewner.2 (CFC.sqrt ρ_prod)
    rw [hSprod_herm', Matrix.mul_smul (CFC.sqrt ρ_prod) (((1 + 3 * e_L : ℝ) : ℂ)) A,
      Matrix.smul_mul] at h
    exact h
  -- Chain with positive scalar Z₀ * c_L^2
  have hZ₀_pos := posDef_trace_pos_b2 (gibbsUnnorm_posDef_of_herm (quadHam_H0_isHermitian sys) β)
  let z₀ : ℝ := (gibbsUnnorm β sys.H0).trace.re
  have hz₀_pos : 0 < z₀ := hZ₀_pos.1
  have hz₀_eq : (gibbsUnnorm β sys.H0).trace = (z₀ : ℂ) := Complex.ext rfl hZ₀_pos.2
  have he_peel_le_half : e_peel ≤ (1 : ℝ) / 2 := by
    have h1 : 2 * C_peel ≤ B_big := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : 2 * e_peel ≤ B_big * Real.exp (-c * (g : ℝ)) := by
      have : 2 * e_peel = (2 * C_peel) * Real.exp (-c * (g : ℝ)) := by simp only [e_peel]; ring
      rw [this]; exact mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
    linarith
  have h3eL_le_half : 3 * e_L ≤ (1 : ℝ) / 2 := by
    have h1 : 6 * C_L ≤ B_big := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : 6 * e_L ≤ B_big * Real.exp (-c * (g : ℝ)) := by
      have : 6 * e_L = (6 * C_L) * Real.exp (-c * (g : ℝ)) := by simp only [e_L]; ring
      rw [this]; exact mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
    linarith
  have hM_core_psd : M_core.PosSemidef := by
    have h := hA_pd.posSemidef.conjTranspose_mul_mul_same (CFC.sqrt ρ_prod)
    rwa [hSprod_herm'] at h
  have hChain_lo : loewnerLe (((1 - C₀ * Real.exp (-c * (g : ℝ)) : ℝ) : ℂ) • (((z₀ * c_L ^ 2 : ℝ) : ℂ) • M_core))
      (fermPartialTrace hKsubT (gibbsUnnorm β sys.H)) := by
    rw [hFull_id, hz₀_eq]
    have h1 := loewnerLe_smul_nonneg hPeel_conj_lo (le_of_lt hz₀_pos)
    have h2 := loewnerLe_smul_nonneg hRest_conj_lo
      (show 0 ≤ z₀ * ((1 - e_peel) * c_L ^ 2) by
        have h1e : 0 ≤ 1 - e_peel := by linarith
        positivity)
    have hprod_lo : 1 - C₀ * Real.exp (-c * (g : ℝ)) ≤ (1 - e_peel) * (1 - 3 * e_L) := by
      have he_peel_nn : 0 ≤ e_peel := by positivity
      have he_L_nn : 0 ≤ e_L := by positivity
      have hC₀_exp : C₀ * Real.exp (-c * (g : ℝ)) = 2 * (e_peel + 3 * e_L) := by
        simp only [C₀, e_peel, e_L]; ring
      nlinarith only [he_peel_nn, he_L_nn, he_peel_le_half, h3eL_le_half, hC₀_exp]
    have h3 : loewnerLe (((1 - C₀ * Real.exp (-c * (g : ℝ)) : ℝ) : ℂ) • (((z₀ * c_L ^ 2 : ℝ) : ℂ) • M_core))
        (((z₀ * ((1 - e_peel) * c_L ^ 2) : ℝ) : ℂ) • (((1 - 3 * e_L : ℝ) : ℂ) • M_core)) := by
      rw [smul_smul, smul_smul]
      have hle_sc : (1 - C₀ * Real.exp (-c * (g : ℝ))) * (z₀ * c_L ^ 2) ≤
          (z₀ * ((1 - e_peel) * c_L ^ 2)) * (1 - 3 * e_L) := by
        have : (z₀ * ((1 - e_peel) * c_L ^ 2)) * (1 - 3 * e_L) =
            ((1 - e_peel) * (1 - 3 * e_L)) * (z₀ * c_L ^ 2) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hprod_lo (by positivity)
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      exact loewnerLe_smul_self_mono hM_core_psd hle_sc
    have hmid_eq : (z₀ : ℂ) • ((1 - e_peel : ℝ) : ℂ) • ((c_L ^ 2 : ℝ) : ℂ) •
        (CFC.sqrt ρ_prod * (matExp (quadOp Y_mat) * A * (matExp (quadOp Y_mat))ᴴ) * CFC.sqrt ρ_prod) =
        ((z₀ * ((1 - e_peel) * c_L ^ 2) : ℝ) : ℂ) •
          (CFC.sqrt ρ_prod * (matExp (quadOp Y_mat) * A * (matExp (quadOp Y_mat))ᴴ) * CFC.sqrt ρ_prod) := by
      rw [smul_smul, smul_smul]
      apply congrArg (· • _)
      push_cast; ring
    rw [hmid_eq] at h1
    exact loewnerLe_trans h3 (loewnerLe_trans h2 h1)
  have hChain_hi : loewnerLe (fermPartialTrace hKsubT (gibbsUnnorm β sys.H))
      (((1 + C₀ * Real.exp (-c * (g : ℝ)) : ℝ) : ℂ) • (((z₀ * c_L ^ 2 : ℝ) : ℂ) • M_core)) := by
    rw [hFull_id, hz₀_eq]
    have h1 := loewnerLe_smul_nonneg hPeel_conj_hi (le_of_lt hz₀_pos)
    have h2 := loewnerLe_smul_nonneg hRest_conj_hi
      (show 0 ≤ z₀ * ((1 + e_peel) * c_L ^ 2) by
        have h1e : 0 ≤ 1 + e_peel := by linarith
        positivity)
    have hprod_hi : (1 + e_peel) * (1 + 3 * e_L) ≤ 1 + C₀ * Real.exp (-c * (g : ℝ)) := by
      have he_peel_nn : 0 ≤ e_peel := by positivity
      have he_L_nn : 0 ≤ e_L := by positivity
      have hC₀_exp : C₀ * Real.exp (-c * (g : ℝ)) = 2 * (e_peel + 3 * e_L) := by
        simp only [C₀, e_peel, e_L]; ring
      nlinarith only [he_peel_nn, he_L_nn, he_peel_le_half, h3eL_le_half, hC₀_exp]
    have h3 : loewnerLe (((z₀ * ((1 + e_peel) * c_L ^ 2) : ℝ) : ℂ) • (((1 + 3 * e_L : ℝ) : ℂ) • M_core))
        (((1 + C₀ * Real.exp (-c * (g : ℝ)) : ℝ) : ℂ) • (((z₀ * c_L ^ 2 : ℝ) : ℂ) • M_core)) := by
      rw [smul_smul, smul_smul]
      have hle_sc : (z₀ * ((1 + e_peel) * c_L ^ 2)) * (1 + 3 * e_L) ≤
          (1 + C₀ * Real.exp (-c * (g : ℝ))) * (z₀ * c_L ^ 2) := by
        have : (z₀ * ((1 + e_peel) * c_L ^ 2)) * (1 + 3 * e_L) =
            ((1 + e_peel) * (1 + 3 * e_L)) * (z₀ * c_L ^ 2) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hprod_hi (by positivity)
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      exact loewnerLe_smul_self_mono hM_core_psd hle_sc
    have hmid_eq : (z₀ : ℂ) • ((1 + e_peel : ℝ) : ℂ) • ((c_L ^ 2 : ℝ) : ℂ) •
        (CFC.sqrt ρ_prod * (matExp (quadOp Y_mat) * A * (matExp (quadOp Y_mat))ᴴ) * CFC.sqrt ρ_prod) =
        ((z₀ * ((1 + e_peel) * c_L ^ 2) : ℝ) : ℂ) •
          (CFC.sqrt ρ_prod * (matExp (quadOp Y_mat) * A * (matExp (quadOp Y_mat))ᴴ) * CFC.sqrt ρ_prod) := by
      rw [smul_smul, smul_smul]
      apply congrArg (· • _)
      push_cast; ring
    rw [hmid_eq] at h1
    exact loewnerLe_trans h1 (loewnerLe_trans h2 h3)
  -- Finally, express ((z₀ * c_L^2) • M_core) as prodFermContacts hKsub σ!
  let Z_loc : (i : Fin C.p) → ClOp (C.K i) k₀ := fun i => restrictFermOp (hKsub i) (Z_c i)
  have hZ_loc_emb : ∀ i : Fin C.p, embedFerm (hKsub i) (Z_loc i) = Z_c i := fun i =>
    embedFerm_restrictFermOp (hKsub i) (hZc_supp i)
  have hZ_loc_pd : ∀ i : Fin C.p, (Z_loc i).PosDef := fun i =>
    restrictFermOp_posDef (hKsub i) (hZc_pd i)
  have hZ_loc_even : ∀ i : Fin C.p, IsParityEven (Z_loc i) := fun i =>
    restrictFermOp_isParityEven (hKsub i) (hZc_even i)
  -- Identify CFC.sqrt ρ_prod = prodFermContacts hKsub (fun i => CFC.sqrt (ρ_i i))
  let S_i : (i : Fin C.p) → ClOp (C.K i) k₀ := fun i => CFC.sqrt (ρ_i i)
  have hSi_pd : ∀ i : Fin C.p, (S_i i).PosDef := fun i =>
    (posDef_sqrt_props_b2 (hρi_props i).1).2.2.1
  have hSi_even : ∀ i : Fin C.p, IsParityEven (S_i i) := fun i =>
    isParityEven_cfc_sqrt_b2 (hρi_props i).1.posSemidef (hρi_props i).2
  have hSprod_eq : CFC.sqrt ρ_prod = prodFermContacts hKsub S_i := by
    have hfold_comm : ∀ (L : List (Fin C.p)) (i : Fin C.p)
        (X : ClOp (C.K i) k₀) (g : (j : Fin C.p) → ClOp (C.K j) k₀),
        i ∉ L → IsParityEven X → (∀ j, IsParityEven (g j)) →
        embedFerm (hKsub i) X * L.foldr (fun j acc => embedFerm (hKsub j) (g j) * acc) 1 =
          L.foldr (fun j acc => embedFerm (hKsub j) (g j) * acc) 1 * embedFerm (hKsub i) X := by
      intro L i X g hiL hEX hg
      induction L with
      | nil => simp
      | cons j t ih =>
        have hij : i ≠ j := fun h => hiL (h ▸ List.mem_cons_self)
        have hit : i ∉ t := fun h => hiL (List.mem_cons_of_mem j h)
        have hcomm_ij : embedFerm (hKsub i) X * embedFerm (hKsub j) (g j) =
            embedFerm (hKsub j) (g j) * embedFerm (hKsub i) X :=
          lemma_C_2_part1_disjoint_even_comm _ _ _ _ (hK_disj i j hij)
            (embedFerm_isFermSupportedOn_b2m _ _) (embedFerm_isParityEven_b2m _ hEX)
            (embedFerm_isFermSupportedOn_b2m _ _) (embedFerm_isParityEven_b2m _ (hg j))
        simp only [List.foldr_cons]
        calc embedFerm (hKsub i) X * (embedFerm (hKsub j) (g j) * t.foldr (fun k acc => embedFerm (hKsub k) (g k) * acc) 1)
            = (embedFerm (hKsub i) X * embedFerm (hKsub j) (g j)) * t.foldr (fun k acc => embedFerm (hKsub k) (g k) * acc) 1 := by
              simp only [Matrix.mul_assoc]
          _ = embedFerm (hKsub j) (g j) * (embedFerm (hKsub i) X * t.foldr (fun k acc => embedFerm (hKsub k) (g k) * acc) 1) := by
              rw [hcomm_ij]; simp only [Matrix.mul_assoc]
          _ = embedFerm (hKsub j) (g j) * (t.foldr (fun k acc => embedFerm (hKsub k) (g k) * acc) 1 * embedFerm (hKsub i) X) := by
              rw [ih hit]
          _ = (embedFerm (hKsub j) (g j) * t.foldr (fun k acc => embedFerm (hKsub k) (g k) * acc) 1) * embedFerm (hKsub i) X := by
              simp only [Matrix.mul_assoc]
    have hfold_mul : ∀ (L : List (Fin C.p))
        (f g : (i : Fin C.p) → ClOp (C.K i) k₀),
        L.Nodup → (∀ i, IsParityEven (f i)) → (∀ i, IsParityEven (g i)) →
        L.foldr (fun i acc => embedFerm (hKsub i) (f i) * acc) 1 *
          L.foldr (fun i acc => embedFerm (hKsub i) (g i) * acc) 1 =
        L.foldr (fun i acc => embedFerm (hKsub i) (f i * g i) * acc) 1 := by
      intro L f g hnd hf hg
      induction L with
      | nil => simp
      | cons i t ih =>
        rcases List.nodup_cons.mp hnd with ⟨hit, hndt⟩
        simp only [List.foldr_cons]
        have hcomm := hfold_comm t i (g i) f hit (hg i) hf
        calc (embedFerm (hKsub i) (f i) * t.foldr (fun j acc => embedFerm (hKsub j) (f j) * acc) 1) *
              (embedFerm (hKsub i) (g i) * t.foldr (fun j acc => embedFerm (hKsub j) (g j) * acc) 1)
            = embedFerm (hKsub i) (f i) *
              (t.foldr (fun j acc => embedFerm (hKsub j) (f j) * acc) 1 * embedFerm (hKsub i) (g i)) *
              t.foldr (fun j acc => embedFerm (hKsub j) (g j) * acc) 1 := by simp only [Matrix.mul_assoc]
          _ = embedFerm (hKsub i) (f i) *
              (embedFerm (hKsub i) (g i) * t.foldr (fun j acc => embedFerm (hKsub j) (f j) * acc) 1) *
              t.foldr (fun j acc => embedFerm (hKsub j) (g j) * acc) 1 := by rw [← hcomm]
          _ = (embedFerm (hKsub i) (f i) * embedFerm (hKsub i) (g i)) *
              (t.foldr (fun j acc => embedFerm (hKsub j) (f j) * acc) 1 *
                t.foldr (fun j acc => embedFerm (hKsub j) (g j) * acc) 1) := by simp only [Matrix.mul_assoc]
          _ = embedFerm (hKsub i) (f i * g i) *
              t.foldr (fun j acc => embedFerm (hKsub j) (f j * g j) * acc) 1 := by
              rw [← embedFerm_mul_b2m, ih hndt]
    have hfold_pd : ∀ (L : List (Fin C.p)) (f : (i : Fin C.p) → ClOp (C.K i) k₀),
        L.Nodup → (∀ i, (f i).PosDef ∧ IsParityEven (f i)) →
        (L.foldr (fun i acc => embedFerm (hKsub i) (f i) * acc) 1).PosDef := by
      intro L f hnd hf
      induction L with
      | nil => exact Matrix.PosDef.one
      | cons i t ih =>
        rcases List.nodup_cons.mp hnd with ⟨hit, hndt⟩
        simp only [List.foldr_cons]
        exact posDef_mul_of_comm (embedFerm_posDef (hKsub i) (hf i).1) (ih hndt)
          (hfold_comm t i (f i) f hit (hf i).2 (fun j => (hf j).2))
    have hSprod_pd' : (prodFermContacts hKsub S_i).PosDef :=
      hfold_pd (List.finRange C.p) S_i (List.nodup_finRange C.p) (fun i => ⟨hSi_pd i, hSi_even i⟩)
    have hsq : prodFermContacts hKsub S_i * prodFermContacts hKsub S_i = ρ_prod := by
      have hSi_sq : (fun i : Fin C.p => S_i i * S_i i) = ρ_i := by
        funext i
        exact (posDef_sqrt_props_b2 (hρi_props i).1).2.1
      change (List.finRange C.p).foldr (fun i acc => embedFerm (hKsub i) (S_i i) * acc) 1 *
          (List.finRange C.p).foldr (fun i acc => embedFerm (hKsub i) (S_i i) * acc) 1 =
        prodFermContacts hKsub ρ_i
      rw [hfold_mul (List.finRange C.p) S_i S_i (List.nodup_finRange C.p) hSi_even hSi_even]
      exact congrArg (prodFermContacts hKsub) hSi_sq
    rw [← hsq, CFC.sqrt_mul_self (prodFermContacts hKsub S_i) hSprod_pd'.posSemidef.nonneg]
  -- Combine prodFermContacts S_i * prodFermContacts Z_loc * prodFermContacts S_i
  have hprod_mul : ∀ (f g : (i : Fin C.p) → ClOp (C.K i) k₀),
      (∀ i, IsParityEven (f i)) → (∀ i, IsParityEven (g i)) →
      prodFermContacts hKsub f * prodFermContacts hKsub g =
        prodFermContacts hKsub (fun i => f i * g i) := by
    intro f g hf hg
    have hfold_comm : ∀ (L : List (Fin C.p)) (i : Fin C.p)
        (X : ClOp (C.K i) k₀) (h : (j : Fin C.p) → ClOp (C.K j) k₀),
        i ∉ L → IsParityEven X → (∀ j, IsParityEven (h j)) →
        embedFerm (hKsub i) X * L.foldr (fun j acc => embedFerm (hKsub j) (h j) * acc) 1 =
          L.foldr (fun j acc => embedFerm (hKsub j) (h j) * acc) 1 * embedFerm (hKsub i) X := by
      intro L i X h hiL hEX hh
      induction L with
      | nil => simp
      | cons j t ih =>
        have hij : i ≠ j := fun h' => hiL (h' ▸ List.mem_cons_self)
        have hit : i ∉ t := fun h' => hiL (List.mem_cons_of_mem j h')
        have hcomm_ij : embedFerm (hKsub i) X * embedFerm (hKsub j) (h j) =
            embedFerm (hKsub j) (h j) * embedFerm (hKsub i) X :=
          lemma_C_2_part1_disjoint_even_comm _ _ _ _ (hK_disj i j hij)
            (embedFerm_isFermSupportedOn_b2m _ _) (embedFerm_isParityEven_b2m _ hEX)
            (embedFerm_isFermSupportedOn_b2m _ _) (embedFerm_isParityEven_b2m _ (hh j))
        simp only [List.foldr_cons]
        calc embedFerm (hKsub i) X * (embedFerm (hKsub j) (h j) * t.foldr (fun k acc => embedFerm (hKsub k) (h k) * acc) 1)
            = (embedFerm (hKsub i) X * embedFerm (hKsub j) (h j)) * t.foldr (fun k acc => embedFerm (hKsub k) (h k) * acc) 1 := by
              simp only [Matrix.mul_assoc]
          _ = embedFerm (hKsub j) (h j) * (embedFerm (hKsub i) X * t.foldr (fun k acc => embedFerm (hKsub k) (h k) * acc) 1) := by
              rw [hcomm_ij]; simp only [Matrix.mul_assoc]
          _ = embedFerm (hKsub j) (h j) * (t.foldr (fun k acc => embedFerm (hKsub k) (h k) * acc) 1 * embedFerm (hKsub i) X) := by
              rw [ih hit]
          _ = (embedFerm (hKsub j) (h j) * t.foldr (fun k acc => embedFerm (hKsub k) (h k) * acc) 1) * embedFerm (hKsub i) X := by
              simp only [Matrix.mul_assoc]
    unfold prodFermContacts
    have hnd := List.nodup_finRange C.p
    generalize List.finRange C.p = L at hnd
    induction L with
    | nil => simp
    | cons i t ih =>
      rcases List.nodup_cons.mp hnd with ⟨hit, hndt⟩
      simp only [List.foldr_cons]
      have hcomm := hfold_comm t i (g i) f hit (hg i) hf
      calc (embedFerm (hKsub i) (f i) * t.foldr (fun j acc => embedFerm (hKsub j) (f j) * acc) 1) *
            (embedFerm (hKsub i) (g i) * t.foldr (fun j acc => embedFerm (hKsub j) (g j) * acc) 1)
          = embedFerm (hKsub i) (f i) *
            (t.foldr (fun j acc => embedFerm (hKsub j) (f j) * acc) 1 * embedFerm (hKsub i) (g i)) *
            t.foldr (fun j acc => embedFerm (hKsub j) (g j) * acc) 1 := by simp only [Matrix.mul_assoc]
        _ = embedFerm (hKsub i) (f i) *
            (embedFerm (hKsub i) (g i) * t.foldr (fun j acc => embedFerm (hKsub j) (f j) * acc) 1) *
            t.foldr (fun j acc => embedFerm (hKsub j) (g j) * acc) 1 := by rw [← hcomm]
        _ = (embedFerm (hKsub i) (f i) * embedFerm (hKsub i) (g i)) *
            (t.foldr (fun j acc => embedFerm (hKsub j) (f j) * acc) 1 *
              t.foldr (fun j acc => embedFerm (hKsub j) (g j) * acc) 1) := by simp only [Matrix.mul_assoc]
        _ = embedFerm (hKsub i) (f i * g i) *
            t.foldr (fun j acc => embedFerm (hKsub j) (f j * g j) * acc) 1 := by
            rw [← embedFerm_mul_b2m, ih hndt]
  let i₀ : Fin C.p := ⟨0, C.hp_pos⟩
  let α_tot : ℝ := z₀ * c_L ^ 2 * c_empty ^ (1 - (C.p : ℤ))
  have hα_pos : 0 < α_tot := mul_pos (mul_pos hz₀_pos (sq_pos_of_pos hc_L_pos)) (zpow_pos hc_empty_pos _)
  let σ_base : (i : Fin C.p) → ClOp (C.K i) k₀ := fun i => S_i i * Z_loc i * S_i i
  let σ : (i : Fin C.p) → ClOp (C.K i) k₀ := fun i =>
    if i = i₀ then (α_tot : ℂ) • σ_base i else σ_base i
  have hσ_props : ∀ i : Fin C.p, (σ i).PosDef ∧ IsParityEven (σ i) := by
    intro i
    have hbase_pd : (σ_base i).PosDef := by
      have hSi_herm := (posDef_sqrt_props_b2 (hρi_props i).1).1
      have hSi_det : IsUnit (S_i i).det := (Matrix.isUnit_iff_isUnit_det _).mp (hSi_pd i).isUnit
      have h := posDef_conj_unit (hZ_loc_pd i) hSi_det
      rwa [hSi_herm.eq] at h
    have hbase_even : IsParityEven (σ_base i) :=
      isParityEven_mul_b2 (isParityEven_mul_b2 (hSi_even i) (hZ_loc_even i)) (hSi_even i)
    simp only [σ]
    split_ifs
    · exact ⟨posDef_smul_pos hbase_pd hα_pos, isParityEven_smul_b2 _ hbase_even⟩
    · exact ⟨hbase_pd, hbase_even⟩
  have hProd_eq : prodFermContacts hKsub σ = ((z₀ * c_L ^ 2 : ℝ) : ℂ) • M_core := by
    have h1 : prodFermContacts hKsub σ = (α_tot : ℂ) • prodFermContacts hKsub σ_base :=
      prodFermContacts_smul_at hKsub σ_base i₀ (α_tot : ℂ)
    have h2 : prodFermContacts hKsub σ_base =
        CFC.sqrt ρ_prod * prodFermContacts hKsub Z_loc * CFC.sqrt ρ_prod := by
      rw [hSprod_eq, hprod_mul S_i Z_loc hSi_even hZ_loc_even,
        hprod_mul (fun i => S_i i * Z_loc i) S_i (fun i => isParityEven_mul_b2 (hSi_even i) (hZ_loc_even i)) hSi_even]
    have hA_eq : A = (((c_empty : ℝ) ^ (1 - (C.p : ℤ)) : ℝ) : ℂ) • prodFermContacts hKsub Z_loc := by
      unfold prodFermContacts
      simp only [A, hZ_loc_emb]
    rw [h1, h2]
    simp only [M_core, hA_eq, Matrix.mul_smul, Matrix.smul_mul, smul_smul, α_tot]
    apply congrArg (· • (CFC.sqrt ρ_prod * prodFermContacts hKsub Z_loc * CFC.sqrt ρ_prod))
    push_cast; ring
  refine ⟨σ, hσ_props, ?_, ?_⟩
  · rwa [hProd_eq]
  · rwa [hProd_eq]

/-! ## Section 4: `LocalEvenFermHam` Conversion, Core Padding, and Part (2) Proof -/

private lemma norm_entry_le_opNorm_b2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (i j : ι) :
    ‖M i j‖ ≤ opNorm M := by
  let L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    (Matrix.toEuclideanLin M).toContinuousLinearMap
  let e : EuclideanSpace ℂ ι := (WithLp.equiv 2 (ι → ℂ)).symm (Pi.single j (1 : ℂ))
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      change ∑ x : ι, ‖(Pi.single j (1 : ℂ) : ι → ℂ) x‖ ^ 2 = 1
      simp [Pi.single_apply, apply_ite norm]
    nlinarith [norm_nonneg e]
  have hLe : (L e) i = M i j := by
    change (M *ᵥ Pi.single j (1 : ℂ)) i = M i j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have h1 : ‖M i j‖ ^ 2 ≤ ‖L e‖ ^ 2 := by
    rw [← hLe, EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (f := fun k => ‖(L e) k‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : ‖L e‖ ≤ opNorm M := by
    have hL : ‖L‖ = opNorm M := by
      change ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ = ‖M‖
      rw [Matrix.l2_opNorm_def]; rfl
    rw [← hL]
    simpa [he_norm] using ContinuousLinearMap.le_opNorm L e
  nlinarith [norm_nonneg (M i j), norm_nonneg (L e), opNorm_nonneg M]

private lemma opNorm_zero_pad_submatrix_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (M : Matrix ι ι ℂ) (f : κ ↪ ι) (p : κ → Prop) [DecidablePred p] :
    opNorm (Matrix.of fun a b : κ => if p a ∧ p b then M (f a) (f b) else 0) ≤ opNorm M := by
  let M' : Matrix κ κ ℂ := Matrix.of fun a b => if p a ∧ p b then M (f a) (f b) else 0
  have hMsub : opNorm (M.submatrix f f) ≤ opNorm M := opNorm_submatrix_le M f
  refine le_trans ?_ hMsub
  apply opNorm_le_of_euclidean_b2 M' (opNorm_nonneg (M.submatrix f f))
  intro x
  let v : κ → ℂ := WithLp.equiv 2 (κ → ℂ) x
  let w : κ → ℂ := fun a => if p a then v a else 0
  let y : EuclideanSpace ℂ κ := (WithLp.equiv 2 (κ → ℂ)).symm w
  have hy_le : ‖y‖ ≤ ‖x‖ := by
    have hsq : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      apply Finset.sum_le_sum; intro a _
      change ‖w a‖ ^ 2 ≤ ‖v a‖ ^ 2
      simp only [w]
      split_ifs
      · exact le_refl _
      · simp
    nlinarith [norm_nonneg y, norm_nonneg x]
  have hMv_le : ‖(Matrix.toEuclideanLin M') x‖ ≤ ‖(Matrix.toEuclideanLin (M.submatrix f f)) y‖ := by
    have hsq : ‖(Matrix.toEuclideanLin M') x‖ ^ 2 ≤ ‖(Matrix.toEuclideanLin (M.submatrix f f)) y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      apply Finset.sum_le_sum; intro a _
      change ‖(M' *ᵥ v) a‖ ^ 2 ≤ ‖(M.submatrix f f *ᵥ w) a‖ ^ 2
      by_cases hpa : p a
      · have heq : (M' *ᵥ v) a = (M.submatrix f f *ᵥ w) a := by
          simp only [Matrix.mulVec, dotProduct, M', w, Matrix.of_apply, Matrix.submatrix_apply, hpa,
            true_and]
          apply Finset.sum_congr rfl; intro b _
          split_ifs <;> simp
        rw [heq]
      · have h0 : (M' *ᵥ v) a = 0 := by
          simp only [Matrix.mulVec, dotProduct, M', Matrix.of_apply, hpa, false_and, ↓reduceIte,
            zero_mul, Finset.sum_const_zero]
        rw [h0, norm_zero, zero_pow (by decide)]
        exact sq_nonneg _
    nlinarith [norm_nonneg ((Matrix.toEuclideanLin M') x),
      norm_nonneg ((Matrix.toEuclideanLin (M.submatrix f f)) y)]
  have hop : ‖(Matrix.toEuclideanLin (M.submatrix f f)) y‖ ≤ opNorm (M.submatrix f f) * ‖y‖ := by
    let Lsub : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ :=
      (Matrix.toEuclideanLin (M.submatrix f f)).toContinuousLinearMap
    have hL : ‖Lsub‖ = opNorm (M.submatrix f f) := by
      change ‖(Matrix.toEuclideanLin (M.submatrix f f)).toContinuousLinearMap‖ = ‖M.submatrix f f‖
      rw [Matrix.l2_opNorm_def]; rfl
    rw [← hL]
    exact ContinuousLinearMap.le_opNorm Lsub y
  exact le_trans hMv_le (le_trans hop (mul_le_mul_of_nonneg_left hy_le (opNorm_nonneg _)))

private lemma card_l1Ball_le_b2m (Λ : Finset Site) (r : ℕ) (x : Site) :
    (l1Ball Λ r x).card ≤ (2 * r + 1) ^ 2 := by
  have hsub : l1Ball Λ r x ⊆
      Finset.Icc (x.1 - (r : ℤ)) (x.1 + (r : ℤ)) ×ˢ Finset.Icc (x.2 - (r : ℤ)) (x.2 + (r : ℤ)) := by
    intro y hy
    have hd : (x.1 - y.1).natAbs + (x.2 - y.2).natAbs ≤ r := (Finset.mem_filter.mp hy).2
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩ <;> omega
  have hc1 : (Finset.Icc (x.1 - (r : ℤ)) (x.1 + (r : ℤ))).card = 2 * r + 1 := by
    rw [Int.card_Icc]; omega
  have hc2 : (Finset.Icc (x.2 - (r : ℤ)) (x.2 + (r : ℤ))).card = 2 * r + 1 := by
    rw [Int.card_Icc]; omega
  calc (l1Ball Λ r x).card
      ≤ (Finset.Icc (x.1 - (r : ℤ)) (x.1 + (r : ℤ)) ×ˢ
          Finset.Icc (x.2 - (r : ℤ)) (x.2 + (r : ℤ))).card := Finset.card_le_card hsub
    _ = (Finset.Icc (x.1 - (r : ℤ)) (x.1 + (r : ℤ))).card *
        (Finset.Icc (x.2 - (r : ℤ)) (x.2 + (r : ℤ))).card := Finset.card_product _ _
    _ = (2 * r + 1) ^ 2 := by rw [hc1, hc2, sq]

private lemma l1Dist_comm_b2 (x y : Site) : l1Dist x y = l1Dist y x := by
  unfold l1Dist; omega

private lemma l1Dist_triangle_b2 (x y z : Site) : l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  unfold l1Dist
  have h1 : (x.1 - z.1).natAbs ≤ (x.1 - y.1).natAbs + (y.1 - z.1).natAbs := by
    have := Int.natAbs_add_le (x.1 - y.1) (y.1 - z.1)
    rwa [sub_add_sub_cancel] at this
  have h2 : (x.2 - z.2).natAbs ≤ (x.2 - y.2).natAbs + (y.2 - z.2).natAbs := by
    have := Int.natAbs_add_le (x.2 - y.2) (y.2 - z.2)
    rwa [sub_add_sub_cancel] at this
  omega

private lemma isFermSupportedOn_majorana_mul {Λ : Finset Site} {k₀ : ℕ}
    {S : Finset Site} {a b : MajoranaIdx Λ k₀}
    (ha : (a.1.1 : Site) ∈ S) (hb : (b.1.1 : Site) ∈ S) :
    IsFermSupportedOn S (majorana a * majorana b) := by
  have hb_mono : majorana b = majoranaMonomial ({b} : Finset (MajoranaIdx Λ k₀)) := by
    simp [majoranaMonomial, majoranaOrderedList]
  rw [hb_mono, majorana_mul_monomial_exact]
  unfold IsFermSupportedOn
  apply Submodule.smul_mem
  apply Submodule.subset_span
  have hsub : symmDiff ({b} : Finset (MajoranaIdx Λ k₀)) {a} ⊆ modesOf Λ k₀ S := by
    intro c hc
    rcases Finset.mem_symmDiff.mp hc with ⟨hcb, _⟩ | ⟨hca, _⟩
    · rw [Finset.mem_singleton.mp hcb]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
    · rw [Finset.mem_singleton.mp hca]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, Finset.mem_powerset.mpr hsub, rfl⟩)

private lemma isParityEven_majorana_mul {Λ : Finset Site} {k₀ : ℕ}
    (a b : MajoranaIdx Λ k₀) :
    IsParityEven (majorana a * majorana b) := by
  unfold IsParityEven
  have ha := (parityOp_props a).2.2
  have hb := (parityOp_props b).2.2
  calc parityOp * (majorana a * majorana b)
      = (parityOp * majorana a) * majorana b := by simp only [Matrix.mul_assoc]
    _ = -(majorana a * (parityOp * majorana b)) := by rw [ha, Matrix.neg_mul, Matrix.mul_assoc]
    _ = majorana a * majorana b * parityOp := by rw [hb, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- Cast a `QuadraticMajoranaHam` on `Λ` with `lam ≤ lam₀` as a `LocalEvenFermHam` of range `2 * r`
and uniform strength `J_eff = (2 k₀² J + lam₀) (2 r + 1)²`, with identical total Hamiltonian
and exact whole-term core restrictions. -/
private noncomputable def quadHam_to_localEvenFermHam
    {Λ : Finset Site} {k₀ r : ℕ} {J lam lam₀ : ℝ}
    (sys : QuadraticMajoranaHam Λ k₀ r J lam) (hlam : lam ≤ lam₀) :
    LocalEvenFermHam Λ k₀ (2 * r)
      ((2 * (k₀ : ℝ) ^ 2 * J + lam₀) * ((2 * r + 1 : ℕ) : ℝ) ^ 2) :=
  let h_quad : Finset Site → ClOp Λ k₀ := fun X =>
    (Complex.I / 4) • ∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀,
      if ({a.1.1.1, b.1.1.1} : Finset Site) = X then
        (sys.A₀ a b : ℂ) • (majorana a * majorana b)
      else 0
  let h_V : Finset Site → ClOp Λ k₀ := fun X =>
    ∑ x : Λ, if l1Ball Λ r x.1 = X then (lam : ℂ) • sys.V_hat x else 0
  { hk₀ := sys.hk₀
    hJ := by
      have hJ := sys.hJ
      have hlam0 : 0 ≤ lam₀ := le_trans sys.hlam hlam
      positivity
    h := fun X => h_quad X + h_V X
    h_supp := fun X => by
      apply Submodule.add_mem
      · apply Submodule.smul_mem
        apply Submodule.sum_mem; intro a _
        apply Submodule.sum_mem; intro b _
        split_ifs with heq
        · apply Submodule.smul_mem
          have ha : a.1.1.1 ∈ X := heq ▸ Finset.mem_insert_self _ _
          have hb : b.1.1.1 ∈ X := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact isFermSupportedOn_majorana_mul ha hb
        · exact Submodule.zero_mem _
      · apply Submodule.sum_mem; intro x _
        split_ifs with heq
        · apply Submodule.smul_mem
          rw [← heq]
          exact sys.hV_supp x
        · exact Submodule.zero_mem _
    h_sub := fun X hne => by
      by_cases hq : h_quad X ≠ 0
      · have hex : ∃ a b : MajoranaIdx Λ k₀, ({a.1.1.1, b.1.1.1} : Finset Site) = X := by
          by_contra hall
          push Not at hall
          apply hq
          simp only [h_quad]
          have : ∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀,
              (if ({a.1.1.1, b.1.1.1} : Finset Site) = X then
                (sys.A₀ a b : ℂ) • (majorana a * majorana b) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro a _
            apply Finset.sum_eq_zero; intro b _
            simp only [hall a b, ↓reduceIte]
          rw [this, smul_zero]
        rcases hex with ⟨a, b, rfl⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact a.1.1.2
        · rw [Finset.mem_singleton.mp hz']; exact b.1.1.2
      · push Not at hq
        have hv : h_V X ≠ 0 := by intro hv0; exact hne (by rw [hq, hv0, add_zero])
        have hex : ∃ x : Λ, l1Ball Λ r x.1 = X := by
          by_contra hall
          push Not at hall
          apply hv
          simp only [h_V]
          apply Finset.sum_eq_zero; intro x _
          simp only [hall x, ↓reduceIte]
        rcases hex with ⟨x, rfl⟩
        exact Finset.filter_subset _ _
    h_diam := fun X hne => by
      by_cases hq : h_quad X ≠ 0
      · have hex : ∃ a b : MajoranaIdx Λ k₀, ({a.1.1.1, b.1.1.1} : Finset Site) = X ∧ sys.A₀ a b ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hq
          simp only [h_quad]
          have : ∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀,
              (if ({a.1.1.1, b.1.1.1} : Finset Site) = X then
                (sys.A₀ a b : ℂ) • (majorana a * majorana b) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro a _
            apply Finset.sum_eq_zero; intro b _
            split_ifs with heq
            · have h0 := hall a b heq; simp [h0]
            · rfl
          rw [this, smul_zero]
        rcases hex with ⟨a, b, rfl, hab⟩
        have hdist : l1Dist a.1.1.1 b.1.1.1 ≤ r := by
          by_contra hgt
          exact hab (sys.hRange a b (Nat.lt_of_not_le hgt))
        unfold l1Diam
        apply Finset.sup_le; intro y hy
        apply Finset.sup_le; intro z hz
        rcases Finset.mem_insert.mp hy with rfl | hy' <;>
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · simp [l1Dist]
        · rw [Finset.mem_singleton.mp hz']; omega
        · rw [Finset.mem_singleton.mp hy', l1Dist_comm_b2]; omega
        · rw [Finset.mem_singleton.mp hy', Finset.mem_singleton.mp hz']; simp [l1Dist]
      · push Not at hq
        have hv : h_V X ≠ 0 := by intro hv0; exact hne (by rw [hq, hv0, add_zero])
        have hex : ∃ x : Λ, l1Ball Λ r x.1 = X := by
          by_contra hall
          push Not at hall
          apply hv
          simp only [h_V]
          apply Finset.sum_eq_zero; intro x _
          simp only [hall x, ↓reduceIte]
        rcases hex with ⟨x, rfl⟩
        unfold l1Diam
        apply Finset.sup_le; intro y hy
        apply Finset.sup_le; intro z hz
        have hxy : l1Dist x.1 y ≤ r := (Finset.mem_filter.mp hy).2
        have hxz : l1Dist x.1 z ≤ r := (Finset.mem_filter.mp hz).2
        have htri := l1Dist_triangle_b2 y x.1 z
        rw [l1Dist_comm_b2 y x.1] at htri
        omega
    h_herm := fun X => by
      have hq_herm : (h_quad X).IsHermitian := by
        change (h_quad X)ᴴ = h_quad X
        simp only [h_quad, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
        have hI : star (Complex.I / 4) = -(Complex.I / 4) := by simp [neg_div]
        rw [hI, neg_smul, ← smul_neg]
        congr 1
        rw [← Finset.sum_neg_distrib]
        simp_rw [← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro a _
        have hpair : ({a.1.1.1, b.1.1.1} : Finset Site) = {b.1.1.1, a.1.1.1} :=
          Finset.pair_comm _ _
        by_cases heq : ({b.1.1.1, a.1.1.1} : Finset Site) = X
        · have heq' : ({a.1.1.1, b.1.1.1} : Finset Site) = X := hpair.trans heq
          simp only [heq', heq, ↓reduceIte, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_mul, (majorana_isHermitian _).eq,
            RCLike.star_def, Complex.conj_ofReal]
          have hskew : sys.A₀ a b = -sys.A₀ b a := by
            have := congrFun (congrFun sys.hSkew b) a
            simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
          rw [hskew]; push_cast; rw [neg_smul, neg_neg]
        · have heq' : ({a.1.1.1, b.1.1.1} : Finset Site) ≠ X := fun h => heq (hpair.symm.trans h)
          simp only [heq', heq, ↓reduceIte, Matrix.conjTranspose_zero, neg_zero]
      have hv_herm : (h_V X).IsHermitian := by
        change (h_V X)ᴴ = h_V X
        simp only [h_V, Matrix.conjTranspose_sum]
        apply Finset.sum_congr rfl; intro x _
        split_ifs
        · rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, (sys.hV_herm x).eq]
        · exact Matrix.conjTranspose_zero
      change (h_quad X + h_V X)ᴴ = h_quad X + h_V X
      rw [Matrix.conjTranspose_add, hq_herm.eq, hv_herm.eq]
    h_even := fun X => by
      apply isParityEven_add_b2
      · apply isParityEven_smul_b2
        apply isParityEven_sum_b2; intro a _
        apply isParityEven_sum_b2; intro b _
        split_ifs
        · exact isParityEven_smul_b2 _ (isParityEven_majorana_mul a b)
        · simp [IsParityEven]
      · apply isParityEven_sum_b2; intro x _
        split_ifs
        · exact isParityEven_smul_b2 _ (sys.hV_even x)
        · simp [IsParityEven]
    h_bound := fun x₀ hx₀ => by
      have hlam0 : 0 ≤ lam₀ := le_trans sys.hlam hlam
      have hsplit : ∑ X ∈ Λ.powerset.filter (fun X => x₀ ∈ X), opNorm (h_quad X + h_V X) ≤
          (∑ X ∈ Λ.powerset.filter (fun X => x₀ ∈ X), opNorm (h_quad X)) +
          (∑ X ∈ Λ.powerset.filter (fun X => x₀ ∈ X), opNorm (h_V X)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun X _ => norm_add_le _ _
      -- Bound quadratic part
      have hQ_bound : ∑ X ∈ Λ.powerset.filter (fun X => x₀ ∈ X), opNorm (h_quad X) ≤
          2 * (k₀ : ℝ) ^ 2 * J * ((2 * r + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : ∀ X ∈ Λ.powerset.filter (fun X => x₀ ∈ X),
            opNorm (h_quad X) ≤ ((1 : ℝ) / 4) *
              ∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀,
                if ({a.1.1.1, b.1.1.1} : Finset Site) = X then |sys.A₀ a b| else 0 := by
          intro X _
          simp only [h_quad]
          change ‖(Complex.I / 4) • _‖ ≤ _
          rw [norm_smul]
          have hI4 : ‖Complex.I / 4‖ = (1 : ℝ) / 4 := by
            rw [norm_div, Complex.norm_I]; norm_num
          rw [hI4]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          calc ‖∑ a, ∑ b, if ({a.1.1.1, b.1.1.1} : Finset Site) = X then
                (sys.A₀ a b : ℂ) • (majorana a * majorana b) else 0‖
              ≤ ∑ a, ‖∑ b, if ({a.1.1.1, b.1.1.1} : Finset Site) = X then
                (sys.A₀ a b : ℂ) • (majorana a * majorana b) else 0‖ := norm_sum_le _ _
            _ ≤ ∑ a, ∑ b, ‖if ({a.1.1.1, b.1.1.1} : Finset Site) = X then
                (sys.A₀ a b : ℂ) • (majorana a * majorana b) else 0‖ :=
                Finset.sum_le_sum fun a _ => norm_sum_le _ _
            _ ≤ ∑ a, ∑ b, if ({a.1.1.1, b.1.1.1} : Finset Site) = X then |sys.A₀ a b| else 0 := by
                apply Finset.sum_le_sum; intro a _
                apply Finset.sum_le_sum; intro b _
                split_ifs
                · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
                  have hgg : opNorm (majorana a * majorana b) ≤ 1 :=
                    le_trans (opNorm_mul_le _ _)
                      (le_trans (mul_le_mul (opNorm_majorana_le_one a) (opNorm_majorana_le_one b)
                        (opNorm_nonneg _) zero_le_one) (by norm_num))
                  calc |sys.A₀ a b| * opNorm (majorana a * majorana b)
                      ≤ |sys.A₀ a b| * 1 := mul_le_mul_of_nonneg_left hgg (abs_nonneg _)
                    _ = |sys.A₀ a b| := mul_one _
                · simp
        have h2 : ∑ X ∈ Λ.powerset.filter (fun X => x₀ ∈ X),
              ∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀,
                (if ({a.1.1.1, b.1.1.1} : Finset Site) = X then |sys.A₀ a b| else 0) =
            ∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀,
              if x₀ ∈ ({a.1.1.1, b.1.1.1} : Finset Site) then |sys.A₀ a b| else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b _
          have hmem_pow : ({a.1.1.1, b.1.1.1} : Finset Site) ∈ Λ.powerset := by
            rw [Finset.mem_powerset]
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact a.1.1.2
            · rw [Finset.mem_singleton.mp hz']; exact b.1.1.2
          by_cases hx : x₀ ∈ ({a.1.1.1, b.1.1.1} : Finset Site)
          · simp only [hx, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_filter, hmem_pow, and_self]
          · simp only [hx, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_filter, and_false]
        have hA_le : ∀ a b : MajoranaIdx Λ k₀, |sys.A₀ a b| ≤ if l1Dist a.1.1.1 b.1.1.1 ≤ r then J else 0 := by
          intro a b
          split_ifs with hd
          · have h1 := norm_entry_le_opNorm_b2 (sys.A₀.map Complex.ofReal) a b
            simp only [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs] at h1
            exact le_trans h1 sys.hNorm
          · rw [sys.hRange a b (Nat.lt_of_not_le hd), abs_zero]
        -- Count pairs with a.1.1.1 = x₀ or b.1.1.1 = x₀ and l1Dist ≤ r
        have hcount_one : (Finset.univ.filter fun a : MajoranaIdx Λ k₀ => a.1.1.1 = x₀).card = 2 * k₀ := by
          let f : Fin k₀ × Fin 2 → MajoranaIdx Λ k₀ := fun p => ((⟨x₀, hx₀⟩, p.1), p.2)
          have heq : (Finset.univ.filter fun a : MajoranaIdx Λ k₀ => a.1.1.1 = x₀) = Finset.univ.image f := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
            constructor
            · intro h; rcases a with ⟨⟨⟨ax, hax⟩, ai⟩, as⟩; simp only at h; subst h; exact ⟨(ai, as), rfl⟩
            · rintro ⟨⟨ai, as⟩, rfl⟩; rfl
          rw [heq, Finset.card_image_of_injective]
          · simp [mul_comm]
          · intro p q hpq; rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
            simp only [f, Prod.mk.injEq] at hpq; exact Prod.ext hpq.1.2 hpq.2
        have hcount_ball : (Finset.univ.filter fun b : MajoranaIdx Λ k₀ => l1Dist x₀ b.1.1.1 ≤ r).card ≤
            2 * k₀ * (2 * r + 1) ^ 2 := by
          let B_x : Finset Site := l1Ball Λ r x₀
          have hBsub : B_x ⊆ Λ := Finset.filter_subset _ _
          have hsub : (Finset.univ.filter fun b : MajoranaIdx Λ k₀ => l1Dist x₀ b.1.1.1 ≤ r) ⊆
              modesOf Λ k₀ B_x := by
            intro b hb
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨b.1.1.2, (Finset.mem_filter.mp hb).2⟩⟩
          have hcard_modes : (modesOf Λ k₀ B_x).card = 2 * k₀ * B_x.card := by
            have himg : (Finset.univ : Finset (MajoranaIdx B_x k₀)).image (liftMode hBsub) =
                modesOf Λ k₀ B_x := by
              ext a
              rw [Finset.mem_image]
              simp only [Finset.mem_univ, true_and, modesOf, Finset.mem_filter]
              constructor
              · rintro ⟨b, rfl⟩; exact b.1.1.2
              · intro ha; refine ⟨((⟨a.1.1.1, ha⟩, a.1.2), a.2), ?_⟩; cases a; rfl
            rw [← himg, Finset.card_image_of_injective _ (liftMode_injective_b2 hBsub),
              Finset.card_univ]
            simp only [MajoranaIdx, FermPairIdx, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
            ring
          calc (Finset.univ.filter fun b : MajoranaIdx Λ k₀ => l1Dist x₀ b.1.1.1 ≤ r).card
              ≤ (modesOf Λ k₀ B_x).card := Finset.card_le_card hsub
            _ = 2 * k₀ * B_x.card := hcard_modes
            _ ≤ 2 * k₀ * (2 * r + 1) ^ 2 := Nat.mul_le_mul_left _ (card_l1Ball_le_b2m Λ r x₀)
        have hsum_ab : ∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀,
              (if x₀ ∈ ({a.1.1.1, b.1.1.1} : Finset Site) then |sys.A₀ a b| else 0) ≤
            8 * (k₀ : ℝ) ^ 2 * J * ((2 * r + 1 : ℕ) : ℝ) ^ 2 := by
          have hle_split : ∀ a b : MajoranaIdx Λ k₀,
              (if x₀ ∈ ({a.1.1.1, b.1.1.1} : Finset Site) then |sys.A₀ a b| else 0) ≤
              (if a.1.1.1 = x₀ ∧ l1Dist x₀ b.1.1.1 ≤ r then J else 0) +
              (if b.1.1.1 = x₀ ∧ l1Dist x₀ a.1.1.1 ≤ r then J else 0) := by
            intro a b
            by_cases hx : x₀ ∈ ({a.1.1.1, b.1.1.1} : Finset Site)
            · simp only [hx, ↓reduceIte]
              rcases Finset.mem_insert.mp hx with hxa | hxb
              · have hax : a.1.1.1 = x₀ := hxa.symm
                have h1 := hA_le a b
                rw [hax] at h1
                have h2 : (0 : ℝ) ≤ if b.1.1.1 = x₀ ∧ l1Dist x₀ x₀ ≤ r then J else 0 := by
                  split_ifs <;> linarith [sys.hJ]
                by_cases hd : l1Dist x₀ b.1.1.1 ≤ r
                · simp only [hd, hax, and_self, ↓reduceIte] at h1 ⊢; linarith
                · simp only [hd, hax, and_false, ↓reduceIte] at h1 ⊢; linarith
              · have hbx : b.1.1.1 = x₀ := (Finset.mem_singleton.mp hxb).symm
                have h1 := hA_le a b
                rw [hbx, l1Dist_comm_b2] at h1
                have h2 : (0 : ℝ) ≤ if a.1.1.1 = x₀ ∧ l1Dist x₀ x₀ ≤ r then J else 0 := by
                  split_ifs <;> linarith [sys.hJ]
                by_cases hd : l1Dist x₀ a.1.1.1 ≤ r
                · simp only [hd, hbx, and_self, ↓reduceIte] at h1 ⊢; linarith
                · simp only [hd, hbx, and_false, ↓reduceIte] at h1 ⊢; linarith
            · simp only [hx, ↓reduceIte]
              have h1 : (0 : ℝ) ≤ if a.1.1.1 = x₀ ∧ l1Dist x₀ b.1.1.1 ≤ r then J else 0 := by
                split_ifs <;> linarith [sys.hJ]
              have h2 : (0 : ℝ) ≤ if b.1.1.1 = x₀ ∧ l1Dist x₀ a.1.1.1 ≤ r then J else 0 := by
                split_ifs <;> linarith [sys.hJ]
              linarith
          have hhalf : ∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀,
              (if a.1.1.1 = x₀ ∧ l1Dist x₀ b.1.1.1 ≤ r then J else 0) ≤
              4 * (k₀ : ℝ) ^ 2 * J * ((2 * r + 1 : ℕ) : ℝ) ^ 2 := by
            have heq : ∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀,
                (if a.1.1.1 = x₀ ∧ l1Dist x₀ b.1.1.1 ≤ r then J else 0) =
                ((Finset.univ.filter fun a : MajoranaIdx Λ k₀ => a.1.1.1 = x₀).card : ℝ) *
                ((Finset.univ.filter fun b : MajoranaIdx Λ k₀ => l1Dist x₀ b.1.1.1 ≤ r).card : ℝ) * J := by
              have hinner : ∀ a : MajoranaIdx Λ k₀,
                  (∑ b : MajoranaIdx Λ k₀, if a.1.1.1 = x₀ ∧ l1Dist x₀ b.1.1.1 ≤ r then J else 0) =
                  if a.1.1.1 = x₀ then
                    ((Finset.univ.filter fun b : MajoranaIdx Λ k₀ => l1Dist x₀ b.1.1.1 ≤ r).card : ℝ) * J
                  else 0 := by
                intro a
                by_cases ha : a.1.1.1 = x₀
                · simp [ha, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
                · simp [ha]
              simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                nsmul_eq_mul, mul_assoc]
            rw [heq, hcount_one]
            have hcb : ((Finset.univ.filter fun b : MajoranaIdx Λ k₀ => l1Dist x₀ b.1.1.1 ≤ r).card : ℝ) ≤
                2 * (k₀ : ℝ) * ((2 * r + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hcount_ball
            have hJ0 := sys.hJ
            have h2k : ((2 * k₀ : ℕ) : ℝ) = 2 * (k₀ : ℝ) := by push_cast; ring
            rw [h2k]
            calc 2 * (k₀ : ℝ) * ((Finset.univ.filter fun b : MajoranaIdx Λ k₀ => l1Dist x₀ b.1.1.1 ≤ r).card : ℝ) * J
                ≤ 2 * (k₀ : ℝ) * (2 * (k₀ : ℝ) * ((2 * r + 1 : ℕ) : ℝ) ^ 2) * J := by
                  gcongr
              _ = 4 * (k₀ : ℝ) ^ 2 * J * ((2 * r + 1 : ℕ) : ℝ) ^ 2 := by ring
          have hswap_ab : (∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀,
                if b.1.1.1 = x₀ ∧ l1Dist x₀ a.1.1.1 ≤ r then J else 0) =
              ∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀,
                if a.1.1.1 = x₀ ∧ l1Dist x₀ b.1.1.1 ≤ r then J else 0 :=
            Finset.sum_comm
          calc ∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀,
                (if x₀ ∈ ({a.1.1.1, b.1.1.1} : Finset Site) then |sys.A₀ a b| else 0)
              ≤ ∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀,
                  ((if a.1.1.1 = x₀ ∧ l1Dist x₀ b.1.1.1 ≤ r then J else 0) +
                   (if b.1.1.1 = x₀ ∧ l1Dist x₀ a.1.1.1 ≤ r then J else 0)) :=
                Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hle_split a b
            _ = (∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀,
                  if a.1.1.1 = x₀ ∧ l1Dist x₀ b.1.1.1 ≤ r then J else 0) +
                (∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀,
                  if b.1.1.1 = x₀ ∧ l1Dist x₀ a.1.1.1 ≤ r then J else 0) := by
                simp only [Finset.sum_add_distrib]
            _ = 2 * ∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀,
                  if a.1.1.1 = x₀ ∧ l1Dist x₀ b.1.1.1 ≤ r then J else 0 := by
                rw [hswap_ab]; ring
            _ ≤ 8 * (k₀ : ℝ) ^ 2 * J * ((2 * r + 1 : ℕ) : ℝ) ^ 2 := by linarith
        calc ∑ X ∈ Λ.powerset.filter (fun X => x₀ ∈ X), opNorm (h_quad X)
            ≤ ∑ X ∈ Λ.powerset.filter (fun X => x₀ ∈ X),
                ((1 : ℝ) / 4) * ∑ a, ∑ b, if ({a.1.1.1, b.1.1.1} : Finset Site) = X then |sys.A₀ a b| else 0 :=
              Finset.sum_le_sum h1
          _ = ((1 : ℝ) / 4) * ∑ a, ∑ b, if x₀ ∈ ({a.1.1.1, b.1.1.1} : Finset Site) then |sys.A₀ a b| else 0 := by
              rw [← Finset.mul_sum, h2]
          _ ≤ ((1 : ℝ) / 4) * (8 * (k₀ : ℝ) ^ 2 * J * ((2 * r + 1 : ℕ) : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_ab (by norm_num)
          _ = 2 * (k₀ : ℝ) ^ 2 * J * ((2 * r + 1 : ℕ) : ℝ) ^ 2 := by ring
      -- Bound perturbation part
      have hV_bound : ∑ X ∈ Λ.powerset.filter (fun X => x₀ ∈ X), opNorm (h_V X) ≤
          lam₀ * ((2 * r + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : ∀ X ∈ Λ.powerset.filter (fun X => x₀ ∈ X),
            opNorm (h_V X) ≤ ∑ x : Λ, if l1Ball Λ r x.1 = X then lam₀ else 0 := by
          intro X _
          calc opNorm (h_V X)
              ≤ ∑ x : Λ, opNorm (if l1Ball Λ r x.1 = X then (lam : ℂ) • sys.V_hat x else 0) :=
                norm_sum_le _ _
            _ ≤ ∑ x : Λ, if l1Ball Λ r x.1 = X then lam₀ else 0 := by
                apply Finset.sum_le_sum; intro x _
                split_ifs
                · change ‖(lam : ℂ) • sys.V_hat x‖ ≤ lam₀
                  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg sys.hlam]
                  calc lam * opNorm (sys.V_hat x)
                      ≤ lam * 1 := mul_le_mul_of_nonneg_left (sys.hV_norm x) sys.hlam
                    _ = lam := mul_one _
                    _ ≤ lam₀ := hlam
                · simp [opNorm]
        have h2 : ∑ X ∈ Λ.powerset.filter (fun X => x₀ ∈ X),
              ∑ x : Λ, (if l1Ball Λ r x.1 = X then lam₀ else 0) =
            ∑ x : Λ, if x₀ ∈ l1Ball Λ r x.1 then lam₀ else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _
          have hmem : l1Ball Λ r x.1 ∈ Λ.powerset :=
            Finset.mem_powerset.mpr (Finset.filter_subset _ _)
          by_cases hx : x₀ ∈ l1Ball Λ r x.1
          · simp only [hx, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_filter, hmem, and_self]
          · simp only [hx, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_filter, and_false]
        have h3 : (Finset.univ.filter fun x : Λ => x₀ ∈ l1Ball Λ r x.1).card ≤ (2 * r + 1) ^ 2 := by
          have himg : ((Finset.univ.filter fun x : Λ => x₀ ∈ l1Ball Λ r x.1).image Subtype.val) ⊆
              l1Ball Λ r x₀ := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            have hball := (Finset.mem_filter.mp hx).2
            have hd := (Finset.mem_filter.mp hball).2
            rw [l1Dist_comm_b2] at hd
            exact Finset.mem_filter.mpr ⟨x.2, hd⟩
          calc (Finset.univ.filter fun x : Λ => x₀ ∈ l1Ball Λ r x.1).card
              = ((Finset.univ.filter fun x : Λ => x₀ ∈ l1Ball Λ r x.1).image Subtype.val).card :=
                (Finset.card_image_of_injective _ Subtype.val_injective).symm
            _ ≤ (l1Ball Λ r x₀).card := Finset.card_le_card himg
            _ ≤ (2 * r + 1) ^ 2 := card_l1Ball_le_b2m Λ r x₀
        calc ∑ X ∈ Λ.powerset.filter (fun X => x₀ ∈ X), opNorm (h_V X)
            ≤ ∑ X ∈ Λ.powerset.filter (fun X => x₀ ∈ X),
                ∑ x : Λ, (if l1Ball Λ r x.1 = X then lam₀ else 0) := Finset.sum_le_sum h1
          _ = ∑ x : Λ, if x₀ ∈ l1Ball Λ r x.1 then lam₀ else 0 := h2
          _ = ((Finset.univ.filter fun x : Λ => x₀ ∈ l1Ball Λ r x.1).card : ℝ) * lam₀ := by
              simp [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (((2 * r + 1) ^ 2 : ℕ) : ℝ) * lam₀ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast h3) hlam0
          _ = lam₀ * ((2 * r + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
      linarith }

private lemma quadHam_to_localEvenFermHam_H_eq
    {Λ : Finset Site} {k₀ r : ℕ} {J lam lam₀ : ℝ}
    (sys : QuadraticMajoranaHam Λ k₀ r J lam) (hlam : lam ≤ lam₀) :
    (quadHam_to_localEvenFermHam sys hlam).H = sys.H := by
  unfold LocalEvenFermHam.H quadHam_to_localEvenFermHam QuadraticMajoranaHam.H
    QuadraticMajoranaHam.H0 QuadraticMajoranaHam.V
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    have hmem : ({a.1.1.1, b.1.1.1} : Finset Site) ∈ Λ.powerset := by
      rw [Finset.mem_powerset]
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact a.1.1.2
      · rw [Finset.mem_singleton.mp hz']; exact b.1.1.2
    simp only [Finset.sum_ite_eq, hmem, ↓reduceIte]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    have hmem : l1Ball Λ r x.1 ∈ Λ.powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    simp only [Finset.sum_ite_eq, hmem, ↓reduceIte]

private lemma restrictFermOp_add {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) (A B : ClOp Λ k₀) :
    restrictFermOp hS (A + B) = restrictFermOp hS A + restrictFermOp hS B := by
  simp only [restrictFermOp, Matrix.mul_add, Matrix.trace_add, add_smul, Finset.sum_add_distrib,
    smul_add]

private lemma restrictFermOp_smul {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) (c : ℂ) (A : ClOp Λ k₀) :
    restrictFermOp hS (c • A) = c • restrictFermOp hS A := by
  unfold restrictFermOp
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  rw [smul_comm]

private lemma restrictFermOp_zero {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) :
    restrictFermOp hS (0 : ClOp Λ k₀) = 0 := by
  simp [restrictFermOp]

private lemma restrictFermOp_sum {Λ S : Finset Site} {k₀ : ℕ} {α : Type*}
    (hS : S ⊆ Λ) (s : Finset α) (f : α → ClOp Λ k₀) :
    restrictFermOp hS (∑ i ∈ s, f i) = ∑ i ∈ s, restrictFermOp hS (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [restrictFermOp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, restrictFermOp_add, ih]

private lemma embedFerm_restrictFermOp_mid {Λ T D : Finset Site} {k₀ : ℕ}
    (hDT : D ⊆ T) (hTΛ : T ⊆ Λ) {Y : ClOp Λ k₀} (hSupp : IsFermSupportedOn D Y) :
    embedFerm hDT (restrictFermOp (hDT.trans hTΛ) Y) = restrictFermOp hTΛ Y := by
  have h1 : embedFerm hTΛ (embedFerm hDT (restrictFermOp (hDT.trans hTΛ) Y)) = Y := by
    rw [embedFerm_comp, embedFerm_restrictFermOp (hDT.trans hTΛ) hSupp]
  have h2 := congrArg (restrictFermOp hTΛ) h1
  rwa [restrictFermOp_embedFerm] at h2

/-- Zero-padded `QuadraticMajoranaHam` on `T ⊆ Λ` matching `HCore D` (`D ⊆ T ⊆ Λ`). -/
private noncomputable def quadHam_core_pad
    {Λ T D : Finset Site} {k₀ r : ℕ} {J lam : ℝ}
    (sys : QuadraticMajoranaHam Λ k₀ r J lam)
    (hDT : D ⊆ T) (hTΛ : T ⊆ Λ) :
    QuadraticMajoranaHam T k₀ r J lam :=
  let A₀_pad : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℝ :=
    fun a b => if a.1.1.1 ∈ D ∧ b.1.1.1 ∈ D then sys.A₀ (liftMode hTΛ a) (liftMode hTΛ b) else 0
  { hk₀ := sys.hk₀
    hJ := sys.hJ
    hlam := sys.hlam
    A₀ := A₀_pad
    hSkew := by
      ext a b
      change A₀_pad b a = -(A₀_pad a b)
      simp only [A₀_pad]
      by_cases h : b.1.1.1 ∈ D ∧ a.1.1.1 ∈ D
      · simp only [h, and_self, ↓reduceIte]
        have := congrFun (congrFun sys.hSkew (liftMode hTΛ a)) (liftMode hTΛ b)
        simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
      · have h' : ¬ (a.1.1.1 ∈ D ∧ b.1.1.1 ∈ D) := fun h' => h ⟨h'.2, h'.1⟩
        simp only [h, h', ↓reduceIte, neg_zero]
    hRange := fun a b hd => by
      change (if a.1.1.1 ∈ D ∧ b.1.1.1 ∈ D then sys.A₀ (liftMode hTΛ a) (liftMode hTΛ b) else 0) = 0
      split_ifs
      · exact sys.hRange (liftMode hTΛ a) (liftMode hTΛ b) hd
      · rfl
    hNorm := by
      let f : MajoranaIdx T k₀ ↪ MajoranaIdx Λ k₀ := ⟨liftMode hTΛ, liftMode_injective_b2 hTΛ⟩
      have hmap : A₀_pad.map Complex.ofReal =
          Matrix.of fun a b : MajoranaIdx T k₀ =>
            if a.1.1.1 ∈ D ∧ b.1.1.1 ∈ D then (sys.A₀.map Complex.ofReal) (f a) (f b) else 0 := by
        ext a b
        change ((if a.1.1.1 ∈ D ∧ b.1.1.1 ∈ D then sys.A₀ (liftMode hTΛ a) (liftMode hTΛ b) else 0 : ℝ) : ℂ) =
          if a.1.1.1 ∈ D ∧ b.1.1.1 ∈ D then (sys.A₀ (liftMode hTΛ a) (liftMode hTΛ b) : ℂ) else 0
        split_ifs <;> simp
      rw [hmap]
      exact le_trans (opNorm_zero_pad_submatrix_le (sys.A₀.map Complex.ofReal) f (fun a => a.1.1.1 ∈ D))
        sys.hNorm
    V_hat := fun x =>
      if l1Ball Λ r x.1 ⊆ D then restrictFermOp hTΛ (sys.V_hat ⟨x.1, hTΛ x.2⟩) else 0
    hV_herm := fun x => by
      split_ifs
      · exact restrictFermOp_isHermitian hTΛ (sys.hV_herm ⟨x.1, hTΛ x.2⟩)
      · exact Matrix.isHermitian_zero
    hV_even := fun x => by
      split_ifs
      · exact restrictFermOp_isParityEven hTΛ (sys.hV_even ⟨x.1, hTΛ x.2⟩)
      · simp [IsParityEven]
    hV_supp := fun x => by
      split_ifs with hBall
      · have hBsubT : l1Ball Λ r x.1 ⊆ T := hBall.trans hDT
        have hBeq : l1Ball T r x.1 = l1Ball Λ r x.1 := by
          ext y
          simp only [l1Ball, Finset.mem_filter]
          exact ⟨fun ⟨hyT, hd⟩ => ⟨hTΛ hyT, hd⟩,
            fun ⟨hyΛ, hd⟩ => ⟨hBsubT (Finset.mem_filter.mpr ⟨hyΛ, hd⟩), hd⟩⟩
        rw [hBeq]
        have heq := embedFerm_restrictFermOp_mid hBsubT hTΛ (sys.hV_supp ⟨x.1, hTΛ x.2⟩)
        rw [← heq]
        exact embedFerm_isFermSupportedOn_b2m hBsubT
          (restrictFermOp (hBsubT.trans hTΛ) (sys.V_hat ⟨x.1, hTΛ x.2⟩))
      · exact Submodule.zero_mem _
    hV_norm := fun x => by
      by_cases hBall : l1Ball Λ r x.1 ⊆ D
      · simp only [hBall, ↓reduceIte]
        have hSuppT : IsFermSupportedOn T (sys.V_hat ⟨x.1, hTΛ x.2⟩) :=
          isFermSupportedOn_mono_b2m (hBall.trans hDT) (sys.hV_supp ⟨x.1, hTΛ x.2⟩)
        exact le_trans (opNorm_restrictFermOp_le_of_supp hTΛ hSuppT) (sys.hV_norm ⟨x.1, hTΛ x.2⟩)
      · simp only [hBall, ↓reduceIte]
        exact opNorm_zero_le_one_b2 }

private lemma quadHam_core_pad_H_eq
    {Λ T D : Finset Site} {k₀ r : ℕ} {J lam lam₀ : ℝ}
    (sys : QuadraticMajoranaHam Λ k₀ r J lam) (hlam : lam ≤ lam₀)
    (hDT : D ⊆ T) (hTΛ : T ⊆ Λ) :
    (quadHam_core_pad sys hDT hTΛ).H =
      embedFerm hDT ((quadHam_to_localEvenFermHam sys hlam).HCore (hDT.trans hTΛ)) := by
  let hDΛ : D ⊆ Λ := hDT.trans hTΛ
  unfold LocalEvenFermHam.HCore quadHam_to_localEvenFermHam
  dsimp only
  simp_rw [restrictFermOp_add, Finset.sum_add_distrib, embedFerm_add_b2m]
  unfold QuadraticMajoranaHam.H
  congr 1
  · -- Quadratic part
    unfold QuadraticMajoranaHam.H0 quadHam_core_pad
    dsimp only
    rw [embedFerm_sum_b2m]
    simp_rw [restrictFermOp_smul, embedFerm_smul_b2m]
    rw [← Finset.smul_sum]
    congr 1
    simp_rw [restrictFermOp_sum, embedFerm_sum_b2m]
    conv_rhs => rw [Finset.sum_comm]
    have hswap : ∑ a : MajoranaIdx Λ k₀, ∑ X ∈ D.powerset,
          ∑ b : MajoranaIdx Λ k₀,
            embedFerm hDT (restrictFermOp hDΛ
              (if ({a.1.1.1, b.1.1.1} : Finset Site) = X then
                (sys.A₀ a b : ℂ) • (majorana a * majorana b) else 0)) =
        ∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀,
          if a.1.1.1 ∈ D ∧ b.1.1.1 ∈ D then
            (sys.A₀ a b : ℂ) •
              embedFerm hDT (restrictFermOp hDΛ (majorana a * majorana b))
          else 0 := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      by_cases hab : a.1.1.1 ∈ D ∧ b.1.1.1 ∈ D
      · have hmem : ({a.1.1.1, b.1.1.1} : Finset Site) ∈ D.powerset := by
          rw [Finset.mem_powerset]
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hab.1
          · rw [Finset.mem_singleton.mp hz']; exact hab.2
        simp only [hab, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single ({a.1.1.1, b.1.1.1} : Finset Site)]
        · simp only [ite_true, restrictFermOp_smul, embedFerm_smul_b2m]
        · intro X _ hne; simp only [Ne.symm hne, ↓reduceIte, restrictFermOp_zero, embedFerm_zero]
        · intro h; exact absurd hmem h
      · simp only [hab, ↓reduceIte]
        apply Finset.sum_eq_zero; intro X hX
        have hne : ({a.1.1.1, b.1.1.1} : Finset Site) ≠ X := by
          intro heq
          apply hab
          have hsub := Finset.mem_powerset.mp hX
          rw [← heq] at hsub
          exact ⟨hsub (Finset.mem_insert_self _ _),
            hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
        simp only [hne, ↓reduceIte, restrictFermOp_zero, embedFerm_zero]
    rw [hswap]
    -- Reindex sum over MajoranaIdx T k₀ into MajoranaIdx Λ k₀ via liftMode hTΛ
    symm
    have hreidx : ∀ (f : MajoranaIdx Λ k₀ → MajoranaIdx Λ k₀ → ClOp T k₀),
        (∀ a b, (¬ (a.1.1.1 ∈ D ∧ b.1.1.1 ∈ D)) → f a b = 0) →
        ∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀, f a b =
        ∑ a : MajoranaIdx T k₀, ∑ b : MajoranaIdx T k₀, f (liftMode hTΛ a) (liftMode hTΛ b) := by
      intro f hf
      have h1 : ∀ a : MajoranaIdx Λ k₀,
          (∑ b : MajoranaIdx Λ k₀, f a b) =
          ∑ b : MajoranaIdx T k₀, f a (liftMode hTΛ b) := by
        intro a
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (liftMode hTΛ)))]
        · rw [Finset.sum_image (fun x _ y _ h => liftMode_injective_b2 hTΛ h)]
        · intro b _ hbnot
          apply hf a b
          rintro ⟨_, hbD⟩
          apply hbnot
          refine Finset.mem_image.mpr ⟨((⟨b.1.1.1, hDT hbD⟩, b.1.2), b.2), Finset.mem_univ _, ?_⟩
          cases b; rfl
      simp_rw [h1]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (liftMode hTΛ)))]
      · rw [Finset.sum_image (fun x _ y _ h => liftMode_injective_b2 hTΛ h)]
      · intro a _ hanot
        apply Finset.sum_eq_zero; intro b _
        apply hf a (liftMode hTΛ b)
        rintro ⟨haD, _⟩
        apply hanot
        refine Finset.mem_image.mpr ⟨((⟨a.1.1.1, hDT haD⟩, a.1.2), a.2), Finset.mem_univ _, ?_⟩
        cases a; rfl
    rw [hreidx (fun a b => if a.1.1.1 ∈ D ∧ b.1.1.1 ∈ D then
        (sys.A₀ a b : ℂ) • embedFerm hDT (restrictFermOp hDΛ (majorana a * majorana b)) else 0)
      (fun a b h => by simp only [h, ↓reduceIte])]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    by_cases hab : a.1.1.1 ∈ D ∧ b.1.1.1 ∈ D
    · have hab' : (liftMode hTΛ a).1.1.1 ∈ D ∧ (liftMode hTΛ b).1.1.1 ∈ D := hab
      simp only [hab, hab', and_self, ↓reduceIte]
      congr 1
      have hsupp : IsFermSupportedOn D (majorana (liftMode hTΛ a) * majorana (liftMode hTΛ b)) :=
        isFermSupportedOn_majorana_mul hab.1 hab.2
      rw [embedFerm_restrictFermOp_mid hDT hTΛ hsupp, ← embedFerm_majorana_b2m hTΛ a,
        ← embedFerm_majorana_b2m hTΛ b, ← embedFerm_mul_b2m hTΛ, restrictFermOp_embedFerm]
    · have hab' : ¬ ((liftMode hTΛ a).1.1.1 ∈ D ∧ (liftMode hTΛ b).1.1.1 ∈ D) := hab
      simp only [hab, hab', ↓reduceIte, Complex.ofReal_zero, zero_smul]
  · -- Perturbation part
    unfold QuadraticMajoranaHam.V quadHam_core_pad
    dsimp only
    rw [embedFerm_sum_b2m]
    simp_rw [restrictFermOp_sum, embedFerm_sum_b2m]
    rw [Finset.sum_comm]
    have hinner : ∀ x : Λ,
        (∑ X ∈ D.powerset, embedFerm hDT (restrictFermOp hDΛ
          (if l1Ball Λ r x.1 = X then (lam : ℂ) • sys.V_hat x else 0))) =
        if l1Ball Λ r x.1 ⊆ D then (lam : ℂ) • restrictFermOp hTΛ (sys.V_hat x) else 0 := by
      intro x
      by_cases hB : l1Ball Λ r x.1 ⊆ D
      · simp only [hB, ↓reduceIte]
        rw [Finset.sum_eq_single (l1Ball Λ r x.1)]
        · simp only [↓reduceIte, restrictFermOp_smul, embedFerm_smul_b2m]
          congr 1
          exact embedFerm_restrictFermOp_mid hDT hTΛ (isFermSupportedOn_mono_b2m hB (sys.hV_supp x))
        · intro X _ hne; simp only [Ne.symm hne, ↓reduceIte, restrictFermOp_zero, embedFerm_zero]
        · intro h; exact absurd (Finset.mem_powerset.mpr hB) h
      · simp only [hB, ↓reduceIte]
        apply Finset.sum_eq_zero; intro X hX
        have hne : l1Ball Λ r x.1 ≠ X := fun heq => hB (heq ▸ Finset.mem_powerset.mp hX)
        simp only [hne, ↓reduceIte, restrictFermOp_zero, embedFerm_zero]
    simp_rw [hinner]
    symm
    let liftSite : T → Λ := fun x => ⟨x.1, hTΛ x.2⟩
    have hlift_inj : Function.Injective liftSite := fun x y h =>
      Subtype.ext (congrArg (fun z : Λ => z.1) h)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image liftSite))]
    · rw [Finset.sum_image (fun x _ y _ h => hlift_inj h)]
      apply Finset.sum_congr rfl; intro x _
      split_ifs <;> simp [liftSite]
    · intro x _ hxnot
      have hnotB : ¬ l1Ball Λ r x.1 ⊆ D := by
        intro hB
        have hxD : x.1 ∈ D := hB (Finset.mem_filter.mpr ⟨x.2, by simp [l1Dist]⟩)
        exact hxnot (Finset.mem_image.mpr ⟨⟨x.1, hDT hxD⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      simp only [hnotB, ↓reduceIte]

/-- **Theorem B2 (Theorem 6.1), Part (2): All-Temperature 2D Fermionic Thermal Triviality.**
Takes `hC1` (the exact statement of `theorem_C1 hCuts hFlow`) as an explicit parameter so
`B2_Main.lean` compiles independently of `C_GradedEngine.lean`. -/
theorem theorem_B2_part_2_proof
    (hBKAR : AbdesselamRivasseau1995BKAR)
    (hC1 : ∀ (k₀ r : ℕ) (β J a c₀ q : ℝ),
      1 ≤ k₀ → 0 < β → 0 ≤ J → 0 < a → 0 < c₀ → 0 ≤ q → q < (1 : ℝ) / 100 →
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
            ε (gibbsState β sys.H))
    (k₀ r : ℕ) (β J : ℝ)
    (hk₀ : 1 ≤ k₀) (hβ : 0 < β) (hJ : 0 ≤ J) :
    ∃ (lam₀ C_poly : ℝ) (deg : ℕ), 0 < lam₀ ∧ 0 < C_poly ∧
      ∀ (L : ℕ) (lam ε : ℝ)
        (sys : QuadraticMajoranaHam (openSquare L) k₀ r J lam),
        0 < L → 0 < ε → ε < (1 : ℝ) / 2 → lam ≤ lam₀ →
        IsFermThermallyTrivial (openSquare L) k₀
          (C_poly * (Real.log (((openSquare L).card : ℝ) / ε)) ^ deg)
          ε (gibbsState β sys.H) := by
  obtain ⟨lam₀, c, hlam₀, hc, hB2_1⟩ := theorem_B2_part_1_proof hBKAR k₀ r β J hk₀ hβ hJ
  obtain ⟨C₀, g₀, hC₀, hPart1⟩ := hB2_1 1 2 zero_lt_one (by norm_num)
  let J_eff : ℝ := (2 * (k₀ : ℝ) ^ 2 * J + lam₀) * ((2 * r + 1 : ℕ) : ℝ) ^ 2
  have hJ_eff : 0 ≤ J_eff := by positivity
  let a : ℝ := max (4 * ((g₀ : ℝ) + 2)) ((4 / c) * (3 + c + max 0 (Real.log C₀)))
  have ha : 0 < a := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨C_poly, deg, hC_poly, hTriv⟩ :=
    hC1 k₀ (2 * r) β J_eff a 1 0 hk₀ hβ hJ_eff ha zero_lt_one le_rfl (by norm_num)
  refine ⟨lam₀, C_poly, deg, hlam₀, hC_poly, ?_⟩
  intro L lam ε sys hL hε0 hε1 hlam
  let sys_loc := quadHam_to_localEvenFermHam sys hlam
  have hH_eq : sys_loc.H = sys.H := quadHam_to_localEvenFermHam_H_eq sys hlam
  rw [← hH_eq]
  apply hTriv L ε sys_loc hL hε0 hε1
  dsimp only
  intro Lx Ly H_side C D hTsub hDsubT hKi _htK
  let ℓ : ℝ := Real.log (100 * ((openSquare L).card : ℝ) / ε)
  let b : ℕ := Nat.ceil (a * Real.log ℓ)
  let g : ℕ := b / 4
  -- Always 1 < Real.log ℓ (since 100 * L^2 / ε > 200 > exp(exp(1)))
  have hcard_ge1 : (1 : ℝ) ≤ ((openSquare L).card : ℝ) := by
    have h1 : 1 ≤ (openSquare L).card := by
      have hIcc : (Finset.Icc (1 : ℤ) (L : ℤ)).card = L := by rw [Int.card_Icc]; omega
      simp only [openSquare, openRect, Finset.card_product, hIcc]
      nlinarith
    exact_mod_cast h1
  have h200 : (200 : ℝ) < 100 * ((openSquare L).card : ℝ) / ε := by
    rw [lt_div_iff₀ hε0]
    nlinarith
  have hℓ_gt_e : Real.exp 1 < ℓ := by
    have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hexp_e : Real.exp (Real.exp 1) < 200 := by
      have h1 : Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.mpr he3
      have h2 : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_natCast_mul]; norm_num
      have h3 : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ he3 (le_of_lt (Real.exp_pos 1)) (by decide)
      linarith [show (3 : ℝ) ^ 3 = 27 by norm_num]
    have hlt := lt_trans hexp_e h200
    have hlog := Real.log_lt_log (Real.exp_pos _) hlt
    rwa [Real.log_exp] at hlog
  have hlogℓ_gt1 : 1 < Real.log ℓ := by
    have h := Real.log_lt_log (Real.exp_pos 1) hℓ_gt_e
    rwa [Real.log_exp] at h
  have hℓ_pos : 0 < ℓ := lt_trans (Real.exp_pos 1) hℓ_gt_e
  -- Verify g ≥ g₀
  have hg_ge : g₀ ≤ g := by
    have ha1 : 4 * ((g₀ : ℝ) + 2) ≤ a := le_max_left _ _
    have hab : 4 * ((g₀ : ℝ) + 2) ≤ (b : ℝ) :=
      le_trans (by nlinarith) (Nat.le_ceil _)
    have hb_nat : 4 * g₀ + 8 ≤ b := by
      have : ((4 * g₀ + 8 : ℕ) : ℝ) ≤ (b : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  -- Verify C₀ * exp(-c * g) ≤ 1 * ℓ ^ (-3 : ℤ)
  have herr_le : C₀ * Real.exp (-c * (g : ℝ)) ≤ 1 * ℓ ^ (-3 : ℤ) := by
    have hg_real : (a / 4) * Real.log ℓ - 1 ≤ (g : ℝ) := by
      have hdiv : b ≤ 4 * g + 3 := by omega
      have hdiv_r : (b : ℝ) ≤ 4 * (g : ℝ) + 3 := by exact_mod_cast hdiv
      have hb_ge : a * Real.log ℓ ≤ (b : ℝ) := Nat.le_ceil _
      linarith
    have ha2 : (4 / c) * (3 + c + max 0 (Real.log C₀)) ≤ a := le_max_right _ _
    have hca : 3 + c + max 0 (Real.log C₀) ≤ c * a / 4 := by
      have h1 := mul_le_mul_of_nonneg_left ha2 (le_of_lt hc)
      have h2 : c * ((4 / c) * (3 + c + max 0 (Real.log C₀))) = 4 * (3 + c + max 0 (Real.log C₀)) := by
        field_simp [ne_of_gt hc]
      linarith
    have hcg : 3 * Real.log ℓ + Real.log C₀ ≤ c * (g : ℝ) := by
      have h1 : (c * a / 4) * Real.log ℓ - c ≤ c * (g : ℝ) := by
        have := mul_le_mul_of_nonneg_left hg_real (le_of_lt hc)
        linarith
      have h2 : (3 + c + max 0 (Real.log C₀)) * Real.log ℓ ≤ (c * a / 4) * Real.log ℓ :=
        mul_le_mul_of_nonneg_right hca (by linarith)
      have h3 : 0 ≤ c + max 0 (Real.log C₀) := by
        have := le_max_left (0 : ℝ) (Real.log C₀); linarith
      have h4 : (c + max 0 (Real.log C₀)) * 1 ≤ (c + max 0 (Real.log C₀)) * Real.log ℓ :=
        mul_le_mul_of_nonneg_left (le_of_lt hlogℓ_gt1) h3
      have h5 : Real.log C₀ ≤ max 0 (Real.log C₀) := le_max_right _ _
      linarith
    have hexp_le : Real.exp (Real.log C₀ - c * (g : ℝ)) ≤ Real.exp (-3 * Real.log ℓ) :=
      Real.exp_le_exp.mpr (by linarith)
    have hlhs : Real.exp (Real.log C₀ - c * (g : ℝ)) = C₀ * Real.exp (-c * (g : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hC₀, neg_mul]
    have hrhs : Real.exp (-3 * Real.log ℓ) = 1 * ℓ ^ (-3 : ℤ) := by
      rw [one_mul, show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
        show -3 * Real.log ℓ = -((3 : ℕ) * Real.log ℓ) from by push_cast; ring,
        Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hℓ_pos]
    rwa [hlhs, hrhs] at hexp_le
  -- Apply Part (1) to the zero-padded QuadraticMajoranaHam on openRect Lx Ly
  let sys_pad := quadHam_core_pad sys hDsubT hTsub
  have hPad_H : sys_pad.H = embedFerm hDsubT (sys_loc.HCore (hDsubT.trans hTsub)) :=
    quadHam_core_pad_H_eq sys hlam hDsubT hTsub
  have hPad_gibbs : gibbsUnnorm β sys_pad.H =
      embedFerm hDsubT (gibbsUnnorm β (sys_loc.HCore (hDsubT.trans hTsub))) := by
    unfold gibbsUnnorm
    rw [hPad_H, ← embedFerm_smul_b2m, embedFerm_matExp_b2m]
  obtain ⟨σ_pad, hσ_pad, hlo_pad, hhi_pad⟩ := hPart1 Lx Ly g H_side lam C sys_pad hg_ge hlam
  -- Relate fermPartialTrace on T to fermPartialTrace on D via scalar 2^{k₀ |T \ D|}
  let K : Finset Site := C.union
  have hKsub : ∀ i : Fin C.p, C.K i ⊆ K := fun i _ hx =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
  have hKsubD : K ⊆ D := Finset.biUnion_subset.mpr fun i _ => hKi i
  have hKsubT : K ⊆ openRect Lx Ly := hKsubD.trans hDsubT
  have hTr_rel : fermPartialTrace hKsubT (gibbsUnnorm β sys_pad.H) =
      ((2 : ℂ) ^ (k₀ * (openRect Lx Ly \ D).card)) •
        fermPartialTrace hKsubD (gibbsUnnorm β (sys_loc.HCore (hDsubT.trans hTsub))) := by
    rw [hPad_gibbs]
    exact fermPartialTrace_embedFerm hKsubD hDsubT _
  -- Rescale σ_pad on contact 0 by 2^{-k₀ |T \ D|}
  let i₀ : Fin C.p := ⟨0, C.hp_pos⟩
  let s_inv : ℝ := ((2 : ℝ) ^ (k₀ * (openRect Lx Ly \ D).card))⁻¹
  have hs_inv_pos : 0 < s_inv := inv_pos.mpr (pow_pos (by norm_num) _)
  let σ : (i : Fin C.p) → ClOp (C.K i) k₀ := fun i =>
    if i = i₀ then (s_inv : ℂ) • σ_pad i else σ_pad i
  have hσ_props : ∀ i : Fin C.p, (σ i).PosDef ∧ IsParityEven (σ i) := by
    intro i; simp only [σ]; split_ifs
    · exact ⟨posDef_smul_pos (hσ_pad i).1 hs_inv_pos, isParityEven_smul_b2 _ (hσ_pad i).2⟩
    · exact hσ_pad i
  have hProd_scale : prodFermContacts hKsub σ = (s_inv : ℂ) • prodFermContacts hKsub σ_pad :=
    prodFermContacts_smul_at hKsub σ_pad i₀ (s_inv : ℂ)
  have hProd_psd : (prodFermContacts hKsub σ).PosSemidef := by
    have hK_disj : ∀ i j : Fin C.p, i ≠ j → Disjoint (C.K i) (C.K j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      have hsep := C.hSep i j hij x hxi x hxj
      have h0 : l1Dist x x = 0 := by simp [l1Dist]
      have := C.hg; omega
    have hfold_pd : ∀ (L : List (Fin C.p)), L.Nodup →
        (L.foldr (fun i acc => embedFerm (hKsub i) (σ i) * acc) 1).PosDef := by
      intro L hnd
      induction L with
      | nil => exact Matrix.PosDef.one
      | cons i t ih =>
        rcases List.nodup_cons.mp hnd with ⟨hit, hndt⟩
        simp only [List.foldr_cons]
        have hcomm : embedFerm (hKsub i) (σ i) * t.foldr (fun j acc => embedFerm (hKsub j) (σ j) * acc) 1 =
            t.foldr (fun j acc => embedFerm (hKsub j) (σ j) * acc) 1 * embedFerm (hKsub i) (σ i) := by
          clear ih hndt hnd
          induction t with
          | nil => simp
          | cons j s ihs =>
            have hij : i ≠ j := fun h => hit (h ▸ List.mem_cons_self)
            have his : i ∉ s := fun h => hit (List.mem_cons_of_mem j h)
            have hc := lemma_C_2_part1_disjoint_even_comm (C.K i) (C.K j)
              (embedFerm (hKsub i) (σ i)) (embedFerm (hKsub j) (σ j)) (hK_disj i j hij)
              (embedFerm_isFermSupportedOn_b2m (hKsub i) (σ i))
              (embedFerm_isParityEven_b2m (hKsub i) (hσ_props i).2)
              (embedFerm_isFermSupportedOn_b2m (hKsub j) (σ j))
              (embedFerm_isParityEven_b2m (hKsub j) (hσ_props j).2)
            simp only [List.foldr_cons]
            calc embedFerm (hKsub i) (σ i) * (embedFerm (hKsub j) (σ j) * s.foldr (fun k acc => embedFerm (hKsub k) (σ k) * acc) 1)
                = (embedFerm (hKsub i) (σ i) * embedFerm (hKsub j) (σ j)) * s.foldr (fun k acc => embedFerm (hKsub k) (σ k) * acc) 1 := by
                  simp only [Matrix.mul_assoc]
              _ = embedFerm (hKsub j) (σ j) * (embedFerm (hKsub i) (σ i) * s.foldr (fun k acc => embedFerm (hKsub k) (σ k) * acc) 1) := by
                  rw [hc]; simp only [Matrix.mul_assoc]
              _ = embedFerm (hKsub j) (σ j) * (s.foldr (fun k acc => embedFerm (hKsub k) (σ k) * acc) 1 * embedFerm (hKsub i) (σ i)) := by
                  rw [ihs his]
              _ = (embedFerm (hKsub j) (σ j) * s.foldr (fun k acc => embedFerm (hKsub k) (σ k) * acc) 1) * embedFerm (hKsub i) (σ i) := by
                  simp only [Matrix.mul_assoc]
        exact posDef_mul_of_comm (embedFerm_posDef (hKsub i) (hσ_props i).1) (ih hndt) hcomm
    exact (hfold_pd (List.finRange C.p) (List.nodup_finRange C.p)).posSemidef
  have hW_herm : (sys_loc.HCore (hDsubT.trans hTsub)).IsHermitian := by
    unfold LocalEvenFermHam.HCore
    change (∑ X ∈ D.powerset, restrictFermOp (hDsubT.trans hTsub) (sys_loc.h X))ᴴ = _
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl; intro X _
    exact (restrictFermOp_isHermitian _ (sys_loc.h_herm X)).eq
  have hW_even : IsParityEven (sys_loc.HCore (hDsubT.trans hTsub)) := by
    unfold LocalEvenFermHam.HCore
    apply isParityEven_sum_b2; intro X _
    exact restrictFermOp_isParityEven _ (sys_loc.h_even X)
  have hGibbs_pd : (gibbsUnnorm β (sys_loc.HCore (hDsubT.trans hTsub))).PosDef :=
    gibbsUnnorm_posDef_of_herm hW_herm β
  have hGibbs_even : IsParityEven (gibbsUnnorm β (sys_loc.HCore (hDsubT.trans hTsub))) := by
    have hP2 : parityOp (Λ := D) (k₀ := k₀) * parityOp = 1 := parityOp_sq_b2
    have hP_unit : IsUnit (parityOp (Λ := D) (k₀ := k₀)) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hP2, Matrix.det_one]))
    have hP_inv : (parityOp (Λ := D) (k₀ := k₀))⁻¹ = parityOp := by
      have hu := (Matrix.isUnit_iff_isUnit_det _).mp hP_unit
      calc (parityOp (Λ := D) (k₀ := k₀))⁻¹
          = parityOp⁻¹ * (parityOp * parityOp) := by rw [hP2, Matrix.mul_one]
        _ = (parityOp⁻¹ * parityOp) * parityOp := by simp only [Matrix.mul_assoc]
        _ = parityOp := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    have hneg_even : IsParityEven ((-β : ℂ) • sys_loc.HCore (hDsubT.trans hTsub)) :=
      isParityEven_smul_b2 _ hW_even
    have hconj : parityOp * ((-β : ℂ) • sys_loc.HCore (hDsubT.trans hTsub)) * parityOp⁻¹ =
        (-β : ℂ) • sys_loc.HCore (hDsubT.trans hTsub) := by
      rw [hP_inv, hneg_even, Matrix.mul_assoc, hP2, Matrix.mul_one]
    unfold gibbsUnnorm matExp IsParityEven
    have heq : parityOp * NormedSpace.exp ((-β : ℂ) • sys_loc.HCore (hDsubT.trans hTsub)) * parityOp⁻¹ =
        NormedSpace.exp ((-β : ℂ) • sys_loc.HCore (hDsubT.trans hTsub)) := by
      rw [← Matrix.exp_conj _ _ hP_unit, hconj]
    rw [hP_inv] at heq
    calc parityOp * NormedSpace.exp ((-β : ℂ) • sys_loc.HCore (hDsubT.trans hTsub))
        = (parityOp * NormedSpace.exp ((-β : ℂ) • sys_loc.HCore (hDsubT.trans hTsub)) * parityOp) * parityOp := by
          rw [Matrix.mul_assoc, hP2, Matrix.mul_one]
      _ = NormedSpace.exp ((-β : ℂ) • sys_loc.HCore (hDsubT.trans hTsub)) * parityOp := by rw [heq]
  -- Assemble SatisfiesFermContactLoewner with m = 1, good = Finset.univ
  refine ⟨1, fun _ => gibbsUnnorm β (sys_loc.HCore (hDsubT.trans hTsub)), Finset.univ,
    fun _ => ⟨hGibbs_pd.posSemidef, hGibbs_even⟩, by simp, ?_, ?_⟩
  · -- Bad part is empty sum = 0 ≤ₗ 0
    simp only [Finset.compl_univ, Finset.sum_empty, Complex.ofReal_zero, zero_smul]
    have h0 : ∀ h : Finset.univ.biUnion C.K ⊆ D, fermPartialTrace h (0 : ClOp D k₀) = 0 :=
      fun _ => by simp [fermPartialTrace]
    rw [h0]
    exact loewnerLe_refl 0
  · intro _ _
    refine ⟨σ, hσ_props, ?_, ?_⟩
    · have hlo1 := loewnerLe_smul_nonneg hlo_pad (le_of_lt hs_inv_pos)
      have hcancel : (s_inv : ℂ) * (2 : ℂ) ^ (k₀ * (openRect Lx Ly \ D).card) = 1 := by
        have hne : (2 : ℂ) ^ (k₀ * (openRect Lx Ly \ D).card) ≠ 0 := pow_ne_zero _ (by norm_num)
        simp only [s_inv, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
        exact inv_mul_cancel₀ hne
      rw [hTr_rel, smul_comm (s_inv : ℂ) ((1 - C₀ * Real.exp (-c * (g : ℝ)) : ℝ) : ℂ),
        ← hProd_scale, smul_smul, hcancel, one_smul] at hlo1
      exact loewnerLe_trans (loewnerLe_smul_self_mono hProd_psd (by linarith)) hlo1
    · have hhi1 := loewnerLe_smul_nonneg hhi_pad (le_of_lt hs_inv_pos)
      have hcancel : (s_inv : ℂ) * (2 : ℂ) ^ (k₀ * (openRect Lx Ly \ D).card) = 1 := by
        have hne : (2 : ℂ) ^ (k₀ * (openRect Lx Ly \ D).card) ≠ 0 := pow_ne_zero _ (by norm_num)
        simp only [s_inv, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
        exact inv_mul_cancel₀ hne
      rw [hTr_rel, smul_comm (s_inv : ℂ) ((1 + C₀ * Real.exp (-c * (g : ℝ)) : ℝ) : ℂ),
        ← hProd_scale, smul_smul, hcancel, one_smul] at hhi1
      exact loewnerLe_trans hhi1 (loewnerLe_smul_self_mono hProd_psd (by linarith))

end PerturbedThermalTriviality
