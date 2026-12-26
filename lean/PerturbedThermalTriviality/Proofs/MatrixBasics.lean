-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Defs

/-!
# Matrix norms, Loewner order, Gibbs positivity, and commuting-idempotent spectral gap

Self-contained finite-dimensional matrix analysis used throughout Sections 5, 6, and Appendix C:
1. Spectral operator norm and Loewner congruence lemmas.
2. Unnormalized Gibbs positivity (`gibbsUnnorm_posDef`, `gibbsUnnorm_trace_pos`).
3. Lemma C.4(1) (`F = (1 + E) F₀` Loewner sandwich for `‖E‖ ≤ 1/9`).
4. Lemma C.4(2) (whitened filter norm bound `‖T_vu - 1‖ ≤ ε_loc`).
5. Lemma C.5(1) (exact commuting-idempotent identity and uniform spectral gap `ℋ² ≥ ℋ/2`).
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-- Spectral norm satisfies `‖A‖ = ‖Aᴴ‖`. -/
lemma opNorm_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : opNorm Aᴴ = opNorm A :=
  norm_star A

/-- Spectral norm is submultiplicative. -/
lemma opNorm_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : opNorm (A * B) ≤ opNorm A * opNorm B :=
  norm_mul_le A B

/-- `opNorm A` is nonnegative. -/
lemma opNorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : 0 ≤ opNorm A :=
  norm_nonneg A

/-- Loewner order is reflexive. -/
lemma loewnerLe_refl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : loewnerLe A A := by
  simp [loewnerLe, Matrix.PosSemidef.zero]

/-- Loewner order is transitive. -/
lemma loewnerLe_trans {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C : Matrix ι ι ℂ} (hAB : loewnerLe A B) (hBC : loewnerLe B C) :
    loewnerLe A C := by
  unfold loewnerLe at *
  have h : C - A = (C - B) + (B - A) := by abel
  rw [h]
  exact hBC.add hAB

/-- Loewner order is preserved by congruence `Xᴴ * · * X`. -/
lemma loewnerLe_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hAB : loewnerLe A B) (X : Matrix ι ι ℂ) :
    loewnerLe (Xᴴ * A * X) (Xᴴ * B * X) := by
  unfold loewnerLe at *
  have h : Xᴴ * B * X - Xᴴ * A * X = Xᴴ * (B - A) * X := by
    simp [Matrix.mul_sub, Matrix.sub_mul]
  rw [h]
  exact hAB.conjTranspose_mul_mul_same X

/-- Bound on the Euclidean quadratic form `‖star v ⬝ᵥ (A *ᵥ v)‖ ≤ opNorm A * ‖v‖²`. -/
lemma norm_dotProduct_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    ‖star v ⬝ᵥ (A *ᵥ v)‖ ≤ opNorm A * (∑ i : ι, ‖v i‖ ^ 2) := by
  let x : EuclideanSpace ℂ ι := (WithLp.equiv 2 (ι → ℂ)).symm v
  let L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hinner : @inner ℂ _ _ x (L x) = star v ⬝ᵥ (A *ᵥ v) := by
    simp [x, L, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) x (L x)
  rw [hinner] at hcs
  have hop : ‖L x‖ ≤ ‖L‖ * ‖x‖ := ContinuousLinearMap.le_opNorm L x
  have hnormA : ‖L‖ = opNorm A := by
    change ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ = ‖A‖
    rw [Matrix.l2_opNorm_def]
    rfl
  have hnormx2 : ‖x‖ ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  calc ‖star v ⬝ᵥ (A *ᵥ v)‖
      ≤ ‖x‖ * ‖L x‖ := hcs
    _ ≤ ‖x‖ * (opNorm A * ‖x‖) := by
        rw [← hnormA]
        exact mul_le_mul_of_nonneg_left hop (norm_nonneg x)
    _ = opNorm A * ‖x‖ ^ 2 := by ring
    _ = opNorm A * (∑ i : ι, ‖v i‖ ^ 2) := by rw [hnormx2]

/-- Real-valued quadratic form of a Hermitian matrix. -/
lemma isHermitian_dotProduct_mulVec_im {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ (H *ᵥ v)).im = 0 := by
  have hconj : star (star v ⬝ᵥ (H *ᵥ v)) = star v ⬝ᵥ (H *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply, star_star]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    have hij : star (H j i) = H i j := congrFun (congrFun hH.eq i) j
    rw [hij]
    ring
  exact Complex.conj_eq_iff_im.mp hconj

/-- If `H` is Hermitian, `-‖H‖ • 1 ≤ₗ H ≤ₗ ‖H‖ • 1`. -/
lemma hermitian_loewner_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    loewnerLe (((-opNorm H : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) H ∧
    loewnerLe H (((opNorm H : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
  have hre : ∀ v : ι → ℂ, |(star v ⬝ᵥ (H *ᵥ v)).re| ≤ opNorm H * (∑ i : ι, ‖v i‖ ^ 2) := by
    intro v
    exact le_trans (Complex.abs_re_le_norm _) (norm_dotProduct_mulVec_le H v)
  have hquad1 : ∀ v : ι → ℂ, (star v ⬝ᵥ ((1 : Matrix ι ι ℂ) *ᵥ v)) = ∑ i : ι, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    simp only [dotProduct, Matrix.one_mulVec, Pi.star_apply, RCLike.star_def]
    apply Finset.sum_congr rfl; intro i _
    rw [Complex.conj_mul']
    push_cast
    rfl
  constructor
  · have hHerm : (H - ((-opNorm H : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
      simp only [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hH.eq, RCLike.star_def, Complex.conj_ofReal]
    rw [loewnerLe, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun v => ?_⟩
    rw [Complex.nonneg_iff]
    refine ⟨?_, (isHermitian_dotProduct_mulVec_im hHerm v).symm⟩
    have h := (abs_le.mp (hre v)).1
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hquad1, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    linarith
  · have hHerm : (((opNorm H : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - H).IsHermitian := by
      simp only [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hH.eq, RCLike.star_def, Complex.conj_ofReal]
    rw [loewnerLe, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun v => ?_⟩
    rw [Complex.nonneg_iff]
    refine ⟨?_, (isHermitian_dotProduct_mulVec_im hHerm v).symm⟩
    have h := (abs_le.mp (hre v)).2
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hquad1, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    linarith

/-- **Lemma C.4, Part (1)**: If `F = (1 + E) * F₀` and `‖E‖ ≤ 1/9`, then
`(1 - 3 ‖E‖) • (F₀ᴴ * F₀) ≤ₗ Fᴴ * F ≤ₗ (1 + 3 ‖E‖) • (F₀ᴴ * F₀)`. -/
theorem lemma_C_4_part1_F_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F₀ E : Matrix ι ι ℂ) (hE : opNorm E ≤ (1 : ℝ) / 9) :
    let F : Matrix ι ι ℂ := (1 + E) * F₀
    loewnerLe (((1 - 3 * opNorm E : ℝ) : ℂ) • (F₀ᴴ * F₀)) (Fᴴ * F) ∧
    loewnerLe (Fᴴ * F) (((1 + 3 * opNorm E : ℝ) : ℂ) • (F₀ᴴ * F₀)) := by
  intro F
  let Δ : Matrix ι ι ℂ := Eᴴ + E + Eᴴ * E
  have hΔherm : Δ.IsHermitian := by
    simp [Δ, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      add_left_comm, add_assoc]
  have hΔnorm : opNorm Δ ≤ 3 * opNorm E := by
    have h1 : opNorm Δ ≤ opNorm Eᴴ + opNorm E + opNorm (Eᴴ * E) := by
      calc opNorm Δ = ‖Eᴴ + E + Eᴴ * E‖ := rfl
        _ ≤ ‖Eᴴ + E‖ + ‖Eᴴ * E‖ := norm_add_le _ _
        _ ≤ (‖Eᴴ‖ + ‖E‖) + ‖Eᴴ * E‖ := by gcongr; exact norm_add_le _ _
    have h2 : opNorm (Eᴴ * E) ≤ opNorm E * opNorm E := by
      calc opNorm (Eᴴ * E) ≤ opNorm Eᴴ * opNorm E := opNorm_mul_le _ _
        _ = opNorm E * opNorm E := by rw [opNorm_conjTranspose]
    have hE0 : 0 ≤ opNorm E := opNorm_nonneg E
    rw [opNorm_conjTranspose] at h1
    nlinarith
  have hF : Fᴴ * F = F₀ᴴ * (1 + Δ) * F₀ := by
    simp only [F, Δ, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
      Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have hΔb := hermitian_loewner_bounds hΔherm
  have hlow1 : loewnerLe (((-3 * opNorm E : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) Δ := by
    apply loewnerLe_trans _ hΔb.1
    rw [loewnerLe]
    have hsub : ((-opNorm Δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
        ((-3 * opNorm E : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
        (((3 * opNorm E - opNorm Δ : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ) := by
      rw [← sub_smul]; congr 1; push_cast; ring
    rw [hsub]
    exact Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨by simp; linarith, rfl⟩)
  have hhi1 : loewnerLe Δ (((3 * opNorm E : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
    apply loewnerLe_trans hΔb.2
    rw [loewnerLe]
    have hsub : ((3 * opNorm E : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
        ((opNorm Δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
        (((3 * opNorm E - opNorm Δ : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ) := by
      rw [← sub_smul]; congr 1; push_cast; ring
    rw [hsub]
    exact Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨by simp; linarith, rfl⟩)
  constructor
  · have h1 : loewnerLe (((1 - 3 * opNorm E : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) (1 + Δ) := by
      unfold loewnerLe at hlow1 ⊢
      have heq : (1 + Δ) - ((1 - 3 * opNorm E : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
          Δ - ((-3 * opNorm E : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
        have hsc : ((1 - 3 * opNorm E : ℝ) : ℂ) = (1 : ℂ) + ((-3 * opNorm E : ℝ) : ℂ) := by
          push_cast; ring
        rw [hsc, add_smul, one_smul]; abel
      rw [heq]; exact hlow1
    have h2 := loewnerLe_conj h1 F₀
    rw [← hF] at h2
    simpa [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using h2
  · have h1 : loewnerLe (1 + Δ) (((1 + 3 * opNorm E : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
      unfold loewnerLe at hhi1 ⊢
      have heq : ((1 + 3 * opNorm E : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (1 + Δ) =
          ((3 * opNorm E : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Δ := by
        have hsc : ((1 + 3 * opNorm E : ℝ) : ℂ) = (1 : ℂ) + ((3 * opNorm E : ℝ) : ℂ) := by
          push_cast; ring
        rw [hsc, add_smul, one_smul]; abel
      rw [heq]; exact hhi1
    have h2 := loewnerLe_conj h1 F₀
    rw [← hF] at h2
    simpa [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using h2

/-- **Lemma C.5(1)**: Exact commuting-idempotent identity and uniform spectral gap `ℋ² ≥ ℋ/2`. -/
theorem lemma_C_5_commuting_idempotents_gap_proof
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (D : Fin m → Matrix ι ι ℂ)
    (hIdem : ∀ i : Fin m, D i * D i = D i)
    (hComm : ∀ i j : Fin m, D i * D j = D j * D i) :
    let H : Matrix ι ι ℂ := ∑ i : Fin m, (D i)ᴴ * D i
    (H * H = (∑ i : Fin m, ∑ j : Fin m, (D i * D j)ᴴ * (D i * D j)) +
      ∑ i : Fin m, ∑ j : Fin m, (D i)ᴴ * (D i * (D j)ᴴ - (D j)ᴴ * D i) * D j) ∧
    ((∀ i : Fin m, ∑ j : Fin m, opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i) ≤ (1 : ℝ) / 2) →
      loewnerLe (((1 : ℝ) / 2 : ℂ) • H) (H * H)) := by
  intro H
  have hIdent : H * H =
      (∑ i : Fin m, ∑ j : Fin m, (D i * D j)ᴴ * (D i * D j)) +
      ∑ i : Fin m, ∑ j : Fin m, (D i)ᴴ * (D i * (D j)ᴴ - (D j)ᴴ * D i) * D j := by
    have hHH : H * H = ∑ i : Fin m, ∑ j : Fin m, (D i)ᴴ * D i * ((D j)ᴴ * D j) := by
      simp only [H, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hHH, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    have hconj : (D i * D j)ᴴ * (D i * D j) = (D i)ᴴ * (D j)ᴴ * D i * D j := by
      rw [hComm i j, Matrix.conjTranspose_mul, (hComm i j).symm]
      simp only [Matrix.mul_assoc]
    rw [hconj]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  refine ⟨hIdent, ?_⟩
  intro hRow
  have hH_herm : H.IsHermitian := by
    simp only [H, Matrix.IsHermitian, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hHH_herm : (H * H).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, hH_herm.eq]
  have hDiffHerm : (H * H - (((1 : ℝ) / 2 : ℂ) • H)).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      hHH_herm.eq, hH_herm.eq, RCLike.star_def, map_div₀, map_ofNat, Complex.conj_ofReal]
  rw [loewnerLe, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hDiffHerm, fun v => ?_⟩
  rw [Complex.nonneg_iff]
  refine ⟨?_, (isHermitian_dotProduct_mulVec_im hDiffHerm v).symm⟩
  · -- Let a_i = ‖D_i v‖₂ ≥ 0; then ⟨v, H v⟩ = ∑ a_i²
    let e : (ι → ℂ) → EuclideanSpace ℂ ι := fun w => (WithLp.equiv 2 (ι → ℂ)).symm w
    let a : Fin m → ℝ := fun i => ‖e (D i *ᵥ v)‖
    have hquad_Di : ∀ i : Fin m, (star v ⬝ᵥ (((D i)ᴴ * D i) *ᵥ v)).re = (a i) ^ 2 := by
      intro i
      have h1 : star v ⬝ᵥ (((D i)ᴴ * D i) *ᵥ v) = star (D i *ᵥ v) ⬝ᵥ (D i *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
          star_star]
      rw [h1]
      have h2 : star (D i *ᵥ v) ⬝ᵥ (D i *ᵥ v) = ∑ k : ι, ((‖(D i *ᵥ v) k‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def]
        apply Finset.sum_congr rfl; intro k _
        rw [Complex.conj_mul']; push_cast; rfl
      rw [h2, Complex.re_sum]
      simp only [Complex.ofReal_re, a]
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    have hHv : (star v ⬝ᵥ (H *ᵥ v)).re = ∑ i : Fin m, (a i) ^ 2 := by
      simp only [H, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => hquad_Di i
    -- Diagonal of first sum gives H, off-diagonal terms are ≥ 0
    have hFirst : ∑ i : Fin m, (a i) ^ 2 ≤
        (star v ⬝ᵥ ((∑ i : Fin m, ∑ j : Fin m, (D i * D j)ᴴ * (D i * D j)) *ᵥ v)).re := by
      simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      apply Finset.sum_le_sum
      intro i _
      have hdiag : (a i) ^ 2 = (star v ⬝ᵥ (((D i * D i)ᴴ * (D i * D i)) *ᵥ v)).re := by
        rw [hIdem i, hquad_Di i]
      rw [hdiag]
      refine Finset.single_le_sum (f := fun j => (star v ⬝ᵥ (((D i * D j)ᴴ * (D i * D j)) *ᵥ v)).re)
        (fun j _ => ?_) (Finset.mem_univ i)
      exact (Matrix.posSemidef_conjTranspose_mul_self (D i * D j)).re_dotProduct_nonneg v
    -- Bound the commutator sum from below by -(1/2) ∑ a_i²
    have hCommTerm : ∀ i j : Fin m,
        -(opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i) * (a i * a j)) ≤
        (star v ⬝ᵥ (((D i)ᴴ * (D i * (D j)ᴴ - (D j)ᴴ * D i) * D j) *ᵥ v)).re := by
      intro i j
      let Cij := D i * (D j)ᴴ - (D j)ᴴ * D i
      let Lij : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
        (Matrix.toEuclideanLin Cij).toContinuousLinearMap
      have heq : star v ⬝ᵥ (((D i)ᴴ * Cij * D j) *ᵥ v) =
          @inner ℂ _ _ (e (D i *ᵥ v)) (Lij (e (D j *ᵥ v))) := by
        have h1 : ((D i)ᴴ * Cij * D j) *ᵥ v = (D i)ᴴ *ᵥ (Cij *ᵥ (D j *ᵥ v)) := by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
        simp [e, Lij, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      have hbd : ‖star v ⬝ᵥ (((D i)ᴴ * Cij * D j) *ᵥ v)‖ ≤ opNorm Cij * (a i * a j) := by
        rw [heq]
        have hcs := norm_inner_le_norm (𝕜 := ℂ) (e (D i *ᵥ v)) (Lij (e (D j *ᵥ v)))
        have hop := ContinuousLinearMap.le_opNorm Lij (e (D j *ᵥ v))
        have hnormC : ‖Lij‖ = opNorm Cij := by
          change ‖(Matrix.toEuclideanLin Cij).toContinuousLinearMap‖ = ‖Cij‖
          rw [Matrix.l2_opNorm_def]; rfl
        rw [hnormC] at hop
        calc ‖@inner ℂ _ _ (e (D i *ᵥ v)) (Lij (e (D j *ᵥ v)))‖
            ≤ a i * ‖Lij (e (D j *ᵥ v))‖ := hcs
          _ ≤ a i * (opNorm Cij * a j) := mul_le_mul_of_nonneg_left hop (norm_nonneg _)
          _ = opNorm Cij * (a i * a j) := by ring
      exact (abs_le.mp (le_trans (Complex.abs_re_le_norm _) hbd)).1
    have hCommSym : ∀ i j : Fin m,
        opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i) = opNorm (D j * (D i)ᴴ - (D i)ᴴ * D j) := by
      intro i j
      have h : (D i * (D j)ᴴ - (D j)ᴴ * D i)ᴴ = D j * (D i)ᴴ - (D i)ᴴ * D j := by
        simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
      rw [← opNorm_conjTranspose, h]
    have hSecond : -((1 : ℝ) / 2) * ∑ i : Fin m, (a i) ^ 2 ≤
        (star v ⬝ᵥ ((∑ i : Fin m, ∑ j : Fin m,
          (D i)ᴴ * (D i * (D j)ᴴ - (D j)ᴴ * D i) * D j) *ᵥ v)).re := by
      simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      have h1 : ∑ i : Fin m, ∑ j : Fin m,
          -(opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i) * (a i * a j)) ≤
          ∑ i : Fin m, ∑ j : Fin m,
            (star v ⬝ᵥ (((D i)ᴴ * (D i * (D j)ᴴ - (D j)ᴴ * D i) * D j) *ᵥ v)).re :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hCommTerm i j
      have h2 : ∑ i : Fin m, ∑ j : Fin m,
          opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i) * (a i * a j) ≤
          (1 / 2 : ℝ) * ∑ i : Fin m, (a i) ^ 2 := by
        have hAMGM : ∀ i j : Fin m,
            opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i) * (a i * a j) ≤
            opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i) * (((a i) ^ 2 + (a j) ^ 2) / 2) := by
          intro i j
          apply mul_le_mul_of_nonneg_left _ (opNorm_nonneg _)
          nlinarith [sq_nonneg (a i - a j)]
        have hsum_eq : ∑ i : Fin m, ∑ j : Fin m,
            opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i) * (((a i) ^ 2 + (a j) ^ 2) / 2) =
            (1 / 2 : ℝ) * (∑ i : Fin m, (a i) ^ 2 * ∑ j : Fin m, opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i)) +
            (1 / 2 : ℝ) * (∑ j : Fin m, (a j) ^ 2 * ∑ i : Fin m, opNorm (D j * (D i)ᴴ - (D i)ᴴ * D j)) := by
          have hsplit : ∀ i j : Fin m,
              opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i) * (((a i) ^ 2 + (a j) ^ 2) / 2) =
              (1 / 2 : ℝ) * ((a i) ^ 2 * opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i)) +
              (1 / 2 : ℝ) * ((a j) ^ 2 * opNorm (D j * (D i)ᴴ - (D i)ᴴ * D j)) := by
            intro i j; rw [hCommSym i j]; ring
          calc ∑ i : Fin m, ∑ j : Fin m,
                opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i) * (((a i) ^ 2 + (a j) ^ 2) / 2)
              = ∑ i : Fin m, ∑ j : Fin m,
                  ((1 / 2 : ℝ) * ((a i) ^ 2 * opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i)) +
                   (1 / 2 : ℝ) * ((a j) ^ 2 * opNorm (D j * (D i)ᴴ - (D i)ᴴ * D j))) := by
                apply Finset.sum_congr rfl; intro i _
                apply Finset.sum_congr rfl; intro j _
                exact hsplit i j
            _ = (∑ i : Fin m, ∑ j : Fin m,
                  (1 / 2 : ℝ) * ((a i) ^ 2 * opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i))) +
                (∑ i : Fin m, ∑ j : Fin m,
                  (1 / 2 : ℝ) * ((a j) ^ 2 * opNorm (D j * (D i)ᴴ - (D i)ᴴ * D j))) := by
                simp only [Finset.sum_add_distrib]
            _ = (1 / 2 : ℝ) * (∑ i : Fin m, (a i) ^ 2 * ∑ j : Fin m, opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i)) +
                (1 / 2 : ℝ) * (∑ j : Fin m, (a j) ^ 2 * ∑ i : Fin m, opNorm (D j * (D i)ᴴ - (D i)ᴴ * D j)) := by
                congr 1
                · simp_rw [← Finset.mul_sum]
                · rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
        calc ∑ i : Fin m, ∑ j : Fin m,
              opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i) * (a i * a j)
            ≤ ∑ i : Fin m, ∑ j : Fin m,
              opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i) * (((a i) ^ 2 + (a j) ^ 2) / 2) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hAMGM i j
          _ = (1 / 2 : ℝ) * (∑ i : Fin m, (a i) ^ 2 * ∑ j : Fin m, opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i)) +
              (1 / 2 : ℝ) * (∑ j : Fin m, (a j) ^ 2 * ∑ i : Fin m, opNorm (D j * (D i)ᴴ - (D i)ᴴ * D j)) := hsum_eq
          _ ≤ (1 / 2 : ℝ) * (∑ i : Fin m, (a i) ^ 2 * (1 / 2 : ℝ)) +
              (1 / 2 : ℝ) * (∑ j : Fin m, (a j) ^ 2 * (1 / 2 : ℝ)) := by
              gcongr with i _ j _
              · exact hRow i
              · exact hRow j
          _ = (1 / 2 : ℝ) * ∑ i : Fin m, (a i) ^ 2 := by
              simp only [← Finset.sum_mul]; ring
      have hneg : ∑ i : Fin m, ∑ j : Fin m,
          -(opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i) * (a i * a j)) =
          -(∑ i : Fin m, ∑ j : Fin m, opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i) * (a i * a j)) := by
        simp [Finset.sum_neg_distrib]
      linarith
    have hsplit_sub : (star v ⬝ᵥ ((H * H - ((1 : ℝ) / 2 : ℂ) • H) *ᵥ v)).re =
        (star v ⬝ᵥ ((H * H) *ᵥ v)).re - (1 / 2 : ℝ) * (star v ⬝ᵥ (H *ᵥ v)).re := by
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
    rw [hsplit_sub, hHv, hIdent]
    simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    linarith

end PerturbedThermalTriviality
