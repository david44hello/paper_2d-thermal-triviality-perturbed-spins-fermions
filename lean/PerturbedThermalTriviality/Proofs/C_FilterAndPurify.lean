-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.MatrixBasics
public import PerturbedThermalTriviality.Proofs.MajoranaCAR

/-!
# Appendix C helpers: Unitary norm invariance, Lemma C.4(1) and (3), and Trace-norm subadditivity

Proves:
1. Unitary invariance of `opNorm` and Loewner-to-norm bound for Hermitian matrices.
2. Parity-evenness closure (`CFC.sqrt`, inverse, algebraic operations).
3. Lemma C.4(3) for a positive definite reference under the stated effect bounds.
4. Lemma C.4(1), a globally even purification of any parity-even density matrix.
5. Subadditivity and positive homogeneity of `traceNorm`.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-! ## 1. Operator norm helpers and unitary invariance -/

/-- Generic bound for `opNorm A` from its Euclidean action (avoids unfolding concrete index types). -/
lemma opNorm_le_of_euclidean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : EuclideanSpace ℂ ι, ‖(Matrix.toEuclideanLin A) x‖ ≤ c * ‖x‖) :
    opNorm A ≤ c := by
  change ‖A‖ ≤ c
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc h

/-- Spectral norm of the identity matrix is at most `1`. -/
lemma opNorm_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    opNorm (1 : Matrix ι ι ℂ) ≤ 1 := by
  refine opNorm_le_of_euclidean 1 zero_le_one fun x => ?_
  rw [one_mul]
  have hx : (Matrix.toEuclideanLin (1 : Matrix ι ι ℂ)) x = x := by
    ext i
    change ((1 : Matrix ι ι ℂ) *ᵥ x.ofLp) i = x.ofLp i
    rw [Matrix.one_mulVec]
  rw [hx]

/-- Right inverse identity for a unitary matrix (`Uᴴ * U = 1 → U * Uᴴ = 1`). -/
lemma unitary_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitaryMat U) : U * Uᴴ = 1 := by
  have hdet : IsUnit U.det :=
    isUnit_of_mul_isUnit_right (by rw [← Matrix.det_mul, hU, Matrix.det_one]; exact isUnit_one)
  have hinv : Uᴴ = U⁻¹ := by
    calc Uᴴ = Uᴴ * (U * U⁻¹) := by rw [Matrix.mul_nonsing_inv U hdet, Matrix.mul_one]
      _ = (Uᴴ * U) * U⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = U⁻¹ := by rw [hU, Matrix.one_mul]
  rw [hinv, Matrix.mul_nonsing_inv U hdet]

lemma isUnitaryMat_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitaryMat U) : IsUnitaryMat Uᴴ := by
  unfold IsUnitaryMat
  rw [Matrix.conjTranspose_conjTranspose]
  exact unitary_mul_conjTranspose hU

/-- Real part of `star w ⬝ᵥ w` equals `∑ i, ‖w i‖²`. -/
lemma re_star_dotProduct_self {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    (star w ⬝ᵥ w).re = ∑ i : ι, ‖w i‖ ^ 2 := by
  have h : star w ⬝ᵥ w = ∑ i : ι, ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    apply Finset.sum_congr rfl; intro i _
    rw [Complex.conj_mul']; push_cast; rfl
  rw [h, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

/-- Spectral norm is invariant under left multiplication by a unitary matrix. -/
lemma opNorm_unitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitaryMat U) (A : Matrix ι ι ℂ) :
    opNorm (U * A) = opNorm A := by
  have h1 : opNorm U ≤ 1 := by
    refine opNorm_le_of_euclidean U zero_le_one fun x => ?_
    rw [one_mul]
    have hsq : ‖(Matrix.toEuclideanLin U) x‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      have hdot : star (U *ᵥ x.ofLp) ⬝ᵥ (U *ᵥ x.ofLp) = star x.ofLp ⬝ᵥ x.ofLp := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
          Matrix.vecMul_one]
      have hre := congrArg Complex.re hdot
      rw [re_star_dotProduct_self, re_star_dotProduct_self] at hre
      exact hre
    nlinarith [norm_nonneg ((Matrix.toEuclideanLin U) x), norm_nonneg x]
  have h2 : opNorm Uᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact h1
  apply le_antisymm
  · calc opNorm (U * A) ≤ opNorm U * opNorm A := opNorm_mul_le U A
      _ ≤ 1 * opNorm A := mul_le_mul_of_nonneg_right h1 (opNorm_nonneg A)
      _ = opNorm A := one_mul _
  · calc opNorm A = opNorm (Uᴴ * (U * A)) := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
      _ ≤ opNorm Uᴴ * opNorm (U * A) := opNorm_mul_le Uᴴ (U * A)
      _ ≤ 1 * opNorm (U * A) := mul_le_mul_of_nonneg_right h2 (opNorm_nonneg _)
      _ = opNorm (U * A) := one_mul _

/-- Spectral norm is invariant under right multiplication by a unitary matrix. -/
lemma opNorm_mul_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {U : Matrix ι ι ℂ} (hU : IsUnitaryMat U) :
    opNorm (A * U) = opNorm A := by
  calc opNorm (A * U) = opNorm (A * U)ᴴ := (opNorm_conjTranspose _).symm
    _ = opNorm (Uᴴ * Aᴴ) := by rw [Matrix.conjTranspose_mul]
    _ = opNorm Aᴴ := opNorm_unitary_mul (isUnitaryMat_conjTranspose hU) Aᴴ
    _ = opNorm A := opNorm_conjTranspose A

/-- If `H` is Hermitian and `-c • 1 ≤ₗ H ≤ₗ c • 1` (`0 ≤ c`), then `opNorm H ≤ c`. -/
lemma opNorm_le_of_hermitian_loewner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {c : ℝ} (hH : H.IsHermitian) (hc : 0 ≤ c)
    (hlo : loewnerLe (((-c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) H)
    (hhi : loewnerLe H (((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))) :
    opNorm H ≤ c := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary.val
  have hU_mem := hH.eigenvectorUnitary.prop
  have hU : IsUnitaryMat U := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hU' : IsUnitaryMat Uᴴ := isUnitaryMat_conjTranspose hU
  have hspec : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have heig : ∀ i : ι, |hH.eigenvalues i| ≤ c := by
    intro i
    let v : ι → ℂ := U *ᵥ Pi.single i 1
    have hv_dot : star v ⬝ᵥ v = 1 := by
      simp only [v]
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
        Matrix.vecMul_one, dotProduct]
      simp [Pi.single_apply]
    have hv_norm : (star v ⬝ᵥ ((1 : Matrix ι ι ℂ) *ᵥ v)).re = 1 := by
      rw [Matrix.one_mulVec, hv_dot]; simp
    have hHv : star v ⬝ᵥ (H *ᵥ v) = (hH.eigenvalues i : ℂ) := by
      conv_lhs => rw [hspec]
      have h1 : (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ) *ᵥ v =
          U *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ Pi.single i 1) := by
        simp only [v]
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (U * _) Uᴴ U, hU, Matrix.mul_one,
          ← Matrix.mulVec_mulVec]
      rw [h1]
      simp only [v]
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
        Matrix.vecMul_one]
      simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    have hlo_v : 0 ≤ (star v ⬝ᵥ ((H - ((-c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ v)).re :=
      hlo.re_dotProduct_nonneg v
    have hhi_v : 0 ≤ (star v ⬝ᵥ ((((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - H) *ᵥ v)).re :=
      hhi.re_dotProduct_nonneg v
    have hsub1 : (star v ⬝ᵥ ((H - ((-c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ v)).re =
        hH.eigenvalues i + c := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, Complex.sub_re, hHv, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, hv_norm]
      ring
    have hsub2 : (star v ⬝ᵥ ((((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - H) *ᵥ v)).re =
        c - hH.eigenvalues i := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, Complex.sub_re, hHv, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, hv_norm]
      ring
    rw [hsub1] at hlo_v
    rw [hsub2] at hhi_v
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  conv_lhs => rw [hspec]
  rw [opNorm_mul_unitary _ hU', opNorm_unitary_mul hU]
  refine opNorm_le_of_euclidean _ hc fun x => ?_
  have hsq : ‖(Matrix.toEuclideanLin (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues))) x‖ ^ 2 ≤
      (c * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    change ‖(Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ x.ofLp) i‖ ^ 2 ≤
      c ^ 2 * ‖x.ofLp i‖ ^ 2
    rw [Matrix.mulVec_diagonal, Function.comp_apply, norm_mul, RCLike.norm_ofReal, mul_pow]
    have hi := heig i
    have hi2 : |hH.eigenvalues i| ^ 2 ≤ c ^ 2 := by
      have habs : 0 ≤ |hH.eigenvalues i| := abs_nonneg _
      nlinarith
    exact mul_le_mul_of_nonneg_right hi2 (sq_nonneg _)
  nlinarith [norm_nonneg ((Matrix.toEuclideanLin (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues))) x),
    mul_nonneg hc (norm_nonneg x)]

/-! ## 2. Parity-evenness closure properties -/

lemma parityOp_isHermitian_local {Λ : Finset Site} {k₀ : ℕ} :
    (parityOp (Λ := Λ) (k₀ := k₀)).IsHermitian := by
  ext σ τ
  simp only [parityOp, Matrix.conjTranspose_apply, RCLike.star_def]
  by_cases h : σ = τ
  · subst h
    simp only [↓reduceIte, map_prod]
    apply Finset.prod_congr rfl; intro p _
    split_ifs <;> simp
  · have h' : τ ≠ σ := Ne.symm h
    simp [h, h']

lemma parityOp_sq_local {Λ : Finset Site} {k₀ : ℕ} :
    parityOp (Λ := Λ) (k₀ := k₀) * parityOp = 1 := by
  ext σ τ
  simp only [parityOp, Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single σ]
  · by_cases h : σ = τ
    · rw [h]; simp only [↓reduceIte, ← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one; intro p _
      split_ifs <;> norm_num
    · simp [h]
  · intro ρ _ hρ; simp [Ne.symm hρ]
  · intro h; exact absurd (Finset.mem_univ σ) h

lemma parityOp_mul_cfc_sqrt {Λ : Finset Site} {k₀ : ℕ}
    {A : ClOp Λ k₀} (hA : A.PosSemidef) (hEven : IsParityEven A) :
    IsParityEven (CFC.sqrt A) := by
  let P : ClOp Λ k₀ := parityOp
  have hPherm : P.IsHermitian := parityOp_isHermitian_local
  have hPsq : P * P = 1 := parityOp_sq_local
  have hPAP : P * A * P = A := by
    calc P * A * P = A * P * P := by rw [hEven]
      _ = A * (P * P) := Matrix.mul_assoc _ _ _
      _ = A := by rw [hPsq, Matrix.mul_one]
  let S : ClOp Λ k₀ := CFC.sqrt A
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)
  let T : ClOp Λ k₀ := P * S * P
  have hT_psd : T.PosSemidef := by
    have : T = Pᴴ * S * P := by rw [hPherm.eq]
    rw [this]
    exact hS_psd.conjTranspose_mul_mul_same P
  have hT_sq : T * T = A := by
    calc T * T = P * S * (P * P) * S * P := by simp only [T, Matrix.mul_assoc]
      _ = P * (S * S) * P := by rw [hPsq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = P * A * P := by rw [hS_sq]
      _ = A := hPAP
  have hTeq : T = S := by
    have h1 : CFC.sqrt (T * T) = T :=
      (CFC.sqrt_eq_iff (T * T) T
        (Matrix.nonneg_iff_posSemidef.mpr (by rw [hT_sq]; exact hA))
        (Matrix.nonneg_iff_posSemidef.mpr hT_psd)).mpr rfl
    rw [hT_sq] at h1
    exact h1.symm
  unfold IsParityEven
  calc P * S = (P * S * P) * P := by rw [Matrix.mul_assoc, hPsq, Matrix.mul_one]
    _ = T * P := rfl
    _ = S * P := by rw [hTeq]

lemma isParityEven_inv {Λ : Finset Site} {k₀ : ℕ}
    {A : ClOp Λ k₀} (hEven : IsParityEven A) (hUnit : IsUnit A.det) :
    IsParityEven A⁻¹ := by
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hUnit
  have hmul' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hUnit
  unfold IsParityEven at *
  calc parityOp * A⁻¹ = (A⁻¹ * A) * parityOp * A⁻¹ := by rw [hmul', Matrix.one_mul]
    _ = A⁻¹ * (A * parityOp) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * (parityOp * A) * A⁻¹ := by rw [hEven]
    _ = A⁻¹ * parityOp * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * parityOp := by rw [hmul, Matrix.mul_one]

lemma isParityEven_mul {Λ : Finset Site} {k₀ : ℕ}
    {A B : ClOp Λ k₀} (hA : IsParityEven A) (hB : IsParityEven B) :
    IsParityEven (A * B) := by
  unfold IsParityEven at *
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc]

lemma isParityEven_one {Λ : Finset Site} {k₀ : ℕ} :
    IsParityEven (1 : ClOp Λ k₀) := by simp [IsParityEven]

lemma isParityEven_add {Λ : Finset Site} {k₀ : ℕ}
    {A B : ClOp Λ k₀} (hA : IsParityEven A) (hB : IsParityEven B) :
    IsParityEven (A + B) := by
  unfold IsParityEven at *; rw [Matrix.mul_add, Matrix.add_mul, hA, hB]

lemma isParityEven_sub {Λ : Finset Site} {k₀ : ℕ}
    {A B : ClOp Λ k₀} (hA : IsParityEven A) (hB : IsParityEven B) :
    IsParityEven (A - B) := by
  unfold IsParityEven at *; rw [Matrix.mul_sub, Matrix.sub_mul, hA, hB]

lemma isParityEven_smul {Λ : Finset Site} {k₀ : ℕ}
    (c : ℂ) {A : ClOp Λ k₀} (hA : IsParityEven A) :
    IsParityEven (c • A) := by
  unfold IsParityEven at *; rw [Matrix.mul_smul, Matrix.smul_mul, hA]

lemma isParityEven_conjTranspose {Λ : Finset Site} {k₀ : ℕ}
    {A : ClOp Λ k₀} (hA : IsParityEven A) :
    IsParityEven Aᴴ := by
  have hPherm : (parityOp (Λ := Λ) (k₀ := k₀)).IsHermitian := parityOp_isHermitian_local
  unfold IsParityEven at *
  have h := congrArg Matrix.conjTranspose hA
  simp only [Matrix.conjTranspose_mul, hPherm.eq] at h
  exact h.symm

lemma isParityEven_sum {Λ : Finset Site} {k₀ : ℕ} {α : Type*}
    (s : Finset α) (f : α → ClOp Λ k₀) (hf : ∀ i ∈ s, IsParityEven (f i)) :
    IsParityEven (∑ i ∈ s, f i) := by
  unfold IsParityEven at *
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i hi => hf i hi

/-! ## 3. Lemma C.4, Part (3), whitened filter -/

/-- Generic matrix bound: if `T.PosSemidef` and `T * T = M`, then `opNorm (T - 1) ≤ opNorm (M - 1)`. -/
lemma opNorm_sqrt_sub_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T M : Matrix ι ι ℂ} (hT : T.PosSemidef) (hsq : T * T = M) :
    opNorm (T - 1) ≤ opNorm (M - 1) := by
  have hfac : (T + 1) * (T - 1) = M - 1 := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsq]; abel
  refine opNorm_le_of_euclidean (T - 1) (opNorm_nonneg (M - 1)) fun x => ?_
  let w : EuclideanSpace ℂ ι := (Matrix.toEuclideanLin (T - 1)) x
  let wv : ι → ℂ := w.ofLp
  have hw_nonneg : 0 ≤ (star wv ⬝ᵥ (T *ᵥ wv)).re := hT.re_dotProduct_nonneg wv
  have hw_sq : (star wv ⬝ᵥ ((1 : Matrix ι ι ℂ) *ᵥ wv)).re = ‖w‖ ^ 2 := by
    rw [Matrix.one_mulVec, re_star_dotProduct_self, EuclideanSpace.norm_sq_eq]
  have hinner : @inner ℂ _ _ w ((Matrix.toEuclideanLin (T + 1)) w) =
      star wv ⬝ᵥ ((T + 1) *ᵥ wv) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have h1 : ‖w‖ ^ 2 ≤ ‖w‖ * ‖(Matrix.toEuclideanLin (T + 1)) w‖ := by
    have hre_ge : ‖w‖ ^ 2 ≤ (star wv ⬝ᵥ ((T + 1) *ᵥ wv)).re := by
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, hw_sq]
      linarith
    have hcs := norm_inner_le_norm (𝕜 := ℂ) w ((Matrix.toEuclideanLin (T + 1)) w)
    rw [hinner] at hcs
    exact le_trans hre_ge (le_trans (Complex.re_le_norm _) hcs)
  have h2 : (Matrix.toEuclideanLin (T + 1)) w = (Matrix.toEuclideanLin (M - 1)) x := by
    ext i
    change ((T + 1) *ᵥ ((T - 1) *ᵥ x.ofLp)) i = ((M - 1) *ᵥ x.ofLp) i
    rw [Matrix.mulVec_mulVec, hfac]
  rw [h2] at h1
  have h3 : ‖(Matrix.toEuclideanLin (M - 1)) x‖ ≤ opNorm (M - 1) * ‖x‖ := by
    have hop := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin (M - 1)).toContinuousLinearMap x
    have hnormM : ‖(Matrix.toEuclideanLin (M - 1)).toContinuousLinearMap‖ = opNorm (M - 1) := by
      change ‖(Matrix.toEuclideanLin (M - 1)).toContinuousLinearMap‖ = ‖M - 1‖
      rw [Matrix.l2_opNorm_def]; rfl
    rw [hnormM] at hop
    exact hop
  by_cases hw0 : ‖w‖ = 0
  · change ‖w‖ ≤ opNorm (M - 1) * ‖x‖
    rw [hw0]
    exact mul_nonneg (opNorm_nonneg _) (norm_nonneg x)
  · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    change ‖w‖ ≤ opNorm (M - 1) * ‖x‖
    nlinarith

/-- Whitened filter bound for a positive definite reference and even effects satisfying the sandwich. -/
theorem lemma_C_4_part2_whitened_filter
    {Λ : Finset Site} {k₀ : ℕ}
    (G_vu G₀ : ClOp Λ k₀) (ε_loc : ℝ)
    (hEvu : IsParityEven G_vu) (hE0 : IsParityEven G₀)
    (hPosvu : G_vu.PosSemidef) (hPos0 : G₀.PosDef)
    (hε0 : 0 ≤ ε_loc) (_hε1 : ε_loc < 1)
    (hlo : loewnerLe (((1 - ε_loc : ℝ) : ℂ) • G₀) G_vu)
    (hhi : loewnerLe G_vu (((1 + ε_loc : ℝ) : ℂ) • G₀)) :
    let S₀ : ClOp Λ k₀ := CFC.sqrt G₀
    let T_vu : ClOp Λ k₀ := CFC.sqrt (S₀⁻¹ * G_vu * S₀⁻¹)
    IsParityEven T_vu ∧ opNorm (T_vu - 1) ≤ ε_loc := by
  intro S₀ T_vu
  have hS0_psd : S₀.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G₀)
  have hS0_sq : S₀ * S₀ = G₀ :=
    CFC.sqrt_mul_sqrt_self G₀ (Matrix.nonneg_iff_posSemidef.mpr hPos0.posSemidef)
  have hS0_herm : S₀.IsHermitian := hS0_psd.isHermitian
  have hS0_unit : IsUnit S₀.det := by
    have hdet : S₀.det * S₀.det = G₀.det := by rw [← Matrix.det_mul, hS0_sq]
    have hG0_unit : IsUnit G₀.det :=
      isUnit_iff_ne_zero.mpr (hPos0.posSemidef.posDef_iff_det_ne_zero.mp hPos0)
    rw [← hdet] at hG0_unit
    exact isUnit_of_mul_isUnit_left hG0_unit
  have hS0inv_herm : S₀⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hS0_herm.eq]
  let M : ClOp Λ k₀ := S₀⁻¹ * G_vu * S₀⁻¹
  have hM_psd : M.PosSemidef := by
    have : M = S₀⁻¹ᴴ * G_vu * S₀⁻¹ := by rw [hS0inv_herm.eq]
    rw [this]
    exact hPosvu.conjTranspose_mul_mul_same S₀⁻¹
  have hS0_even : IsParityEven S₀ := parityOp_mul_cfc_sqrt hPos0.posSemidef hE0
  have hS0inv_even : IsParityEven S₀⁻¹ := isParityEven_inv hS0_even hS0_unit
  have hM_even : IsParityEven M := isParityEven_mul (isParityEven_mul hS0inv_even hEvu) hS0inv_even
  have hT_even : IsParityEven T_vu := parityOp_mul_cfc_sqrt hM_psd hM_even
  refine ⟨hT_even, ?_⟩
  have hS0G0S0 : S₀⁻¹ * G₀ * S₀⁻¹ = 1 := by
    calc S₀⁻¹ * G₀ * S₀⁻¹ = S₀⁻¹ * (S₀ * S₀) * S₀⁻¹ := by rw [hS0_sq]
      _ = (S₀⁻¹ * S₀) * (S₀ * S₀⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [Matrix.nonsing_inv_mul S₀ hS0_unit, Matrix.mul_nonsing_inv S₀ hS0_unit]
      _ = 1 := Matrix.one_mul 1
  have hM_lo : loewnerLe (((1 - ε_loc : ℝ) : ℂ) • (1 : ClOp Λ k₀)) M := by
    have h := loewnerLe_conj hlo S₀⁻¹
    rw [hS0inv_herm.eq] at h
    simpa [M, Matrix.mul_smul, Matrix.smul_mul, hS0G0S0] using h
  have hM_hi : loewnerLe M (((1 + ε_loc : ℝ) : ℂ) • (1 : ClOp Λ k₀)) := by
    have h := loewnerLe_conj hhi S₀⁻¹
    rw [hS0inv_herm.eq] at h
    simpa [M, Matrix.mul_smul, Matrix.smul_mul, hS0G0S0] using h
  have hMsub_lo : loewnerLe (((-ε_loc : ℝ) : ℂ) • (1 : ClOp Λ k₀)) (M - 1) := by
    unfold loewnerLe at hM_lo ⊢
    have heq : (M - 1) - ((-ε_loc : ℝ) : ℂ) • (1 : ClOp Λ k₀) =
        M - ((1 - ε_loc : ℝ) : ℂ) • (1 : ClOp Λ k₀) := by
      have hsc : ((1 - ε_loc : ℝ) : ℂ) = (1 : ℂ) + ((-ε_loc : ℝ) : ℂ) := by push_cast; ring
      rw [hsc, add_smul, one_smul]; abel
    rw [heq]; exact hM_lo
  have hMsub_hi : loewnerLe (M - 1) (((ε_loc : ℝ) : ℂ) • (1 : ClOp Λ k₀)) := by
    unfold loewnerLe at hM_hi ⊢
    have heq : ((ε_loc : ℝ) : ℂ) • (1 : ClOp Λ k₀) - (M - 1) =
        ((1 + ε_loc : ℝ) : ℂ) • (1 : ClOp Λ k₀) - M := by
      have hsc : ((1 + ε_loc : ℝ) : ℂ) = (1 : ℂ) + ((ε_loc : ℝ) : ℂ) := by push_cast; ring
      rw [hsc, add_smul, one_smul]; abel
    rw [heq]; exact hM_hi
  have hMsub_herm : (M - 1).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_sub, hM_psd.isHermitian.eq]
  have hMsub_norm : opNorm (M - 1) ≤ ε_loc :=
    opNorm_le_of_hermitian_loewner hMsub_herm hε0 hMsub_lo hMsub_hi
  have hT_psd : T_vu.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hT_sq : T_vu * T_vu = M :=
    CFC.sqrt_mul_sqrt_self M (Matrix.nonneg_iff_posSemidef.mpr hM_psd)
  exact le_trans (opNorm_sqrt_sub_one_le hT_psd hT_sq) hMsub_norm

/-! ## 4. Lemma C.4, Part (1), globally parity-even purification -/

def splitFockSys {Λ : Finset Site} {k₀ anc : ℕ}
    (ω : FockBasis Λ (k₀ + anc)) : FockBasis Λ k₀ :=
  fun p => ω (p.1, Fin.castAdd anc p.2)

def splitFockAnc {Λ : Finset Site} {k₀ anc : ℕ}
    (ω : FockBasis Λ (k₀ + anc)) : FockBasis Λ anc :=
  fun p => ω (p.1, Fin.natAdd k₀ p.2)

def mergeFockAnc {Λ : Finset Site} {k₀ anc : ℕ}
    (σ : FockBasis Λ k₀) (τ : FockBasis Λ anc) : FockBasis Λ (k₀ + anc) :=
  fun p =>
    if h : (p.2 : ℕ) < k₀ then
      σ (p.1, ⟨p.2.1, h⟩)
    else
      τ (p.1, ⟨p.2.1 - k₀, by have := p.2.isLt; omega⟩)

def fockAncEquiv (Λ : Finset Site) (k₀ anc : ℕ) :
    FockBasis Λ (k₀ + anc) ≃ FockBasis Λ k₀ × FockBasis Λ anc where
  toFun ω := (splitFockSys ω, splitFockAnc ω)
  invFun p := mergeFockAnc p.1 p.2
  left_inv ω := by
    funext ⟨x, i⟩
    simp only [mergeFockAnc, splitFockSys, splitFockAnc]
    split_ifs with h
    · rfl
    · congr 1
      exact Prod.ext rfl (Fin.ext (by simp only [Fin.val_natAdd]; have := i.isLt; omega))
  right_inv p := by
    rcases p with ⟨σ, τ⟩
    apply Prod.ext
    · funext ⟨x, i⟩
      simp only [splitFockSys, mergeFockAnc, Fin.val_castAdd, i.isLt, ↓reduceDIte]
    · funext ⟨x, i⟩
      simp only [splitFockAnc, mergeFockAnc, Fin.val_natAdd]
      have h : ¬ (k₀ + i.1 < k₀) := by omega
      simp only [h, ↓reduceDIte]
      congr 1; exact Prod.ext rfl (Fin.ext (by simp))

@[simp] lemma splitFockSys_fockAncEquiv_symm {Λ : Finset Site} {k₀ anc : ℕ}
    (σ : FockBasis Λ k₀) (τ : FockBasis Λ anc) :
    splitFockSys ((fockAncEquiv Λ k₀ anc).symm (σ, τ)) = σ :=
  congrArg Prod.fst ((fockAncEquiv Λ k₀ anc).apply_symm_apply (σ, τ))

@[simp] lemma splitFockAnc_fockAncEquiv_symm {Λ : Finset Site} {k₀ anc : ℕ}
    (σ : FockBasis Λ k₀) (τ : FockBasis Λ anc) :
    splitFockAnc ((fockAncEquiv Λ k₀ anc).symm (σ, τ)) = τ :=
  congrArg Prod.snd ((fockAncEquiv Λ k₀ anc).apply_symm_apply (σ, τ))

def jwAncDecoupleSign {Λ : Finset Site} {k₀ anc : ℕ}
    (ω : FockBasis Λ (k₀ + anc)) : ℂ :=
  ∏ x : Λ, ∏ i : Fin k₀,
    if splitFockSys ω (x, i) then
      ∏ y ∈ (Finset.univ : Finset Λ).filter (fun y => siteLt y.1 x.1),
        ∏ j : Fin anc, if splitFockAnc ω (y, j) then (-1 : ℂ) else 1
    else 1

lemma jwAncDecoupleSign_sq {Λ : Finset Site} {k₀ anc : ℕ}
    (ω : FockBasis Λ (k₀ + anc)) :
    jwAncDecoupleSign ω * jwAncDecoupleSign ω = 1 := by
  unfold jwAncDecoupleSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one; intro x _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one; intro i _
  split_ifs
  · rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one; intro y _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one; intro j _
    split_ifs <;> norm_num
  · ring

lemma jwAncDecoupleSign_conj {Λ : Finset Site} {k₀ anc : ℕ}
    (ω : FockBasis Λ (k₀ + anc)) :
    star (jwAncDecoupleSign ω) = jwAncDecoupleSign ω := by
  unfold jwAncDecoupleSign
  rw [star_prod]
  apply Finset.prod_congr rfl; intro x _
  rw [star_prod]
  apply Finset.prod_congr rfl; intro i _
  split_ifs
  · rw [star_prod]
    apply Finset.prod_congr rfl; intro y _
    rw [star_prod]
    apply Finset.prod_congr rfl; intro j _
    split_ifs <;> simp
  · simp

def jwAncDecoupleMat (Λ : Finset Site) (k₀ anc : ℕ) : ClOp Λ (k₀ + anc) :=
  Matrix.diagonal jwAncDecoupleSign

lemma jwAncDecoupleMat_conj_majorana {Λ : Finset Site} {k₀ anc : ℕ}
    (a : MajoranaIdx Λ k₀) (ω₁ ω₂ : FockBasis Λ (k₀ + anc)) :
    (jwAncDecoupleMat Λ k₀ anc * majorana (liftAncMode (anc := anc) a) *
      jwAncDecoupleMat Λ k₀ anc) ω₁ ω₂ =
    if splitFockAnc ω₁ = splitFockAnc ω₂ then
      majorana a (splitFockSys ω₁) (splitFockSys ω₂)
    else 0 := by
  simp only [jwAncDecoupleMat, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hupd_iff :
      (ω₂ = Function.update ω₁ (liftAncMode (anc := anc) a).1 (!ω₁ (liftAncMode (anc := anc) a).1)) ↔
      (splitFockAnc ω₁ = splitFockAnc ω₂ ∧
        splitFockSys ω₂ = Function.update (splitFockSys ω₁) a.1 (!(splitFockSys ω₁ a.1))) := by
    constructor
    · intro h
      subst h
      constructor
      · funext ⟨y, j⟩
        simp only [splitFockAnc, liftAncMode]
        rw [Function.update_of_ne]
        intro heq
        have hval := congrArg (fun p : FermPairIdx Λ (k₀ + anc) => p.2.1) heq
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
        omega
      · funext ⟨y, i⟩
        simp only [splitFockSys, liftAncMode, Function.update]
        by_cases h : (y, i) = a.1
        · have hy : y = a.1.1 := congrArg Prod.fst h
          have hi : i = a.1.2 := congrArg Prod.snd h
          subst hy; subst hi; simp
        · have hne : (y, Fin.castAdd anc i) ≠ (a.1.1, Fin.castAdd anc a.1.2) := by
            intro heq
            apply h
            rcases a with ⟨⟨ax, ai⟩, ab⟩
            simp only [Prod.mk.injEq] at heq ⊢
            exact ⟨heq.1, Fin.ext (by simpa using congrArg Fin.val heq.2)⟩
          simp [h, hne]
    · rintro ⟨hanc, hsys⟩
      apply (fockAncEquiv Λ k₀ anc).injective
      apply Prod.ext
      · funext ⟨y, i⟩
        change splitFockSys ω₂ (y, i) =
          splitFockSys (Function.update ω₁ (liftAncMode (anc := anc) a).1 (!ω₁ (liftAncMode (anc := anc) a).1)) (y, i)
        rw [hsys]
        simp only [splitFockSys, liftAncMode, Function.update]
        by_cases h : (y, i) = a.1
        · have hy : y = a.1.1 := congrArg Prod.fst h
          have hi : i = a.1.2 := congrArg Prod.snd h
          subst hy; subst hi; simp
        · have hne : (y, Fin.castAdd anc i) ≠ (a.1.1, Fin.castAdd anc a.1.2) := by
            intro heq
            apply h
            rcases a with ⟨⟨ax, ai⟩, ab⟩
            simp only [Prod.mk.injEq] at heq ⊢
            exact ⟨heq.1, Fin.ext (by simpa using congrArg Fin.val heq.2)⟩
          simp [h, hne]
      · funext ⟨y, i⟩
        change splitFockAnc ω₂ (y, i) =
          splitFockAnc (Function.update ω₁ (liftAncMode (anc := anc) a).1 (!ω₁ (liftAncMode (anc := anc) a).1)) (y, i)
        rw [← hanc]
        simp only [splitFockAnc, liftAncMode]
        rw [Function.update_of_ne]
        intro heq
        have hval := congrArg (fun p : FermPairIdx Λ (k₀ + anc) => p.2.1) heq
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
        omega
  by_cases hupd : ω₂ = Function.update ω₁ (liftAncMode (anc := anc) a).1 (!ω₁ (liftAncMode (anc := anc) a).1)
  · have ⟨hanc, hsys⟩ := hupd_iff.mp hupd
    simp only [eq_true hanc, ↓reduceIte]
    unfold majorana
    simp only [eq_true hupd, eq_true hsys, ↓reduceIte]
    let ancProd : ℂ := ∏ y ∈ (Finset.univ : Finset Λ).filter (fun y => siteLt y.1 a.1.1.1),
      ∏ j : Fin anc, if splitFockAnc ω₁ (y, j) then (-1 : ℂ) else 1
    have hsign_prod : jwAncDecoupleSign ω₁ * jwAncDecoupleSign ω₂ = ancProd := by
      unfold jwAncDecoupleSign
      rw [← Finset.prod_mul_distrib]
      have hfactor : ∀ x : Λ, ∀ i : Fin k₀,
          (if splitFockSys ω₁ (x, i) then
            ∏ y ∈ (Finset.univ : Finset Λ).filter (fun y => siteLt y.1 x.1),
              ∏ j : Fin anc, if splitFockAnc ω₁ (y, j) then (-1 : ℂ) else 1
          else 1) *
          (if splitFockSys ω₂ (x, i) then
            ∏ y ∈ (Finset.univ : Finset Λ).filter (fun y => siteLt y.1 x.1),
              ∏ j : Fin anc, if splitFockAnc ω₂ (y, j) then (-1 : ℂ) else 1
          else 1) =
          if (x, i) = a.1 then ancProd else 1 := by
        intro x i
        rw [← hanc, hsys]
        by_cases hxi : (x, i) = a.1
        · have hx : x = a.1.1 := congrArg Prod.fst hxi
          have hi : i = a.1.2 := congrArg Prod.snd hxi
          rw [hxi, Function.update_self]
          simp only [↓reduceIte, hx, ancProd]
          cases splitFockSys ω₁ a.1 <;> simp
        · simp only [Function.update_of_ne hxi, hxi, ↓reduceIte]
          split_ifs
          · rw [← Finset.prod_mul_distrib]
            apply Finset.prod_eq_one; intro y _
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_eq_one; intro j _
            split_ifs <;> norm_num
          · ring
      calc ∏ x : Λ, (∏ i : Fin k₀, _) * (∏ i : Fin k₀, _)
          = ∏ x : Λ, ∏ i : Fin k₀, if (x, i) = a.1 then ancProd else 1 := by
            apply Finset.prod_congr rfl; intro x _
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl; intro i _
            exact hfactor x i
        _ = ancProd := by
            rw [Finset.prod_eq_single a.1.1]
            · rw [Finset.prod_eq_single a.1.2]
              · simp
              · intro i _ hi
                have : (a.1.1, i) ≠ a.1 := fun h => hi (congrArg Prod.snd h)
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x _ hx
              apply Finset.prod_eq_one; intro i _
              have : (x, i) ≠ a.1 := fun h => hx (congrArg Prod.fst h)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
    have hjw_split :
        jwSign (liftAncMode (anc := anc) a).1 ω₁ =
        jwSign a.1 (splitFockSys ω₁) * ancProd := by
      unfold jwSign
      let S_all := Finset.univ.filter (fun q : FermPairIdx Λ (k₀ + anc) =>
        fermPairLt q (liftAncMode (anc := anc) a).1)
      let S_sys := S_all.filter (fun q => (q.2 : ℕ) < k₀)
      let S_anc := S_all.filter (fun q => ¬ (q.2 : ℕ) < k₀)
      have hpart : S_all = S_sys ∪ S_anc := by
        ext q; simp only [S_sys, S_anc, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint S_sys S_anc := by
        rw [Finset.disjoint_left]; intro q h1 h2
        simp only [S_sys, S_anc, Finset.mem_filter] at h1 h2
        exact h2.2 h1.2
      rw [show (Finset.univ.filter fun q => fermPairLt q (liftAncMode (anc := anc) a).1) = S_all from rfl,
        hpart, Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_bij (fun q hq => (q.1, ⟨q.2.1, (Finset.mem_filter.mp hq).2⟩))
          ?_ ?_ ?_ ?_
        · intro q hq
          simp only [S_sys, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          rcases hq.1 with hlt | ⟨heq, hilt⟩
          · exact Or.inl hlt
          · exact Or.inr ⟨heq, Fin.mk_lt_mk.mpr hilt⟩
        · intro q₁ _ q₂ _ h
          rcases q₁ with ⟨x₁, i₁⟩; rcases q₂ with ⟨x₂, i₂⟩
          simp only [Prod.mk.injEq, Fin.mk.injEq] at h
          exact Prod.ext h.1 (Fin.ext h.2)
        · intro p hp
          refine ⟨(p.1, Fin.castAdd anc p.2), ?_, rfl⟩
          simp only [S_sys, S_all, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.val_castAdd, p.2.isLt, and_true]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rcases hp with hlt | ⟨heq, hilt⟩
          · exact Or.inl hlt
          · exact Or.inr ⟨heq, hilt⟩
        · intro q hq
          rfl
      · unfold ancProd
        rw [← Finset.prod_product']
        refine Finset.prod_bij (fun q hq => (q.1, ⟨q.2.1 - k₀, by
            have := (Finset.mem_filter.mp hq).2; have := q.2.isLt; omega⟩))
          ?_ ?_ ?_ ?_
        · intro q hq
          simp only [S_anc, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          rcases hq.1 with hlt | ⟨heq, hilt⟩
          · exact hlt
          · exfalso
            simp only [liftAncMode, Fin.lt_def, Fin.val_castAdd] at hilt
            exact hq.2 (lt_trans hilt a.1.2.isLt)
        · intro q₁ hq₁ q₂ hq₂ h
          rcases q₁ with ⟨x₁, i₁⟩; rcases q₂ with ⟨x₂, i₂⟩
          dsimp only at h
          have h1 : ¬ (i₁ : ℕ) < k₀ := (Finset.mem_filter.mp hq₁).2
          have h2 : ¬ (i₂ : ℕ) < k₀ := (Finset.mem_filter.mp hq₂).2
          simp only [Prod.mk.injEq, Fin.mk.injEq] at h
          rcases h with ⟨hx, hi⟩
          exact Prod.ext hx (Fin.ext (show (i₁ : ℕ) = (i₂ : ℕ) by omega))
        · intro p hp
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
          refine ⟨(p.1, Fin.natAdd k₀ p.2), ?_, ?_⟩
          · simp only [S_anc, S_all, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_natAdd]
            exact ⟨Or.inl hp, by omega⟩
          · rcases p with ⟨px, pi⟩
            exact Prod.ext rfl (Fin.ext (by simp))
        · intro q hq
          have h1 := (Finset.mem_filter.mp hq).2
          have h2 : q.2 = Fin.natAdd k₀ ⟨q.2.1 - k₀, by have := q.2.isLt; omega⟩ :=
            Fin.ext (by simp only [Fin.val_natAdd]; omega)
          change (if ω₁ (q.1, q.2) = true then (-1 : ℂ) else 1) =
            if ω₁ (q.1, Fin.natAdd k₀ ⟨q.2.1 - k₀, _⟩) = true then (-1 : ℂ) else 1
          rw [← h2]
    have hanc_sq : ancProd * ancProd = 1 := by
      unfold ancProd
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one; intro y _
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one; intro j _
      split_ifs <;> norm_num
    have hsys_val : ω₁ (liftAncMode (anc := anc) a).1 = splitFockSys ω₁ a.1 := rfl
    have hab : (liftAncMode (anc := anc) a).2 = a.2 := rfl
    rw [hab, hsys_val, hjw_split]
    split_ifs
    · calc jwAncDecoupleSign ω₁ * (jwSign a.1 (splitFockSys ω₁) * ancProd) * jwAncDecoupleSign ω₂
          = jwSign a.1 (splitFockSys ω₁) * ((jwAncDecoupleSign ω₁ * jwAncDecoupleSign ω₂) * ancProd) := by ring
        _ = jwSign a.1 (splitFockSys ω₁) * (ancProd * ancProd) := by rw [hsign_prod]
        _ = jwSign a.1 (splitFockSys ω₁) := by rw [hanc_sq, mul_one]
    · calc jwAncDecoupleSign ω₁ * (jwSign a.1 (splitFockSys ω₁) * ancProd * Complex.I) * jwAncDecoupleSign ω₂
          = jwSign a.1 (splitFockSys ω₁) * Complex.I * ((jwAncDecoupleSign ω₁ * jwAncDecoupleSign ω₂) * ancProd) := by ring
        _ = jwSign a.1 (splitFockSys ω₁) * Complex.I * (ancProd * ancProd) := by rw [hsign_prod]
        _ = jwSign a.1 (splitFockSys ω₁) * Complex.I := by rw [hanc_sq, mul_one]
    · calc jwAncDecoupleSign ω₁ * (jwSign a.1 (splitFockSys ω₁) * ancProd * -Complex.I) * jwAncDecoupleSign ω₂
          = jwSign a.1 (splitFockSys ω₁) * -Complex.I * ((jwAncDecoupleSign ω₁ * jwAncDecoupleSign ω₂) * ancProd) := by ring
        _ = jwSign a.1 (splitFockSys ω₁) * -Complex.I * (ancProd * ancProd) := by rw [hsign_prod]
        _ = jwSign a.1 (splitFockSys ω₁) * -Complex.I := by rw [hanc_sq, mul_one]
  · unfold majorana
    simp only [eq_false hupd, ↓reduceIte, mul_zero, zero_mul]
    by_cases hanc : splitFockAnc ω₁ = splitFockAnc ω₂
    · simp only [eq_true hanc, ↓reduceIte]
      have hnsys : ¬ splitFockSys ω₂ = Function.update (splitFockSys ω₁) a.1 (!splitFockSys ω₁ a.1) :=
        fun hsys => hupd (hupd_iff.mpr ⟨hanc, hsys⟩)
      simp only [eq_false hnsys, ↓reduceIte]
    · simp only [eq_false hanc, ↓reduceIte]

lemma liftAncMode_strictMono {Λ : Finset Site} {k₀ anc : ℕ}
    (a b : MajoranaIdx Λ k₀) :
    majoranaLe (liftAncMode (anc := anc) a) (liftAncMode (anc := anc) b) ↔ majoranaLe a b := by
  rcases a with ⟨⟨ax, ai⟩, ab⟩; rcases b with ⟨⟨bx, bi⟩, bb⟩
  simp only [majoranaLe, fermPairLt, liftAncMode, Prod.mk.injEq, Fin.lt_def, Fin.val_castAdd]
  constructor
  · rintro (⟨⟨h1, h2⟩, h3⟩ | (h1 | ⟨h1, h2⟩) | ⟨⟨h1, h2⟩, h3⟩)
    · left; exact ⟨⟨h1, Fin.ext (by simpa using congrArg Fin.val h2)⟩, h3⟩
    · right; left; left; exact h1
    · right; left; right; exact ⟨h1, h2⟩
    · right; right; exact ⟨⟨h1, Fin.ext (by simpa using congrArg Fin.val h2)⟩, h3⟩
  · rintro (⟨⟨h1, h2⟩, h3⟩ | (h1 | ⟨h1, h2⟩) | ⟨⟨h1, h2⟩, h3⟩)
    · left; exact ⟨⟨h1, by rw [h2]⟩, h3⟩
    · right; left; left; exact h1
    · right; left; right; exact ⟨h1, h2⟩
    · right; right; exact ⟨⟨h1, by rw [h2]⟩, h3⟩

lemma majoranaLe_props {Λ : Finset Site} {k : ℕ} :
    (∀ x y z : MajoranaIdx Λ k, majoranaLe x y → majoranaLe y z → majoranaLe x z) ∧
    (∀ x y : MajoranaIdx Λ k, majoranaLe x y → majoranaLe y x → x = y) ∧
    (∀ x y : MajoranaIdx Λ k, majoranaLe x y ∨ majoranaLe y x) := by
  have hsite_tr : ∀ x y z : Site, siteLt x y → siteLt y z → siteLt x z := by
    intro x y z h1 h2
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨h1a.trans h2a, lt_trans h1b h2b⟩
  have hsite_irrefl : ∀ x : Site, ¬ siteLt x x := by
    intro x h; rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
  have hsite_tri : ∀ x y : Site, siteLt x y ∨ x = y ∨ siteLt y x := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    rcases lt_trichotomy x1 y1 with h | h | h
    · exact Or.inl (Or.inl h)
    · subst h
      rcases lt_trichotomy x2 y2 with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨rfl, h2⟩)
      · subst h2; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h2⟩))
    · exact Or.inr (Or.inr (Or.inl h))
  have hpair_tr : ∀ x y z : FermPairIdx Λ k, fermPairLt x y → fermPairLt y z → fermPairLt x z := by
    intro x y z h1 h2
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
    · exact Or.inl (hsite_tr _ _ _ h1 h2)
    · exact Or.inl (by rwa [← h2a])
    · exact Or.inl (by rwa [h1a])
    · exact Or.inr ⟨h1a.trans h2a, lt_trans h1b h2b⟩
  have hpair_irrefl : ∀ x : FermPairIdx Λ k, ¬ fermPairLt x x := by
    intro x h
    rcases h with h | ⟨_, h⟩
    · exact hsite_irrefl _ h
    · exact lt_irrefl _ h
  have hpair_tri : ∀ x y : FermPairIdx Λ k, fermPairLt x y ∨ x = y ∨ fermPairLt y x := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    rcases hsite_tri x1.1 y1.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · have hx : x1 = y1 := Subtype.ext h
      subst hx
      rcases lt_trichotomy x2 y2 with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨rfl, h2⟩)
      · subst h2; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h2⟩))
    · exact Or.inr (Or.inr (Or.inl h))
  refine ⟨?_, ?_, ?_⟩
  · intro x y z h1 h2
    rcases h1 with rfl | h1 | ⟨h1a, h1b⟩
    · exact h2
    · rcases h2 with rfl | h2 | ⟨h2a, _⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inl (hpair_tr _ _ _ h1 h2))
      · exact Or.inr (Or.inl (by rwa [← h2a]))
    · rcases h2 with rfl | h2 | ⟨h2a, h2b⟩
      · exact Or.inr (Or.inr ⟨h1a, h1b⟩)
      · exact Or.inr (Or.inl (by rwa [h1a]))
      · exact Or.inr (Or.inr ⟨h1a.trans h2a, lt_trans h1b h2b⟩)
  · intro x y h1 h2
    rcases h1 with rfl | h1 | ⟨h1a, h1b⟩
    · rfl
    · rcases h2 with rfl | h2 | ⟨h2a, _⟩
      · rfl
      · exact absurd (hpair_tr _ _ _ h1 h2) (hpair_irrefl _)
      · rw [h2a] at h1; exact absurd h1 (hpair_irrefl _)
    · rcases h2 with rfl | h2 | ⟨_, h2b⟩
      · rfl
      · rw [h1a] at h2; exact absurd h2 (hpair_irrefl _)
      · exact absurd (lt_trans h1b h2b) (lt_irrefl _)
  · intro ⟨x1, x2⟩ ⟨y1, y2⟩
    rcases hpair_tri x1 y1 with h | h | h
    · exact Or.inl (Or.inr (Or.inl h))
    · subst h
      rcases lt_trichotomy x2 y2 with h2 | h2 | h2
      · exact Or.inl (Or.inr (Or.inr ⟨rfl, h2⟩))
      · subst h2; exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h2⟩))
    · exact Or.inr (Or.inr (Or.inl h))

lemma jwAncDecoupleMat_conj_monomial {Λ : Finset Site} {k₀ anc : ℕ}
    (I : Finset (MajoranaIdx Λ k₀)) (ω₁ ω₂ : FockBasis Λ (k₀ + anc)) :
    (jwAncDecoupleMat Λ k₀ anc * majoranaMonomial (liftAncModes (anc := anc) I) *
      jwAncDecoupleMat Λ k₀ anc) ω₁ ω₂ =
    if splitFockAnc ω₁ = splitFockAnc ω₂ then
      majoranaMonomial I (splitFockSys ω₁) (splitFockSys ω₂)
    else 0 := by
  have hDsq : jwAncDecoupleMat Λ k₀ anc * jwAncDecoupleMat Λ k₀ anc = 1 := by
    ext ω₁' ω₂'
    simp only [jwAncDecoupleMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply, jwAncDecoupleSign_sq]
  have hlist :
      majoranaOrderedList (liftAncModes (anc := anc) I) =
      (majoranaOrderedList I).map (liftAncMode (anc := anc)) := by
    have hinj : Function.Injective (liftAncMode (Λ := Λ) (k₀ := k₀) (anc := anc)) := by
      intro a b h
      rcases a with ⟨⟨ax, ai⟩, ab⟩; rcases b with ⟨⟨bx, bi⟩, bb⟩
      simp only [liftAncMode, Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.1 (Fin.ext (by simpa using congrArg Fin.val h.1.2))) h.2
    have hperm : (majoranaOrderedList (liftAncModes (anc := anc) I)).Perm
        ((majoranaOrderedList I).map (liftAncMode (anc := anc))) := by
      unfold majoranaOrderedList liftAncModes
      have h1 := List.mergeSort_perm (I.image (liftAncMode (anc := anc))).toList
        (fun a b => decide (majoranaLe a b))
      have h2 := List.mergeSort_perm I.toList (fun a b => decide (majoranaLe a b))
      have h3 : (I.image (liftAncMode (anc := anc))).toList.Perm
          (I.toList.map (liftAncMode (anc := anc))) := by
        rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
          ((Finset.nodup_toList I).map hinj)]
        intro x; simp
      exact h1.trans (h3.trans (h2.symm.map _))
    have hsorted1 : (majoranaOrderedList (liftAncModes (anc := anc) I)).Pairwise
        (fun a b => decide (majoranaLe a b) = true) := by
      unfold majoranaOrderedList
      apply List.pairwise_mergeSort
      · intro a b c hab hbc
        exact decide_eq_true (majoranaLe_props.1 a b c (of_decide_eq_true hab) (of_decide_eq_true hbc))
      · intro a b
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact majoranaLe_props.2.2 a b
    have hsorted2 : ((majoranaOrderedList I).map (liftAncMode (anc := anc))).Pairwise
        (fun a b => decide (majoranaLe a b) = true) := by
      rw [List.pairwise_map]
      have h0 : (majoranaOrderedList I).Pairwise (fun a b => decide (majoranaLe a b) = true) := by
        unfold majoranaOrderedList
        apply List.pairwise_mergeSort
        · intro a b c hab hbc
          exact decide_eq_true (majoranaLe_props.1 a b c (of_decide_eq_true hab) (of_decide_eq_true hbc))
        · intro a b
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact majoranaLe_props.2.2 a b
      exact h0.imp fun {a b} h =>
        decide_eq_true ((liftAncMode_strictMono a b).mpr (of_decide_eq_true h))
    exact List.Perm.eq_of_pairwise (fun x y _ _ hxy hyx =>
      majoranaLe_props.2.1 x y (of_decide_eq_true hxy) (of_decide_eq_true hyx))
      hsorted1 hsorted2 hperm
  unfold majoranaMonomial
  rw [hlist]
  generalize majoranaOrderedList I = l
  induction l generalizing ω₁ ω₂ with
  | nil =>
    simp only [List.map_nil, List.foldr_nil, Matrix.mul_one, hDsq, Matrix.one_apply]
    by_cases hanc : splitFockAnc ω₁ = splitFockAnc ω₂
    · simp only [hanc, ↓reduceIte]
      by_cases hsys : splitFockSys ω₁ = splitFockSys ω₂
      · have heq : ω₁ = ω₂ := (fockAncEquiv Λ k₀ anc).injective (Prod.ext hsys hanc)
        simp [heq]
      · have hne : ω₁ ≠ ω₂ := fun h => hsys (congrArg splitFockSys h)
        simp [hsys, hne]
    · have hne : ω₁ ≠ ω₂ := fun h => hanc (congrArg splitFockAnc h)
      simp [hanc, hne]
  | cons a tl ih =>
    simp only [List.map_cons, List.foldr_cons]
    have hsplit :
        jwAncDecoupleMat Λ k₀ anc *
          (majorana (liftAncMode (anc := anc) a) *
            (tl.map (liftAncMode (anc := anc))).foldr (fun x acc => majorana x * acc) 1) *
          jwAncDecoupleMat Λ k₀ anc =
        (jwAncDecoupleMat Λ k₀ anc * majorana (liftAncMode (anc := anc) a) *
          jwAncDecoupleMat Λ k₀ anc) *
        (jwAncDecoupleMat Λ k₀ anc *
          (tl.map (liftAncMode (anc := anc))).foldr (fun x acc => majorana x * acc) 1 *
          jwAncDecoupleMat Λ k₀ anc) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (jwAncDecoupleMat Λ k₀ anc) (jwAncDecoupleMat Λ k₀ anc), hDsq,
        Matrix.one_mul]
    rw [hsplit, Matrix.mul_apply]
    simp_rw [jwAncDecoupleMat_conj_majorana, ih]
    by_cases hanc : splitFockAnc ω₁ = splitFockAnc ω₂
    · simp only [hanc, ↓reduceIte, Matrix.mul_apply]
      rw [← (fockAncEquiv Λ k₀ anc).symm.sum_comp]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro σ _
      rw [Finset.sum_eq_single (splitFockAnc ω₂)]
      · simp
      · intro τ _ hτ
        simp [Ne.symm hτ]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hanc, ↓reduceIte]
      apply Finset.sum_eq_zero; intro ω _
      split_ifs with h1 h2
      · exact absurd (h1.trans h2) hanc
      · simp
      · simp
      · simp

/-- **Lemma C.4, Part (1)**: Globally parity-even purification of any parity-even density matrix. -/
theorem lemma_C_4_part3_even_purification
    {Λ : Finset Site} {k₀ : ℕ}
    (ρ : ClOp Λ k₀) (hDens : IsDensityMat ρ) (hEven : IsParityEven ρ) :
    ∃ (ψ : ClOp Λ (k₀ + k₀)),
      IsDensityMat ψ ∧ IsParityEven ψ ∧ ψ * ψ = ψ ∧
      fermPartialTraceAnc (anc := k₀) ψ = ρ := by
  let S : ClOp Λ k₀ := CFC.sqrt ρ
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hS_herm : S.IsHermitian := hS_psd.isHermitian
  have hS_sq : S * S = ρ :=
    CFC.sqrt_mul_sqrt_self ρ (Matrix.nonneg_iff_posSemidef.mpr hDens.1)
  have hS_even : IsParityEven S := parityOp_mul_cfc_sqrt hDens.1 hEven
  let v : FockBasis Λ (k₀ + k₀) → ℂ := fun ω =>
    jwAncDecoupleSign ω * S (splitFockSys ω) (splitFockAnc ω)
  let ψ : ClOp Λ (k₀ + k₀) := fun ω₁ ω₂ => v ω₁ * star (v ω₂)
  have hv_norm_sq : ∑ ω : FockBasis Λ (k₀ + k₀), star (v ω) * v ω = 1 := by
    have h1 : ∀ ω, star (v ω) * v ω =
        star (S (splitFockSys ω) (splitFockAnc ω)) * S (splitFockSys ω) (splitFockAnc ω) := by
      intro ω
      simp only [v, star_mul, jwAncDecoupleSign_conj]
      linear_combination (star (S (splitFockSys ω) (splitFockAnc ω)) *
        S (splitFockSys ω) (splitFockAnc ω)) * jwAncDecoupleSign_sq ω
    simp_rw [h1]
    rw [← (fockAncEquiv Λ k₀ k₀).symm.sum_comp, Fintype.sum_prod_type]
    have heq : ∑ σ : FockBasis Λ k₀, ∑ τ : FockBasis Λ k₀,
        star (S (splitFockSys ((fockAncEquiv Λ k₀ k₀).symm (σ, τ)))
          (splitFockAnc ((fockAncEquiv Λ k₀ k₀).symm (σ, τ)))) *
        S (splitFockSys ((fockAncEquiv Λ k₀ k₀).symm (σ, τ)))
          (splitFockAnc ((fockAncEquiv Λ k₀ k₀).symm (σ, τ))) = (Sᴴ * S).trace := by
      simp only [splitFockSys_fockAncEquiv_symm, splitFockAnc_fockAncEquiv_symm,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
    rw [heq, hS_herm.eq, hS_sq, hDens.2]
  refine ⟨ψ, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hψherm : ψ.IsHermitian := by
      ext ω₁ ω₂; rw [Matrix.conjTranspose_apply]; simp [ψ, mul_comm]
    refine ⟨hψherm, fun w => ?_⟩
    have hquad : star w ⬝ᵥ (ψ *ᵥ w) =
        star (∑ ω, star (v ω) * w ω) * (∑ ω, star (v ω) * w ω) := by
      simp only [dotProduct, Matrix.mulVec, ψ, star_sum, star_mul', star_star, Pi.star_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ω₁ _
      apply Finset.sum_congr rfl; intro ω₂ _
      ring
    rw [hquad, Complex.nonneg_iff]
    refine ⟨?_, ?_⟩
    · rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      exact sq_nonneg _
    · rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
  · simp only [Matrix.trace, Matrix.diag, ψ]
    have : ∑ ω, v ω * star (v ω) = ∑ ω, star (v ω) * v ω :=
      Finset.sum_congr rfl fun ω _ => mul_comm _ _
    rw [this, hv_norm_sq]
  · have hpar_split : ∀ ω : FockBasis Λ (k₀ + k₀),
        (∏ p : FermPairIdx Λ (k₀ + k₀), if ω p then (-1 : ℂ) else 1) =
        (∏ p : FermPairIdx Λ k₀, if splitFockSys ω p then (-1 : ℂ) else 1) *
        (∏ p : FermPairIdx Λ k₀, if splitFockAnc ω p then (-1 : ℂ) else 1) := by
      intro ω
      let S1 := (Finset.univ : Finset (FermPairIdx Λ (k₀ + k₀))).filter (fun p => (p.2 : ℕ) < k₀)
      let S2 := (Finset.univ : Finset (FermPairIdx Λ (k₀ + k₀))).filter (fun p => ¬ (p.2 : ℕ) < k₀)
      have hunion : (Finset.univ : Finset (FermPairIdx Λ (k₀ + k₀))) = S1 ∪ S2 := by
        ext p; simp [S1, S2]; omega
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [S1, S2, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      rw [hunion, Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_bij (fun p hp => (p.1, ⟨p.2.1, (Finset.mem_filter.mp hp).2⟩))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro p₁ _ p₂ _ h
          rcases p₁ with ⟨x₁, i₁⟩; rcases p₂ with ⟨x₂, i₂⟩
          simp only [Prod.mk.injEq, Fin.mk.injEq] at h
          exact Prod.ext h.1 (Fin.ext h.2)
        · intro p _
          exact ⟨(p.1, Fin.castAdd k₀ p.2), by simp [S1, p.2.isLt], rfl⟩
        · intro p hp; rfl
      · refine Finset.prod_bij (fun p hp => (p.1, ⟨p.2.1 - k₀, by
            have := (Finset.mem_filter.mp hp).2; have := p.2.isLt; omega⟩))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ h
          rcases p₁ with ⟨x₁, i₁⟩; rcases p₂ with ⟨x₂, i₂⟩
          dsimp only at h
          have h1 : ¬ (i₁ : ℕ) < k₀ := (Finset.mem_filter.mp hp₁).2
          have h2 : ¬ (i₂ : ℕ) < k₀ := (Finset.mem_filter.mp hp₂).2
          simp only [Prod.mk.injEq, Fin.mk.injEq] at h
          rcases h with ⟨hx, hi⟩
          exact Prod.ext hx (Fin.ext (show (i₁ : ℕ) = (i₂ : ℕ) by omega))
        · intro p _
          refine ⟨(p.1, Fin.natAdd k₀ p.2), ?_, ?_⟩
          · simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_natAdd]; omega
          · rcases p with ⟨px, pi⟩
            exact Prod.ext rfl (Fin.ext (by simp))
        · intro p hp
          have h1 := (Finset.mem_filter.mp hp).2
          have h2 : p.2 = Fin.natAdd k₀ ⟨p.2.1 - k₀, by have := p.2.isLt; omega⟩ :=
            Fin.ext (by simp only [Fin.val_natAdd]; omega)
          change (if ω (p.1, p.2) = true then (-1 : ℂ) else 1) =
            if ω (p.1, Fin.natAdd k₀ ⟨p.2.1 - k₀, _⟩) = true then (-1 : ℂ) else 1
          rw [← h2]
    have hv_even : ∀ ω : FockBasis Λ (k₀ + k₀),
        (∏ p : FermPairIdx Λ (k₀ + k₀), if ω p then (-1 : ℂ) else 1) * v ω = v ω := by
      intro ω
      by_cases hS0 : S (splitFockSys ω) (splitFockAnc ω) = 0
      · simp [v, hS0]
      · have hcomm := congrFun (congrFun hS_even (splitFockSys ω)) (splitFockAnc ω)
        simp only [Matrix.mul_apply, parityOp] at hcomm
        rw [Finset.sum_eq_single (splitFockSys ω), Finset.sum_eq_single (splitFockAnc ω)] at hcomm
        · simp only [↓reduceIte] at hcomm
          have hp_eq : (∏ p : FermPairIdx Λ k₀, if splitFockSys ω p then (-1 : ℂ) else 1) =
              (∏ p : FermPairIdx Λ k₀, if splitFockAnc ω p then (-1 : ℂ) else 1) :=
            mul_right_cancel₀ hS0 (by simpa [mul_comm] using hcomm)
          rw [hpar_split ω, hp_eq, ← Finset.prod_mul_distrib]
          have hone : (∏ p : FermPairIdx Λ k₀,
              (if splitFockAnc ω p then (-1 : ℂ) else 1) *
              (if splitFockAnc ω p then (-1 : ℂ) else 1)) = 1 := by
            apply Finset.prod_eq_one; intro p _; split_ifs <;> norm_num
          rw [hone, one_mul]
        · intro τ _ hτ; simp [hτ]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro σ _ hσ; simp [Ne.symm hσ]
        · intro h; exact absurd (Finset.mem_univ _) h
    unfold IsParityEven
    ext ω₁ ω₂
    simp only [Matrix.mul_apply, parityOp]
    rw [Finset.sum_eq_single ω₁, Finset.sum_eq_single ω₂]
    · simp only [↓reduceIte, ψ]
      have h1 := hv_even ω₁
      have h2 := congrArg star (hv_even ω₂)
      have hpar_star : star (∏ p : FermPairIdx Λ (k₀ + k₀), if ω₂ p then (-1 : ℂ) else 1) =
          ∏ p : FermPairIdx Λ (k₀ + k₀), if ω₂ p then (-1 : ℂ) else 1 := by
        rw [star_prod]; apply Finset.prod_congr rfl; intro p _; split_ifs <;> simp
      rw [star_mul, hpar_star] at h2
      calc (∏ p, if ω₁ p then (-1 : ℂ) else 1) * (v ω₁ * star (v ω₂))
          = ((∏ p, if ω₁ p then (-1 : ℂ) else 1) * v ω₁) * star (v ω₂) := by ring
        _ = v ω₁ * star (v ω₂) := by rw [h1]
        _ = v ω₁ * (star (v ω₂) * ∏ p, if ω₂ p then (-1 : ℂ) else 1) := by rw [h2]
        _ = v ω₁ * star (v ω₂) * ∏ p, if ω₂ p then (-1 : ℂ) else 1 := by ring
    · intro ρ _ hρ; simp [hρ]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro ρ _ hρ; simp [Ne.symm hρ]
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext ω₁ ω₂
    change ∑ ω, ψ ω₁ ω * ψ ω ω₂ = ψ ω₁ ω₂
    simp only [ψ]
    calc ∑ ω, v ω₁ * star (v ω) * (v ω * star (v ω₂))
        = v ω₁ * (∑ ω, star (v ω) * v ω) * star (v ω₂) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro ω _; ring
      _ = v ω₁ * star (v ω₂) := by rw [hv_norm_sq, mul_one]
  · unfold fermPartialTraceAnc
    rw [clOp_monomial_expansion ρ]
    congr 1
    apply Finset.sum_congr rfl; intro I _
    congr 1
    have hD_herm : (jwAncDecoupleMat Λ k₀ k₀).IsHermitian := by
      ext ω₁ ω₂
      simp only [jwAncDecoupleMat, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : ω₁ = ω₂
      · subst h; simp [jwAncDecoupleSign_conj]
      · have h' : ω₂ ≠ ω₁ := Ne.symm h; simp [h, h']
    have hD_sq : jwAncDecoupleMat Λ k₀ k₀ * jwAncDecoupleMat Λ k₀ k₀ = 1 := by
      ext ω₁ ω₂
      simp only [jwAncDecoupleMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
        Matrix.one_apply, jwAncDecoupleSign_sq]
    let Mconj : ClOp Λ (k₀ + k₀) :=
      jwAncDecoupleMat Λ k₀ k₀ * majoranaMonomial (liftAncModes (anc := k₀) I) *
        jwAncDecoupleMat Λ k₀ k₀
    let ψconj : ClOp Λ (k₀ + k₀) :=
      jwAncDecoupleMat Λ k₀ k₀ * ψ * jwAncDecoupleMat Λ k₀ k₀
    have htr_conj :
        ((majoranaMonomial (liftAncModes (anc := k₀) I))ᴴ * ψ).trace =
        (Mconjᴴ * ψconj).trace := by
      simp only [Mconj, ψconj, Matrix.conjTranspose_mul, hD_herm.eq]
      calc ((majoranaMonomial (liftAncModes (anc := k₀) I))ᴴ * ψ).trace
          = ((majoranaMonomial (liftAncModes (anc := k₀) I))ᴴ * ψ *
              (jwAncDecoupleMat Λ k₀ k₀ * jwAncDecoupleMat Λ k₀ k₀)).trace := by
            rw [hD_sq, Matrix.mul_one]
        _ = (jwAncDecoupleMat Λ k₀ k₀ *
              ((majoranaMonomial (liftAncModes (anc := k₀) I))ᴴ * ψ *
                jwAncDecoupleMat Λ k₀ k₀)).trace := by
            rw [← Matrix.mul_assoc ((majoranaMonomial (liftAncModes (anc := k₀) I))ᴴ * ψ),
              Matrix.trace_mul_comm]
        _ = _ := by
            congr 1
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (jwAncDecoupleMat Λ k₀ k₀) (jwAncDecoupleMat Λ k₀ k₀),
              hD_sq, Matrix.one_mul]
    rw [htr_conj]
    have hDψD : ∀ ω₁ ω₂,
        ψconj ω₁ ω₂ =
        S (splitFockSys ω₁) (splitFockAnc ω₁) * star (S (splitFockSys ω₂) (splitFockAnc ω₂)) := by
      intro ω₁ ω₂
      simp only [ψconj, jwAncDecoupleMat]
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [ψ, v, star_mul, jwAncDecoupleSign_conj]
      calc jwAncDecoupleSign ω₁ *
            (jwAncDecoupleSign ω₁ * S (splitFockSys ω₁) (splitFockAnc ω₁) *
              (star (S (splitFockSys ω₂) (splitFockAnc ω₂)) * jwAncDecoupleSign ω₂)) *
            jwAncDecoupleSign ω₂
          = (jwAncDecoupleSign ω₁ * jwAncDecoupleSign ω₁) *
            (jwAncDecoupleSign ω₂ * jwAncDecoupleSign ω₂) *
            (S (splitFockSys ω₁) (splitFockAnc ω₁) * star (S (splitFockSys ω₂) (splitFockAnc ω₂))) := by
            ring
        _ = S (splitFockSys ω₁) (splitFockAnc ω₁) * star (S (splitFockSys ω₂) (splitFockAnc ω₂)) := by
            rw [jwAncDecoupleSign_sq, jwAncDecoupleSign_sq, one_mul, one_mul]
    have hMconj : ∀ ω₁ ω₂, Mconj ω₁ ω₂ =
        if splitFockAnc ω₁ = splitFockAnc ω₂ then
          majoranaMonomial I (splitFockSys ω₁) (splitFockSys ω₂)
        else 0 := fun ω₁ ω₂ => jwAncDecoupleMat_conj_monomial I ω₁ ω₂
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      hMconj, hDψD]
    rw [← (fockAncEquiv Λ k₀ k₀).symm.sum_comp, Fintype.sum_prod_type]
    have hinner_sum : ∀ σ₁ τ₁,
        ∑ ω₂ : FockBasis Λ (k₀ + k₀),
          star (if splitFockAnc ω₂ = splitFockAnc ((fockAncEquiv Λ k₀ k₀).symm (σ₁, τ₁)) then
            majoranaMonomial I (splitFockSys ω₂) (splitFockSys ((fockAncEquiv Λ k₀ k₀).symm (σ₁, τ₁)))
          else 0) *
          (S (splitFockSys ω₂) (splitFockAnc ω₂) *
            star (S (splitFockSys ((fockAncEquiv Λ k₀ k₀).symm (σ₁, τ₁)))
              (splitFockAnc ((fockAncEquiv Λ k₀ k₀).symm (σ₁, τ₁))))) =
        ∑ σ₂ : FockBasis Λ k₀,
          (majoranaMonomial I)ᴴ σ₁ σ₂ * (S σ₂ τ₁ * star (S σ₁ τ₁)) := by
      intro σ₁ τ₁
      simp only [splitFockSys_fockAncEquiv_symm, splitFockAnc_fockAncEquiv_symm]
      rw [← (fockAncEquiv Λ k₀ k₀).symm.sum_comp, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro σ₂ _
      rw [Finset.sum_eq_single τ₁]
      · simp [Matrix.conjTranspose_apply]
      · intro τ₂ _ hτ₂
        simp [hτ₂]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner_sum]
    apply Finset.sum_congr rfl; intro σ₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro σ₂ _
    rw [← Finset.mul_sum]
    congr 1
    rw [← hS_sq, Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro τ₁ _
    have hS_sym : star (S σ₁ τ₁) = S τ₁ σ₁ := congrFun (congrFun hS_herm.eq τ₁) σ₁
    rw [hS_sym]

/-! ## 5. Trace norm properties (nonnegativity, homogeneity, subadditivity) -/

lemma traceNorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    0 ≤ traceNorm A := by
  unfold traceNorm
  have hpsd := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
  have hre : (CFC.sqrt (Aᴴ * A)).trace.re = ∑ i : ι, (CFC.sqrt (Aᴴ * A) i i).re := by
    simp [Matrix.trace, Complex.re_sum]
  rw [hre]
  refine Finset.sum_nonneg fun i _ => ?_
  have h := hpsd.re_dotProduct_nonneg (Pi.single i 1)
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

lemma traceNorm_smul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι ι ℂ) :
    traceNorm ((c : ℂ) • A) = c * traceNorm A := by
  unfold traceNorm
  have h1 : (((c : ℂ) • A)ᴴ * ((c : ℂ) • A)) = (((c ^ 2 : ℝ) : ℂ)) • (Aᴴ * A) := by
    simp only [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; push_cast; ring
  have hS : CFC.sqrt (((c ^ 2 : ℝ) : ℂ) • (Aᴴ * A)) = (c : ℂ) • CFC.sqrt (Aᴴ * A) := by
    have hpsdA := Matrix.posSemidef_conjTranspose_mul_self A
    have hT_psd : ((c : ℂ) • CFC.sqrt (Aᴴ * A)).PosSemidef :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))).smul
        (Complex.nonneg_iff.mpr ⟨by simp [hc], rfl⟩)
    have hT_sq : ((c : ℂ) • CFC.sqrt (Aᴴ * A)) * ((c : ℂ) • CFC.sqrt (Aᴴ * A)) =
        ((c ^ 2 : ℝ) : ℂ) • (Aᴴ * A) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        CFC.sqrt_mul_sqrt_self (Aᴴ * A) (Matrix.nonneg_iff_posSemidef.mpr hpsdA)]
      congr 1; push_cast; ring
    have h := (CFC.sqrt_eq_iff (((c ^ 2 : ℝ) : ℂ) • (Aᴴ * A)) ((c : ℂ) • CFC.sqrt (Aᴴ * A))
      (Matrix.nonneg_iff_posSemidef.mpr (hpsdA.smul (Complex.nonneg_iff.mpr
        ⟨by rw [Complex.ofReal_re]; exact sq_nonneg c,
         by rw [Complex.ofReal_im]⟩)))
      (Matrix.nonneg_iff_posSemidef.mpr hT_psd)).mpr hT_sq
    exact h
  rw [h1, hS, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

lemma re_trace_unitary_mul_le_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U A : Matrix ι ι ℂ) (hU : IsUnitaryMat U) :
    (U * A).trace.re ≤ traceNorm A := by
  let P := CFC.sqrt (Aᴴ * A)
  have hP_psd : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
  have hP_herm : P.IsHermitian := hP_psd.isHermitian
  have hP_sq : P * P = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self (Aᴴ * A) (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self A))
  let W : Matrix ι ι ℂ := hP_herm.eigenvectorUnitary.val
  have hW_mem := hP_herm.eigenvectorUnitary.prop
  have hW : IsUnitaryMat W := Matrix.mem_unitaryGroup_iff'.mp hW_mem
  have hW' : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW_mem
  have hspec : P = W * Matrix.diagonal (RCLike.ofReal ∘ hP_herm.eigenvalues) * Wᴴ := by
    have h := hP_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have heig_nonneg : ∀ i, 0 ≤ hP_herm.eigenvalues i := hP_psd.eigenvalues_nonneg
  have htrP : traceNorm A = ∑ i : ι, hP_herm.eigenvalues i := by
    unfold traceNorm
    change P.trace.re = _
    conv_lhs => rw [hspec]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  have htrUA : (U * A).trace =
      ∑ i : ι, star (W *ᵥ Pi.single i 1) ⬝ᵥ ((U * A) *ᵥ (W *ᵥ Pi.single i 1)) := by
    have h1 : (U * A).trace = (Wᴴ * (U * A) * W).trace := by
      rw [Matrix.trace_mul_comm (Wᴴ * (U * A)) W, ← Matrix.mul_assoc W Wᴴ, hW', Matrix.one_mul]
    rw [h1, Matrix.trace]
    apply Finset.sum_congr rfl; intro i _
    change (Wᴴ * (U * A) * W) i i = _
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    simp only [dotProduct, Matrix.vecMul, Pi.single_apply, Pi.star_apply, star_ite, star_one,
      star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mul_assoc]
  rw [htrP, htrUA, Complex.re_sum]
  apply Finset.sum_le_sum; intro i _
  let vi : ι → ℂ := W *ᵥ Pi.single i 1
  have hvi_dot : star vi ⬝ᵥ vi = 1 := by
    simp only [vi]
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hW,
      Matrix.vecMul_one, dotProduct]
    simp [Pi.single_apply]
  have hvi_norm : ∑ k, ‖vi k‖ ^ 2 = 1 := by
    rw [← re_star_dotProduct_self, hvi_dot]; simp
  have hUAvi_norm : ∑ k, ‖((U * A) *ᵥ vi) k‖ ^ 2 = (hP_herm.eigenvalues i) ^ 2 := by
    have hdot : star ((U * A) *ᵥ vi) ⬝ᵥ ((U * A) *ᵥ vi) =
        star (P *ᵥ vi) ⬝ᵥ (P *ᵥ vi) := by
      have hL : star ((U * A) *ᵥ vi) ⬝ᵥ ((U * A) *ᵥ vi) =
          star vi ⬝ᵥ (((U * A)ᴴ * (U * A)) *ᵥ vi) := by
        rw [Matrix.star_mulVec (U * A) vi, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          ← Matrix.dotProduct_mulVec]
      have hR : star (P *ᵥ vi) ⬝ᵥ (P *ᵥ vi) = star vi ⬝ᵥ ((Pᴴ * P) *ᵥ vi) := by
        rw [Matrix.star_mulVec P vi, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          ← Matrix.dotProduct_mulVec]
      rw [hL, hR, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU,
        Matrix.one_mul, ← hP_sq, hP_herm.eq]
    have hPvi : P *ᵥ vi = (hP_herm.eigenvalues i : ℂ) • vi := by
      have hPW : P * W = W * Matrix.diagonal (RCLike.ofReal ∘ hP_herm.eigenvalues) := by
        calc P * W = (W * Matrix.diagonal (RCLike.ofReal ∘ hP_herm.eigenvalues) * Wᴴ) * W :=
              congrArg (· * W) hspec
          _ = W * Matrix.diagonal (RCLike.ofReal ∘ hP_herm.eigenvalues) * (Wᴴ * W) :=
              Matrix.mul_assoc _ _ _
          _ = W * Matrix.diagonal (RCLike.ofReal ∘ hP_herm.eigenvalues) := by
              rw [hW, Matrix.mul_one]
      simp only [vi]
      rw [Matrix.mulVec_mulVec, hPW, ← Matrix.mulVec_mulVec]
      have hsing : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hP_herm.eigenvalues) *ᵥ Pi.single i (1 : ℂ) =
          (hP_herm.eigenvalues i : ℂ) • Pi.single i (1 : ℂ) := by
        funext j; rw [Matrix.mulVec_diagonal]
        simp only [Function.comp_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs with h <;> simp [h]
      rw [hsing, Matrix.mulVec_smul]
    rw [← re_star_dotProduct_self, hdot, hPvi]
    have h2 : star ((hP_herm.eigenvalues i : ℂ) • vi) ⬝ᵥ ((hP_herm.eigenvalues i : ℂ) • vi) =
        (((hP_herm.eigenvalues i) ^ 2 : ℝ) : ℂ) * (star vi ⬝ᵥ vi) := by
      simp only [star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, RCLike.star_def,
        Complex.conj_ofReal]
      push_cast; ring
    rw [h2, hvi_dot, mul_one, Complex.ofReal_re]
  let x : EuclideanSpace ℂ ι := (WithLp.equiv 2 (ι → ℂ)).symm vi
  let y : EuclideanSpace ℂ ι := (WithLp.equiv 2 (ι → ℂ)).symm ((U * A) *ᵥ vi)
  have hinner : @inner ℂ _ _ x y = star vi ⬝ᵥ ((U * A) *ᵥ vi) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  have hcs := norm_inner_le_norm (𝕜 := ℂ) x y
  rw [hinner] at hcs
  have hx1 : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; exact hvi_norm
    nlinarith [norm_nonneg x]
  have hy1 : ‖y‖ = hP_herm.eigenvalues i := by
    have hsq : ‖y‖ ^ 2 = (hP_herm.eigenvalues i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; exact hUAvi_norm
    nlinarith [norm_nonneg y, heig_nonneg i]
  rw [hx1, hy1, one_mul] at hcs
  exact le_trans (Complex.re_le_norm _) hcs

lemma exists_unitary_trace_eq_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    ∃ U : Matrix ι ι ℂ, IsUnitaryMat U ∧ (U * A).trace.re = traceNorm A := by
  let P := CFC.sqrt (Aᴴ * A)
  have hP_psd : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
  have hP_herm : P.IsHermitian := hP_psd.isHermitian
  have hP_sq : P * P = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self (Aᴴ * A) (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self A))
  let W : Matrix ι ι ℂ := hP_herm.eigenvectorUnitary.val
  have hW_mem := hP_herm.eigenvectorUnitary.prop
  have hW : IsUnitaryMat W := Matrix.mem_unitaryGroup_iff'.mp hW_mem
  have hW' : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW_mem
  have hspec : P = W * Matrix.diagonal (RCLike.ofReal ∘ hP_herm.eigenvalues) * Wᴴ := by
    have h := hP_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have heig_nonneg : ∀ i, 0 ≤ hP_herm.eigenvalues i := hP_psd.eigenvalues_nonneg
  let E := EuclideanSpace ℂ ι
  let posIdx := {i : ι // 0 < hP_herm.eigenvalues i}
  let v : ι → E := fun i => (WithLp.equiv 2 (ι → ℂ)).symm (W *ᵥ Pi.single i 1)
  let uPos : posIdx → E := fun i =>
    ((hP_herm.eigenvalues i.1)⁻¹ : ℂ) • ((Matrix.toEuclideanLin A) (v i.1))
  have hP_action : ∀ k : ι,
      P *ᵥ (W *ᵥ Pi.single k 1) = (hP_herm.eigenvalues k : ℂ) • (W *ᵥ Pi.single k 1) := by
    intro k
    have hPW : P * W = W * Matrix.diagonal (RCLike.ofReal ∘ hP_herm.eigenvalues) := by
      calc P * W = (W * Matrix.diagonal (RCLike.ofReal ∘ hP_herm.eigenvalues) * Wᴴ) * W :=
            congrArg (· * W) hspec
        _ = W * Matrix.diagonal (RCLike.ofReal ∘ hP_herm.eigenvalues) * (Wᴴ * W) :=
            Matrix.mul_assoc _ _ _
        _ = W * Matrix.diagonal (RCLike.ofReal ∘ hP_herm.eigenvalues) := by
            rw [hW, Matrix.mul_one]
    rw [Matrix.mulVec_mulVec, hPW, ← Matrix.mulVec_mulVec]
    have hdiag : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hP_herm.eigenvalues) *ᵥ Pi.single k (1 : ℂ) =
        (hP_herm.eigenvalues k : ℂ) • Pi.single k (1 : ℂ) := by
      funext l; rw [Matrix.mulVec_diagonal]
      simp only [Function.comp_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs with h <;> simp [h]
    rw [hdiag, Matrix.mulVec_smul]
  have huPos_orth : Orthonormal ℂ uPos := by
    rw [orthonormal_iff_ite]
    intro i j
    have hinner : @inner ℂ _ _ ((Matrix.toEuclideanLin A) (v i.1)) ((Matrix.toEuclideanLin A) (v j.1)) =
        if i.1 = j.1 then ((hP_herm.eigenvalues i.1) ^ 2 : ℂ) else 0 := by
      have h1 : @inner ℂ _ _ ((Matrix.toEuclideanLin A) (v i.1)) ((Matrix.toEuclideanLin A) (v j.1)) =
          star (W *ᵥ Pi.single i.1 1) ⬝ᵥ ((Aᴴ * A) *ᵥ (W *ᵥ Pi.single j.1 1)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        change star (A *ᵥ (W *ᵥ Pi.single i.1 1)) ⬝ᵥ (A *ᵥ (W *ᵥ Pi.single j.1 1)) = _
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          ← Matrix.dotProduct_mulVec]
      rw [h1, ← hP_sq, ← Matrix.mulVec_mulVec, hP_action j.1, Matrix.mulVec_smul, hP_action j.1,
        smul_smul, dotProduct_smul, smul_eq_mul]
      have hW_orth : star (W *ᵥ Pi.single i.1 1) ⬝ᵥ (W *ᵥ Pi.single j.1 1) =
          if i.1 = j.1 then 1 else 0 := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hW,
          Matrix.vecMul_one, dotProduct]
        simp only [Pi.star_apply, Pi.single_apply, star_ite, star_one, star_zero, ite_mul,
          one_mul, zero_mul]
        by_cases h : i.1 = j.1 <;> simp [h]
      rw [hW_orth]
      by_cases h : i.1 = j.1
      · simp [h, sq]
      · simp [h]
    simp only [uPos, inner_smul_left, inner_smul_right, hinner]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hne : (hP_herm.eigenvalues i.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt i.2)
      simp only [map_inv₀, Complex.conj_ofReal]
      field_simp
    · have hval : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp [hij, hval]
  let V_pos : Submodule ℂ E := Submodule.span ℂ (Set.range uPos)
  have hfin_V : Module.finrank ℂ V_pos = Fintype.card posIdx := by
    rw [finrank_span_eq_card huPos_orth.linearIndependent]
  have hfin_tot : Module.finrank ℂ E = Fintype.card ι := finrank_euclideanSpace
  let negIdx := {i : ι // ¬ (0 < hP_herm.eigenvalues i)}
  have hcard_split : Fintype.card posIdx + Fintype.card negIdx = Fintype.card ι := by
    have h1 := Fintype.card_subtype_compl (fun i : ι => 0 < hP_herm.eigenvalues i)
    have h2 := Fintype.card_subtype_le (fun i : ι => 0 < hP_herm.eigenvalues i)
    change Fintype.card {i : ι // 0 < hP_herm.eigenvalues i} +
      Fintype.card {i : ι // ¬ (0 < hP_herm.eigenvalues i)} = Fintype.card ι
    omega
  have hfin_orth : Module.finrank ℂ V_posᗮ = Fintype.card negIdx := by
    have hadd := Submodule.finrank_add_finrank_orthogonal V_pos
    omega
  let bOrth : OrthonormalBasis negIdx ℂ V_posᗮ :=
    (stdOrthonormalBasis ℂ V_posᗮ).reindex (Fintype.equivOfCardEq (by rw [Fintype.card_fin]; exact hfin_orth))
  let u : ι → E := fun i =>
    if h : 0 < hP_herm.eigenvalues i then uPos ⟨i, h⟩
    else (bOrth ⟨i, h⟩ : E)
  have hu_orth : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : 0 < hP_herm.eigenvalues i <;> by_cases hj : 0 < hP_herm.eigenvalues j
    · simp only [u, hi, hj, ↓reduceDIte]
      have h := orthonormal_iff_ite.mp huPos_orth ⟨i, hi⟩ ⟨j, hj⟩
      by_cases hij : i = j
      · subst hij; simpa using h
      · have hne : (⟨i, hi⟩ : posIdx) ≠ ⟨j, hj⟩ := fun heq => hij (congrArg Subtype.val heq)
        simpa [hij, hne] using h
    · simp only [u, hi, hj, ↓reduceDIte]
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      simp only [hne, ↓reduceIte]
      have hmem1 : uPos ⟨i, hi⟩ ∈ V_pos := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      have hmem2 : (bOrth ⟨j, hj⟩ : E) ∈ V_posᗮ := (bOrth ⟨j, hj⟩).2
      exact Submodule.inner_right_of_mem_orthogonal hmem1 hmem2
    · simp only [u, hi, hj, ↓reduceDIte]
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      simp only [hne, ↓reduceIte]
      have hmem1 : (bOrth ⟨i, hi⟩ : E) ∈ V_posᗮ := (bOrth ⟨i, hi⟩).2
      have hmem2 : uPos ⟨j, hj⟩ ∈ V_pos := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      exact Submodule.inner_left_of_mem_orthogonal hmem2 hmem1
    · simp only [u, hi, hj, ↓reduceDIte]
      change @inner ℂ _ _ (bOrth ⟨i, hi⟩) (bOrth ⟨j, hj⟩) = _
      rw [orthonormal_iff_ite.mp bOrth.orthonormal]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i, hi⟩ : negIdx) ≠ ⟨j, hj⟩ := fun heq => hij (congrArg Subtype.val heq)
        simp [hij, hne]
  let U_col : Matrix ι ι ℂ := fun k j => (u j).ofLp k
  have hUcol : IsUnitaryMat U_col := by
    unfold IsUnitaryMat
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := orthonormal_iff_ite.mp hu_orth i j
    have h2 : @inner ℂ _ _ (u i) (u j) = ∑ k : ι, U_colᴴ i k * U_col k j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    rw [← h2, h1]
  let U : Matrix ι ι ℂ := W * U_colᴴ
  have hU : IsUnitaryMat U := by
    unfold IsUnitaryMat
    simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul, unitary_mul_conjTranspose hUcol]
  refine ⟨U, hU, ?_⟩
  have htrP : traceNorm A = ∑ i : ι, hP_herm.eigenvalues i := by
    unfold traceNorm
    change P.trace.re = _
    conv_lhs => rw [hspec]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  have htrUA : (U * A).trace = ∑ i : ι, @inner ℂ _ _ (u i) ((Matrix.toEuclideanLin A) (v i)) := by
    have h1 : (U * A).trace = (U_colᴴ * A * W).trace := by
      simp only [U, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace]
    apply Finset.sum_congr rfl; intro i _
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change (U_colᴴ * A * W) i i = star (u i).ofLp ⬝ᵥ (A *ᵥ (W *ᵥ Pi.single i 1))
    simp only [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Pi.star_apply]
    simp only [U_col, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    ring
  rw [htrP, htrUA, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  by_cases hi : 0 < hP_herm.eigenvalues i
  · have hAv : (Matrix.toEuclideanLin A) (v i) = (hP_herm.eigenvalues i : ℂ) • u i := by
      simp only [u, hi, ↓reduceDIte, uPos, smul_smul]
      have hne : (hP_herm.eigenvalues i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hi)
      rw [mul_inv_cancel₀ hne, one_smul]
    rw [hAv, inner_smul_right, orthonormal_iff_ite.mp hu_orth i i]
    simp
  · have hzero : hP_herm.eigenvalues i = 0 := le_antisymm (not_lt.mp hi) (heig_nonneg i)
    have hAv0 : (Matrix.toEuclideanLin A) (v i) = 0 := by
      have hsq : ‖(Matrix.toEuclideanLin A) (v i)‖ ^ 2 = 0 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hdot : star (A *ᵥ (W *ᵥ Pi.single i 1)) ⬝ᵥ (A *ᵥ (W *ᵥ Pi.single i 1)) = 0 := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            ← Matrix.dotProduct_mulVec, ← hP_sq, ← Matrix.mulVec_mulVec, hP_action i,
            hzero, Complex.ofReal_zero, zero_smul, Matrix.mulVec_zero, dotProduct_zero]
        have hre := congrArg Complex.re hdot
        rw [re_star_dotProduct_self] at hre
        exact hre
      have hnorm0 : ‖(Matrix.toEuclideanLin A) (v i)‖ = 0 := sq_eq_zero_iff.mp hsq
      exact norm_eq_zero.mp hnorm0
    rw [hAv0, inner_zero_right, hzero]; simp

lemma traceNorm_add_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  obtain ⟨U, hU, htr⟩ := exists_unitary_trace_eq_traceNorm (A + B)
  rw [← htr, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  exact add_le_add (re_trace_unitary_mul_le_traceNorm U A hU)
    (re_trace_unitary_mul_le_traceNorm U B hU)

lemma traceNorm_sum_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → Matrix ι ι ℂ) :
    traceNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, traceNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : traceNorm (0 : Matrix ι ι ℂ) = 0 := by
      unfold traceNorm
      have hsq : CFC.sqrt ((0 : Matrix ι ι ℂ)ᴴ * 0) = 0 := by
        simp
      rw [hsq]; simp
    rw [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (traceNorm_add_le _ _) (add_le_add (le_refl _) ih)

end PerturbedThermalTriviality
