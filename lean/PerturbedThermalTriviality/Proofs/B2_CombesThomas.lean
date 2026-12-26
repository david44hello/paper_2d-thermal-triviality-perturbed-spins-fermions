-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.MatrixBasics
public import PerturbedThermalTriviality.Proofs.CornerGeometry

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Section 6.3 (Lemma 6.3): Combes--Thomas decay and free-fermion Spin-lift Loewner bound

Self-contained finite-dimensional matrix analysis for Lemma 6.3:
1. Schur's test (`opNorm M ≤ √(maxRowSum * maxColSum)`).
2. Combes--Thomas tilted resolvent decay on finite subsets of `ℤ²`:
   for any Hermitian matrix `G` with `‖G‖ ≤ a < 1` and exponentially decaying entries
   `|G_{uv}| ≤ C₀ e^{-α₀ |u - v|}`, on the contour `|z| = (1 + a)/2`,
   `|((z I - G)⁻¹)_{v, u₀}| ≤ (4 / (1 - a)) e^{-α |v - u₀|}`.
3. Duhamel identity for matrix exponentials and `ℓ₁`-to-`ℓ₁` / entry-sum bounds on
   `e^{X₀/2} e^{-X(t)/2} - I` and its principal matrix logarithm `Y(t)`.
4. Free-fermion Loewner bound `e^{-2 δ₀'} ρ₀ ≤ₗ ρ_K^{(0)} ≤ₗ e^{2 δ₀'} ρ₀`.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-! ### Helper lemmas for `opNorm` and matrix entries -/

private lemma opNorm_eq_clm_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    opNorm M = ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ := by
  change ‖M‖ = ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖
  rw [Matrix.l2_opNorm_def]
  rfl

private lemma norm_entry_le_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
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
    rw [opNorm_eq_clm_norm]
    simpa [he_norm] using ContinuousLinearMap.le_opNorm L e
  nlinarith [norm_nonneg (M i j), norm_nonneg (L e), opNorm_nonneg M]

private lemma norm_one_matrix_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [show ‖(1 : Matrix ι ι ℂ)‖ = opNorm (1 : Matrix ι ι ℂ) from rfl, opNorm_eq_clm_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have hx : ((Matrix.toEuclideanLin (1 : Matrix ι ι ℂ)).toContinuousLinearMap) x = x := by
    ext i
    change ((1 : Matrix ι ι ℂ) *ᵥ (WithLp.equiv 2 (ι → ℂ) x)) i = x i
    simp
  rw [hx, one_mul]

private lemma norm_pow_matrix_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ∀ k : ℕ, ‖A ^ k‖ ≤ ‖A‖ ^ k
  | 0 => by simpa using norm_one_matrix_le (ι := ι)
  | k + 1 => by
    rw [pow_succ, pow_succ]
    calc ‖A ^ k * A‖ ≤ ‖A ^ k‖ * ‖A‖ := norm_mul_le _ _
      _ ≤ ‖A‖ ^ k * ‖A‖ := mul_le_mul_of_nonneg_right (norm_pow_matrix_le A k) (norm_nonneg A)

private lemma continuous_matrix_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Continuous (fun A : Matrix ι ι ℂ => A i j) := by
  rw [Metric.continuous_iff]
  intro A ε hε
  refine ⟨ε, hε, fun B hB => ?_⟩
  rw [dist_eq_norm] at hB ⊢
  have h : B i j - A i j = (B - A) i j := rfl
  rw [h]
  exact lt_of_le_of_lt (norm_entry_le_opNorm (B - A) i j) hB

private lemma tsum_matrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℕ → Matrix ι ι ℂ} (hf : Summable f) (i j : ι) :
    (∑' k : ℕ, f k) i j = ∑' k : ℕ, f k i j := by
  let φ : Matrix ι ι ℂ →+ ℂ :=
    { toFun := fun A => A i j
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact (hf.hasSum.map φ (continuous_matrix_entry i j)).tsum_eq.symm

private lemma matExp_eq_tsum_complex {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℂ) :
    matExp A = ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • A ^ k := by
  unfold matExp
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]

private lemma matExp_series_summable {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℂ) :
    Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) := by
  have h := NormedSpace.expSeries_summable (𝕂 := ℂ) A
  simpa [NormedSpace.expSeries_apply_eq] using h

private lemma matExp_add_of_commute {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A B : Matrix κ κ ℂ} (h : Commute A B) :
    matExp (A + B) = matExp A * matExp B := by
  have hA := matExp_series_summable A
  have hB := matExp_series_summable B
  rw [matExp_eq_tsum_complex, matExp_eq_tsum_complex, matExp_eq_tsum_complex]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hA.norm hB.norm]
  refine tsum_congr fun n => ?_
  rw [h.add_pow, Finset.smul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((i.factorial : ℂ)⁻¹ • A ^ i) * ((j.factorial : ℂ)⁻¹ • B ^ j))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : ((n.choose k : ℕ) : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hcoeff : (n.factorial : ℂ)⁻¹ * ((n.choose k : ℕ) : ℂ) =
      (k.factorial : ℂ)⁻¹ * ((n - k).factorial : ℂ)⁻¹ := by
    have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnkf : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    field_simp [hnf, hkf, hnkf]
    linear_combination hchoose
  rw [smul_mul_smul_comm, ← hcoeff, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

private lemma commute_matExp_right {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A B : Matrix κ κ ℂ} (h : Commute A B) :
    Commute A (matExp B) := by
  have hsum := matExp_series_summable B
  unfold Commute SemiconjBy
  rw [matExp_eq_tsum_complex B,
    ← (hsum.hasSum.mul_left A).tsum_eq, ← (hsum.hasSum.mul_right A).tsum_eq]
  refine tsum_congr fun k => ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  exact (h.pow_right k).eq

/-! ### 1. Schur's test -/

/-- Schur's test for finite complex matrices: if every row sum of `‖M i j‖` is `≤ R`
and every column sum of `‖M i j‖` is `≤ C`, then `opNorm M ≤ √(R * C)`. -/
theorem schur_test_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hRow : ∀ i : ι, ∑ j : ι, ‖M i j‖ ≤ R)
    (hCol : ∀ j : ι, ∑ i : ι, ‖M i j‖ ≤ C) :
    opNorm M ≤ Real.sqrt (R * C) := by
  rw [opNorm_eq_clm_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg (R * C)) fun x => ?_
  let v : ι → ℂ := WithLp.equiv 2 (ι → ℂ) x
  let L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    (Matrix.toEuclideanLin M).toContinuousLinearMap
  have hsq : ‖L x‖ ^ 2 ≤ (Real.sqrt (R * C) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hR hC)]
    have hLx : ‖L x‖ ^ 2 = ∑ i : ι, ‖∑ j : ι, M i j * v j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖(M *ᵥ v) i‖ ^ 2 = _
      simp [Matrix.mulVec, dotProduct]
    have hx2 : ‖x‖ ^ 2 = ∑ j : ι, ‖v j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    rw [hLx, hx2]
    have hrow_cs : ∀ i : ι, ‖∑ j : ι, M i j * v j‖ ^ 2 ≤ R * ∑ j : ι, ‖M i j‖ * ‖v j‖ ^ 2 := by
      intro i
      have h1 : ‖∑ j : ι, M i j * v j‖ ≤ ∑ j : ι, ‖M i j‖ * ‖v j‖ := by
        calc ‖∑ j : ι, M i j * v j‖
            ≤ ∑ j : ι, ‖M i j * v j‖ := norm_sum_le _ _
          _ = ∑ j : ι, ‖M i j‖ * ‖v j‖ := by simp
      have h2 : ∑ j : ι, ‖M i j‖ * ‖v j‖ =
          ∑ j : ι, Real.sqrt ‖M i j‖ * (Real.sqrt ‖M i j‖ * ‖v j‖) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
        (fun j => Real.sqrt ‖M i j‖) (fun j => Real.sqrt ‖M i j‖ * ‖v j‖)
      have hsq1 : ∑ j : ι, (Real.sqrt ‖M i j‖) ^ 2 = ∑ j : ι, ‖M i j‖ := by
        refine Finset.sum_congr rfl fun j _ => Real.sq_sqrt (norm_nonneg _)
      have hsq2 : ∑ j : ι, (Real.sqrt ‖M i j‖ * ‖v j‖) ^ 2 = ∑ j : ι, ‖M i j‖ * ‖v j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      rw [hsq1, hsq2] at hcs
      calc ‖∑ j : ι, M i j * v j‖ ^ 2
          ≤ (∑ j : ι, ‖M i j‖ * ‖v j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (∑ j : ι, Real.sqrt ‖M i j‖ * (Real.sqrt ‖M i j‖ * ‖v j‖)) ^ 2 := by rw [h2]
        _ ≤ (∑ j : ι, ‖M i j‖) * (∑ j : ι, ‖M i j‖ * ‖v j‖ ^ 2) := hcs
        _ ≤ R * (∑ j : ι, ‖M i j‖ * ‖v j‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (hRow i)
              (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
    calc ∑ i : ι, ‖∑ j : ι, M i j * v j‖ ^ 2
        ≤ ∑ i : ι, R * ∑ j : ι, ‖M i j‖ * ‖v j‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hrow_cs i
      _ = R * ∑ i : ι, ∑ j : ι, ‖M i j‖ * ‖v j‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = R * ∑ j : ι, (∑ i : ι, ‖M i j‖) * ‖v j‖ ^ 2 := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
      _ ≤ R * ∑ j : ι, C * ‖v j‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hR
          exact Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hCol j) (sq_nonneg _)
      _ = R * C * ∑ j : ι, ‖v j‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_assoc]
  nlinarith [norm_nonneg (L x), mul_nonneg (Real.sqrt_nonneg (R * C)) (norm_nonneg x)]

/-! ### 2. Principal submatrix spectral norm bound -/

/-- Principal submatrix spectral norm bound (`‖M.submatrix f f‖ ≤ ‖M‖`) for any injection `f`. -/
theorem opNorm_submatrix_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (M : Matrix ι ι ℂ) (f : κ ↪ ι) :
    opNorm (M.submatrix f f) ≤ opNorm M := by
  rw [opNorm_eq_clm_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (opNorm_nonneg M) fun x => ?_
  let v : κ → ℂ := WithLp.equiv 2 (κ → ℂ) x
  let w : ι → ℂ := Function.extend f v 0
  let y : EuclideanSpace ℂ ι := (WithLp.equiv 2 (ι → ℂ)).symm w
  let Lsub : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ :=
    (Matrix.toEuclideanLin (M.submatrix f f)).toContinuousLinearMap
  let L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    (Matrix.toEuclideanLin M).toContinuousLinearMap
  have hw_apply : ∀ k : κ, w (f k) = v k := fun k => f.injective.extend_apply v 0 k
  have hw_zero : ∀ i : ι, i ∉ Finset.univ.image f → w i = 0 := by
    intro i hi
    apply Function.extend_apply'
    intro ⟨k, hk⟩
    exact hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
  have hy_norm : ‖y‖ = ‖x‖ := by
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      change ∑ i : ι, ‖w i‖ ^ 2 = ∑ k : κ, ‖v k‖ ^ 2
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
      · rw [Finset.sum_image (fun a _ b _ h => f.injective h)]
        refine Finset.sum_congr rfl fun k _ => by rw [hw_apply]
      · intro i _ hi
        simp [hw_zero i hi]
    nlinarith [norm_nonneg y, norm_nonneg x]
  have hmul : ∀ k : κ, ((M.submatrix f f) *ᵥ v) k = (M *ᵥ w) (f k) := by
    intro k
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun a _ b _ h => f.injective h)]
      refine Finset.sum_congr rfl fun l _ => by rw [hw_apply]
    · intro i _ hi
      simp [hw_zero i hi]
  have hLsub_le : ‖Lsub x‖ ≤ ‖L y‖ := by
    have hsq : ‖Lsub x‖ ^ 2 ≤ ‖L y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      change ∑ k : κ, ‖((M.submatrix f f) *ᵥ v) k‖ ^ 2 ≤ ∑ i : ι, ‖(M *ᵥ w) i‖ ^ 2
      have heq : ∑ k : κ, ‖((M.submatrix f f) *ᵥ v) k‖ ^ 2 =
          ∑ i ∈ Finset.univ.image f, ‖(M *ᵥ w) i‖ ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h => f.injective h)]
        refine Finset.sum_congr rfl fun k _ => by rw [hmul]
      rw [heq]
      exact Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
    nlinarith [norm_nonneg (Lsub x), norm_nonneg (L y)]
  calc ‖Lsub x‖
      ≤ ‖L y‖ := hLsub_le
    _ ≤ ‖L‖ * ‖y‖ := ContinuousLinearMap.le_opNorm L y
    _ = opNorm M * ‖x‖ := by rw [← opNorm_eq_clm_norm, hy_norm]

/-! ### 3. Neumann series inverse and Combes--Thomas resolvent decay -/

private lemma neumann_series_inverse {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℂ) (hA : ‖A‖ < 1) :
    let S : Matrix κ κ ℂ := ∑' k : ℕ, A ^ k
    (1 - A) * S = 1 ∧ S * (1 - A) = 1 ∧ ‖S‖ ≤ (1 - ‖A‖)⁻¹ := by
  intro S
  have hgeom : Summable (fun k : ℕ => ‖A‖ ^ k) :=
    summable_geometric_of_lt_one (norm_nonneg A) hA
  have hsum : Summable (fun k : ℕ => A ^ k) :=
    Summable.of_norm_bounded (g := fun k => ‖A‖ ^ k) hgeom (norm_pow_matrix_le A)
  have hS_eq : S = 1 + ∑' k : ℕ, A ^ (k + 1) := by
    simpa [S, pow_zero] using hsum.tsum_eq_zero_add
  have hleft : A * S = ∑' k : ℕ, A ^ (k + 1) := by
    have h := (hsum.hasSum.mul_left A).tsum_eq
    simpa [S, pow_succ'] using h.symm
  have hright : S * A = ∑' k : ℕ, A ^ (k + 1) := by
    have h := (hsum.hasSum.mul_right A).tsum_eq
    simpa [S, pow_succ] using h.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_mul, one_mul, hleft, hS_eq]
    abel
  · rw [mul_sub, mul_one, hright, hS_eq]
    abel
  · calc ‖S‖ ≤ ∑' k : ℕ, ‖A ^ k‖ := norm_tsum_le_tsum_norm hsum.norm
      _ ≤ ∑' k : ℕ, ‖A‖ ^ k :=
        Summable.tsum_le_tsum (norm_pow_matrix_le A) hsum.norm hgeom
      _ = (1 - ‖A‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg A) hA

/-- Combes--Thomas tilted resolvent decay on any finite weighted index set `κ` with metric `d`:
if `G` is Hermitian with `opNorm G ≤ a < 1`, `α > 0`, and the tilted perturbation
`D_α G D_α⁻¹ - G` (for `D_α = diag(e^{α d(v, u₀)})`) has `opNorm ≤ (1 - a) / 4`,
then for every `z : ℂ` with `‖z‖ = (1 + a) / 2`, `z • 1 - G` is invertible and
`‖((z • 1 - G)⁻¹) v u₀‖ ≤ (4 / (1 - a)) * exp (-α * d v u₀)`. -/
theorem combes_thomas_resolvent_decay
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix κ κ ℂ) (d : κ → κ → ℝ) (a α : ℝ) (u₀ : κ)
    (hG : G.IsHermitian) (ha0 : 0 ≤ a) (ha1 : a < 1) (hα : 0 < α)
    (hGnorm : opNorm G ≤ a)
    (hd0 : d u₀ u₀ = 0)
    (hTilt :
      let D : Matrix κ κ ℂ := Matrix.diagonal fun v => (Real.exp (α * d v u₀) : ℂ)
      let Dinv : Matrix κ κ ℂ := Matrix.diagonal fun v => (Real.exp (-α * d v u₀) : ℂ)
      opNorm (D * G * Dinv - G) ≤ (1 - a) / 4)
    (z : ℂ) (hz : ‖z‖ = (1 + a) / 2) :
    IsUnit (z • (1 : Matrix κ κ ℂ) - G).det ∧
    ∀ v : κ, ‖((z • (1 : Matrix κ κ ℂ) - G)⁻¹) v u₀‖ ≤
      (4 / (1 - a)) * Real.exp (-α * d v u₀) := by
  let _ := hG; let _ := hα
  let D : Matrix κ κ ℂ := Matrix.diagonal fun v => (Real.exp (α * d v u₀) : ℂ)
  let Dinv : Matrix κ κ ℂ := Matrix.diagonal fun v => (Real.exp (-α * d v u₀) : ℂ)
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with v
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with v
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  let Gα : Matrix κ κ ℂ := D * G * Dinv
  have hGα_norm : ‖Gα‖ ≤ (1 + 3 * a) / 4 := by
    calc ‖Gα‖ = ‖G + (Gα - G)‖ := by congr 1; abel
      _ ≤ ‖G‖ + ‖Gα - G‖ := norm_add_le _ _
      _ ≤ a + (1 - a) / 4 := add_le_add hGnorm hTilt
      _ = (1 + 3 * a) / 4 := by ring
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hz_pos)
  let A : Matrix κ κ ℂ := z⁻¹ • Gα
  have hA_bound : ‖A‖ ≤ (1 + 3 * a) / (2 * (1 + a)) := by
    rw [norm_smul, norm_inv, hz]
    calc ((1 + a) / 2)⁻¹ * ‖Gα‖
        ≤ ((1 + a) / 2)⁻¹ * ((1 + 3 * a) / 4) :=
          mul_le_mul_of_nonneg_left hGα_norm (by positivity)
      _ = (1 + 3 * a) / (2 * (1 + a)) := by field_simp; ring
  have hA_lt : ‖A‖ < 1 := by
    have h1 : (1 + 3 * a) / (2 * (1 + a)) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    exact lt_of_le_of_lt hA_bound h1
  have h1mA : (1 - a) / (2 * (1 + a)) ≤ 1 - ‖A‖ := by
    have hsub : 1 - (1 + 3 * a) / (2 * (1 + a)) = (1 - a) / (2 * (1 + a)) := by
      field_simp; ring
    linarith
  obtain ⟨hS_left, hS_right, hS_norm⟩ := neumann_series_inverse A hA_lt
  let S : Matrix κ κ ℂ := ∑' k : ℕ, A ^ k
  let Rα : Matrix κ κ ℂ := z⁻¹ • S
  have hRα_left : (z • (1 : Matrix κ κ ℂ) - Gα) * Rα = 1 := by
    have hfac : z • (1 : Matrix κ κ ℂ) - Gα = z • (1 - A) := by
      simp only [A, smul_sub, smul_smul, mul_inv_cancel₀ hz_ne, one_smul]
    rw [hfac, smul_mul_smul_comm, mul_inv_cancel₀ hz_ne, one_smul]
    exact hS_left
  have hRα_norm : opNorm Rα ≤ 4 / (1 - a) := by
    change ‖z⁻¹ • S‖ ≤ 4 / (1 - a)
    rw [norm_smul, norm_inv, hz]
    have hinv_le : (1 - ‖A‖)⁻¹ ≤ ((1 - a) / (2 * (1 + a)))⁻¹ :=
      inv_anti₀ (by positivity) h1mA
    calc ((1 + a) / 2)⁻¹ * ‖S‖
        ≤ ((1 + a) / 2)⁻¹ * (1 - ‖A‖)⁻¹ :=
          mul_le_mul_of_nonneg_left hS_norm (by positivity)
      _ ≤ ((1 + a) / 2)⁻¹ * ((1 - a) / (2 * (1 + a)))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = 4 / (1 - a) := by field_simp; ring
  let R : Matrix κ κ ℂ := Dinv * Rα * D
  have hconj : z • (1 : Matrix κ κ ℂ) - G = Dinv * (z • 1 - Gα) * D := by
    simp only [Gα, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    rw [hDinvD, Matrix.mul_one, ← Matrix.mul_assoc Dinv D, hDinvD, Matrix.one_mul]
  have hR_left : (z • (1 : Matrix κ κ ℂ) - G) * R = 1 := by
    rw [hconj]
    calc Dinv * (z • 1 - Gα) * D * (Dinv * Rα * D)
        = Dinv * (z • 1 - Gα) * (D * Dinv) * Rα * D := by simp only [Matrix.mul_assoc]
      _ = Dinv * ((z • 1 - Gα) * Rα) * D := by
          rw [hDDinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Dinv * 1 * D := by rw [hRα_left]
      _ = 1 := by rw [Matrix.mul_one, hDinvD]
  have hdet_unit : IsUnit (z • (1 : Matrix κ κ ℂ) - G).det := by
    have hdet : (z • (1 : Matrix κ κ ℂ) - G).det * R.det = 1 := by
      rw [← Matrix.det_mul, hR_left, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨R.det, hdet⟩
  have hinv_eq : (z • (1 : Matrix κ κ ℂ) - G)⁻¹ = R := by
    calc (z • (1 : Matrix κ κ ℂ) - G)⁻¹
        = (z • (1 : Matrix κ κ ℂ) - G)⁻¹ * ((z • (1 : Matrix κ κ ℂ) - G) * R) := by
          rw [hR_left, Matrix.mul_one]
      _ = ((z • (1 : Matrix κ κ ℂ) - G)⁻¹ * (z • (1 : Matrix κ κ ℂ) - G)) * R := by
          rw [Matrix.mul_assoc]
      _ = 1 * R := by rw [Matrix.nonsing_inv_mul _ hdet_unit]
      _ = R := Matrix.one_mul R
  refine ⟨hdet_unit, fun v => ?_⟩
  rw [hinv_eq]
  have hentry : R v u₀ = (Real.exp (-α * d v u₀) : ℂ) * Rα v u₀ := by
    simp only [R, D, Dinv, Matrix.mul_diagonal, Matrix.diagonal_mul, hd0, mul_zero,
      Real.exp_zero, Complex.ofReal_one, mul_one]
  rw [hentry, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc Real.exp (-α * d v u₀) * ‖Rα v u₀‖
      ≤ Real.exp (-α * d v u₀) * opNorm Rα :=
        mul_le_mul_of_nonneg_left (norm_entry_le_opNorm Rα v u₀) (Real.exp_nonneg _)
    _ ≤ Real.exp (-α * d v u₀) * (4 / (1 - a)) :=
        mul_le_mul_of_nonneg_left hRα_norm (Real.exp_nonneg _)
    _ = (4 / (1 - a)) * Real.exp (-α * d v u₀) := mul_comm _ _

/-! ### 4. Calculus helper for `matExp` and Duhamel formula -/

private lemma two_pow_le_add_two_factorial : ∀ k : ℕ, (2 : ℝ) ^ k ≤ ((k + 2).factorial : ℝ)
  | 0 => by norm_num
  | k + 1 => by
    have ih := two_pow_le_add_two_factorial k
    have hfac : ((k + 3).factorial : ℝ) = ((k + 3 : ℕ) : ℝ) * ((k + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (k + 2)
    have h2 : (2 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 3)
    rw [pow_succ', hfac]
    exact mul_le_mul h2 ih (by positivity) (by positivity)

private lemma norm_matExp_sub_one_sub_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix κ κ ℂ) (hX : ‖X‖ ≤ 1) :
    ‖matExp X - 1 - X‖ ≤ 2 * ‖X‖ ^ 2 := by
  have hexp := matExp_eq_tsum_complex X
  have hsum_all := matExp_series_summable X
  have hsplit1 := hsum_all.tsum_eq_zero_add
  have hsum1 : Summable (fun k : ℕ => (((k + 1).factorial : ℂ)⁻¹) • X ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr hsum_all
  have hsplit2 := hsum1.tsum_eq_zero_add
  have hrem : matExp X - 1 - X =
      ∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹) • X ^ (k + 2) := by
    rw [hexp, hsplit1, hsplit2]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
      zero_add, Nat.factorial_one, pow_one]
    abel
  have hsum2 : Summable (fun k : ℕ => (((k + 2).factorial : ℂ)⁻¹) • X ^ (k + 2)) :=
    (summable_nat_add_iff 2).mpr hsum_all
  have hterm : ∀ k : ℕ,
      ‖(((k + 2).factorial : ℂ)⁻¹) • X ^ (k + 2)‖ ≤ ‖X‖ ^ 2 * ((1 / 2 : ℝ) ^ k) := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hinv : (((k + 2).factorial : ℝ))⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ :=
      inv_anti₀ (by positivity) (two_pow_le_add_two_factorial k)
    have hpow : ‖X ^ (k + 2)‖ ≤ ‖X‖ ^ 2 := by
      calc ‖X ^ (k + 2)‖ ≤ ‖X‖ ^ (k + 2) := norm_pow_matrix_le X (k + 2)
        _ = ‖X‖ ^ 2 * ‖X‖ ^ k := by rw [add_comm, pow_add]
        _ ≤ ‖X‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg X) hX) (sq_nonneg _)
        _ = ‖X‖ ^ 2 := mul_one _
    calc (((k + 2).factorial : ℝ))⁻¹ * ‖X ^ (k + 2)‖
        ≤ ((2 : ℝ) ^ k)⁻¹ * ‖X‖ ^ 2 :=
          mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
      _ = ‖X‖ ^ 2 * ((1 / 2 : ℝ) ^ k) := by
          rw [mul_comm, one_div, inv_pow]
  have hgeom : Summable (fun k : ℕ => ‖X‖ ^ 2 * ((1 / 2 : ℝ) ^ k)) :=
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left _
  rw [hrem]
  calc ‖∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹) • X ^ (k + 2)‖
      ≤ ∑' k : ℕ, ‖(((k + 2).factorial : ℂ)⁻¹) • X ^ (k + 2)‖ :=
        norm_tsum_le_tsum_norm hsum2.norm
    _ ≤ ∑' k : ℕ, ‖X‖ ^ 2 * ((1 / 2 : ℝ) ^ k) :=
        Summable.tsum_le_tsum hterm hsum2.norm hgeom
    _ = ‖X‖ ^ 2 * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
    _ = ‖X‖ ^ 2 * 2 := by rw [tsum_geometric_two]
    _ = 2 * ‖X‖ ^ 2 := mul_comm _ _

private lemma hasDerivAt_matExp_of_commute {κ : Type*} [Fintype κ] [DecidableEq κ]
    {g : ℝ → Matrix κ κ ℂ} {g' : Matrix κ κ ℂ} {t : ℝ}
    (hg : HasDerivAt g g' t)
    (hcomm : ∀ s : ℝ, Commute (g s) (g t)) :
    HasDerivAt (fun s => matExp (g s)) (g' * matExp (g t)) t := by
  have hzero : HasDerivAt (fun s => matExp (g s - g t) - 1) g' t := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hgt : HasDerivAt (fun s => g s - g t) g' t := hg.sub_const (g t)
    have hgt_slope : Filter.Tendsto (fun s : ℝ => (s - t)⁻¹ • (g s - g t))
        (nhdsWithin t {t}ᶜ) (nhds g') := by
      refine (hasDerivAt_iff_tendsto_slope.mp hgt).congr fun s => ?_
      rw [slope_def_module]
      simp
    have hcont : Filter.Tendsto (fun s => g s - g t) (nhdsWithin t {t}ᶜ) (nhds 0) := by
      have h1 : ContinuousAt (fun s => g s - g t) t :=
        hg.continuousAt.sub (continuousAt_const (y := g t))
      simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
    have hnorm_zero : Filter.Tendsto (fun s => ‖g s - g t‖) (nhdsWithin t {t}ᶜ) (nhds 0) := by
      simpa using hcont.norm
    have hslope_norm : Filter.Tendsto (fun s => ‖(s - t)⁻¹ • (g s - g t)‖)
        (nhdsWithin t {t}ᶜ) (nhds ‖g'‖) := hgt_slope.norm
    have hrem_zero : Filter.Tendsto
        (fun s => (s - t)⁻¹ • (matExp (g s - g t) - 1 - (g s - g t)))
        (nhdsWithin t {t}ᶜ) (nhds 0) := by
      have hupper : Filter.Tendsto
          (fun s => 2 * ‖(s - t)⁻¹ • (g s - g t)‖ * ‖g s - g t‖)
          (nhdsWithin t {t}ᶜ) (nhds 0) := by
        simpa using ((hslope_norm.const_mul 2).mul hnorm_zero)
      refine squeeze_zero_norm' ?_ hupper
      have hev : ∀ᶠ s in nhdsWithin t {t}ᶜ, ‖g s - g t‖ ≤ 1 :=
        hnorm_zero.eventually (Iic_mem_nhds zero_lt_one)
      filter_upwards [hev] with s hs
      have hbd := norm_matExp_sub_one_sub_le (g s - g t) hs
      rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
      calc |(s - t)⁻¹| * ‖matExp (g s - g t) - 1 - (g s - g t)‖
          ≤ |(s - t)⁻¹| * (2 * ‖g s - g t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
        _ = 2 * (|(s - t)⁻¹| * ‖g s - g t‖) * ‖g s - g t‖ := by ring
    have hsum := hgt_slope.add hrem_zero
    rw [add_zero] at hsum
    refine hsum.congr fun s => ?_
    rw [slope_def_module]
    simp only [sub_self, show matExp (0 : Matrix κ κ ℂ) = 1 from NormedSpace.exp_zero, sub_zero]
    rw [← smul_add]
    congr 1
    abel
  have hmul := hzero.mul_const (matExp (g t))
  have hadd := hmul.add_const (matExp (g t))
  refine hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  have hc : Commute (g s - g t) (g t) := (hcomm s).sub_left (Commute.refl _)
  have hexp_add : matExp (g s) = matExp (g s - g t) * matExp (g t) := by
    have hgs : g s = (g s - g t) + g t := by abel
    conv_lhs => rw [hgs]
    exact matExp_add_of_commute hc
  rw [sub_mul, one_mul, sub_add_cancel, hexp_add]

/-- Duhamel formula for matrix exponentials:
`matExp A * matExp B - 1 = ∫ s in (0:ℝ)..1, matExp (s • A) * (A + B) * matExp ((1 - s) • B)`
Wait: standard form `matExp (X₀/2) * matExp (-X/2) - 1 = -∫ s in 0..1/2, matExp (X₀/2) * matExp (-s • X₀) * (X - X₀) * matExp (-(1/2 - s) • X)`. -/
theorem duhamel_exp_product_sub_one
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X₀ X : Matrix κ κ ℂ) :
    matExp (((1 : ℝ) / 2 : ℂ) • X₀) * matExp (((-(1 : ℝ) / 2) : ℂ) • X) - 1 =
      -(∫ s in (0 : ℝ)..(1 / 2 : ℝ),
        matExp (((1 : ℝ) / 2 : ℂ) • X₀) * matExp ((-s : ℂ) • X₀) *
          (X - X₀) * matExp ((-(1 / 2 - s) : ℂ) • X)) := by
  let C₀ : Matrix κ κ ℂ := matExp (((1 : ℝ) / 2 : ℂ) • X₀)
  let g₁ : ℝ → Matrix κ κ ℂ := fun s => (-s : ℂ) • X₀
  let g₂ : ℝ → Matrix κ κ ℂ := fun s => (-(1 / 2 - s) : ℂ) • X
  let f : ℝ → Matrix κ κ ℂ := fun s => C₀ * matExp (g₁ s) * matExp (g₂ s)
  let f' : ℝ → Matrix κ κ ℂ := fun s =>
    C₀ * matExp (g₁ s) * (X - X₀) * matExp (g₂ s)
  have hg₁_deriv : ∀ s : ℝ, HasDerivAt g₁ (-X₀) s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ => -r) (-1 : ℝ) s := (hasDerivAt_id s).neg
    have h2 : HasDerivAt (fun r : ℝ => (-r : ℝ) • X₀) ((-1 : ℝ) • X₀) s := h1.smul_const X₀
    simpa [g₁, Complex.real_smul] using h2
  have hg₂_deriv : ∀ s : ℝ, HasDerivAt g₂ X s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ => r - (1 / 2 : ℝ)) (1 : ℝ) s :=
      (hasDerivAt_id s).sub_const (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun r : ℝ => (r - (1 / 2 : ℝ)) • X) X s := by
      simpa using h1.smul_const X
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    ext i j
    simp only [g₂, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  have he₁ : ∀ s : ℝ, HasDerivAt (fun r => matExp (g₁ r)) ((-X₀) * matExp (g₁ s)) s := fun s =>
    hasDerivAt_matExp_of_commute (hg₁_deriv s) fun r =>
      ((Commute.refl X₀).smul_left _).smul_right _
  have he₂ : ∀ s : ℝ, HasDerivAt (fun r => matExp (g₂ r)) (X * matExp (g₂ s)) s := fun s =>
    hasDerivAt_matExp_of_commute (hg₂_deriv s) fun r =>
      ((Commute.refl X).smul_left _).smul_right _
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (f' s) s := by
    intro s
    have hprod := ((he₁ s).const_mul C₀).mul (he₂ s)
    have hcomm₁ : (-X₀) * matExp (g₁ s) = matExp (g₁ s) * (-X₀) := by
      have hcommX : Commute (-X₀) (g₁ s) :=
        ((Commute.refl X₀).neg_left).smul_right (-s : ℂ)
      exact (commute_matExp_right hcommX).eq
    have heq_deriv :
        C₀ * ((-X₀) * matExp (g₁ s)) * matExp (g₂ s) +
          C₀ * matExp (g₁ s) * (X * matExp (g₂ s)) = f' s := by
      rw [hcomm₁]
      simp only [f', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_assoc]
      abel
    rw [heq_deriv] at hprod
    exact hprod
  have hf'_cont : Continuous f' := by
    have hc₁ : Continuous (fun s : ℝ => matExp (g₁ s)) :=
      continuous_iff_continuousAt.mpr fun s => (he₁ s).continuousAt
    have hc₂ : Continuous (fun s : ℝ => matExp (g₂ s)) :=
      continuous_iff_continuousAt.mpr fun s => (he₂ s).continuousAt
    exact ((continuous_const.mul hc₁).mul continuous_const).mul hc₂
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hf_deriv s) (hf'_cont.intervalIntegrable 0 (1 / 2))
  have hf_half : f (1 / 2) = 1 := by
    have h1 : g₁ (1 / 2) = -(((1 : ℝ) / 2 : ℂ) • X₀) := by
      rw [show g₁ (1 / 2) = (-(1 / 2 : ℝ) : ℂ) • X₀ from rfl, ← neg_smul]
      congr 1
      push_cast
      ring
    have h2 : g₂ (1 / 2) = 0 := by
      simp [g₂]
    have hcomm : Commute (((1 : ℝ) / 2 : ℂ) • X₀) (-(((1 : ℝ) / 2 : ℂ) • X₀)) :=
      (Commute.refl _).neg_right
    simp only [f, C₀, h1, h2]
    rw [show matExp (0 : Matrix κ κ ℂ) = 1 from NormedSpace.exp_zero, Matrix.mul_one]
    rw [← matExp_add_of_commute hcomm, add_neg_cancel]
    exact NormedSpace.exp_zero
  have hf_zero : f 0 = matExp (((1 : ℝ) / 2 : ℂ) • X₀) * matExp (((-(1 : ℝ) / 2) : ℂ) • X) := by
    have h1 : g₁ 0 = 0 := by simp [g₁]
    have h2 : g₂ 0 = ((-(1 : ℝ) / 2) : ℂ) • X := by
      simp [g₂, neg_div]
    simp only [f, C₀, h1, h2]
    rw [show matExp (0 : Matrix κ κ ℂ) = 1 from NormedSpace.exp_zero, Matrix.mul_one]
  rw [hf_half, hf_zero] at hftc
  change matExp (((1 : ℝ) / 2 : ℂ) • X₀) * matExp (((-(1 : ℝ) / 2) : ℂ) • X) - 1 =
    -(∫ s in (0 : ℝ)..(1 / 2 : ℝ), f' s)
  rw [hftc]
  abel

/-! ### 5. Entry-`ℓ₁` matrix logarithm and orthogonality antisymmetry -/

private noncomputable def entryL1 {κ : Type*} [Fintype κ] (A : Matrix κ κ ℂ) : ℝ :=
  ∑ u : κ, ∑ v : κ, ‖A u v‖

private lemma entryL1_nonneg {κ : Type*} [Fintype κ] (A : Matrix κ κ ℂ) :
    0 ≤ entryL1 A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

private lemma entryL1_smul {κ : Type*} [Fintype κ] (c : ℂ) (A : Matrix κ κ ℂ) :
    entryL1 (c • A) = ‖c‖ * entryL1 A := by
  simp only [entryL1, Matrix.smul_apply, smul_eq_mul, norm_mul, ← Finset.mul_sum]

private lemma entryL1_mul {κ : Type*} [Fintype κ] [DecidableEq κ] (A B : Matrix κ κ ℂ) :
    entryL1 (A * B) ≤ entryL1 A * entryL1 B := by
  unfold entryL1
  calc ∑ u : κ, ∑ v : κ, ‖(A * B) u v‖
      = ∑ u : κ, ∑ v : κ, ‖∑ w : κ, A u w * B w v‖ := by
        simp [Matrix.mul_apply]
    _ ≤ ∑ u : κ, ∑ v : κ, ∑ w : κ, ‖A u w‖ * ‖B w v‖ := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        calc ‖∑ w : κ, A u w * B w v‖
            ≤ ∑ w : κ, ‖A u w * B w v‖ := norm_sum_le _ _
          _ = ∑ w : κ, ‖A u w‖ * ‖B w v‖ := by simp
    _ = ∑ u : κ, ∑ w : κ, ‖A u w‖ * (∑ v : κ, ‖B w v‖) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ u : κ, ∑ w : κ, ‖A u w‖ * (∑ w' : κ, ∑ v : κ, ‖B w' v‖) := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact Finset.single_le_sum (f := fun w' => ∑ v : κ, ‖B w' v‖)
          (fun w' _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ w)
    _ = (∑ u : κ, ∑ w : κ, ‖A u w‖) * (∑ w' : κ, ∑ v : κ, ‖B w' v‖) := by
        simp only [← Finset.sum_mul]

private lemma entryL1_pow_succ {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℂ) : ∀ k : ℕ, entryL1 (A ^ (k + 1)) ≤ (entryL1 A) ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_succ]
    calc entryL1 (A ^ (k + 1) * A)
        ≤ entryL1 (A ^ (k + 1)) * entryL1 A := entryL1_mul _ _
      _ ≤ (entryL1 A) ^ (k + 1) * entryL1 A :=
          mul_le_mul_of_nonneg_right (entryL1_pow_succ A k) (entryL1_nonneg A)

private lemma opNorm_le_entryL1 {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℂ) : opNorm A ≤ entryL1 A := by
  have hrow : ∀ i : κ, ∑ j : κ, ‖A i j‖ ≤ entryL1 A := fun i =>
    Finset.single_le_sum (f := fun u => ∑ v : κ, ‖A u v‖)
      (fun u _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hcol : ∀ j : κ, ∑ i : κ, ‖A i j‖ ≤ entryL1 A := fun j => by
    unfold entryL1
    rw [Finset.sum_comm]
    exact Finset.single_le_sum (f := fun v => ∑ u : κ, ‖A u v‖)
      (fun v _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have h := schur_test_opNorm A (entryL1 A) (entryL1 A) (entryL1_nonneg A) (entryL1_nonneg A) hrow hcol
  simpa [Real.sqrt_mul_self (entryL1_nonneg A)] using h

private lemma entryL1_transpose {κ : Type*} [Fintype κ] (A : Matrix κ κ ℂ) :
    entryL1 Aᵀ = entryL1 A := by
  unfold entryL1
  rw [Finset.sum_comm]
  rfl

private noncomputable def logTerm {κ : Type*} [Fintype κ] [DecidableEq κ]
    (E : Matrix κ κ ℂ) (k : ℕ) : Matrix κ κ ℂ :=
  ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) • E ^ (k + 1)

private lemma entryL1_logTerm_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (E : Matrix κ κ ℂ) (k : ℕ) :
    entryL1 (logTerm E k) ≤ (entryL1 E) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  unfold logTerm
  rw [entryL1_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
  rw [one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (entryL1_pow_succ E k) (Nat.cast_nonneg _)

private lemma norm_logTerm_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (E : Matrix κ κ ℂ) (k : ℕ) :
    ‖logTerm E k‖ ≤ (entryL1 E) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) :=
  le_trans (opNorm_le_entryL1 _) (entryL1_logTerm_le E k)

private lemma norm_logTerm_le_pow {κ : Type*} [Fintype κ] [DecidableEq κ]
    (E : Matrix κ κ ℂ) {c : ℝ} (hc : entryL1 E ≤ c) (k : ℕ) :
    ‖logTerm E k‖ ≤ c ^ (k + 1) := by
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  calc ‖logTerm E k‖
      ≤ (entryL1 E) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := norm_logTerm_le E k
    _ ≤ (entryL1 E) ^ (k + 1) / 1 :=
        div_le_div_of_nonneg_left (pow_nonneg (entryL1_nonneg E) _) zero_lt_one hk1
    _ = (entryL1 E) ^ (k + 1) := div_one _
    _ ≤ c ^ (k + 1) := pow_le_pow_left₀ (entryL1_nonneg E) hc _

private lemma summable_logTerm {κ : Type*} [Fintype κ] [DecidableEq κ]
    (E : Matrix κ κ ℂ) (hE : entryL1 E ≤ (1 : ℝ) / 2) :
    Summable (fun k : ℕ => logTerm E k) := by
  have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
    simpa [pow_succ] using
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_right (1 / 2 : ℝ)
  exact Summable.of_norm_bounded hgeom (norm_logTerm_le_pow E hE)

/-- Elementary `O(|s - t|^2)` remainder bound for `s^{k+1} - t^{k+1} - (k+1)(s-t)t^k`. -/
private lemma pow_succ_taylor_bound (k : ℕ) {s t r : ℝ}
    (hr : 1 ≤ r) (hs : |s| ≤ r) (ht : |t| ≤ r) :
    |s ^ (k + 1) - t ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * (s - t) * t ^ k| ≤
      |s - t| ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k := by
  have hr0 : 0 ≤ r := by linarith
  have hdiff : s ^ (k + 1) - t ^ (k + 1) =
      (s - t) * ∑ j ∈ Finset.range (k + 1), s ^ j * t ^ (k - j) := by
    rw [mul_comm]
    simpa [Nat.add_sub_cancel] using (geom_sum₂_mul s t (k + 1)).symm
  have hlin : ((k + 1 : ℕ) : ℝ) * t ^ k =
      ∑ j ∈ Finset.range (k + 1), t ^ j * t ^ (k - j) := by
    have hconst : ∀ j ∈ Finset.range (k + 1), t ^ j * t ^ (k - j) = t ^ k := by
      intro j hj
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hfac : s ^ (k + 1) - t ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * (s - t) * t ^ k =
      (s - t) * ∑ j ∈ Finset.range (k + 1), (s ^ j - t ^ j) * t ^ (k - j) := by
    rw [hdiff, show ((k + 1 : ℕ) : ℝ) * (s - t) * t ^ k = (s - t) * (((k + 1 : ℕ) : ℝ) * t ^ k) by ring]
    rw [hlin, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hfac, abs_mul]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      |(s ^ j - t ^ j) * t ^ (k - j)| ≤ |s - t| * ((k + 1 : ℕ) : ℝ) * r ^ k := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [abs_mul, abs_pow]
    have hsj : |s ^ j - t ^ j| ≤ |s - t| * (j : ℝ) * r ^ j := by
      rcases j with _ | j
      · simp
      · have hdiffj : s ^ (j + 1) - t ^ (j + 1) =
            (s - t) * ∑ i ∈ Finset.range (j + 1), s ^ i * t ^ (j - i) := by
          rw [mul_comm]
          simpa [Nat.add_sub_cancel] using (geom_sum₂_mul s t (j + 1)).symm
        rw [hdiffj, abs_mul]
        have hsum_le : |∑ i ∈ Finset.range (j + 1), s ^ i * t ^ (j - i)| ≤
            ((j + 1 : ℕ) : ℝ) * r ^ (j + 1) := by
          calc |∑ i ∈ Finset.range (j + 1), s ^ i * t ^ (j - i)|
              ≤ ∑ i ∈ Finset.range (j + 1), |s ^ i * t ^ (j - i)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i ∈ Finset.range (j + 1), r ^ (j + 1) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                rw [abs_mul, abs_pow, abs_pow]
                calc |s| ^ i * |t| ^ (j - i)
                    ≤ r ^ i * r ^ (j - i) :=
                      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs i)
                        (pow_le_pow_left₀ (abs_nonneg _) ht (j - i)) (by positivity) (by positivity)
                  _ = r ^ j := by rw [← pow_add, Nat.add_sub_of_le hij]
                  _ ≤ r ^ (j + 1) := by
                      rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hr
            _ = ((j + 1 : ℕ) : ℝ) * r ^ (j + 1) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc |s - t| * |∑ i ∈ Finset.range (j + 1), s ^ i * t ^ (j - i)|
            ≤ |s - t| * (((j + 1 : ℕ) : ℝ) * r ^ (j + 1)) :=
              mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
          _ = |s - t| * ((j + 1 : ℕ) : ℝ) * r ^ (j + 1) := by ring
    have hj_le : (j : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ k + 1)
    calc |s ^ j - t ^ j| * |t| ^ (k - j)
        ≤ (|s - t| * (j : ℝ) * r ^ j) * r ^ (k - j) :=
          mul_le_mul hsj (pow_le_pow_left₀ (abs_nonneg _) ht (k - j)) (by positivity) (by positivity)
      _ = |s - t| * (j : ℝ) * r ^ k := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hjk]
      _ ≤ |s - t| * ((k + 1 : ℕ) : ℝ) * r ^ k := by
          gcongr
  calc |s - t| * |∑ j ∈ Finset.range (k + 1), (s ^ j - t ^ j) * t ^ (k - j)|
      ≤ |s - t| * ∑ j ∈ Finset.range (k + 1), |(s ^ j - t ^ j) * t ^ (k - j)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ ≤ |s - t| * ∑ _j ∈ Finset.range (k + 1), (|s - t| * ((k + 1 : ℕ) : ℝ) * r ^ k) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (abs_nonneg _)
    _ = |s - t| ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

private lemma summable_nat_succ_mul_three_fourths :
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k) := by
  have hdom : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k ≤ 6 * (7 / 8 : ℝ) ^ k := by
    intro k
    have hbern : 1 + (k : ℝ) * (1 / 6 : ℝ) ≤ (1 + 1 / 6 : ℝ) ^ k :=
      one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 6) k
    have hk : ((k + 1 : ℕ) : ℝ) ≤ 6 * (7 / 6 : ℝ) ^ k := by
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ 6 * (1 + (k : ℝ) * (1 / 6 : ℝ)) := by
        push_cast; linarith
      have h2 : (1 + 1 / 6 : ℝ) = 7 / 6 := by norm_num
      rw [h2] at hbern
      linarith
    calc ((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k
        ≤ (6 * (7 / 6 : ℝ) ^ k) * (3 / 4 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hk (by positivity)
      _ = 6 * ((7 / 6 : ℝ) * (3 / 4 : ℝ)) ^ k := by rw [mul_assoc, ← mul_pow]
      _ = 6 * (7 / 8 : ℝ) ^ k := by norm_num
  exact Summable.of_nonneg_of_le (fun k => by positivity) hdom
    ((summable_geometric_of_lt_one (r := (7 / 8 : ℝ)) (by norm_num) (by norm_num)).mul_left 6)

/-- Differentiability of `t ↦ ∑' k, t^{k+1} • logTerm E k` on `[-1, 1]` when `entryL1 E ≤ 1/2`. -/
private lemma hasDerivAt_logSeries_path {κ : Type*} [Fintype κ] [DecidableEq κ]
    (E : Matrix κ κ ℂ) (hE : entryL1 E ≤ (1 : ℝ) / 2) (t : ℝ) (ht : |t| ≤ 1) :
    HasDerivAt (fun s : ℝ => ∑' k : ℕ, (s ^ (k + 1)) • logTerm E k)
      (E * ∑' k : ℕ, ((-t) • E) ^ k) t := by
  have hE_op : ‖E‖ ≤ (1 : ℝ) / 2 := le_trans (opNorm_le_entryL1 E) hE
  have hterm_log : ∀ s : ℝ, |s| ≤ 3 / 2 →
      Summable (fun k : ℕ => (s ^ (k + 1)) • logTerm E k) := by
    intro s hs
    have hbd : ∀ k : ℕ, ‖(s ^ (k + 1)) • logTerm E k‖ ≤ (3 / 4 : ℝ) ^ (k + 1) := by
      intro k
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      calc |s| ^ (k + 1) * ‖logTerm E k‖
          ≤ (3 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs _) (norm_logTerm_le_pow E hE k)
              (norm_nonneg _) (by positivity)
        _ = (3 / 4 : ℝ) ^ (k + 1) := by rw [← mul_pow]; norm_num
    refine Summable.of_norm_bounded (g := fun k => (3 / 4 : ℝ) ^ (k + 1)) ?_ hbd
    simpa [pow_succ] using
      (summable_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_right (3 / 4 : ℝ)
  have hderiv_eq : E * ∑' k : ℕ, ((-t) • E) ^ k =
      ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) * t ^ k) • logTerm E k := by
    have hgeom : Summable (fun k : ℕ => ((-t) • E) ^ k) := by
      have hnt : ‖(-t) • E‖ < 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg]
        calc |t| * ‖E‖ ≤ 1 * (1 / 2) := mul_le_mul ht hE_op (norm_nonneg _) zero_le_one
          _ < 1 := by norm_num
      exact Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hnt)
        (norm_pow_matrix_le _)
    have hmul := (hgeom.hasSum.mul_left E).tsum_eq.symm
    rw [hmul]
    refine tsum_congr fun k => ?_
    unfold logTerm
    have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [smul_pow, Matrix.mul_smul, ← pow_succ']
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    rw [show ((-t : ℂ) ^ k) = (-1 : ℂ) ^ k * (t : ℂ) ^ k by
      rw [← mul_pow]; congr 1; ring]
    field_simp [hk_ne]
  rw [hderiv_eq]
  have hsum_d : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) * t ^ k) • logTerm E k) := by
    have hbd : ∀ k : ℕ, ‖(((k + 1 : ℕ) : ℝ) * t ^ k) • logTerm E k‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      intro k
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      have h1 : ‖logTerm E k‖ ≤ (1 / 2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) :=
        le_trans (norm_logTerm_le E k)
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (entryL1_nonneg E) hE _) (Nat.cast_nonneg _))
      have h2 : |t| ^ k ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ht k
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      calc ((k + 1 : ℕ) : ℝ) * |t| ^ k * ‖logTerm E k‖
          ≤ ((k + 1 : ℕ) : ℝ) * 1 * ((1 / 2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) h1
              (norm_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) ^ (k + 1) := by
            rw [mul_one]
            field_simp [ne_of_gt hkpos]
    refine Summable.of_norm_bounded (g := fun k => (1 / 2 : ℝ) ^ (k + 1)) ?_ hbd
    simpa [pow_succ] using
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_right (1 / 2 : ℝ)
  let M : ℝ := (1 / 2 : ℝ) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k
  have hsub_zero : Filter.Tendsto (fun s : ℝ => |s - t|) (nhdsWithin t {t}ᶜ) (nhds 0) := by
    have hcont : ContinuousAt (fun s : ℝ => |s - t|) t :=
      (continuous_id.sub (continuous_const (y := t))).abs.continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  have htend : Filter.Tendsto
      (fun s : ℝ => (s - t)⁻¹ • ((∑' k : ℕ, (s ^ (k + 1)) • logTerm E k) -
        (∑' k : ℕ, (t ^ (k + 1)) • logTerm E k) -
        (s - t) • (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) * t ^ k) • logTerm E k)))
      (nhdsWithin t {t}ᶜ) (nhds 0) := by
    have hupper : Filter.Tendsto (fun s : ℝ => |s - t| * M) (nhdsWithin t {t}ᶜ) (nhds 0) := by
      simpa using hsub_zero.mul_const M
    refine squeeze_zero_norm' ?_ hupper
    have hev : ∀ᶠ s in nhdsWithin t {t}ᶜ, |s - t| ≤ 1 / 2 :=
      hsub_zero.eventually (Iic_mem_nhds (by norm_num))
    filter_upwards [hev, self_mem_nhdsWithin] with s hs hne
    have hs_abs : |s| ≤ 3 / 2 := by
      have htri : |s| ≤ |s - t| + |t| := by simpa using abs_add_le (s - t) t
      linarith
    have ht_abs : |t| ≤ 3 / 2 := by linarith
    have hsum_s := hterm_log s hs_abs
    have hsum_t := hterm_log t ht_abs
    have hsum_sd : Summable (fun k : ℕ => (s - t) • ((((k + 1 : ℕ) : ℝ) * t ^ k) • logTerm E k)) :=
      hsum_d.const_smul (s - t)
    have htsum_sd : (s - t) • (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) * t ^ k) • logTerm E k) =
        ∑' k : ℕ, (s - t) • ((((k + 1 : ℕ) : ℝ) * t ^ k) • logTerm E k) :=
      (hsum_d.hasSum.const_smul (s - t)).tsum_eq.symm
    have hcomb :
        (∑' k : ℕ, (s ^ (k + 1)) • logTerm E k) -
        (∑' k : ℕ, (t ^ (k + 1)) • logTerm E k) -
        (s - t) • (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) * t ^ k) • logTerm E k) =
        ∑' k : ℕ, (s ^ (k + 1) - t ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * (s - t) * t ^ k) • logTerm E k := by
      rw [htsum_sd, ← hsum_s.tsum_sub hsum_t, ← (hsum_s.sub hsum_t).tsum_sub hsum_sd]
      refine tsum_congr fun k => ?_
      rw [smul_smul, ← sub_smul, ← sub_smul]
      congr 1
      ring
    have hsum_rem : Summable (fun k : ℕ =>
        (s ^ (k + 1) - t ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * (s - t) * t ^ k) • logTerm E k) := by
      refine ((hsum_s.sub hsum_t).sub hsum_sd).congr fun k => ?_
      rw [smul_smul, ← sub_smul, ← sub_smul]
      congr 1
      ring
    have hterm_rem : ∀ k : ℕ,
        ‖(s ^ (k + 1) - t ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * (s - t) * t ^ k) • logTerm E k‖ ≤
        |s - t| ^ 2 * ((1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k)) := by
      intro k
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := pow_succ_taylor_bound k (by norm_num : (1 : ℝ) ≤ 3 / 2) hs_abs ht_abs
      have h2 : ‖logTerm E k‖ ≤ (1 / 2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) :=
        le_trans (norm_logTerm_le E k)
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (entryL1_nonneg E) hE _) (Nat.cast_nonneg _))
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      calc |s ^ (k + 1) - t ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * (s - t) * t ^ k| * ‖logTerm E k‖
          ≤ (|s - t| ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k) *
              ((1 / 2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = |s - t| ^ 2 * ((1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k)) := by
            rw [pow_succ', show (3 / 4 : ℝ) ^ k = (3 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k by
              rw [← mul_pow]; norm_num]
            field_simp [ne_of_gt hkpos]
            rw [pow_succ]
            ring
    have hsum_dom : Summable (fun k : ℕ =>
        |s - t| ^ 2 * ((1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k))) :=
      (summable_nat_succ_mul_three_fourths.mul_left (1 / 2 : ℝ)).mul_left (|s - t| ^ 2)
    rw [hcomb, norm_smul, Real.norm_eq_abs, abs_inv]
    have hst_ne : |s - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
    calc |s - t|⁻¹ * ‖∑' k : ℕ, (s ^ (k + 1) - t ^ (k + 1) -
            ((k + 1 : ℕ) : ℝ) * (s - t) * t ^ k) • logTerm E k‖
        ≤ |s - t|⁻¹ * ∑' k : ℕ, ‖(s ^ (k + 1) - t ^ (k + 1) -
            ((k + 1 : ℕ) : ℝ) * (s - t) * t ^ k) • logTerm E k‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_rem.norm) (by positivity)
      _ ≤ |s - t|⁻¹ * ∑' k : ℕ, |s - t| ^ 2 * ((1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k)) :=
          mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum hterm_rem hsum_rem.norm hsum_dom) (by positivity)
      _ = |s - t|⁻¹ * (|s - t| ^ 2 * M) := by
          rw [tsum_mul_left, tsum_mul_left]
      _ = |s - t| * M := by field_simp [hst_ne]
  have hfinal := htend.add_const (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) * t ^ k) • logTerm E k)
  rw [zero_add] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hne
  have hst : s - t ≠ 0 := sub_ne_zero.mpr hne
  rw [slope_def_module]
  simp only [smul_sub, smul_smul, inv_mul_cancel₀ hst, one_smul, sub_add_cancel]

/-- Matrix transpose commutes with `matExp`. -/
private lemma matExp_transpose {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℂ) : matExp Aᵀ = (matExp A)ᵀ := by
  have hsum := matExp_series_summable A
  have hsumT := matExp_series_summable Aᵀ
  ext i j
  rw [matExp_eq_tsum_complex Aᵀ, Matrix.transpose_apply, matExp_eq_tsum_complex A,
    tsum_matrix_apply hsumT i j, tsum_matrix_apply hsum j i]
  refine tsum_congr fun k => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [← Matrix.transpose_pow, Matrix.transpose_apply]

/-- Any monic complex polynomial whose only root is `0` equals `X ^ natDegree`. -/
private lemma monic_complex_poly_eq_X_pow_of_roots_zero :
    ∀ n : ℕ, ∀ p : Polynomial ℂ, p.natDegree = n → p.Monic →
      (∀ lam : ℂ, p.IsRoot lam → lam = 0) → p = Polynomial.X ^ n
  | 0, p, hdeg, hmonic, _ => by
    rw [pow_zero]
    exact Polynomial.eq_one_of_monic_natDegree_zero hmonic hdeg
  | n + 1, p, hdeg, hmonic, hroots => by
    have hp_ne : p ≠ 0 := hmonic.ne_zero
    have hdeg_ne : p.degree ≠ 0 := by
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hdeg_ne
    have ha0 : a = 0 := hroots a ha
    rw [ha0] at ha
    have hdvd : Polynomial.X ∣ p := by
      have h1 : Polynomial.X - Polynomial.C (0 : ℂ) ∣ p := Polynomial.dvd_iff_isRoot.mpr ha
      rwa [map_zero, sub_zero] at h1
    obtain ⟨q, hq⟩ := hdvd
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hq
      exact hp_ne hq
    have hq_monic : q.Monic := by
      have hlc : p.leadingCoeff = 1 := hmonic
      rw [hq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul] at hlc
      exact hlc
    have hq_deg : q.natDegree = n := by
      have h1 : p.natDegree = (Polynomial.X : Polynomial ℂ).natDegree + q.natDegree := by
        rw [hq]
        exact Polynomial.natDegree_mul Polynomial.X_ne_zero hq_ne
      rw [Polynomial.natDegree_X] at h1
      omega
    have hq_roots : ∀ lam : ℂ, q.IsRoot lam → lam = 0 := by
      intro lam hlam
      apply hroots lam
      rw [Polynomial.IsRoot, hq, Polynomial.eval_mul, hlam, mul_zero]
    have hq_eq := monic_complex_poly_eq_X_pow_of_roots_zero n q hq_deg hq_monic hq_roots
    rw [hq, hq_eq, pow_succ']

/-- If `matExp Z = 1` and `opNorm Z < 2π`, then `Z = 0`. -/
private lemma matExp_eq_one_imp_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Z : Matrix κ κ ℂ) (hexp : matExp Z = 1) (hnorm : opNorm Z < 2 * Real.pi) :
    Z = 0 := by
  rcases isEmpty_or_nonempty κ with hempty | hne
  · exact Subsingleton.elim Z 0
  have hroot_zero : ∀ lam : ℂ, Z.charpoly.IsRoot lam → lam = 0 := by
    intro lam hroot
    have hdet : (lam • (1 : Matrix κ κ ℂ) - Z).det = 0 := by
      have hchar : Z.charpoly.eval lam = (lam • (1 : Matrix κ κ ℂ) - Z).det := by
        unfold Matrix.charpoly
        have hmap := RingHom.map_det (Polynomial.evalRingHom lam) Z.charmatrix
        change Polynomial.evalRingHom lam Z.charmatrix.det = _
        rw [hmap]
        congr 1
        ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix,
          Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C]
        congr 1
        split_ifs <;> simp
      rw [← hchar]
      exact hroot
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hZv : Z *ᵥ v = lam • v := by
      have h1 : (lam • (1 : Matrix κ κ ℂ)) *ᵥ v - Z *ᵥ v = 0 := by
        simpa [Matrix.sub_mulVec] using hv_eq
      have h2 : (lam • (1 : Matrix κ κ ℂ)) *ᵥ v = lam • v := by
        simp [Matrix.smul_mulVec]
      rw [h2, sub_eq_zero] at h1
      exact h1.symm
    have hZpow : ∀ k : ℕ, (Z ^ k) *ᵥ v = (lam ^ k) • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, ← Matrix.mulVec_mulVec, hZv, Matrix.mulVec_smul, ih, smul_smul,
          mul_comm]
    have hlam_norm : ‖lam‖ ≤ opNorm Z := by
      let x : EuclideanSpace ℂ κ := (WithLp.equiv 2 (κ → ℂ)).symm v
      let L : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ :=
        (Matrix.toEuclideanLin Z).toContinuousLinearMap
      have hLx : L x = lam • x := by
        ext i
        change (Z *ᵥ v) i = lam * v i
        simpa using congrFun hZv i
      have hx_ne : x ≠ 0 := by
        intro hx0
        apply hv_ne
        ext i
        exact congrFun (congrArg (WithLp.equiv 2 (κ → ℂ)) hx0) i
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      have hop : ‖L x‖ ≤ opNorm Z * ‖x‖ := by
        rw [opNorm_eq_clm_norm]
        exact ContinuousLinearMap.le_opNorm L x
      rw [hLx, norm_smul] at hop
      exact le_of_mul_le_mul_right hop hx_pos
    have hexp_mulVec : (matExp Z) *ᵥ v = Complex.exp lam • v := by
      have hsum := matExp_series_summable Z
      ext i
      rw [matExp_eq_tsum_complex Z]
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      have hterm_eq : ∀ j : κ, (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • Z ^ k) i j * v j =
          ∑' k : ℕ, (((k.factorial : ℂ)⁻¹) • Z ^ k) i j * v j := by
        intro j
        rw [tsum_matrix_apply hsum i j, tsum_mul_right]
      simp_rw [hterm_eq]
      have hsum_ij : ∀ j : κ, Summable (fun k : ℕ => (((k.factorial : ℂ)⁻¹) • Z ^ k) i j * v j) := by
        intro j
        let φ : Matrix κ κ ℂ →+ ℂ :=
          { toFun := fun A => A i j
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        exact (hsum.hasSum.map φ (continuous_matrix_entry i j)).summable.mul_right (v j)
      rw [← Summable.tsum_finsetSum (fun j _ => hsum_ij j)]
      have hinner : ∀ k : ℕ, ∑ j : κ, (((k.factorial : ℂ)⁻¹) • Z ^ k) i j * v j =
          ((k.factorial : ℂ)⁻¹ * lam ^ k) * v i := by
        intro k
        have hk := congrFun (hZpow k) i
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
          Pi.smul_apply] at hk ⊢
        calc ∑ j : κ, (k.factorial : ℂ)⁻¹ * (Z ^ k) i j * v j
            = (k.factorial : ℂ)⁻¹ * ∑ j : κ, (Z ^ k) i j * v j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = (k.factorial : ℂ)⁻¹ * (lam ^ k * v i) := by rw [hk]
          _ = ((k.factorial : ℂ)⁻¹ * lam ^ k) * v i := by ring
      simp_rw [hinner]
      rw [tsum_mul_right]
      congr 1
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      rfl
    have hexp_lam : Complex.exp lam = 1 := by
      rw [hexp, Matrix.one_mulVec] at hexp_mulVec
      obtain ⟨i, hi⟩ : ∃ i : κ, v i ≠ 0 := by
        by_contra h
        push Not at h
        exact hv_ne (funext h)
      have hi_eq := congrFun hexp_mulVec i
      simp only [Pi.smul_apply, smul_eq_mul] at hi_eq
      exact mul_right_cancel₀ hi (by rw [one_mul]; exact hi_eq.symm)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_lam
    have hlt : ‖lam‖ < 2 * Real.pi := lt_of_le_of_lt hlam_norm hnorm
    rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos), Complex.norm_I, mul_one] at hlt
    have hk_lt : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have hk_int : |k| < 1 := by exact_mod_cast hk_lt
    rw [abs_lt] at hk_int
    have hk0 : k = 0 := by omega
    simp [hk, hk0]
  have hchar_eq : Z.charpoly = Polynomial.X ^ Z.charpoly.natDegree :=
    monic_complex_poly_eq_X_pow_of_roots_zero Z.charpoly.natDegree Z.charpoly rfl
      (Matrix.charpoly_monic Z) hroot_zero
  let N : ℕ := Z.charpoly.natDegree
  have hZN : Z ^ N = 0 := by
    have hch := Matrix.aeval_self_charpoly Z
    rw [hchar_eq, map_pow, Polynomial.aeval_X] at hch
    exact hch
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · rw [hN0, pow_zero] at hZN
    calc Z = Z * 1 := (Matrix.mul_one Z).symm
      _ = Z * 0 := by rw [hZN]
      _ = 0 := Matrix.mul_zero Z
  · have hZpow_zero : ∀ k : ℕ, N ≤ k → Z ^ k = 0 := by
      intro k hk
      rw [← Nat.add_sub_of_le hk, pow_add, hZN, Matrix.zero_mul]
    have hexp_fin : matExp Z = ∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹) • Z ^ k := by
      rw [matExp_eq_tsum_complex Z]
      refine tsum_eq_sum fun k hk => ?_
      rw [Finset.mem_range, not_lt] at hk
      rw [hZpow_zero k hk, smul_zero]
    let Q : Matrix κ κ ℂ := ∑ k ∈ Finset.range (N - 2),
      (((k + 2).factorial : ℂ)⁻¹) • Z ^ k
    let W : Matrix κ κ ℂ := Z * Q
    have hZW : Z * (1 + W) = 0 := by
      have h1 : matExp Z - 1 = Z * (1 + W) := by
        rw [hexp_fin]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hNpos)
        rcases m with _ | m
        · have hN1 : N = 1 := hm
          have hZ1 : Z = 0 := by simpa [hN1] using hZN
          simp [hN1, W, Q, hZ1]
        · have hN2 : N = m + 2 := hm
          have hQ_eq : Q = ∑ k ∈ Finset.range m, (((k + 2).factorial : ℂ)⁻¹) • Z ^ k := by
            simp [Q, hN2]
          rw [hN2, Finset.sum_range_succ', Finset.sum_range_succ']
          simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
            zero_add, Nat.factorial_one, pow_one, add_sub_cancel_right]
          rw [mul_add, Matrix.mul_one, add_comm]
          congr 1
          simp only [W, hQ_eq, Matrix.mul_sum, Matrix.mul_smul, ← Matrix.mul_assoc]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          rw [pow_succ', pow_succ', Matrix.mul_assoc]
      rw [← h1, hexp, sub_self]
    have hWN : W ^ N = 0 := by
      have hcomm : Commute Z Q := by
        simp only [Commute, SemiconjBy, Q, Matrix.mul_sum, Matrix.sum_mul,
          Matrix.mul_smul, Matrix.smul_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        rw [← pow_succ', ← pow_succ]
      rw [show W = Z * Q from rfl, hcomm.mul_pow, hZN, Matrix.zero_mul]
    let U : Matrix κ κ ℂ := ∑ j ∈ Finset.range N, (-W) ^ j
    have hWU : (1 + W) * U = 1 := by
      have htele : (1 + W) * U = 1 - (-W) ^ N := by
        have hsub : (1 : Matrix κ κ ℂ) + W = 1 - (-W) := by abel
        rw [hsub, sub_mul, one_mul]
        have hshift : (-W) * U = ∑ j ∈ Finset.range N, (-W) ^ (j + 1) := by
          simp only [U, Matrix.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
        rw [hshift]
        have h1 : ∑ j ∈ Finset.range (N + 1), (-W) ^ j =
            (∑ j ∈ Finset.range N, (-W) ^ j) + (-W) ^ N := Finset.sum_range_succ _ N
        have h2 : ∑ j ∈ Finset.range (N + 1), (-W) ^ j =
            1 + ∑ j ∈ Finset.range N, (-W) ^ (j + 1) := by
          rw [Finset.sum_range_succ', pow_zero, add_comm]
        have heq : (∑ j ∈ Finset.range N, (-W) ^ j) + (-W) ^ N =
            1 + ∑ j ∈ Finset.range N, (-W) ^ (j + 1) := h1.symm.trans h2
        change (∑ j ∈ Finset.range N, (-W) ^ j) - (∑ j ∈ Finset.range N, (-W) ^ (j + 1)) = _
        calc (∑ j ∈ Finset.range N, (-W) ^ j) - (∑ j ∈ Finset.range N, (-W) ^ (j + 1))
            = ((∑ j ∈ Finset.range N, (-W) ^ j) + (-W) ^ N) -
                (∑ j ∈ Finset.range N, (-W) ^ (j + 1)) - (-W) ^ N := by abel
          _ = (1 + ∑ j ∈ Finset.range N, (-W) ^ (j + 1)) -
                (∑ j ∈ Finset.range N, (-W) ^ (j + 1)) - (-W) ^ N := by rw [heq]
          _ = 1 - (-W) ^ N := by abel
      rw [htele, neg_pow, hWN, mul_zero, sub_zero]
    calc Z = Z * 1 := (Matrix.mul_one Z).symm
      _ = Z * ((1 + W) * U) := by rw [hWU]
      _ = (Z * (1 + W)) * U := by rw [Matrix.mul_assoc]
      _ = 0 * U := by rw [hZW]
      _ = 0 := Matrix.zero_mul U

private lemma logSeries_entryL1_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (E : Matrix κ κ ℂ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ (1 : ℝ) / 2)
    (hE : entryL1 E ≤ δ) :
    entryL1 (∑' k : ℕ, logTerm E k) ≤ 2 * δ := by
  have hsum_Y := summable_logTerm E (le_trans hE hδ)
  have hsum_entry : ∀ u v : κ, Summable (fun k : ℕ => ‖logTerm E k u v‖) := fun u v => by
    let φ : Matrix κ κ ℂ →+ ℂ :=
      { toFun := fun A => A u v
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact (hsum_Y.hasSum.map φ (continuous_matrix_entry u v)).summable.norm
  have hterm_l1 : ∀ k : ℕ, entryL1 (logTerm E k) ≤ δ * δ ^ k := fun k => by
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    calc entryL1 (logTerm E k)
        ≤ (entryL1 E) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := entryL1_logTerm_le E k
      _ ≤ (entryL1 E) ^ (k + 1) / 1 :=
          div_le_div_of_nonneg_left (pow_nonneg (entryL1_nonneg E) _) zero_lt_one hk1
      _ = (entryL1 E) ^ (k + 1) := div_one _
      _ ≤ δ ^ (k + 1) := pow_le_pow_left₀ (entryL1_nonneg E) hE _
      _ = δ * δ ^ k := pow_succ' δ k
  have hsum_dom : Summable (fun k : ℕ => δ * δ ^ k) :=
    (summable_geometric_of_lt_one hδ0 (by linarith : δ < 1)).mul_left δ
  have hsum_l1 : Summable (fun k : ℕ => entryL1 (logTerm E k)) :=
    Summable.of_nonneg_of_le (fun k => entryL1_nonneg _) hterm_l1 hsum_dom
  have hY_uv : ∀ u v : κ, ‖(∑' k : ℕ, logTerm E k) u v‖ ≤ ∑' k : ℕ, ‖logTerm E k u v‖ := fun u v => by
    rw [tsum_matrix_apply hsum_Y u v]
    exact norm_tsum_le_tsum_norm (hsum_entry u v)
  calc entryL1 (∑' k : ℕ, logTerm E k)
      = ∑ u : κ, ∑ v : κ, ‖(∑' k : ℕ, logTerm E k) u v‖ := rfl
    _ ≤ ∑ u : κ, ∑ v : κ, ∑' k : ℕ, ‖logTerm E k u v‖ :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hY_uv u v
    _ = ∑ u : κ, ∑' k : ℕ, ∑ v : κ, ‖logTerm E k u v‖ := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Summable.tsum_finsetSum (fun v _ => hsum_entry u v)]
    _ = ∑' k : ℕ, entryL1 (logTerm E k) := by
        unfold entryL1
        rw [Summable.tsum_finsetSum (fun u _ =>
          summable_sum (fun v _ => hsum_entry u v))]
    _ ≤ ∑' k : ℕ, δ * δ ^ k :=
        Summable.tsum_le_tsum hterm_l1 hsum_l1 hsum_dom
    _ = δ * (1 - δ)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hδ0 (by linarith : δ < 1)]
    _ ≤ δ * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hδ0
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        linarith
    _ = 2 * δ := mul_comm _ _

private lemma matExp_logSeries {κ : Type*} [Fintype κ] [DecidableEq κ]
    (E : Matrix κ κ ℂ) (hE : entryL1 E ≤ (1 : ℝ) / 2) :
    matExp (∑' k : ℕ, logTerm E k) = 1 + E := by
  have hE_op : ‖E‖ ≤ (1 : ℝ) / 2 := le_trans (opNorm_le_entryL1 E) hE
  let Y : Matrix κ κ ℂ := ∑' k : ℕ, logTerm E k
  let Yp : ℝ → Matrix κ κ ℂ := fun t => ∑' k : ℕ, (t ^ (k + 1)) • logTerm E k
  let φ : ℝ → Matrix κ κ ℂ := fun t => matExp (-Yp t) * (1 + t • E)
  have hcomm_E : ∀ t : ℝ, |t| ≤ 1 → Commute (Yp t) E := by
    intro t ht
    have hsum_t : Summable (fun k : ℕ => (t ^ (k + 1)) • logTerm E k) := by
      have hbd : ∀ k : ℕ, ‖(t ^ (k + 1)) • logTerm E k‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k => by
        rw [norm_smul, Real.norm_eq_abs, abs_pow]
        calc |t| ^ (k + 1) * ‖logTerm E k‖
            ≤ 1 ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) :=
              mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht _) (norm_logTerm_le_pow E hE k)
                (norm_nonneg _) (by positivity)
          _ = (1 / 2 : ℝ) ^ (k + 1) := by simp
      have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
        simpa [pow_succ] using
          (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_right (1 / 2 : ℝ)
      exact Summable.of_norm_bounded hgeom hbd
    unfold Commute SemiconjBy
    rw [← (hsum_t.hasSum.mul_right E).tsum_eq, ← (hsum_t.hasSum.mul_left E).tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [logTerm, Matrix.smul_mul, Matrix.mul_smul, ← pow_succ, ← pow_succ']
  have hcomm_Yp : ∀ s t : ℝ, |t| ≤ 1 → Commute (-Yp s) (-Yp t) := by
    intro s t ht
    apply Commute.neg_left
    apply Commute.neg_right
    by_cases hs : Summable (fun k : ℕ => (s ^ (k + 1)) • logTerm E k)
    · unfold Commute SemiconjBy
      rw [← (hs.hasSum.mul_right (Yp t)).tsum_eq, ← (hs.hasSum.mul_left (Yp t)).tsum_eq]
      refine tsum_congr fun k => ?_
      have hpow : Commute (E ^ (k + 1)) (Yp t) := (hcomm_E t ht).symm.pow_left (k + 1)
      simp only [logTerm, Matrix.smul_mul, Matrix.mul_smul]
      congr 2
    · simp [Yp, tsum_eq_zero_of_not_summable hs]
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ 0 t := by
    intro t ht_mem
    have ht_abs : |t| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [ht_mem.1], ht_mem.2⟩
    have hYp_d := hasDerivAt_logSeries_path E hE t ht_abs
    have hneg_d : HasDerivAt (fun s => -Yp s) (-(E * ∑' k : ℕ, ((-t) • E) ^ k)) t := hYp_d.neg
    have hexp_d : HasDerivAt (fun s => matExp (-Yp s))
        ((-(E * ∑' k : ℕ, ((-t) • E) ^ k)) * matExp (-Yp t)) t :=
      hasDerivAt_matExp_of_commute hneg_d (fun s => hcomm_Yp s t ht_abs)
    have hlin_d : HasDerivAt (fun s : ℝ => (1 : Matrix κ κ ℂ) + s • E) E t := by
      have h1 : HasDerivAt (fun s : ℝ => s • E) ((1 : ℝ) • E) t :=
        (hasDerivAt_id t).smul_const E
      simpa using h1.const_add (1 : Matrix κ κ ℂ)
    have hmul_d := hexp_d.mul hlin_d
    have hnt : ‖(-t) • E‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      calc |t| * ‖E‖ ≤ 1 * (1 / 2) := mul_le_mul ht_abs hE_op (norm_nonneg _) zero_le_one
        _ < 1 := by norm_num
    obtain ⟨_, hS_right, _⟩ := neumann_series_inverse ((-t) • E) hnt
    have h1m : 1 - (-t) • E = 1 + t • E := by rw [neg_smul, sub_neg_eq_add]
    rw [h1m] at hS_right
    have hcomm_exp_E : Commute (matExp (-Yp t)) E :=
      (commute_matExp_right (hcomm_E t ht_abs).symm.neg_right).symm
    have hcomm_exp_S : Commute (matExp (-Yp t)) (∑' k : ℕ, ((-t) • E) ^ k) := by
      have hgeom : Summable (fun k : ℕ => ((-t) • E) ^ k) :=
        Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hnt)
          (norm_pow_matrix_le _)
      unfold Commute SemiconjBy
      rw [← (hgeom.hasSum.mul_left _).tsum_eq, ← (hgeom.hasSum.mul_right _).tsum_eq]
      refine tsum_congr fun k => ?_
      exact (hcomm_exp_E.smul_right (-t)).pow_right k
    have hzero : (-(E * ∑' k : ℕ, ((-t) • E) ^ k)) * matExp (-Yp t) * (1 + t • E) +
        matExp (-Yp t) * E = 0 := by
      have hswap : (E * ∑' k : ℕ, ((-t) • E) ^ k) * matExp (-Yp t) =
          matExp (-Yp t) * E * (∑' k : ℕ, ((-t) • E) ^ k) := by
        calc E * (∑' k : ℕ, ((-t) • E) ^ k) * matExp (-Yp t)
            = E * ((∑' k : ℕ, ((-t) • E) ^ k) * matExp (-Yp t)) := by rw [Matrix.mul_assoc]
          _ = E * (matExp (-Yp t) * ∑' k : ℕ, ((-t) • E) ^ k) := by rw [hcomm_exp_S.eq]
          _ = (E * matExp (-Yp t)) * ∑' k : ℕ, ((-t) • E) ^ k := by rw [Matrix.mul_assoc]
          _ = (matExp (-Yp t) * E) * ∑' k : ℕ, ((-t) • E) ^ k := by rw [hcomm_exp_E.eq]
      rw [Matrix.neg_mul, Matrix.neg_mul, hswap, Matrix.mul_assoc (matExp (-Yp t) * E),
        hS_right, Matrix.mul_one, neg_add_cancel]
    rw [hzero] at hmul_d
    exact hmul_d
  have hconst : φ 1 = φ 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := (1 : ℝ)) (f := φ) (f' := fun _ => (0 : Matrix κ κ ℂ))
      (fun t ht => hφ_deriv t (by simpa [Set.uIcc_of_le zero_le_one] using ht))
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  have hφ0 : φ 0 = 1 := by
    have hYp0 : Yp 0 = 0 := by
      simp [Yp, zero_pow (Nat.succ_ne_zero _)]
    simp [φ, hYp0, matExp, NormedSpace.exp_zero]
  have hφ1 : φ 1 = matExp (-Y) * (1 + E) := by
    have hYp1 : Yp 1 = Y := by simp [Yp, Y]
    simp [φ, hYp1]
  rw [hφ1, hφ0] at hconst
  calc matExp Y = matExp Y * 1 := (Matrix.mul_one _).symm
    _ = matExp Y * (matExp (-Y) * (1 + E)) := by rw [hconst]
    _ = (matExp Y * matExp (-Y)) * (1 + E) := by rw [Matrix.mul_assoc]
    _ = matExp (Y + -Y) * (1 + E) := by
        rw [← matExp_add_of_commute (Commute.refl Y).neg_right]
    _ = 1 * (1 + E) := by
        rw [add_neg_cancel, show matExp (0 : Matrix κ κ ℂ) = 1 from NormedSpace.exp_zero]
    _ = 1 + E := Matrix.one_mul _

/-- Entry-sum (`ℓ₁`) bound on the principal matrix logarithm `Y = ∑_{k ≥ 1} (-1)^{k-1}/k (M - 1)^k`:
if `∑_{u,v} ‖(M - 1) u v‖ ≤ δ ≤ 1/2`, then there exists `Y : Matrix κ κ ℂ` with
`matExp Y = M` and `∑ u, ∑ v, ‖Y u v‖ ≤ 2 * δ`. -/
theorem principal_log_entry_l1_bound
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℂ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ (1 : ℝ) / 2)
    (hM : ∑ u : κ, ∑ v : κ, ‖(M - 1) u v‖ ≤ δ) :
    ∃ Y : Matrix κ κ ℂ,
      matExp Y = M ∧
      (∑ u : κ, ∑ v : κ, ‖Y u v‖ ≤ 2 * δ) ∧
      ((M * Mᵀ = 1) → Yᵀ = -Y) := by
  let E : Matrix κ κ ℂ := M - 1
  have hE_l1 : entryL1 E ≤ δ := hM
  have hE_half : entryL1 E ≤ (1 : ℝ) / 2 := le_trans hE_l1 hδ
  let Y : Matrix κ κ ℂ := ∑' k : ℕ, logTerm E k
  have hY_l1 : entryL1 Y ≤ 2 * δ := logSeries_entryL1_le E δ hδ0 hδ hE_l1
  have hexp_Y : matExp Y = M := by
    have h := matExp_logSeries E hE_half
    simpa [Y, E] using h
  refine ⟨Y, hexp_Y, hY_l1, ?_⟩
  intro hMorth
  have hMorth' : Mᵀ * M = 1 := by
    have hdet : IsUnit M.det := by
      have h1 : M.det * Mᵀ.det = 1 := by
        rw [← Matrix.det_mul, hMorth, Matrix.det_one]
      exact isUnit_iff_exists_inv.mpr ⟨Mᵀ.det, h1⟩
    have hinv : M⁻¹ = Mᵀ := by
      calc M⁻¹ = M⁻¹ * (M * Mᵀ) := by rw [hMorth, Matrix.mul_one]
        _ = (M⁻¹ * M) * Mᵀ := by rw [Matrix.mul_assoc]
        _ = 1 * Mᵀ := by rw [Matrix.nonsing_inv_mul M hdet]
        _ = Mᵀ := Matrix.one_mul _
    rw [← hinv]
    exact Matrix.nonsing_inv_mul M hdet
  have hcomm_E_ET : Commute E Eᵀ := by
    unfold Commute SemiconjBy
    have h1 : E * Eᵀ = M * Mᵀ - M - Mᵀ + 1 := by
      simp only [E, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one]
      abel
    have h2 : Eᵀ * E = Mᵀ * M - Mᵀ - M + 1 := by
      simp only [E, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one]
      abel
    rw [h1, h2, hMorth, hMorth']
    abel
  have hsum_Y := summable_logTerm E hE_half
  have hsum_YT := summable_logTerm Eᵀ (by rw [entryL1_transpose]; exact hE_half)
  have hYT_series : Yᵀ = ∑' k : ℕ, logTerm Eᵀ k := by
    ext i j
    dsimp only [Y]
    rw [Matrix.transpose_apply, tsum_matrix_apply hsum_Y j i, tsum_matrix_apply hsum_YT i j]
    refine tsum_congr fun k => ?_
    simp only [logTerm, Matrix.smul_apply, smul_eq_mul]
    congr 1
    rw [← Matrix.transpose_pow, Matrix.transpose_apply]
  have hcomm_Y_YT : Commute Y Yᵀ := by
    have hcomm_E_YT : Commute E Yᵀ := by
      rw [hYT_series]
      unfold Commute SemiconjBy
      rw [← (hsum_YT.hasSum.mul_left E).tsum_eq, ← (hsum_YT.hasSum.mul_right E).tsum_eq]
      refine tsum_congr fun k => ?_
      simp only [logTerm, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      exact (hcomm_E_ET.pow_right (k + 1)).eq
    unfold Commute SemiconjBy
    rw [← (hsum_Y.hasSum.mul_right Yᵀ).tsum_eq, ← (hsum_Y.hasSum.mul_left Yᵀ).tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [logTerm, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    exact (hcomm_E_YT.pow_left (k + 1)).eq
  have hexp_sum : matExp (Y + Yᵀ) = 1 := by
    rw [matExp_add_of_commute hcomm_Y_YT, matExp_transpose, hexp_Y, hMorth]
  have hnorm_sum : opNorm (Y + Yᵀ) < 2 * Real.pi := by
    have hY_op : opNorm Y ≤ 1 := le_trans (opNorm_le_entryL1 Y) (by linarith)
    have hYT_op : opNorm Yᵀ ≤ 1 := by
      calc opNorm Yᵀ ≤ entryL1 Yᵀ := opNorm_le_entryL1 Yᵀ
        _ = entryL1 Y := entryL1_transpose Y
        _ ≤ 1 := by linarith
    have hsum_le : opNorm (Y + Yᵀ) ≤ 2 := by
      calc opNorm (Y + Yᵀ) ≤ opNorm Y + opNorm Yᵀ := norm_add_le Y Yᵀ
        _ ≤ 1 + 1 := add_le_add hY_op hYT_op
        _ = 2 := by norm_num
    linarith [Real.two_le_pi]
  have hZ0 := matExp_eq_one_imp_zero (Y + Yᵀ) hexp_sum hnorm_sum
  exact eq_neg_of_add_eq_zero_right hZ0

end PerturbedThermalTriviality
