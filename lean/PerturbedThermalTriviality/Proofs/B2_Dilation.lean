-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.MatrixBasics
public import PerturbedThermalTriviality.Proofs.MajoranaCAR
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 6.2 (Lemma 6.2): Quadratic Majorana KMS, Gaudin--Wick Theorem, and Exact Gaussian Stinespring Dilation

Proves all results of Section 6.2 of the paper:
1. Imaginary-time evolution `e^{s H₀} γ_a e^{-s H₀} = (e^{-s X} γ)_a` for quadratic `quadOp X`.
2. Gaudin's KMS proof of Fermionic Gaussian Wick's Theorem (`gaussian_wick_theorem`):
   for any Hermitian skew-symmetric `X` (`Xᴴ = X`, `Xᵀ = -X`), `ρ_X = gibbsState 1 (quadOp X)`
   has two-point matrix `W_X = 2 (1 + e^{-X})⁻¹ = 1 + tanh(X/2)` and every `n`-point correlation
   of linear Majorana operators equals the recursive Pfaffian `pfaffianList W_X L`.
3. Modular Hamiltonian identification: `fermPartialTrace hKT (gibbsState β sys.H0) = gibbsState 1 (quadOp X_K)`
   where `X_K = 2 atanh(G_KK)` with `opNorm G_KK ≤ tanh(β J / 2) < 1` and `opNorm X_K ≤ β J`.
4. Exact Gaussian Stinespring Dilation (Lemma 6.2(1)–(4)):
   `S_TK, S_K, B` are real; `B Bᵀ ≤ₗ 1`, `0 ≤ₗ C ≤ₗ 2(1 - B Bᵀ)`, `C + C̄ = 2(1 - B Bᵀ)`;
   normalized `C̃` defines a physical Gaussian density matrix `ρ_aux`, Hermitian operators
   `ψ_a` (`opNorm (ψ_a) ≤ 1`, `Tr(ψ_a ψ_b ρ_aux) = C_{ab}`), and `*`-homomorphism
   `ι : Cl(T) → Cl(K) ⊗_gr Cl(aux)` with `Φ(X) = Tr_aux(ι(X) ρ_aux)`.
5. Duplicated-field Pfaffian bound (needed in Lemma 6.5): for any real PSD `t : Matrix (Fin q) (Fin q) ℝ`
   with `t a a = 1` and any block assignment, `‖pfaffianList (t ⊗ C) L‖ ≤ 1`.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-- General quadratic Majorana operator `(1/4) ∑_{a,b} X_{ab} γ_a γ_b`. -/
noncomputable def quadOp {Λ : Finset Site} {k₀ : ℕ}
    (X : Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ) : ClOp Λ k₀ :=
  ((1 : ℂ) / 4) • ∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀,
    X a b • (majorana a * majorana b)

/-- Linear combination of Majorana operators `∑_a c_a γ_a`. -/
def linMajorana {Λ : Finset Site} {k₀ : ℕ} (c : MajoranaIdx Λ k₀ → ℂ) : ClOp Λ k₀ :=
  ∑ a : MajoranaIdx Λ k₀, c a • majorana a

/-- Recursive Pfaffian functional on a list of complex coefficient vectors with two-point matrix `W`:
`pfaffianList W [] = 1`, `pfaffianList W [_] = 0`, and
`pfaffianList W (c₀ :: cs) = ∑ j, (-1)^j * (c₀ ⬝ᵥ W *ᵥ cs[j]) * pfaffianList W (cs.eraseIdx j)`. -/
def pfaffianList {κ : Type*} [Fintype κ] (W : Matrix κ κ ℂ) : List (κ → ℂ) → ℂ
  | [] => 1
  | c₀ :: cs =>
    ∑ j : Fin cs.length,
      ((-1 : ℂ) ^ (j : ℕ)) * (c₀ ⬝ᵥ (W *ᵥ cs[j])) * pfaffianList W (cs.eraseIdx j)
termination_by L => L.length
decreasing_by
  simp_wf
  have : (cs.eraseIdx j.1).length = cs.length - 1 := List.length_eraseIdx_of_lt j.2
  omega

/-! ### Shared spectral, exponential, and trace helper lemmas -/

private lemma sum_norm_sq_eq_dotProduct_d {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℂ) :
    ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Complex.conj_mul']; push_cast; rfl

private lemma sum_norm_sq_mulVec_eq_d {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    ∑ i : ι, ‖(A *ᵥ v) i‖ ^ 2 = (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)).re := by
  have h1 : star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  rw [h1, ← sum_norm_sq_eq_dotProduct_d, Complex.ofReal_re]

private lemma opNorm_le_of_mulVec_sq_d {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : ι → ℂ, ∑ i : ι, ‖(A *ᵥ v) i‖ ^ 2 ≤ C ^ 2 * ∑ i : ι, ‖v i‖ ^ 2) :
    opNorm A ≤ C := by
  change ‖A‖ ≤ C
  rw [Matrix.l2_opNorm_def]
  change ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ C
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  have hx : ‖x‖ ^ 2 = ∑ i : ι, ‖x.ofLp i‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
  have hAx : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap x‖ ^ 2 =
      ∑ i : ι, ‖(A *ᵥ x.ofLp) i‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; rfl
  have hsq : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [hAx, mul_pow, hx]; exact h x.ofLp
  nlinarith [norm_nonneg ((Matrix.toEuclideanLin A).toContinuousLinearMap x),
    mul_nonneg hC (norm_nonneg x)]

private lemma opNorm_unitary_le_one_d {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) :
    opNorm U ≤ 1 := by
  apply opNorm_le_of_mulVec_sq_d U (by norm_num)
  intro v
  rw [sum_norm_sq_mulVec_eq_d, hU, Matrix.one_mulVec, ← sum_norm_sq_eq_dotProduct_d,
    Complex.ofReal_re]
  ring_nf; rfl

private lemma opNorm_diagonal_le_d {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i, ‖d i‖ ≤ C) :
    opNorm (Matrix.diagonal d) ≤ C := by
  apply opNorm_le_of_mulVec_sq_d (Matrix.diagonal d) hC
  intro v
  simp only [Matrix.mulVec_diagonal, norm_mul, mul_pow, Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  have hdi : ‖d i‖ ^ 2 ≤ C ^ 2 := by nlinarith [hd i, norm_nonneg (d i)]
  exact mul_le_mul_of_nonneg_right hdi (sq_nonneg _)

private lemma opNorm_unitary_conj_diagonal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hUU : Uᴴ * U = 1) (d : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i, ‖d i‖ ≤ C) :
    opNorm (U * Matrix.diagonal d * Uᴴ) ≤ C := by
  have hU1 : opNorm U ≤ 1 := opNorm_unitary_le_one_d hUU
  have hU1' : opNorm Uᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact hU1
  have hD : opNorm (Matrix.diagonal d) ≤ C := opNorm_diagonal_le_d d hC hd
  calc opNorm (U * Matrix.diagonal d * Uᴴ)
      ≤ opNorm (U * Matrix.diagonal d) * opNorm Uᴴ := opNorm_mul_le _ _
    _ ≤ (opNorm U * opNorm (Matrix.diagonal d)) * opNorm Uᴴ :=
        mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
    _ ≤ (1 * C) * 1 := by
        gcongr
        · exact opNorm_nonneg _
        · exact opNorm_nonneg _
    _ = C := by ring

private lemma hermitian_eigenvalue_abs_le_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i : ι) :
    |hH.eigenvalues i| ≤ opNorm H := by
  let eb := hH.eigenvectorBasis i
  have heb_norm : ‖eb‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  let LH : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    (Matrix.toEuclideanLin H).toContinuousLinearMap
  have hLH : LH eb = (hH.eigenvalues i : ℂ) • eb := by
    ext k
    exact congrFun (hH.mulVec_eigenvectorBasis i) k
  have hnormH : ‖LH‖ = opNorm H := by
    change ‖(Matrix.toEuclideanLin H).toContinuousLinearMap‖ = ‖H‖
    rw [Matrix.l2_opNorm_def]; rfl
  have hle := ContinuousLinearMap.le_opNorm LH eb
  rw [hLH, norm_smul, Complex.norm_real, Real.norm_eq_abs, heb_norm, mul_one, hnormH] at hle
  rwa [mul_one] at hle

private lemma hermitian_spectral_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    H = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
      (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
    hH.spectral_theorem

private lemma smul_unitary_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (U : Matrix ι ι ℂ) (d : ι → ℂ) :
    c • (U * Matrix.diagonal d * Uᴴ) = U * Matrix.diagonal (fun i => c * d i) * Uᴴ := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  rfl

private lemma exp_pi_apply_complex {ι : Type*} [Fintype ι]
    (d : ι → ℂ) (i : ι) :
    (NormedSpace.exp d : ι → ℂ) i = Complex.exp (d i) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : ι => ℂ) i) (continuous_apply i) d

private lemma unitary_conj_diagonal_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (d : ι → ℝ) :
    (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ).IsHermitian := by
  change (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ)ᴴ =
    U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  simp only [Matrix.diagonal_apply, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]

private lemma unitary_conj_diagonal_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hUU' : U * Uᴴ = 1)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ).PosDef := by
  have hD_pd : (Matrix.diagonal (fun i => (d i : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    exact Complex.pos_iff.mpr ⟨hd i, rfl⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨unitary_conj_diagonal_isHermitian U d, fun v hv => ?_⟩
  have hUv_ne : Uᴴ *ᵥ v ≠ 0 := by
    intro h0
    apply hv
    have : U *ᵥ (Uᴴ *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at this
    exact this.symm
  have hquad : star v ⬝ᵥ ((U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) *ᵥ v) =
      star (Uᴴ *ᵥ v) ⬝ᵥ (Matrix.diagonal (fun i => (d i : ℂ)) *ᵥ (Uᴴ *ᵥ v)) := by
    calc star v ⬝ᵥ ((U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) *ᵥ v)
        = star v ⬝ᵥ (U *ᵥ (Matrix.diagonal (fun i => (d i : ℂ)) *ᵥ (Uᴴ *ᵥ v))) := by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (star v ᵥ* U) ⬝ᵥ (Matrix.diagonal (fun i => (d i : ℂ)) *ᵥ (Uᴴ *ᵥ v)) :=
          Matrix.dotProduct_mulVec _ _ _
      _ = star (Uᴴ *ᵥ v) ⬝ᵥ (Matrix.diagonal (fun i => (d i : ℂ)) *ᵥ (Uᴴ *ᵥ v)) := by
          have hvec : star v ᵥ* U = star (Uᴴ *ᵥ v) := by
            conv_lhs => rw [← Matrix.conjTranspose_conjTranspose U]
            rw [Matrix.vecMul_conjTranspose, star_star]
          rw [hvec]
  rw [hquad]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hD_pd).2 hUv_ne

private lemma unitary_conj_diagonal_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hUU : Uᴴ * U = 1) (hUU' : U * Uᴴ = 1)
    {d : ι → ℂ} (hd : ∀ i, d i ≠ 0) :
    IsUnit (U * Matrix.diagonal d * Uᴴ).det ∧
    (U * Matrix.diagonal d * Uᴴ)⁻¹ = U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᴴ := by
  let A := U * Matrix.diagonal d * Uᴴ
  let B := U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᴴ
  have hAB : A * B = 1 := by
    calc A * B
        = U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal (fun i => (d i)⁻¹) * Uᴴ := by
          simp only [A, B, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹)) * Uᴴ := by
          rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (1 : Matrix ι ι ℂ) * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          simp only [Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with h
          · subst h; exact mul_inv_cancel₀ (hd i)
          · rfl
      _ = 1 := by rw [Matrix.mul_one, hUU']
  have hdet : IsUnit A.det := by
    have h1 : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)
  refine ⟨hdet, ?_⟩
  have hinv_l := Matrix.nonsing_inv_mul A hdet
  calc A⁻¹ = A⁻¹ * (A * B) := by rw [hAB, Matrix.mul_one]
    _ = (A⁻¹ * A) * B := by simp only [Matrix.mul_assoc]
    _ = B := by rw [hinv_l, Matrix.one_mul]

private lemma matExp_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (c : ℂ) :
    let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
    matExp (c • H) = U * Matrix.diagonal (fun i => Complex.exp (c * (hH.eigenvalues i : ℂ))) * Uᴴ := by
  intro U
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one
      (by rw [← Matrix.det_mul, hUU', Matrix.det_one]))
  have hU_inv : U⁻¹ = Uᴴ := by
    have hu : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU_unit
    calc U⁻¹ = U⁻¹ * (U * Uᴴ) := by rw [hUU', Matrix.mul_one]
      _ = (U⁻¹ * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = Uᴴ := by rw [Matrix.nonsing_inv_mul U hu, Matrix.one_mul]
  have hspec : H = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ :=
    hermitian_spectral_eq hH
  have hcH : c • H = U * Matrix.diagonal (fun i => c * (hH.eigenvalues i : ℂ)) * U⁻¹ := by
    rw [hU_inv]
    conv_lhs => rw [hspec]
    exact smul_unitary_conj_diagonal c U (fun i => (hH.eigenvalues i : ℂ))
  unfold matExp
  rw [hcH, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, hU_inv]
  congr 2
  ext i j
  simp only [Matrix.diagonal_apply]
  split_ifs
  · exact exp_pi_apply_complex _ i
  · rfl

private lemma matExp_add_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : Commute A B) :
    matExp (A + B) = matExp A * matExp B :=
  Matrix.exp_add_of_commute A B h

private lemma matExp_zero_eq {ι : Type*} [Fintype ι] [DecidableEq ι] :
    matExp (0 : Matrix ι ι ℂ) = 1 :=
  NormedSpace.exp_zero

private lemma matExp_mul_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    matExp A * matExp (-A) = 1 ∧ matExp (-A) * matExp A = 1 := by
  constructor
  · rw [← matExp_add_comm (Commute.neg_right (Commute.refl A)), add_neg_cancel, matExp_zero_eq]
  · rw [← matExp_add_comm (Commute.neg_left (Commute.refl A)), neg_add_cancel, matExp_zero_eq]

private lemma matExp_posDef_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (matExp H).PosDef := by
  have hspec := matExp_spectral hH 1
  simp only [one_smul, one_mul] at hspec
  rw [hspec]
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hdiag : (fun i => Complex.exp (hH.eigenvalues i : ℂ)) =
      (fun i => (Real.exp (hH.eigenvalues i) : ℂ)) := by
    ext i; exact (Complex.ofReal_exp _).symm
  rw [hdiag]
  exact unitary_conj_diagonal_posDef hUU' (fun i => Real.exp_pos _)

private lemma quadOp_comm_majorana {Λ : Finset Site} {k₀ : ℕ}
    {X : Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ}
    (hSkew : Xᵀ = -X) (c : MajoranaIdx Λ k₀) :
    quadOp X * majorana c - majorana c * quadOp X =
      -(∑ b : MajoranaIdx Λ k₀, X c b • majorana b) := by
  have hXsym : ∀ a b, X a b = -X b a := fun a b => by
    have := congrFun (congrFun hSkew b) a
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  have hterm : ∀ a b : MajoranaIdx Λ k₀,
      (majorana a * majorana b) * majorana c - majorana c * (majorana a * majorana b) =
        (if b = c then (2 : ℂ) • majorana a else 0) -
        (if a = c then (2 : ℂ) • majorana b else 0) := by
    intro a b
    have hbc := majorana_anticomm b c
    have hac := majorana_anticomm a c
    have h1 : majorana a * (majorana b * majorana c + majorana c * majorana b) -
        (majorana a * majorana c + majorana c * majorana a) * majorana b =
        (majorana a * majorana b) * majorana c - majorana c * (majorana a * majorana b) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
    rw [← h1, hbc, hac]
    split_ifs <;> simp
  unfold quadOp
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Matrix.smul_mul,
    Matrix.mul_smul, ← smul_sub]
  simp_rw [hterm]
  simp only [smul_sub, Finset.sum_sub_distrib]
  have hsum1 : (∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀,
      X a b • if b = c then (2 : ℂ) • majorana a else 0) =
      (2 : ℂ) • ∑ a : MajoranaIdx Λ k₀, X a c • majorana a := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro a _
    simp [Finset.sum_ite_eq', smul_smul, mul_comm]
  have hsum2 : (∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀,
      X a b • if a = c then (2 : ℂ) • majorana b else 0) =
      (2 : ℂ) • ∑ b : MajoranaIdx Λ k₀, X c b • majorana b := by
    rw [Finset.sum_comm, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro b _
    simp [Finset.sum_ite_eq', smul_smul, mul_comm]
  rw [hsum1, hsum2]
  have hneg1 : (∑ a : MajoranaIdx Λ k₀, X a c • majorana a) =
      -(∑ b : MajoranaIdx Λ k₀, X c b • majorana b) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro b _
    rw [hXsym b c, neg_smul]
  rw [hneg1, smul_neg, smul_neg, smul_smul, ← neg_smul, sub_eq_add_neg,
    ← neg_smul, ← add_smul]
  norm_num

/-- Imaginary-time conjugation of a Majorana operator by `quadOp X` (`Xᵀ = -X`). -/
theorem quadOp_conj_majorana {Λ : Finset Site} {k₀ : ℕ}
    {X : Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ}
    (hSkew : Xᵀ = -X) (s : ℂ) (a : MajoranaIdx Λ k₀) :
    matExp (s • quadOp X) * majorana a * matExp ((-s) • quadOp X) =
      ∑ b : MajoranaIdx Λ k₀, (matExp ((-s) • X) a b) • majorana b := by
  let H : ClOp Λ k₀ := s • quadOp X
  let Y : Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ := s • X
  have hcomm : ∀ c : MajoranaIdx Λ k₀,
      H * majorana c - majorana c * H = -(∑ b, Y c b • majorana b) := by
    intro c
    simp only [H, Y, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.smul_apply, smul_eq_mul]
    rw [quadOp_comm_majorana hSkew c, smul_neg, Finset.smul_sum]
    congr 1; apply Finset.sum_congr rfl; intro b _; rw [smul_smul]
  let L : ℝ → ClOp Λ k₀ := fun t => matExp (t • (-H))
  let R : ℝ → ClOp Λ k₀ := fun t => matExp (t • H)
  let M : ℝ → ClOp Λ k₀ := fun t => ∑ b, (matExp (t • (-Y)) a b) • majorana b
  let F : ℝ → ClOp Λ k₀ := fun t => L t * M t * R t
  have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := by
    intro t
    have hL : HasDerivAt L (L t * (-H)) t := hasDerivAt_exp_smul_const (-H) t
    have hR : HasDerivAt R (H * R t) t := hasDerivAt_exp_smul_const' H t
    have hE : HasDerivAt (fun u : ℝ => matExp (u • (-Y))) (matExp (t • (-Y)) * (-Y)) t :=
      hasDerivAt_exp_smul_const (-Y) t
    let evalCLM : Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ →L[ℝ] ClOp Λ k₀ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A => ∑ b, A a b • majorana b
          map_add' := fun A B => by
            simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun r A => by
            simp only [Matrix.smul_apply, RingHom.id_apply, Finset.smul_sum]
            apply Finset.sum_congr rfl; intro b _
            rw [← smul_assoc, Complex.real_smul] }
    have hM_raw : HasDerivAt M (∑ b, ((matExp (t • (-Y)) * (-Y)) a b) • majorana b) t :=
      evalCLM.hasFDerivAt.comp_hasDerivAt t hE
    have hM_eq : (∑ b, ((matExp (t • (-Y)) * (-Y)) a b) • majorana b) = H * M t - M t * H := by
      calc ∑ b, ((matExp (t • (-Y)) * (-Y)) a b) • majorana b
          = ∑ b, (∑ c, matExp (t • (-Y)) a c * (-Y c b)) • majorana b := by
            apply Finset.sum_congr rfl; intro b _; simp [Matrix.mul_apply]
        _ = ∑ c, matExp (t • (-Y)) a c • (-(∑ b, Y c b • majorana b)) := by
            simp_rw [Finset.sum_smul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro c _
            rw [smul_neg, ← Finset.sum_neg_distrib, Finset.smul_sum]
            apply Finset.sum_congr rfl; intro b _
            rw [mul_neg, neg_smul, smul_neg, smul_smul]
        _ = ∑ c, matExp (t • (-Y)) a c • (H * majorana c - majorana c * H) := by
            apply Finset.sum_congr rfl; intro c _; rw [hcomm c]
        _ = H * M t - M t * H := by
            simp only [M, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
              Matrix.mul_smul, Matrix.smul_mul]
    rw [hM_eq] at hM_raw
    have hF_d : HasDerivAt F
        (((L t * (-H)) * M t + L t * (H * M t - M t * H)) * R t + (L t * M t) * (H * R t)) t :=
      ((hL.mul hM_raw).mul hR)
    have hzero : ((L t * (-H)) * M t + L t * (H * M t - M t * H)) * R t +
        (L t * M t) * (H * R t) = 0 := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.add_mul, Matrix.mul_assoc]
      abel
    rw [hzero] at hF_d
    exact hF_d
  have hF_const : F 1 = F 0 :=
    is_const_of_deriv_eq_zero (fun t => (hF_deriv t).differentiableAt)
      (fun t => (hF_deriv t).deriv) 1 0
  have hF0 : F 0 = majorana a := by
    simp only [F, L, R, M, zero_smul, matExp_zero_eq, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hF1 : matExp (-H) * (∑ b, (matExp (-Y) a b) • majorana b) * matExp H = majorana a := by
    simpa only [F, L, R, M, one_smul, hF0] using hF_const
  obtain ⟨hH_ri, hH_li⟩ := matExp_mul_neg H
  have hnegH : (-s) • quadOp X = -H := by simp [H, neg_smul]
  have hnegY : (-s) • X = -Y := by simp [Y, neg_smul]
  rw [hnegH, hnegY]
  calc matExp H * majorana a * matExp (-H)
      = matExp H * (matExp (-H) * (∑ b, (matExp (-Y) a b) • majorana b) * matExp H) * matExp (-H) := by
        rw [hF1]
    _ = (matExp H * matExp (-H)) * (∑ b, (matExp (-Y) a b) • majorana b) * (matExp H * matExp (-H)) := by
        simp only [Matrix.mul_assoc]
    _ = ∑ b, (matExp (-Y) a b) • majorana b := by rw [hH_ri, Matrix.one_mul, Matrix.mul_one]

/-! ### Helper lemmas for Gaudin's KMS proof of Wick's theorem -/

private lemma quadOp_isHermitian {Λ : Finset Site} {k₀ : ℕ}
    {X : Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ}
    (hHerm : X.IsHermitian) :
    (quadOp X).IsHermitian := by
  change (quadOp X)ᴴ = quadOp X
  unfold quadOp
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hsc : star ((1 : ℂ) / 4) = (1 : ℂ) / 4 := by simp
  rw [hsc]
  congr 1
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    (majorana_isHermitian _).eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  have hba : star (X a b) = X b a := congrFun (congrFun hHerm.eq b) a
  rw [hba]

private lemma quadOp_isParityEven {Λ : Finset Site} {k₀ : ℕ}
    (X : Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ) :
    IsParityEven (quadOp X) := by
  unfold IsParityEven quadOp
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have ha := (parityOp_props a).2.2
  have hb := (parityOp_props b).2.2
  calc parityOp * (majorana a * majorana b)
      = (parityOp * majorana a) * majorana b := (Matrix.mul_assoc _ _ _).symm
    _ = -(majorana a * (parityOp * majorana b)) := by rw [ha, Matrix.neg_mul, Matrix.mul_assoc]
    _ = majorana a * majorana b * parityOp := by rw [hb, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

private lemma isParityEven_matExp {Λ : Finset Site} {k₀ : ℕ}
    {A : ClOp Λ k₀} (hA : IsParityEven A) :
    IsParityEven (matExp A) := by
  have hP2 : (parityOp (Λ := Λ) (k₀ := k₀)) * parityOp = 1 := by
    by_cases hne : Nonempty (MajoranaIdx Λ k₀)
    · exact (parityOp_props (Classical.arbitrary _)).2.1
    · ext σ τ
      simp only [parityOp, Matrix.mul_apply, Matrix.one_apply]
      have hsub : ∀ p : FermPairIdx Λ k₀, False := fun p => hne ⟨(p, 0)⟩
      have hemp : (Finset.univ : Finset (FermPairIdx Λ k₀)) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun p _ => hsub p
      simp [hemp]
  have hP_unit : IsUnit (parityOp (Λ := Λ) (k₀ := k₀)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one
      (by rw [← Matrix.det_mul, hP2, Matrix.det_one]))
  have hP_inv : (parityOp (Λ := Λ) (k₀ := k₀))⁻¹ = parityOp := by
    have hu : IsUnit (parityOp (Λ := Λ) (k₀ := k₀)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hP_unit
    calc (parityOp (Λ := Λ) (k₀ := k₀))⁻¹
        = parityOp⁻¹ * (parityOp * parityOp) := by rw [hP2, Matrix.mul_one]
      _ = (parityOp⁻¹ * parityOp) * parityOp := by simp only [Matrix.mul_assoc]
      _ = parityOp := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hconj : parityOp * A * parityOp⁻¹ = A := by
    rw [hP_inv, hA, Matrix.mul_assoc, hP2, Matrix.mul_one]
  unfold IsParityEven matExp
  have heq : parityOp * NormedSpace.exp A * parityOp⁻¹ = NormedSpace.exp A := by
    rw [← Matrix.exp_conj _ _ hP_unit, hconj]
  rw [hP_inv] at heq
  calc parityOp * NormedSpace.exp A
      = (parityOp * NormedSpace.exp A * parityOp) * parityOp := by
        rw [Matrix.mul_assoc, hP2, Matrix.mul_one]
    _ = NormedSpace.exp A * parityOp := by rw [heq]

private lemma parityOp_sq_clOp {Λ : Finset Site} {k₀ : ℕ} :
    (parityOp (Λ := Λ) (k₀ := k₀)) * parityOp = 1 := by
  by_cases hne : Nonempty (MajoranaIdx Λ k₀)
  · exact (parityOp_props (Classical.arbitrary _)).2.1
  · ext σ τ
    simp only [parityOp, Matrix.mul_apply, Matrix.one_apply]
    have hemp : (Finset.univ : Finset (FermPairIdx Λ k₀)) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun p _ => hne ⟨(p, 0)⟩
    simp [hemp]

private lemma parityOp_mul_linMajorana {Λ : Finset Site} {k₀ : ℕ}
    (c : MajoranaIdx Λ k₀ → ℂ) :
    parityOp * linMajorana c = -(linMajorana c * parityOp) := by
  unfold linMajorana
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro a _
  rw [(parityOp_props a).2.2, smul_neg]

private lemma parityOp_mul_foldr_linMajorana {Λ : Finset Site} {k₀ : ℕ}
    (L : List (MajoranaIdx Λ k₀ → ℂ)) :
    parityOp * L.foldr (fun c acc => linMajorana c * acc) 1 =
      ((-1 : ℂ) ^ L.length) • (L.foldr (fun c acc => linMajorana c * acc) 1 * parityOp) := by
  induction L with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldr_cons, List.length_cons, pow_succ']
    calc parityOp * (linMajorana c * cs.foldr (fun c acc => linMajorana c * acc) 1)
        = (parityOp * linMajorana c) * cs.foldr (fun c acc => linMajorana c * acc) 1 := by
          simp only [Matrix.mul_assoc]
      _ = -(linMajorana c * (parityOp * cs.foldr (fun c acc => linMajorana c * acc) 1)) := by
          rw [parityOp_mul_linMajorana, Matrix.neg_mul, Matrix.mul_assoc]
      _ = ((-1 : ℂ) * (-1 : ℂ) ^ cs.length) •
          (linMajorana c * cs.foldr (fun c acc => linMajorana c * acc) 1 * parityOp) := by
          rw [ih, Matrix.mul_smul, Matrix.mul_assoc, ← neg_smul, neg_one_mul]

private lemma trace_even_mul_odd_linMajorana {Λ : Finset Site} {k₀ : ℕ}
    {ρ : ClOp Λ k₀} (hEven : IsParityEven ρ)
    (L : List (MajoranaIdx Λ k₀ → ℂ)) (hOdd : Odd L.length) :
    (ρ * L.foldr (fun c acc => linMajorana c * acc) 1).trace = 0 := by
  let A := L.foldr (fun c acc => linMajorana c * acc) 1
  have hP2 : (parityOp (Λ := Λ) (k₀ := k₀)) * parityOp = 1 := parityOp_sq_clOp
  have h1 : (ρ * A).trace = -(ρ * A).trace := by
    calc (ρ * A).trace
        = ((parityOp * parityOp) * (ρ * A)).trace := by rw [hP2, Matrix.one_mul]
      _ = (parityOp * (ρ * A) * parityOp).trace := by
          rw [Matrix.mul_assoc parityOp parityOp, Matrix.trace_mul_comm parityOp (parityOp * (ρ * A))]
      _ = (ρ * (parityOp * A) * parityOp).trace := by
          rw [← Matrix.mul_assoc parityOp ρ, hEven]; simp only [Matrix.mul_assoc]
      _ = (ρ * (((-1 : ℂ) ^ L.length) • (A * parityOp)) * parityOp).trace := by
          rw [parityOp_mul_foldr_linMajorana]
      _ = ((-1 : ℂ) ^ L.length) * (ρ * A * (parityOp * parityOp)).trace := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
            Matrix.mul_assoc]
      _ = -(ρ * A).trace := by
          rw [hP2, Matrix.mul_one, hOdd.neg_one_pow, neg_one_mul]
  have h2 : (2 : ℂ) * (ρ * A).trace = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma pfaffianList_odd {κ : Type*} [Fintype κ]
    (W : Matrix κ κ ℂ) :
    ∀ (n : ℕ) (L : List (κ → ℂ)), L.length = n → Odd n → pfaffianList W L = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L hlen hOdd
    cases L with
    | nil => simp at hlen; subst hlen; exact absurd hOdd (by decide)
    | cons c₀ cs =>
      rw [pfaffianList]
      apply Finset.sum_eq_zero
      intro j _
      have hlen_j : (cs.eraseIdx j.1).length = cs.length - 1 := List.length_eraseIdx_of_lt j.2
      have hlt : (cs.eraseIdx j.1).length < n := by simp at hlen; omega
      have hOdd_j : Odd (cs.eraseIdx j.1).length := by
        rcases hOdd with ⟨k, hk⟩
        simp only [List.length_cons] at hlen
        have hj := j.2
        exact ⟨k - 1, by omega⟩
      rw [ih _ hlt _ rfl hOdd_j, mul_zero]

private lemma linMajorana_anticomm {Λ : Finset Site} {k₀ : ℕ}
    (d c : MajoranaIdx Λ k₀ → ℂ) :
    linMajorana d * linMajorana c + linMajorana c * linMajorana d =
      ((2 : ℂ) * (d ⬝ᵥ c)) • (1 : ClOp Λ k₀) := by
  unfold linMajorana
  have h1 : (∑ a : MajoranaIdx Λ k₀, d a • majorana a) * (∑ b, c b • majorana b) =
      ∑ a, ∑ b, (d a * c b) • (majorana a * majorana b) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h2 : (∑ b : MajoranaIdx Λ k₀, c b • majorana b) * (∑ a, d a • majorana a) =
      ∑ a, ∑ b, (d a * c b) • (majorana b * majorana a) := by
    rw [Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a b => (d a * c b) • (majorana b * majorana a))]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hinner : ∀ a : MajoranaIdx Λ k₀,
      (∑ b, (d a * c b) • (majorana a * majorana b)) +
      (∑ b, (d a * c b) • (majorana b * majorana a)) =
      ((2 : ℂ) * (d a * c a)) • (1 : ClOp Λ k₀) := by
    intro a
    rw [← Finset.sum_add_distrib]
    have hstep : ∀ b, (d a * c b) • (majorana a * majorana b) +
        (d a * c b) • (majorana b * majorana a) =
        if a = b then ((2 : ℂ) * (d a * c b)) • (1 : ClOp Λ k₀) else 0 := by
      intro b
      rw [← smul_add, majorana_anticomm a b]
      split_ifs <;> simp [smul_smul, mul_comm]
    simp_rw [hstep]
    simp [Finset.sum_ite_eq]
  simp_rw [hinner, ← Finset.sum_smul, dotProduct, Finset.mul_sum]

private lemma linMajorana_comm_foldr {Λ : Finset Site} {k₀ : ℕ}
    (d : MajoranaIdx Λ k₀ → ℂ) (cs : List (MajoranaIdx Λ k₀ → ℂ)) :
    linMajorana d * cs.foldr (fun c acc => linMajorana c * acc) 1 -
      ((-1 : ℂ) ^ cs.length) • (cs.foldr (fun c acc => linMajorana c * acc) 1 * linMajorana d) =
    ∑ j : Fin cs.length,
      ((-1 : ℂ) ^ (j : ℕ) * ((2 : ℂ) * (d ⬝ᵥ cs[j]))) •
        (cs.eraseIdx j).foldr (fun c acc => linMajorana c * acc) 1 := by
  induction cs with
  | nil =>
    simp only [List.foldr_nil, List.length_nil, pow_zero, one_smul, Matrix.mul_one, Matrix.one_mul,
      sub_self, Finset.univ_eq_empty, Finset.sum_empty]
  | cons c₁ cs' ih =>
    simp only [List.foldr_cons, List.length_cons]
    let P := cs'.foldr (fun c acc => linMajorana c * acc) 1
    have hanti := linMajorana_anticomm d c₁
    have hswap : linMajorana d * (linMajorana c₁ * P) =
        ((2 : ℂ) * (d ⬝ᵥ c₁)) • P - linMajorana c₁ * (linMajorana d * P) := by
      calc linMajorana d * (linMajorana c₁ * P)
          = (linMajorana d * linMajorana c₁ + linMajorana c₁ * linMajorana d) * P -
            linMajorana c₁ * (linMajorana d * P) := by
            simp only [Matrix.add_mul, Matrix.mul_assoc]; abel
        _ = ((2 : ℂ) * (d ⬝ᵥ c₁)) • P - linMajorana c₁ * (linMajorana d * P) := by
            rw [hanti, Matrix.smul_mul, Matrix.one_mul]
    have hlhs : linMajorana d * (linMajorana c₁ * P) -
        ((-1 : ℂ) ^ (cs'.length + 1)) • (linMajorana c₁ * P * linMajorana d) =
        ((2 : ℂ) * (d ⬝ᵥ c₁)) • P -
        linMajorana c₁ * (linMajorana d * P - ((-1 : ℂ) ^ cs'.length) • (P * linMajorana d)) := by
      rw [hswap, pow_succ', Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc]
      have hsc : ((-1 : ℂ) * (-1 : ℂ) ^ cs'.length) • (linMajorana c₁ * (P * linMajorana d)) =
          - (((-1 : ℂ) ^ cs'.length) • (linMajorana c₁ * (P * linMajorana d))) := by
        rw [neg_one_mul, neg_smul]
      rw [hsc]; abel
    rw [hlhs, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, List.eraseIdx_zero,
      List.tail_cons, Fin.val_succ, List.eraseIdx_cons_succ, List.foldr_cons]
    have htail : -(linMajorana c₁ * ∑ j : Fin cs'.length,
        ((-1 : ℂ) ^ (j : ℕ) * ((2 : ℂ) * (d ⬝ᵥ cs'[j]))) •
          (cs'.eraseIdx j).foldr (fun c acc => linMajorana c * acc) 1) =
        ∑ j : Fin cs'.length,
          ((-1 : ℂ) ^ ((j : ℕ) + 1) * ((2 : ℂ) * (d ⬝ᵥ cs'[j]))) •
            (linMajorana c₁ * (cs'.eraseIdx j).foldr (fun c acc => linMajorana c * acc) 1) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [Matrix.mul_smul, ← neg_smul, pow_succ']
      congr 1; ring
    rw [sub_eq_add_neg, htail]
    rfl

/-- For any Hermitian skew-symmetric `X` (`Xᴴ = X`, `Xᵀ = -X`), `gibbsState 1 (quadOp X)` is a
strictly positive parity-even density matrix whose two-point matrix is `W_X = 2 • (1 + matExp (-X))⁻¹`
and whose multi-point expectations satisfy Gaudin's Fermionic Gaussian Wick's Theorem. -/
theorem gaussian_wick_theorem {Λ : Finset Site} {k₀ : ℕ}
    {X : Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ}
    (hHerm : X.IsHermitian) (hSkew : Xᵀ = -X) :
    let ρ := gibbsState 1 (quadOp X)
    let E := matExp (-X)
    let W := (2 : ℂ) • (1 + E)⁻¹
    ρ.PosDef ∧ IsDensityMat ρ ∧ IsParityEven ρ ∧
    IsUnit (1 + E).det ∧
    W.PosSemidef ∧ opNorm W ≤ 2 ∧
    (∀ L : List (MajoranaIdx Λ k₀ → ℂ),
      (ρ * L.foldr (fun c acc => linMajorana c * acc) 1).trace = pfaffianList W L) := by
  intro ρ E W
  let H := quadOp X
  have hH_herm : H.IsHermitian := quadOp_isHermitian hHerm
  have hH_even : IsParityEven H := quadOp_isParityEven X
  have hnegH_herm : (-H).IsHermitian := by
    change (-H)ᴴ = -H; rw [Matrix.conjTranspose_neg, hH_herm.eq]
  have hgU_eq : gibbsUnnorm 1 H = matExp (-H) := by
    unfold gibbsUnnorm; simp
  have hgU_pd : (gibbsUnnorm 1 H).PosDef := by
    rw [hgU_eq]; exact matExp_posDef_of_isHermitian hnegH_herm
  have hgU_even : IsParityEven (gibbsUnnorm 1 H) := by
    rw [hgU_eq]
    apply isParityEven_matExp
    unfold IsParityEven at hH_even ⊢
    rw [Matrix.mul_neg, Matrix.neg_mul, hH_even]
  have hZ_pos : 0 < (gibbsUnnorm 1 H).trace.re ∧ (gibbsUnnorm 1 H).trace.im = 0 := by
    have hdiag : ∀ σ : FockBasis Λ k₀,
        0 < (gibbsUnnorm 1 H σ σ).re ∧ (gibbsUnnorm 1 H σ σ).im = 0 := by
      intro σ
      have he : (Pi.single σ (1 : ℂ) : FockBasis Λ k₀ → ℂ) ≠ 0 := by
        intro h0; have := congrFun h0 σ; simp at this
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hgU_pd).2 he
      have hval : star (Pi.single σ (1 : ℂ)) ⬝ᵥ (gibbsUnnorm 1 H *ᵥ Pi.single σ (1 : ℂ)) =
          gibbsUnnorm 1 H σ σ := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hval, Complex.pos_iff] at hpos
      exact ⟨hpos.1, hpos.2.symm⟩
    have hσ₀ : FockBasis Λ k₀ := fun _ => false
    have hre : 0 < (gibbsUnnorm 1 H).trace.re := by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      exact lt_of_lt_of_le (hdiag hσ₀).1
        (Finset.single_le_sum (f := fun σ => (gibbsUnnorm 1 H σ σ).re)
          (fun σ _ => le_of_lt (hdiag σ).1) (Finset.mem_univ hσ₀))
    have him : (gibbsUnnorm 1 H).trace.im = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
      exact Finset.sum_eq_zero fun σ _ => (hdiag σ).2
    exact ⟨hre, him⟩
  have hZ_ne : (gibbsUnnorm 1 H).trace ≠ 0 := by
    intro h0; rw [h0] at hZ_pos; simp at hZ_pos
  have hZ_inv_pos : 0 < ((gibbsUnnorm 1 H).trace)⁻¹ := by
    have hZ_eq : (gibbsUnnorm 1 H).trace = ((gibbsUnnorm 1 H).trace.re : ℂ) :=
      Complex.ext rfl hZ_pos.2
    rw [hZ_eq, ← Complex.ofReal_inv, Complex.pos_iff]
    exact ⟨inv_pos.mpr hZ_pos.1, rfl⟩
  have hρ_pd : ρ.PosDef := by
    show (((gibbsUnnorm 1 H).trace)⁻¹ • gibbsUnnorm 1 H).PosDef
    have hsc_re : 0 < ((gibbsUnnorm 1 H).trace)⁻¹.re := (Complex.pos_iff.mp hZ_inv_pos).1
    have hsc_im : ((gibbsUnnorm 1 H).trace)⁻¹.im = 0 := (Complex.pos_iff.mp hZ_inv_pos).2.symm
    have hsc_eq : ((gibbsUnnorm 1 H).trace)⁻¹ = (((gibbsUnnorm 1 H).trace)⁻¹.re : ℂ) :=
      Complex.ext rfl hsc_im
    rw [hsc_eq, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · change ((((gibbsUnnorm 1 H).trace)⁻¹.re : ℂ) • gibbsUnnorm 1 H)ᴴ = _
      rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, hgU_pd.isHermitian.eq]
    · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hv_pos := (Matrix.posDef_iff_dotProduct_mulVec.mp hgU_pd).2 hv
      rw [Complex.pos_iff] at hv_pos ⊢
      refine ⟨?_, ?_⟩
      · rw [Complex.mul_re, ← hv_pos.2, mul_zero, sub_zero]
        exact mul_pos hsc_re hv_pos.1
      · rw [Complex.mul_im, ← hv_pos.2, mul_zero, zero_add, Complex.ofReal_im, zero_mul]
  have hρ_dens : IsDensityMat ρ := by
    refine ⟨hρ_pd.posSemidef, ?_⟩
    simp only [ρ, gibbsState, Matrix.trace_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hZ_ne
  have hρ_even : IsParityEven ρ := by
    unfold IsParityEven
    simp only [ρ, gibbsState, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
  -- Spectral analysis of `E = matExp (-X)` and `W = 2 • (1 + E)⁻¹`
  let U : Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ :=
    (hHerm.eigenvectorUnitary : Matrix _ _ ℂ)
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  have hE_spec : E = U * Matrix.diagonal (fun i => (Real.exp (-hHerm.eigenvalues i) : ℂ)) * Uᴴ := by
    have hs := matExp_spectral hHerm (-1)
    simp only [neg_one_smul, neg_one_mul] at hs
    rw [show E = matExp (-X) from rfl, hs]
    congr 2; ext i j
    simp only [Matrix.diagonal_apply]
    split_ifs
    · rw [← Complex.ofReal_neg, Complex.ofReal_exp]
    · rfl
  have h1E_spec : 1 + E =
      U * Matrix.diagonal (fun i => ((1 + Real.exp (-hHerm.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
    rw [hE_spec]
    calc 1 + U * Matrix.diagonal (fun i => (Real.exp (-hHerm.eigenvalues i) : ℂ)) * Uᴴ
        = U * (1 : Matrix _ _ ℂ) * Uᴴ +
          U * Matrix.diagonal (fun i => (Real.exp (-hHerm.eigenvalues i) : ℂ)) * Uᴴ := by
          rw [Matrix.mul_one, hUU']
      _ = U * (1 + Matrix.diagonal (fun i => (Real.exp (-hHerm.eigenvalues i) : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_add, Matrix.add_mul]
      _ = U * Matrix.diagonal (fun i => ((1 + Real.exp (-hHerm.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
          congr 2; ext i j
          simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, Complex.ofReal_add,
            Complex.ofReal_one]
          split_ifs <;> simp
  have h1E_inv_spec := unitary_conj_diagonal_inv hUU hUU'
    (d := fun i => ((1 + Real.exp (-hHerm.eigenvalues i) : ℝ) : ℂ))
    (fun i => by
      exact_mod_cast (ne_of_gt (add_pos zero_lt_one (Real.exp_pos _))))
  rw [← h1E_spec] at h1E_inv_spec
  obtain ⟨h1E_det, h1E_inv⟩ := h1E_inv_spec
  have hW_spec : W =
      U * Matrix.diagonal (fun i => ((2 / (1 + Real.exp (-hHerm.eigenvalues i)) : ℝ) : ℂ)) * Uᴴ := by
    simp only [W, h1E_inv]
    rw [smul_unitary_conj_diagonal]
    congr 2; ext i j
    simp only [Matrix.diagonal_apply]
    split_ifs
    · push_cast; ring
    · rfl
  have hW_pd : W.PosDef := by
    rw [hW_spec]
    exact unitary_conj_diagonal_posDef hUU' fun i =>
      div_pos (by norm_num) (add_pos zero_lt_one (Real.exp_pos _))
  have hW_norm : opNorm W ≤ 2 := by
    rw [hW_spec]
    apply opNorm_unitary_conj_diagonal_le hUU _ (by norm_num)
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < 1 + Real.exp (-hHerm.eigenvalues i) := add_pos zero_lt_one (Real.exp_pos _)
    have hgt1 : 1 ≤ 1 + Real.exp (-hHerm.eigenvalues i) := by linarith [Real.exp_pos (-hHerm.eigenvalues i)]
    have hdiv_pos : 0 ≤ 2 / (1 + Real.exp (-hHerm.eigenvalues i)) := div_nonneg (by norm_num) (le_of_lt hpos)
    rw [abs_of_nonneg hdiv_pos]
    exact (div_le_iff₀ hpos).mpr (by linarith)
  refine ⟨hρ_pd, hρ_dens, hρ_even, h1E_det, hW_pd.posSemidef, hW_norm, ?_⟩
  -- Gaudin's KMS induction on `L.length`
  have hWick : ∀ (n : ℕ) (L : List (MajoranaIdx Λ k₀ → ℂ)), L.length = n →
      (ρ * L.foldr (fun c acc => linMajorana c * acc) 1).trace = pfaffianList W L := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro L hlen
      cases L with
      | nil =>
        simp only [List.foldr_nil, Matrix.mul_one, pfaffianList]
        exact hρ_dens.2
      | cons c₀ cs =>
        by_cases hOdd : Odd (c₀ :: cs).length
        · rw [trace_even_mul_odd_linMajorana hρ_even (c₀ :: cs) hOdd,
            pfaffianList_odd W _ (c₀ :: cs) rfl hOdd]
        · have hEven : Even (c₀ :: cs).length := Nat.not_odd_iff_even.mp hOdd
          have hcs_odd : Odd cs.length := by
            rcases hEven with ⟨k, hk⟩
            simp only [List.length_cons] at hk
            exact ⟨k - 1, by omega⟩
          let P := cs.foldr (fun c acc => linMajorana c * acc) 1
          let d : MajoranaIdx Λ k₀ → ℂ := ((1 + E)⁻¹)ᵀ *ᵥ c₀
          -- Show `(1 + Eᵀ) *ᵥ d = c₀`
          have h1E_ri : (1 + E) * (1 + E)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 + E) h1E_det
          have hd_eq : (1 + Eᵀ) *ᵥ d = c₀ := by
            have h1ET : 1 + Eᵀ = (1 + E)ᵀ := by rw [Matrix.transpose_add, Matrix.transpose_one]
            have hmul : (1 + Eᵀ) * ((1 + E)⁻¹)ᵀ = 1 := by
              rw [h1ET, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul (1 + E) h1E_det,
                Matrix.transpose_one]
            simp only [d, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
          -- KMS identity: `Tr(ρ * P * linMajorana d) = Tr(ρ * linMajorana (Eᵀ *ᵥ d) * P)`
          have hKMS : (ρ * (P * linMajorana d)).trace =
              (ρ * (linMajorana (Eᵀ *ᵥ d) * P)).trace := by
            have hconj_lin : matExp H * linMajorana d * matExp (-H) =
                linMajorana (Eᵀ *ᵥ d) := by
              unfold linMajorana
              simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
              have hstep : ∀ a, d a • (matExp H * majorana a * matExp (-H)) =
                  ∑ b, (d a * E a b) • majorana b := by
                intro a
                have hq := quadOp_conj_majorana hSkew 1 a
                simp only [one_smul, neg_one_smul] at hq
                rw [hq, Finset.smul_sum]
                apply Finset.sum_congr rfl; intro b _
                rw [smul_smul]
              simp_rw [hstep]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro b _
              rw [← Finset.sum_smul]
              congr 1
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
              apply Finset.sum_congr rfl; intro a _; ring
            obtain ⟨hH_ri, hH_li⟩ := matExp_mul_neg H
            calc (ρ * (P * linMajorana d)).trace
                = (linMajorana d * (ρ * P)).trace := by
                  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (ρ * P) (linMajorana d)]
              _ = (((gibbsUnnorm 1 H).trace)⁻¹ • (linMajorana d * (matExp (-H) * P))).trace := by
                  show (linMajorana d * ((((gibbsUnnorm 1 H).trace)⁻¹ • gibbsUnnorm 1 H) * P)).trace = _
                  rw [hgU_eq, Matrix.smul_mul, Matrix.mul_smul]
              _ = (((gibbsUnnorm 1 H).trace)⁻¹ •
                  (matExp (-H) * (matExp H * linMajorana d * matExp (-H)) * P)).trace := by
                  congr 2
                  calc linMajorana d * (matExp (-H) * P)
                      = (matExp (-H) * matExp H) * linMajorana d * matExp (-H) * P := by
                        rw [hH_li, Matrix.one_mul]; simp only [Matrix.mul_assoc]
                    _ = matExp (-H) * (matExp H * linMajorana d * matExp (-H)) * P := by
                        simp only [Matrix.mul_assoc]
              _ = (ρ * (linMajorana (Eᵀ *ᵥ d) * P)).trace := by
                  rw [hconj_lin]
                  show _ = (((((gibbsUnnorm 1 H).trace)⁻¹ • gibbsUnnorm 1 H)) *
                    (linMajorana (Eᵀ *ᵥ d) * P)).trace
                  rw [hgU_eq, Matrix.smul_mul, Matrix.mul_assoc]
          -- Anticommutator expansion
          have hcomm := linMajorana_comm_foldr d cs
          rw [hcs_odd.neg_one_pow, neg_one_smul, sub_neg_eq_add] at hcomm
          have hlin_add : linMajorana d + linMajorana (Eᵀ *ᵥ d) = linMajorana c₀ := by
            rw [← hd_eq]
            unfold linMajorana
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro a _
            rw [← add_smul]
            congr 1
            simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
          have hLHS_eq : (ρ * (linMajorana c₀ * P)).trace =
              (ρ * (linMajorana d * P + P * linMajorana d)).trace := by
            rw [Matrix.mul_add, Matrix.trace_add, hKMS, ← Matrix.trace_add, ← Matrix.mul_add,
              ← Matrix.add_mul, hlin_add]
          simp only [List.foldr_cons]
          rw [hLHS_eq, hcomm, Matrix.mul_sum, Matrix.trace_sum, pfaffianList]
          apply Finset.sum_congr rfl; intro j _
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
          have hlen_j : (cs.eraseIdx j.1).length < n := by
            have := List.length_eraseIdx_of_lt j.2
            simp only [List.length_cons] at hlen; omega
          rw [ih _ hlen_j _ rfl]
          have hdot : (2 : ℂ) * (d ⬝ᵥ cs[j]) = c₀ ⬝ᵥ (W *ᵥ cs[j]) := by
            have hdt : d ⬝ᵥ cs[j] = c₀ ⬝ᵥ ((1 + E)⁻¹ *ᵥ cs[j]) := by
              simp only [d, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul,
                Finset.mul_sum]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro a _
              apply Finset.sum_congr rfl; intro b _; ring
            rw [hdt]
            simp only [W, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          rw [hdot, mul_assoc]
  exact fun L => hWick L.length L rfl

/-- Convergent power series `2 * atanh(G) = 2 ∑_{n ≥ 0} G^{2n+1} / (2n+1)` for `opNorm G < 1`. -/
noncomputable def twoAtanhMat {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  (2 : ℂ) • ∑' n : ℕ, (((2 * n + 1 : ℕ) : ℂ)⁻¹) • G ^ (2 * n + 1)

/-- Properties of `twoAtanhMat G` when `G` is Hermitian skew-symmetric with `opNorm G ≤ tanh(β J / 2)`. -/
theorem twoAtanhMat_props {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : Matrix κ κ ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hHerm : G.IsHermitian) (hSkew : Gᵀ = -G)
    (hNorm : opNorm G ≤ Real.tanh (M / 2)) :
    let X := twoAtanhMat G
    X.IsHermitian ∧ Xᵀ = -X ∧ opNorm X ≤ M ∧
    IsUnit (1 + matExp (-X)).det ∧
    (2 : ℂ) • (1 + matExp (-X))⁻¹ = 1 + G := by
  intro X
  let U : Matrix κ κ ℂ := (hHerm.eigenvectorUnitary : Matrix κ κ ℂ)
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  have hspec : G = U * Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ)) * Uᴴ :=
    hermitian_spectral_eq hHerm
  have htanh_lt1 : Real.tanh (M / 2) < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : 0 < (Real.exp (M / 2) + Real.exp (-(M / 2))) / 2 := by positivity
    rw [div_lt_one hpos]
    linarith [Real.exp_pos (-(M / 2))]
  have heig_le : ∀ i, |hHerm.eigenvalues i| ≤ Real.tanh (M / 2) := fun i =>
    le_trans (hermitian_eigenvalue_abs_le_opNorm hHerm i) hNorm
  have heig_lt1 : ∀ i, |hHerm.eigenvalues i| < 1 := fun i => lt_of_le_of_lt (heig_le i) htanh_lt1
  have hpow : ∀ k : ℕ, G ^ k = U * Matrix.diagonal (fun i => ((hHerm.eigenvalues i ^ k : ℝ) : ℂ)) * Uᴴ := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one, hUU']
    | succ k ih =>
      rw [pow_succ, ih]
      conv_lhs => arg 2; rw [hspec]
      calc U * Matrix.diagonal (fun i => ((hHerm.eigenvalues i ^ k : ℝ) : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ)) * Uᴴ)
          = U * Matrix.diagonal (fun i => ((hHerm.eigenvalues i ^ k : ℝ) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => ((hHerm.eigenvalues i ^ k : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ))) * Uᴴ := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((hHerm.eigenvalues i ^ (k + 1) : ℝ) : ℂ)) * Uᴴ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            ext i j; simp only [Matrix.diagonal_apply]
            split_ifs
            · rw [pow_succ, Complex.ofReal_mul]
            · rfl
  let μ : κ → ℝ := fun i => Real.log (1 + hHerm.eigenvalues i) - Real.log (1 - hHerm.eigenvalues i)
  -- Show HasSum for each diagonal entry and lift via continuous linear map
  have hHasSum_entry : ∀ i : κ,
      HasSum (fun n : ℕ => (((2 * n + 1 : ℕ) : ℂ)⁻¹) * ((hHerm.eigenvalues i ^ (2 * n + 1) : ℝ) : ℂ))
        (((μ i / 2 : ℝ) : ℂ)) := by
    intro i
    have hs_real := Real.hasSum_log_sub_log_of_abs_lt_one (heig_lt1 i)
    have hs_half : HasSum (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ)⁻¹ * hHerm.eigenvalues i ^ (2 * n + 1))
        (μ i / 2) := by
      have h1 := hs_real.mul_left ((2 : ℝ)⁻¹)
      have hterm : (fun n : ℕ => (2 : ℝ)⁻¹ * (2 * (1 / (2 * (n : ℝ) + 1)) * hHerm.eigenvalues i ^ (2 * n + 1))) =
          (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ)⁻¹ * hHerm.eigenvalues i ^ (2 * n + 1)) := by
        ext n; push_cast; ring
      rw [hterm] at h1
      simpa [μ, div_eq_inv_mul] using h1
    have hcomp := Complex.ofRealCLM.hasSum hs_half
    refine hcomp.congr_fun fun n => ?_
    simp [Complex.ofRealCLM_apply]
  have hHasSum_diag :
      HasSum (fun n : ℕ => Matrix.diagonal (fun i =>
        (((2 * n + 1 : ℕ) : ℂ)⁻¹) * ((hHerm.eigenvalues i ^ (2 * n + 1) : ℝ) : ℂ)))
        (Matrix.diagonal (fun i => ((μ i / 2 : ℝ) : ℂ))) := by
    let diagSingle : κ → ℂ →L[ℂ] Matrix κ κ ℂ := fun i =>
      LinearMap.toContinuousLinearMap
        { toFun := fun z => Matrix.of fun r c => if r = i ∧ c = i then z else 0
          map_add' := fun z₁ z₂ => by ext r c; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
          map_smul' := fun s z => by ext r c; simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp }
    have hdiag_eq : ∀ f : κ → ℂ, Matrix.diagonal f = ∑ i : κ, diagSingle i (f i) := by
      intro f; ext r c
      simp only [Matrix.diagonal_apply, Matrix.sum_apply, diagSingle,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      by_cases hrc : r = c
      · subst hrc; simp
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hrc), Finset.sum_eq_zero]
        intro i _; rw [ite_eq_right_iff.mpr]; rintro ⟨rfl, rfl⟩; exact absurd rfl hrc
    have hsum := hasSum_sum (s := (Finset.univ : Finset κ)) fun i _ =>
      (diagSingle i).hasSum (hHasSum_entry i)
    rw [hdiag_eq]
    refine hsum.congr_fun fun n => ?_
    exact hdiag_eq _
  let conjCLM : Matrix κ κ ℂ →L[ℂ] Matrix κ κ ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A => U * A * Uᴴ
        map_add' := fun A B => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c A => by
          simp only [RingHom.id_apply]; rw [Matrix.mul_smul, Matrix.smul_mul] }
  have hHasSum_G :
      HasSum (fun n : ℕ => (((2 * n + 1 : ℕ) : ℂ)⁻¹) • G ^ (2 * n + 1))
        (U * Matrix.diagonal (fun i => ((μ i / 2 : ℝ) : ℂ)) * Uᴴ) := by
    have h1 := conjCLM.hasSum hHasSum_diag
    refine h1.congr_fun fun n => ?_
    change (((2 * n + 1 : ℕ) : ℂ)⁻¹) • G ^ (2 * n + 1) =
      U * Matrix.diagonal (fun i => (((2 * n + 1 : ℕ) : ℂ)⁻¹) *
        ((hHerm.eigenvalues i ^ (2 * n + 1) : ℝ) : ℂ)) * Uᴴ
    rw [hpow (2 * n + 1), smul_unitary_conj_diagonal]
  have hX_spec : X = U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ := by
    change (2 : ℂ) • ∑' n : ℕ, (((2 * n + 1 : ℕ) : ℂ)⁻¹) • G ^ (2 * n + 1) = _
    rw [hHasSum_G.tsum_eq, smul_unitary_conj_diagonal]
    congr 2; ext i j
    simp only [Matrix.diagonal_apply]
    split_ifs
    · push_cast; ring
    · rfl
  have hX_herm : X.IsHermitian := by
    rw [hX_spec]; exact unitary_conj_diagonal_isHermitian U μ
  have hX_skew : Xᵀ = -X := by
    let transCLM : Matrix κ κ ℂ →L[ℂ] Matrix κ κ ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A => Aᵀ
          map_add' := fun A B => Matrix.transpose_add A B
          map_smul' := fun c A => by simp [Matrix.transpose_smul] }
    have hpow_T : ∀ n : ℕ, (G ^ (2 * n + 1))ᵀ = -(G ^ (2 * n + 1)) := by
      intro n
      have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
      rw [Matrix.transpose_pow, hSkew, hodd.neg_pow]
    have hT := transCLM.hasSum hHasSum_G
    have hneg := hHasSum_G.neg
    have hsum_eq : (∑' n : ℕ, (((2 * n + 1 : ℕ) : ℂ)⁻¹) • G ^ (2 * n + 1))ᵀ =
        -(∑' n : ℕ, (((2 * n + 1 : ℕ) : ℂ)⁻¹) • G ^ (2 * n + 1)) := by
      have heq_fn : (fun n : ℕ => transCLM ((((2 * n + 1 : ℕ) : ℂ)⁻¹) • G ^ (2 * n + 1))) =
          (fun n : ℕ => -((((2 * n + 1 : ℕ) : ℂ)⁻¹) • G ^ (2 * n + 1))) := by
        funext n
        change ((((2 * n + 1 : ℕ) : ℂ)⁻¹) • G ^ (2 * n + 1))ᵀ = _
        rw [Matrix.transpose_smul, hpow_T n, smul_neg]
      rw [heq_fn] at hT
      have hu := hT.unique hneg
      have htrans_val : (∑' n : ℕ, (((2 * n + 1 : ℕ) : ℂ)⁻¹) • G ^ (2 * n + 1))ᵀ =
          transCLM (U * Matrix.diagonal (fun i => ((μ i / 2 : ℝ) : ℂ)) * Uᴴ) := by
        rw [hHasSum_G.tsum_eq]; rfl
      rw [htrans_val, hu, hHasSum_G.tsum_eq]
    change ((2 : ℂ) • ∑' n : ℕ, (((2 * n + 1 : ℕ) : ℂ)⁻¹) • G ^ (2 * n + 1))ᵀ = _
    rw [Matrix.transpose_smul, hsum_eq, smul_neg]
    rfl
  -- Bound `|μ i| ≤ M`
  have hμ_le : ∀ i, |μ i| ≤ M := by
    intro i
    have hlt1 := heig_lt1 i
    have hle := heig_le i
    have h1p : 0 < 1 + hHerm.eigenvalues i := by linarith [(abs_lt.mp hlt1).1]
    have h1m : 0 < 1 - hHerm.eigenvalues i := by linarith [(abs_lt.mp hlt1).2]
    have hlog_eq : μ i = Real.log ((1 + hHerm.eigenvalues i) / (1 - hHerm.eigenvalues i)) :=
      (Real.log_div (ne_of_gt h1p) (ne_of_gt h1m)).symm
    have htanh_id : (1 + Real.tanh (M / 2)) / (1 - Real.tanh (M / 2)) = Real.exp M := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hpos : Real.exp (M / 2) + Real.exp (-(M / 2)) ≠ 0 := by positivity
      have hexp_pos : Real.exp (-(M / 2)) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hmul : Real.exp (M / 2) / Real.exp (-(M / 2)) = Real.exp M := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [← hmul]
      field_simp
      ring
    have htanh_neg_id : (1 - Real.tanh (M / 2)) / (1 + Real.tanh (M / 2)) = Real.exp (-M) := by
      rw [Real.exp_neg, ← htanh_id, inv_div]
    rw [hlog_eq, abs_le]
    have hbound := abs_le.mp hle
    have h1mt : 0 < 1 - Real.tanh (M / 2) := by linarith
    have h1pt : 0 < 1 + Real.tanh (M / 2) := by
      have ht_nn : 0 ≤ Real.tanh (M / 2) := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
        have hle_exp : Real.exp (-(M / 2)) ≤ Real.exp (M / 2) := Real.exp_le_exp.mpr (by linarith)
        exact div_nonneg (by linarith) (by positivity)
      linarith
    constructor
    · rw [← Real.log_exp (-M), ← htanh_neg_id]
      apply Real.log_le_log (div_pos h1mt h1pt)
      rw [div_le_div_iff₀ h1pt h1m]
      nlinarith
    · rw [← Real.log_exp M, ← htanh_id]
      apply Real.log_le_log (div_pos h1p h1m)
      rw [div_le_div_iff₀ h1m h1mt]
      nlinarith
  have hX_norm : opNorm X ≤ M := by
    rw [hX_spec]
    apply opNorm_unitary_conj_diagonal_le hUU _ hM
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hμ_le i
  -- Compute `matExp (-X)` and `2 • (1 + matExp (-X))⁻¹ = 1 + G`
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one
      (by rw [← Matrix.det_mul, hUU', Matrix.det_one]))
  have hU_inv : U⁻¹ = Uᴴ := by
    have hu : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU_unit
    calc U⁻¹ = U⁻¹ * (U * Uᴴ) := by rw [hUU', Matrix.mul_one]
      _ = (U⁻¹ * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = Uᴴ := by rw [Matrix.nonsing_inv_mul U hu, Matrix.one_mul]
  have hExp_negX : matExp (-X) =
      U * Matrix.diagonal (fun i => (Real.exp (-μ i) : ℂ)) * Uᴴ := by
    have hnegX : -X = U * Matrix.diagonal (fun i => ((-μ i : ℝ) : ℂ)) * U⁻¹ := by
      rw [hU_inv, hX_spec, ← Matrix.neg_mul, ← Matrix.mul_neg]
      congr 2; ext i j
      simp only [Matrix.neg_apply, Matrix.diagonal_apply, Complex.ofReal_neg]
      split_ifs <;> simp
    unfold matExp
    rw [hnegX, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, hU_inv]
    congr 2; ext i j
    simp only [Matrix.diagonal_apply]
    split_ifs
    · rw [exp_pi_apply_complex, Complex.ofReal_exp]
    · rfl
  have h1Exp : 1 + matExp (-X) =
      U * Matrix.diagonal (fun i => ((1 + Real.exp (-μ i) : ℝ) : ℂ)) * Uᴴ := by
    rw [hExp_negX]
    calc 1 + U * Matrix.diagonal (fun i => (Real.exp (-μ i) : ℂ)) * Uᴴ
        = U * (1 : Matrix κ κ ℂ) * Uᴴ +
          U * Matrix.diagonal (fun i => (Real.exp (-μ i) : ℂ)) * Uᴴ := by
          rw [Matrix.mul_one, hUU']
      _ = U * (1 + Matrix.diagonal (fun i => (Real.exp (-μ i) : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_add, Matrix.add_mul]
      _ = U * Matrix.diagonal (fun i => ((1 + Real.exp (-μ i) : ℝ) : ℂ)) * Uᴴ := by
          congr 2; ext i j
          simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, Complex.ofReal_add,
            Complex.ofReal_one]
          split_ifs <;> simp
  have h1Exp_inv_spec := unitary_conj_diagonal_inv hUU hUU'
    (d := fun i => ((1 + Real.exp (-μ i) : ℝ) : ℂ))
    (fun i => by exact_mod_cast (ne_of_gt (add_pos zero_lt_one (Real.exp_pos _))))
  rw [← h1Exp] at h1Exp_inv_spec
  obtain ⟨hdet, hinv⟩ := h1Exp_inv_spec
  have hW_eq : (2 : ℂ) • (1 + matExp (-X))⁻¹ = 1 + G := by
    rw [hinv, smul_unitary_conj_diagonal]
    have h1G : 1 + G = U * Matrix.diagonal (fun i => ((1 + hHerm.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [hspec]
      calc 1 + U * Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ)) * Uᴴ
          = U * (1 : Matrix κ κ ℂ) * Uᴴ +
            U * Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ)) * Uᴴ := by
            rw [Matrix.mul_one, hUU']
        _ = U * (1 + Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ))) * Uᴴ := by
            simp only [Matrix.mul_add, Matrix.add_mul]
        _ = U * Matrix.diagonal (fun i => ((1 + hHerm.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext i j
            simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, Complex.ofReal_add,
              Complex.ofReal_one]
            split_ifs <;> simp
    rw [h1G]
    congr 2; ext i j
    simp only [Matrix.diagonal_apply]
    split_ifs
    · have hlt1 := heig_lt1 i
      have h1p : 0 < 1 + hHerm.eigenvalues i := by linarith [(abs_lt.mp hlt1).1]
      have h1m : 0 < 1 - hHerm.eigenvalues i := by linarith [(abs_lt.mp hlt1).2]
      have hexp_val : Real.exp (-μ i) = (1 - hHerm.eigenvalues i) / (1 + hHerm.eigenvalues i) := by
        simp only [μ, neg_sub]
        rw [Real.exp_sub, Real.exp_log h1m, Real.exp_log h1p]
      have hreal : (2 : ℝ) * (1 + Real.exp (-μ i))⁻¹ = 1 + hHerm.eigenvalues i := by
        rw [hexp_val]
        have h1p_ne : 1 + hHerm.eigenvalues i ≠ 0 := ne_of_gt h1p
        field_simp
        ring
      exact_mod_cast hreal
    · rfl
  exact ⟨hX_herm, hX_skew, hX_norm, hdet, hW_eq⟩

/-! ### Continuity of `pfaffianList` and compactness for `exists_gaussian_state_of_twoPoint` -/

private lemma continuous_finset_sum_d {α X : Type*} [TopologicalSpace X]
    (s : Finset α) (f : α → X → ℂ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have heq : (fun x => ∑ b ∈ insert a s, f b x) = fun x => f a x + ∑ b ∈ s, f b x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_trace_d {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (Matrix.trace : Matrix ι ι ℂ → ℂ) := by
  have heq : (Matrix.trace : Matrix ι ι ℂ → ℂ) = fun (A : Matrix ι ι ℂ) => ∑ i : ι, A i i := rfl
  rw [heq]
  exact continuous_finset_sum_d Finset.univ (fun i (A : Matrix ι ι ℂ) => A i i) fun i _ =>
    (continuous_apply i).comp (continuous_apply (A := fun _ => ι → ℂ) i)

private lemma continuous_pfaffianList {κ : Type*} [Fintype κ] :
    ∀ (n : ℕ) (L : List (κ → ℂ)), L.length = n →
      Continuous (fun W : Matrix κ κ ℂ => pfaffianList W L) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L hlen
    cases L with
    | nil =>
      simp only [pfaffianList]
      exact continuous_const
    | cons c₀ cs =>
      have heq : (fun W : Matrix κ κ ℂ => pfaffianList W (c₀ :: cs)) =
          fun W => ∑ j : Fin cs.length,
            ((-1 : ℂ) ^ (j : ℕ)) * (c₀ ⬝ᵥ (W *ᵥ cs[j])) * pfaffianList W (cs.eraseIdx j) := by
        funext W; rw [pfaffianList]
      rw [heq]
      apply continuous_finset_sum_d; intro j _
      have hlen_j : (cs.eraseIdx j.1).length < n := by
        have := List.length_eraseIdx_of_lt j.2
        simp only [List.length_cons] at hlen; omega
      have hcont_sub := ih _ hlen_j _ rfl
      have hcont_dot : Continuous (fun W : Matrix κ κ ℂ => c₀ ⬝ᵥ (W *ᵥ cs[j])) := by
        simp only [dotProduct, Matrix.mulVec]
        apply continuous_finset_sum_d; intro a _
        apply continuous_const.mul
        apply continuous_finset_sum_d; intro b _
        exact ((continuous_apply b).comp
          (continuous_apply (A := fun _ => κ → ℂ) a)).mul continuous_const
      exact (continuous_const.mul hcont_dot).mul hcont_sub

private lemma posSemidef_map_star {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (A.map star).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, fun v => ?_⟩
  · change (A.map star)ᴴ = A.map star
    ext i j
    have hij : star (A j i) = A i j := congrFun (congrFun hA.1.eq i) j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_star]
    simpa [star_star] using congrArg star hij
  · have hv := hA.2 (star v)
    have hquad : star v ⬝ᵥ ((A.map star) *ᵥ v) = star (star (star v) ⬝ᵥ (A *ᵥ star v)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, star_sum, star_mul',
        star_star, mul_comm]
    rw [hquad]
    rw [Complex.nonneg_iff] at hv ⊢
    simp only [RCLike.star_def, Complex.conj_re, Complex.conj_im]
    exact ⟨hv.1, by linarith [hv.2]⟩

/-- Every Hermitian positive semidefinite matrix `C` satisfying `C + C.map star = 2 • 1`
is the exact two-point matrix of a physical fermionic Gaussian density matrix `ρ`
(`Tr(ρ γ_a γ_b) = C_{ab}`, `IsDensityMat ρ`, `IsParityEven ρ`, and Wick's theorem holds). -/
theorem exists_gaussian_state_of_twoPoint {Λ : Finset Site} {k₀ : ℕ}
    (C : Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ)
    (hPos : C.PosSemidef)
    (hSym : C + C.map star = (2 : ℂ) • 1) :
    ∃ ρ : ClOp Λ k₀,
      IsDensityMat ρ ∧ IsParityEven ρ ∧
      (∀ L : List (MajoranaIdx Λ k₀ → ℂ),
        (ρ * L.foldr (fun c acc => linMajorana c * acc) 1).trace = pfaffianList C L) := by
  let G := C - 1
  have hC_herm : C.IsHermitian := hPos.isHermitian
  have hG_herm : G.IsHermitian := by
    change (C - 1)ᴴ = C - 1
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hC_herm.eq]
  have hC_map_star : C.map star = Cᵀ := by
    ext i j
    have hij : star (C i j) = C j i := congrFun (congrFun hC_herm.eq j) i
    simpa [Matrix.map_apply, Matrix.transpose_apply, RCLike.star_def] using hij
  have hG_skew : Gᵀ = -G := by
    rw [hC_map_star] at hSym
    have h1 : Cᵀ = (2 : ℂ) • 1 - C := eq_sub_of_add_eq' hSym
    simp only [G, Matrix.transpose_sub, Matrix.transpose_one, h1, two_smul]
    abel
  have hG_norm : opNorm G ≤ 1 := by
    have hC_conj_psd : (C.map star).PosSemidef := posSemidef_map_star hPos
    have h2subC : ((2 : ℂ) • (1 : Matrix _ _ ℂ) - C).PosSemidef := by
      have : (2 : ℂ) • (1 : Matrix _ _ ℂ) - C = C.map star := eq_sub_of_add_eq' hSym |>.symm
      rw [this]; exact hC_conj_psd
    let U : Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ :=
      (hG_herm.eigenvectorUnitary : Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ)
    have hUU : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hG_herm.eigenvectorUnitary
    have hspec : G = U * Matrix.diagonal (fun i => (hG_herm.eigenvalues i : ℂ)) * Uᴴ :=
      hermitian_spectral_eq hG_herm
    rw [hspec]
    apply opNorm_unitary_conj_diagonal_le hUU _ (by norm_num)
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    let v : MajoranaIdx Λ k₀ → ℂ := (hG_herm.eigenvectorBasis i).ofLp
    have hv_norm : ∑ k, ‖v k‖ ^ 2 = 1 := by
      have h1 : ‖hG_herm.eigenvectorBasis i‖ = 1 := hG_herm.eigenvectorBasis.orthonormal.1 i
      have h2 : ‖hG_herm.eigenvectorBasis i‖ ^ 2 = ∑ k, ‖v k‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      rw [← h2, h1, one_pow]
    have hv_G : star v ⬝ᵥ (G *ᵥ v) = (hG_herm.eigenvalues i : ℂ) := by
      rw [hG_herm.mulVec_eigenvectorBasis i, dotProduct_smul, Complex.real_smul,
        ← sum_norm_sq_eq_dotProduct_d, hv_norm, Complex.ofReal_one, mul_one]
    have hv_1 : star v ⬝ᵥ ((1 : Matrix _ _ ℂ) *ᵥ v) = 1 := by
      rw [Matrix.one_mulVec, ← sum_norm_sq_eq_dotProduct_d, hv_norm, Complex.ofReal_one]
    have hlow : 0 ≤ (star v ⬝ᵥ (C *ᵥ v)).re := hPos.re_dotProduct_nonneg v
    have hhi : 0 ≤ (star v ⬝ᵥ (((2 : ℂ) • (1 : Matrix _ _ ℂ) - C) *ᵥ v)).re :=
      h2subC.re_dotProduct_nonneg v
    have hC_eq : C = G + 1 := by simp [G]
    rw [hC_eq, Matrix.add_mulVec, dotProduct_add, hv_G, hv_1] at hlow
    have h2sub_eq : (2 : ℂ) • (1 : Matrix _ _ ℂ) - C = 1 - G := by
      simp only [G, two_smul]; abel
    rw [h2sub_eq, Matrix.sub_mulVec, dotProduct_sub, hv_G, hv_1] at hhi
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re] at hlow hhi
    constructor <;> linarith
  -- Sequence of strictly interior Gaussian states `ρ_n` with `G_n = t_n • G`, `t_n = 1 - 1/(n+2)`
  let t : ℕ → ℝ := fun n => 1 - ((n + 2 : ℕ) : ℝ)⁻¹
  have ht_bounds : ∀ n : ℕ, 0 < t n ∧ t n < 1 := by
    intro n
    have hden : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have hinv_pos : 0 < (((n + 2 : ℕ) : ℝ))⁻¹ := inv_pos.mpr (by linarith)
    have hinv_le : (((n + 2 : ℕ) : ℝ))⁻¹ ≤ (1 : ℝ) / 2 := by
      calc (((n + 2 : ℕ) : ℝ))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hden
        _ = 1 / 2 := by norm_num
    exact ⟨by linarith, by linarith⟩
  let Gn : ℕ → Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ := fun n => (t n : ℂ) • G
  let Xn : ℕ → Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ := fun n => twoAtanhMat (Gn n)
  let ρn : ℕ → ClOp Λ k₀ := fun n => gibbsState 1 (quadOp (Xn n))
  have hρn_props : ∀ n : ℕ,
      IsDensityMat (ρn n) ∧ IsParityEven (ρn n) ∧
      (∀ L : List (MajoranaIdx Λ k₀ → ℂ),
        (ρn n * L.foldr (fun c acc => linMajorana c * acc) 1).trace =
          pfaffianList (1 + Gn n) L) := by
    intro n
    obtain ⟨ht0, ht1⟩ := ht_bounds n
    have hGn_herm : (Gn n).IsHermitian := by
      change ((t n : ℂ) • G)ᴴ = (t n : ℂ) • G
      rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, hG_herm.eq]
    have hGn_skew : (Gn n)ᵀ = -(Gn n) := by
      simp only [Gn, Matrix.transpose_smul, hG_skew, smul_neg]
    let Mn : ℝ := Real.log ((1 + t n) / (1 - t n))
    have hMn0 : 0 ≤ Mn := Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
    have htanh_Mn : Real.tanh (Mn / 2) = t n := by
      have hexp : Real.exp Mn = (1 + t n) / (1 - t n) :=
        Real.exp_log (div_pos (by linarith) (by linarith))
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hsq : Real.exp (Mn / 2) * Real.exp (Mn / 2) = Real.exp Mn := by
        rw [← Real.exp_add]; congr 1; ring
      have hinv : Real.exp (-(Mn / 2)) = (Real.exp (Mn / 2))⁻¹ := Real.exp_neg _
      have hpos : Real.exp (Mn / 2) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have h1mt : 1 - t n ≠ 0 := by linarith
      rw [hinv]
      have hstep : (Real.exp (Mn / 2) - (Real.exp (Mn / 2))⁻¹) / 2 /
          ((Real.exp (Mn / 2) + (Real.exp (Mn / 2))⁻¹) / 2) =
          (Real.exp Mn - 1) / (Real.exp Mn + 1) := by
        rw [← hsq]
        field_simp
      rw [hstep, hexp]
      field_simp
      ring
    have hGn_norm : opNorm (Gn n) ≤ Real.tanh (Mn / 2) := by
      rw [htanh_Mn]
      change ‖(t n : ℂ) • G‖ ≤ t n
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      calc t n * opNorm G ≤ t n * 1 := mul_le_mul_of_nonneg_left hG_norm (le_of_lt ht0)
        _ = t n := mul_one _
    obtain ⟨hX_herm, hX_skew, _, _, hW_eq⟩ := twoAtanhMat_props hMn0 hGn_herm hGn_skew hGn_norm
    obtain ⟨_, hdens, heven, _, _, _, hwick⟩ := gaussian_wick_theorem hX_herm hX_skew
    refine ⟨hdens, heven, fun L => ?_⟩
    rw [hwick L, hW_eq]
  -- Every density matrix lies in the closed unit ball `Metric.closedBall 0 1`
  have hρn_ball : ∀ n : ℕ, ρn n ∈ Metric.closedBall (0 : ClOp Λ k₀) 1 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    have hdens := (hρn_props n).1
    have hHerm_ρ := hdens.1.isHermitian
    let U : ClOp Λ k₀ := (hHerm_ρ.eigenvectorUnitary : ClOp Λ k₀)
    have hUU : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hHerm_ρ.eigenvectorUnitary
    have hspec : ρn n = U * Matrix.diagonal (fun i => (hHerm_ρ.eigenvalues i : ℂ)) * Uᴴ :=
      hermitian_spectral_eq hHerm_ρ
    change opNorm (ρn n) ≤ 1
    rw [hspec]
    apply opNorm_unitary_conj_diagonal_le hUU _ (by norm_num)
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hnn : 0 ≤ hHerm_ρ.eigenvalues i := hdens.1.eigenvalues_nonneg i
    rw [abs_of_nonneg hnn]
    have htr : ∑ j, hHerm_ρ.eigenvalues j = 1 := by
      have h1 := hHerm_ρ.trace_eq_sum_eigenvalues
      rw [hdens.2] at h1
      have hre := congrArg Complex.re h1
      simp only [Complex.one_re, Complex.re_sum] at hre
      exact hre.symm
    rw [← htr]
    exact Finset.single_le_sum (fun j _ => hdens.1.eigenvalues_nonneg j) (Finset.mem_univ i)
  -- Extract convergent subsequence by compactness of `closedBall 0 1`
  have hcomp : IsCompact (Metric.closedBall (0 : ClOp Λ k₀) 1) := isCompact_closedBall _ _
  obtain ⟨ρ, _, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hρn_ball
  refine ⟨ρ, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- `ρ.PosSemidef` by closedness
    exact isClosed_setOfPred_posSemidef.mem_of_tendsto hφ_lim
      (Filter.Eventually.of_forall fun k => (hρn_props (φ k)).1.1)
  · -- `ρ.trace = 1`
    have ht1 : Filter.Tendsto (fun k => (ρn (φ k)).trace) Filter.atTop (nhds ρ.trace) :=
      continuous_trace_d.continuousAt.tendsto.comp hφ_lim
    have ht2 : Filter.Tendsto (fun k => (ρn (φ k)).trace) Filter.atTop (nhds 1) := by
      simp only [fun k => (hρn_props (φ k)).1.2]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht1 ht2
  · -- `IsParityEven ρ`
    unfold IsParityEven
    have h1 : Filter.Tendsto (fun k => parityOp * ρn (φ k)) Filter.atTop (nhds (parityOp * ρ)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.comp hφ_lim
    have h2 : Filter.Tendsto (fun k => ρn (φ k) * parityOp) Filter.atTop (nhds (ρ * parityOp)) :=
      (continuous_id.mul continuous_const).continuousAt.tendsto.comp hφ_lim
    have heq : (fun k => parityOp * ρn (φ k)) = (fun k => ρn (φ k) * parityOp) :=
      funext fun k => (hρn_props (φ k)).2.1
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  · -- Wick's theorem passes to the limit
    intro L
    let A := L.foldr (fun c acc => linMajorana c * acc) 1
    have hcont_tr : Continuous (fun X : ClOp Λ k₀ => (X * A).trace) :=
      continuous_trace_d.comp (continuous_id.mul continuous_const)
    have hLHS : Filter.Tendsto (fun k => (ρn (φ k) * A).trace) Filter.atTop (nhds (ρ * A).trace) :=
      hcont_tr.continuousAt.tendsto.comp hφ_lim
    have ht_lim : Filter.Tendsto t Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (((n : ℝ) + 2))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 2) |>.congr
            fun n => by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat])
      have ht_eq : t = fun n : ℕ => 1 - (((n : ℝ) + 2))⁻¹ := by
        funext n; simp only [t]; push_cast; rfl
      rw [ht_eq]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    have hGn_lim : Filter.Tendsto (fun k => 1 + Gn (φ k)) Filter.atTop (nhds C) := by
      have h1 : Filter.Tendsto (fun k => t (φ k)) Filter.atTop (nhds 1) :=
        ht_lim.comp hφ_mono.tendsto_atTop
      have h2 : Filter.Tendsto (fun k => ((t (φ k) : ℂ) • G)) Filter.atTop (nhds ((1 : ℂ) • G)) :=
        ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const).continuousAt.tendsto.comp h1
      have h3 := (tendsto_const_nhds (x := (1 : Matrix _ _ ℂ))).add h2
      simpa [Gn, G] using h3
    have hRHS : Filter.Tendsto (fun k => pfaffianList (1 + Gn (φ k)) L) Filter.atTop
        (nhds (pfaffianList C L)) :=
      (continuous_pfaffianList L.length L rfl).continuousAt.tendsto.comp hGn_lim
    have heq_fn : (fun k => (ρn (φ k) * A).trace) = (fun k => pfaffianList (1 + Gn (φ k)) L) := by
      ext k; exact (hρn_props (φ k)).2.2 L
    rw [heq_fn] at hLHS
    exact tendsto_nhds_unique hLHS hRHS

/-! ### Helper lemmas for Lemma 6.2 (Exact Gaussian Stinespring Dilation) -/

private lemma opNorm_le_sqrt_of_conjTranspose_mul_self_d {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : opNorm (Aᴴ * A) ≤ C ^ 2) :
    opNorm A ≤ C := by
  apply opNorm_le_of_mulVec_sq_d A hC
  intro v
  rw [sum_norm_sq_mulVec_eq_d]
  have h1 := le_trans (Complex.re_le_norm _) (norm_dotProduct_mulVec_le (Aᴴ * A) v)
  have hnonneg : 0 ≤ ∑ i : ι, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact le_trans h1 (mul_le_mul_of_nonneg_right h hnonneg)

private lemma opNorm_one_le_d {ι : Type*} [Fintype ι] [DecidableEq ι] :
    opNorm (1 : Matrix ι ι ℂ) ≤ 1 :=
  opNorm_unitary_le_one_d (by simp)

private lemma matExp_map_star {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    (matExp A).map star = matExp (A.map star) := by
  have hmap_eq : ∀ M : Matrix ι ι ℂ, M.map star = (Mᴴ)ᵀ := by
    intro M; ext i j; rfl
  rw [hmap_eq (matExp A), hmap_eq A]
  unfold matExp
  rw [Matrix.exp_transpose, Matrix.exp_conjTranspose]

private lemma map_star_mul {ι κ μ : Type*} [Fintype κ]
    (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, RCLike.star_def]

private lemma map_star_add {ι κ : Type*}
    (A B : Matrix ι κ ℂ) :
    (A + B).map star = A.map star + B.map star := by
  ext i j; simp [Matrix.map_apply, RCLike.star_def]

private lemma map_star_sub {ι κ : Type*}
    (A B : Matrix ι κ ℂ) :
    (A - B).map star = A.map star - B.map star := by
  ext i j; simp [Matrix.map_apply, RCLike.star_def]

private lemma map_star_smul {ι κ : Type*}
    (c : ℂ) (A : Matrix ι κ ℂ) :
    (c • A).map star = star c • A.map star := by
  ext i j; simp [Matrix.map_apply, RCLike.star_def]

private lemma map_star_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℂ).map star = 1 := by
  ext i j; simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

private lemma map_star_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hdet : IsUnit A.det) :
    IsUnit (A.map star).det ∧ (A⁻¹).map star = (A.map star)⁻¹ := by
  have hri : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hri' : A.map star * (A⁻¹).map star = 1 := by
    rw [← map_star_mul, hri, map_star_one]
  have hdet' : IsUnit (A.map star).det := by
    have h1 : (A.map star).det * ((A⁻¹).map star).det = 1 := by
      rw [← Matrix.det_mul, hri', Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)
  refine ⟨hdet', ?_⟩
  have hli' := Matrix.nonsing_inv_mul (A.map star) hdet'
  calc (A⁻¹).map star
      = (A.map star)⁻¹ * (A.map star * (A⁻¹).map star) := by
        rw [← Matrix.mul_assoc, hli', Matrix.one_mul]
    _ = (A.map star)⁻¹ := by rw [hri', Matrix.mul_one]

private lemma posDef_mul_inv_self_d {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 := by
  have hu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  exact ⟨Matrix.mul_nonsing_inv A hu, Matrix.nonsing_inv_mul A hu⟩

private lemma posDef_inv_isHermitian_d {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    A⁻¹.IsHermitian := by
  obtain ⟨hri, _⟩ := posDef_mul_inv_self_d hA
  have h1 : A⁻¹ᴴ * A = 1 := by
    calc A⁻¹ᴴ * A = A⁻¹ᴴ * Aᴴ := by rw [hA.isHermitian.eq]
      _ = (A * A⁻¹)ᴴ := by rw [Matrix.conjTranspose_mul]
      _ = 1 := by rw [hri, Matrix.conjTranspose_one]
  change A⁻¹ᴴ = A⁻¹
  calc A⁻¹ᴴ = A⁻¹ᴴ * (A * A⁻¹) := by rw [hri, Matrix.mul_one]
    _ = (A⁻¹ᴴ * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ := by rw [h1, Matrix.one_mul]

private lemma posDef_sqrt_props_d {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    (CFC.sqrt A).IsHermitian ∧
    CFC.sqrt A * CFC.sqrt A = A ∧
    (CFC.sqrt A).PosDef ∧
    CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 ∧
    (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 := by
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
  obtain ⟨hS_ri, hS_li⟩ := posDef_mul_inv_self_d hS_pd
  exact ⟨hS_herm, hS_sq, hS_pd, hS_ri, hS_li⟩

private lemma posSemidef_sqrt_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (hReal : A.map star = A) :
    (CFC.sqrt A).map star = CFC.sqrt A := by
  let S := CFC.sqrt A
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hS'_psd : (S.map star).PosSemidef := posSemidef_map_star hS_psd
  have hS'_sq : S.map star * S.map star = A := by
    rw [← map_star_mul, hS_sq, hReal]
  exact ((CFC.sqrt_eq_iff A (S.map star) hA.nonneg hS'_psd.nonneg).mpr hS'_sq).symm

private lemma opNorm_submatrix_le {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (f : κ → ι) (hf : Function.Injective f) :
    opNorm (A.submatrix f f) ≤ opNorm A := by
  classical
  apply opNorm_le_of_mulVec_sq_d (A.submatrix f f) (opNorm_nonneg A)
  intro v
  let w : ι → ℂ := fun i => if h : ∃ k : κ, f k = i then v (Classical.choose h) else 0
  have hw_f : ∀ k : κ, w (f k) = v k := by
    intro k
    have hex : ∃ k' : κ, f k' = f k := ⟨k, rfl⟩
    simp only [w, hex, ↓reduceDIte]
    have heq : Classical.choose hex = k := hf (Classical.choose_spec hex)
    rw [heq]
  have hsum_w : ∑ i : ι, ‖w i‖ ^ 2 = ∑ k : κ, ‖v k‖ ^ 2 := by
    have hsub : Finset.univ.image f ⊆ (Finset.univ : Finset ι) := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ h => hf h)]
      apply Finset.sum_congr rfl; intro k _; rw [hw_f k]
    · intro i _ hi
      have hno : ¬ ∃ k : κ, f k = i := by
        rintro ⟨k, rfl⟩; exact hi (Finset.mem_image_of_mem f (Finset.mem_univ k))
      simp [w, hno]
  have hmul_f : ∀ k : κ, ((A.submatrix f f) *ᵥ v) k = (A *ᵥ w) (f k) := by
    intro k
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    have hsub : Finset.univ.image f ⊆ (Finset.univ : Finset ι) := Finset.subset_univ _
    symm
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ h => hf h)]
      apply Finset.sum_congr rfl; intro j _; rw [hw_f j]
    · intro i _ hi
      have hno : ¬ ∃ j : κ, f j = i := by
        rintro ⟨j, rfl⟩; exact hi (Finset.mem_image_of_mem f (Finset.mem_univ j))
      simp [w, hno]
  have hsum_sub : ∑ k : κ, ‖((A.submatrix f f) *ᵥ v) k‖ ^ 2 ≤ ∑ i : ι, ‖(A *ᵥ w) i‖ ^ 2 := by
    calc ∑ k : κ, ‖((A.submatrix f f) *ᵥ v) k‖ ^ 2
        = ∑ k : κ, ‖(A *ᵥ w) (f k)‖ ^ 2 := Finset.sum_congr rfl fun k _ => by rw [hmul_f k]
      _ = ∑ i ∈ Finset.univ.image f, ‖(A *ᵥ w) i‖ ^ 2 :=
          (Finset.sum_image (f := fun i => ‖(A *ᵥ w) i‖ ^ 2) (fun a _ b _ h => hf h)).symm
      _ ≤ ∑ i : ι, ‖(A *ᵥ w) i‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hAw : ∑ i : ι, ‖(A *ᵥ w) i‖ ^ 2 ≤ opNorm A ^ 2 * ∑ i : ι, ‖w i‖ ^ 2 := by
    let x : EuclideanSpace ℂ ι := (WithLp.equiv 2 (ι → ℂ)).symm w
    let LA : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
      (Matrix.toEuclideanLin A).toContinuousLinearMap
    have hop : ‖LA x‖ ≤ opNorm A * ‖x‖ := by
      have hnormA : ‖LA‖ = opNorm A := by
        change ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ = ‖A‖
        rw [Matrix.l2_opNorm_def]; rfl
      rw [← hnormA]; exact ContinuousLinearMap.le_opNorm LA x
    have hx : ‖x‖ ^ 2 = ∑ i : ι, ‖w i‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; rfl
    have hLAx : ‖LA x‖ ^ 2 = ∑ i : ι, ‖(A *ᵥ w) i‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; rfl
    rw [← hLAx, ← hx, ← mul_pow]
    nlinarith [norm_nonneg (LA x), mul_nonneg (opNorm_nonneg A) (norm_nonneg x)]
  rw [← hsum_w]
  exact le_trans hsum_sub hAw

private lemma liftMode_injective {T K : Finset Site} {k₀ : ℕ} (hKT : K ⊆ T) :
    Function.Injective (liftMode (k₀ := k₀) hKT) := by
  intro a b h
  rcases a with ⟨⟨⟨xa, hxa⟩, pa⟩, ba⟩
  rcases b with ⟨⟨⟨xb, hxb⟩, pb⟩, bb⟩
  simp only [liftMode, Prod.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  rfl

private lemma majoranaLe_antisymm {Λ : Finset Site} {k₀ : ℕ}
    {a b : MajoranaIdx Λ k₀} (hab : majoranaLe a b) (hba : majoranaLe b a) :
    a = b := by
  rcases hab with rfl | h1 | ⟨h1, h2⟩
  · rfl
  · rcases hba with rfl | h3 | ⟨h3, _⟩
    · rfl
    · exfalso
      rcases h1 with hs1 | ⟨hp1, hl1⟩ <;> rcases h3 with hs3 | ⟨hp3, hl3⟩
      · rcases hs1 with h | ⟨h, h'⟩ <;> rcases hs3 with k | ⟨k, k'⟩ <;> omega
      · rw [hp3] at hs1; rcases hs1 with h | ⟨_, h⟩ <;> omega
      · rw [hp1] at hs3; rcases hs3 with h | ⟨_, h⟩ <;> omega
      · omega
    · exfalso
      rw [h3] at h1
      rcases h1 with hs | ⟨_, hl⟩
      · rcases hs with h | ⟨_, h⟩ <;> omega
      · omega
  · rcases hba with rfl | h3 | ⟨_, h4⟩
    · rfl
    · exfalso
      rw [h1] at h3
      rcases h3 with hs | ⟨_, hl⟩
      · rcases hs with h | ⟨_, h⟩ <;> omega
      · omega
    · omega

private lemma majoranaLe_total {Λ : Finset Site} {k₀ : ℕ}
    (a b : MajoranaIdx Λ k₀) :
    majoranaLe a b ∨ majoranaLe b a := by
  rcases a with ⟨⟨⟨xa, hxa⟩, pa⟩, ba⟩
  rcases b with ⟨⟨⟨xb, hxb⟩, pb⟩, bb⟩
  unfold majoranaLe fermPairLt siteLt
  dsimp only
  by_cases h1 : xa.1 < xb.1
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl h1))))
  by_cases h2 : xb.1 < xa.1
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl h2))))
  have hx1 : xa.1 = xb.1 := by omega
  by_cases h3 : xa.2 < xb.2
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr ⟨hx1, h3⟩))))
  by_cases h4 : xb.2 < xa.2
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr ⟨hx1.symm, h4⟩))))
  have hx2 : xa.2 = xb.2 := by omega
  have hx : (⟨xa, hxa⟩ : Λ) = ⟨xb, hxb⟩ := Subtype.ext (Prod.ext hx1 hx2)
  by_cases h5 : pa < pb
  · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨hx, h5⟩)))
  by_cases h6 : pb < pa
  · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hx.symm, h6⟩)))
  have hp : pa = pb := le_antisymm (not_lt.mp h6) (not_lt.mp h5)
  have hpair : ((⟨xa, hxa⟩ : Λ), pa) = (⟨xb, hxb⟩, pb) := Prod.ext hx hp
  by_cases h7 : ba < bb
  · exact Or.inl (Or.inr (Or.inr ⟨hpair, h7⟩))
  by_cases h8 : bb < ba
  · exact Or.inr (Or.inr (Or.inr ⟨hpair.symm, h8⟩))
  have hb : ba = bb := le_antisymm (not_lt.mp h8) (not_lt.mp h7)
  exact Or.inl (Or.inl (Prod.ext hpair hb))

private lemma majoranaLe_trans {Λ : Finset Site} {k₀ : ℕ}
    {a b c : MajoranaIdx Λ k₀} (hab : majoranaLe a b) (hbc : majoranaLe b c) :
    majoranaLe a c := by
  have hsite_trans : ∀ x y z : Site, siteLt x y → siteLt y z → siteLt x z := by
    intro x y z hxy hyz
    rcases hxy with h1 | ⟨h1, h2⟩ <;> rcases hyz with k1 | ⟨k1, k2⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩
  have hpair_trans : ∀ p q r : FermPairIdx Λ k₀, fermPairLt p q → fermPairLt q r → fermPairLt p r := by
    intro p q r hpq hqr
    unfold fermPairLt at hpq hqr ⊢
    rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqr with k1 | ⟨k1, k2⟩
    · exact Or.inl (hsite_trans _ _ _ h1 k1)
    · rw [← k1]; exact Or.inl h1
    · rw [h1]; exact Or.inl k1
    · exact Or.inr ⟨h1.trans k1, lt_trans h2 k2⟩
  unfold majoranaLe at hab hbc ⊢
  rcases hab with rfl | h1 | ⟨h1, h2⟩
  · exact hbc
  · rcases hbc with rfl | k1 | ⟨k1, _⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inl (hpair_trans _ _ _ h1 k1))
    · rw [← k1]; exact Or.inr (Or.inl h1)
  · rcases hbc with rfl | k1 | ⟨k1, k2⟩
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · rw [h1]; exact Or.inr (Or.inl k1)
    · exact Or.inr (Or.inr ⟨h1.trans k1, lt_trans h2 k2⟩)

private lemma majoranaLe_liftMode_iff {T K : Finset Site} {k₀ : ℕ} (hKT : K ⊆ T)
    (a b : MajoranaIdx K k₀) :
    majoranaLe (liftMode hKT a) (liftMode hKT b) ↔ majoranaLe a b := by
  rcases a with ⟨⟨⟨xa, hxa⟩, pa⟩, ba⟩
  rcases b with ⟨⟨⟨xb, hxb⟩, pb⟩, bb⟩
  simp only [majoranaLe, fermPairLt, siteLt, liftMode, Prod.mk.injEq, Subtype.mk.injEq]

private lemma list_eq_of_perm_pairwise_antisymm {α : Type*} {R : α → α → Prop}
    (hanti : ∀ {x y}, R x y → R y x → x = y) :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise R → l₂.Pairwise R → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ hp _ _
    exact List.Perm.nil_eq hp
  | cons a as ih =>
    intro l₂ hp h1 h2
    cases l₂ with
    | nil => exact absurd hp.symm (List.not_perm_nil_cons a as)
    | cons b bs =>
      have hab : a = b := by
        by_cases heq : a = b
        · exact heq
        · have ha_in : a ∈ b :: bs := hp.subset (List.mem_cons_self ..)
          have hb_in : b ∈ a :: as := hp.symm.subset (List.mem_cons_self ..)
          have ha_bs : a ∈ bs := (List.mem_cons.mp ha_in).resolve_left heq
          have hb_as : b ∈ as := (List.mem_cons.mp hb_in).resolve_left (Ne.symm heq)
          exact hanti ((List.pairwise_cons.mp h1).1 b hb_as)
            ((List.pairwise_cons.mp h2).1 a ha_bs)
      subst hab
      congr 1
      exact ih hp.cons_inv (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2

private lemma majoranaOrderedList_liftModes {T K : Finset Site} {k₀ : ℕ}
    (hKT : K ⊆ T) (I : Finset (MajoranaIdx K k₀)) :
    majoranaOrderedList (liftModes hKT I) = (majoranaOrderedList I).map (liftMode hKT) := by
  unfold majoranaOrderedList
  have htrans : ∀ {Λ : Finset Site} (a b c : MajoranaIdx Λ k₀),
      decide (majoranaLe a b) = true → decide (majoranaLe b c) = true →
      decide (majoranaLe a c) = true := fun a b c h1 h2 =>
    decide_eq_true (majoranaLe_trans (of_decide_eq_true h1) (of_decide_eq_true h2))
  have htot : ∀ {Λ : Finset Site} (a b : MajoranaIdx Λ k₀),
      (decide (majoranaLe a b) || decide (majoranaLe b a)) = true := fun a b => by
    rcases majoranaLe_total a b with h | h <;> simp [h]
  have hp1_dec := List.pairwise_mergeSort (le := fun a b : MajoranaIdx T k₀ => decide (majoranaLe a b))
    (fun a b c => htrans a b c) (fun a b => htot a b) (liftModes hKT I).toList
  have hp1 : ((liftModes hKT I).toList.mergeSort (fun a b => decide (majoranaLe a b))).Pairwise
      majoranaLe := hp1_dec.imp (fun h => of_decide_eq_true h)
  have hpI_dec := List.pairwise_mergeSort (le := fun a b : MajoranaIdx K k₀ => decide (majoranaLe a b))
    (fun a b c => htrans a b c) (fun a b => htot a b) I.toList
  have hp2 : ((I.toList.mergeSort (fun a b => decide (majoranaLe a b))).map (liftMode hKT)).Pairwise
      majoranaLe := by
    rw [List.pairwise_map]
    exact hpI_dec.imp fun h => (majoranaLe_liftMode_iff hKT _ _).mpr (of_decide_eq_true h)
  have hnd1 : ((liftModes hKT I).toList.mergeSort (fun a b => decide (majoranaLe a b))).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  have hnd2 : ((I.toList.mergeSort (fun a b => decide (majoranaLe a b))).map (liftMode hKT)).Nodup :=
    ((List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)).map (liftMode_injective hKT)
  have hperm : ((liftModes hKT I).toList.mergeSort (fun a b => decide (majoranaLe a b))).Perm
      ((I.toList.mergeSort (fun a b => decide (majoranaLe a b))).map (liftMode hKT)) := by
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro x
    simp only [List.mem_mergeSort, Finset.mem_toList, liftModes, Finset.mem_image, List.mem_map]
  exact list_eq_of_perm_pairwise_antisymm majoranaLe_antisymm hperm hp1 hp2

private lemma linMajorana_single {Λ : Finset Site} {k₀ : ℕ} (a : MajoranaIdx Λ k₀) :
    linMajorana (Pi.single a (1 : ℂ)) = majorana a := by
  unfold linMajorana
  simp [Pi.single_apply]

private lemma foldr_majorana_conjTranspose {Λ : Finset Site} {k₀ : ℕ}
    (xs : List (MajoranaIdx Λ k₀)) :
    (xs.foldr (fun a acc => majorana a * acc) (1 : ClOp Λ k₀))ᴴ =
      xs.reverse.foldr (fun a acc => majorana a * acc) 1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldr_cons, List.reverse_cons, List.foldr_append, List.foldr_nil,
      Matrix.conjTranspose_mul, (majorana_isHermitian a).eq, ih]
    have hfold_mul : ∀ (ys : List (MajoranaIdx Λ k₀)) (M : ClOp Λ k₀),
        ys.foldr (fun b acc => majorana b * acc) M =
          ys.foldr (fun b acc => majorana b * acc) 1 * M := by
      intro ys M
      induction ys with
      | nil => simp
      | cons b ys ih' => simp only [List.foldr_cons, ih', Matrix.mul_assoc]
    rw [hfold_mul xs.reverse (majorana a * 1), Matrix.mul_one]

private lemma majoranaMonomial_conjTranspose_eq_foldr {Λ : Finset Site} {k₀ : ℕ}
    (I : Finset (MajoranaIdx Λ k₀)) :
    (majoranaMonomial I)ᴴ =
      ((majoranaOrderedList I).reverse.map fun u => Pi.single u (1 : ℂ)).foldr
        (fun c acc => linMajorana c * acc) 1 := by
  unfold majoranaMonomial
  rw [foldr_majorana_conjTranspose, List.foldr_map]
  congr 1; funext a acc; rw [linMajorana_single]

private lemma eraseIdx_map_d {α β : Type*} (g : α → β) :
    ∀ (xs : List α) (k : ℕ), (xs.map g).eraseIdx k = (xs.eraseIdx k).map g
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: xs, k + 1 => by
    simp only [List.map_cons, List.eraseIdx_cons_succ]
    exact congrArg (g a :: ·) (eraseIdx_map_d g xs k)

private lemma pfaffianList_congr_bilinear {α κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (W₁ : Matrix κ₁ κ₁ ℂ) (W₂ : Matrix κ₂ κ₂ ℂ)
    (g₁ : α → κ₁ → ℂ) (g₂ : α → κ₂ → ℂ)
    (hbil : ∀ x y : α, g₁ x ⬝ᵥ (W₁ *ᵥ g₁ y) = g₂ x ⬝ᵥ (W₂ *ᵥ g₂ y)) :
    ∀ (n : ℕ) (xs : List α), xs.length = n →
      pfaffianList W₁ (xs.map g₁) = pfaffianList W₂ (xs.map g₂) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs hlen
    cases xs with
    | nil => simp [pfaffianList]
    | cons x₀ xs' =>
      simp only [List.map_cons]
      rw [pfaffianList, pfaffianList]
      have hlen_eq : (xs'.map g₁).length = (xs'.map g₂).length := by simp
      refine Finset.sum_bij (fun (j : Fin (xs'.map g₁).length) _ => ⟨j.1, hlen_eq ▸ j.2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, hlen_eq.symm ▸ j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ => ?_)
      have hj : j.1 < xs'.length := by simpa using j.2
      have hlt : (xs'.eraseIdx j.1).length < n := by
        have := List.length_eraseIdx_of_lt hj
        simp only [List.length_cons] at hlen; omega
      have hg1 : (xs'.map g₁)[j] = g₁ (xs'[j.1]'hj) := List.getElem_map ..
      let j2 : Fin (xs'.map g₂).length := ⟨j.1, hlen_eq ▸ j.2⟩
      have hg2 : (xs'.map g₂)[j2] = g₂ (xs'[j.1]'hj) := List.getElem_map ..
      simp only [eraseIdx_map_d]
      change ((-1 : ℂ) ^ (j : ℕ)) * (g₁ x₀ ⬝ᵥ (W₁ *ᵥ (xs'.map g₁)[j])) *
          pfaffianList W₁ ((xs'.eraseIdx j.1).map g₁) =
        ((-1 : ℂ) ^ (j : ℕ)) * (g₂ x₀ ⬝ᵥ (W₂ *ᵥ (xs'.map g₂)[j2])) *
          pfaffianList W₂ ((xs'.eraseIdx j.1).map g₂)
      rw [hg1, hg2, hbil, ih _ hlt _ rfl]

private lemma norm_trace_density_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMat ρ) (A : Matrix ι ι ℂ) :
    ‖(ρ * A).trace‖ ≤ opNorm A := by
  have hHerm := hρ.1.isHermitian
  let U : Matrix ι ι ℂ := (hHerm.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  have hspec : ρ = U * Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ)) * Uᴴ :=
    hermitian_spectral_eq hHerm
  have htr_eq : (ρ * A).trace =
      ∑ i : ι, (hHerm.eigenvalues i : ℂ) * (Uᴴ * A * U) i i := by
    conv_lhs => rw [hspec]
    calc (U * Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ)) * Uᴴ * A).trace
        = (U * (Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ)) * (Uᴴ * A))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ)) * (Uᴴ * A * U)).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = ∑ i : ι, (hHerm.eigenvalues i : ℂ) * (Uᴴ * A * U) i i := by
          simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply]
  have hU1 : opNorm U ≤ 1 := opNorm_unitary_le_one_d hUU
  have hU1' : opNorm Uᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact hU1
  have hUAU_le : opNorm (Uᴴ * A * U) ≤ opNorm A := by
    calc opNorm (Uᴴ * A * U)
        ≤ opNorm (Uᴴ * A) * opNorm U := opNorm_mul_le _ _
      _ ≤ (opNorm Uᴴ * opNorm A) * opNorm U :=
          mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
      _ ≤ (1 * opNorm A) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hU1' (opNorm_nonneg _)) hU1
            (opNorm_nonneg _) (mul_nonneg (by norm_num) (opNorm_nonneg _))
      _ = opNorm A := by ring
  have hdiag_le : ∀ i : ι, ‖(Uᴴ * A * U) i i‖ ≤ opNorm A := by
    intro i
    have hq : star (Pi.single i (1 : ℂ)) ⬝ᵥ ((Uᴴ * A * U) *ᵥ Pi.single i (1 : ℂ)) =
        (Uᴴ * A * U) i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hnorm1 : ∑ k : ι, ‖(Pi.single i (1 : ℂ) : ι → ℂ) k‖ ^ 2 = 1 := by
      have hterm : ∀ k : ι, ‖(Pi.single i (1 : ℂ) : ι → ℂ) k‖ ^ 2 = if k = i then (1 : ℝ) else 0 := by
        intro k; by_cases hki : k = i
        · subst hki; simp
        · simp [hki]
      simp_rw [hterm]
      simp
    have hle := norm_dotProduct_mulVec_le (Uᴴ * A * U) (Pi.single i (1 : ℂ))
    rw [hq, hnorm1, mul_one] at hle
    exact le_trans hle hUAU_le
  have hsum_eig : ∑ i : ι, hHerm.eigenvalues i = 1 := by
    have h1 := hHerm.trace_eq_sum_eigenvalues
    rw [hρ.2] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.one_re, Complex.re_sum] at hre
    exact hre.symm
  rw [htr_eq]
  calc ‖∑ i : ι, (hHerm.eigenvalues i : ℂ) * (Uᴴ * A * U) i i‖
      ≤ ∑ i : ι, ‖(hHerm.eigenvalues i : ℂ) * (Uᴴ * A * U) i i‖ := norm_sum_le _ _
    _ = ∑ i : ι, hHerm.eigenvalues i * ‖(Uᴴ * A * U) i i‖ := by
        apply Finset.sum_congr rfl; intro i _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hρ.1.eigenvalues_nonneg i)]
    _ ≤ ∑ i : ι, hHerm.eigenvalues i * opNorm A :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hdiag_le i) (hρ.1.eigenvalues_nonneg i)
    _ = (∑ i : ι, hHerm.eigenvalues i) * opNorm A := (Finset.sum_mul _ _ _).symm
    _ = opNorm A := by rw [hsum_eig, one_mul]

private lemma opNorm_foldr_linMajorana_le_one {Λ : Finset Site} {k₀ : ℕ}
    (L : List (MajoranaIdx Λ k₀ → ℂ))
    (hL : ∀ c ∈ L, opNorm (linMajorana c) ≤ 1) :
    opNorm (L.foldr (fun c acc => linMajorana c * acc) 1) ≤ 1 := by
  induction L with
  | nil => exact opNorm_one_le_d
  | cons c cs ih =>
    simp only [List.foldr_cons]
    have hc : opNorm (linMajorana c) ≤ 1 := hL c (List.mem_cons_self ..)
    have hcs : opNorm (cs.foldr (fun c acc => linMajorana c * acc) 1) ≤ 1 :=
      ih fun c' hc' => hL c' (List.mem_cons_of_mem c hc')
    calc opNorm (linMajorana c * cs.foldr (fun c acc => linMajorana c * acc) 1)
        ≤ opNorm (linMajorana c) * opNorm (cs.foldr (fun c acc => linMajorana c * acc) 1) :=
          opNorm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul hc hcs (opNorm_nonneg _) (by norm_num)
      _ = 1 := one_mul 1

/-- Duplicated-field Pfaffian bound via ε-regularization and physical Gaussian dilation. -/
private lemma duplicated_field_pfaffian_bound
    {T K : Finset Site} {k₀ : ℕ}
    (B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ)
    (C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
    (hB_real : B.map star = B)
    (hB_im : ∀ a u, (B a u).im = 0)
    (hC_psd : C.PosSemidef)
    (hC_sym : C + C.map star = (2 : ℂ) • (1 - B * Bᵀ))
    (hBBt_le_1 : loewnerLe (B * Bᵀ) 1)
    (q : ℕ) (t : Matrix (Fin q) (Fin q) ℝ)
    (ht_psd : (t.map Complex.ofReal).PosSemidef) (ht_diag : ∀ b, t b b = 1)
    (L : List (Fin q × MajoranaIdx T k₀)) :
    ‖pfaffianList (fun p₁ p₂ : Fin q × MajoranaIdx T k₀ =>
        (t p₁.1 p₂.1 : ℂ) * C p₁.2 p₂.2)
      (L.map fun p => Pi.single p (1 : ℂ))‖ ≤ 1 := by
  let tC : Matrix (Fin q) (Fin q) ℂ := t.map Complex.ofReal
  let R : Matrix (Fin q) (Fin q) ℂ := CFC.sqrt tC
  have htC_real : tC.map star = tC := by ext a b; simp [tC, RCLike.star_def]
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg tC)
  have hR_sq : R * R = tC := CFC.sqrt_mul_sqrt_self tC ht_psd.nonneg
  have hR_real : R.map star = R := posSemidef_sqrt_real ht_psd htC_real
  have hR_symm : Rᵀ = R := by
    ext a b
    have h1 := congrFun (congrFun hR_psd.isHermitian.eq a) b
    have h2 := congrFun (congrFun hR_real b) a
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply] at h1 h2 ⊢
    rw [← h1, h2]
  -- Build disjoint translated copy lattice `T_dup` of `Fin q × T`
  let sMax : ℕ := T.sup (fun x : Site => x.1.natAbs)
  let Mx : ℤ := 2 * (sMax : ℤ) + 1
  let shift : Fin q × T → Site := fun p => (p.2.1.1 + (p.1.1 : ℤ) * Mx, p.2.1.2)
  have hshift_inj : Function.Injective shift := by
    rintro ⟨b₁, ⟨x₁, hx₁⟩⟩ ⟨b₂, ⟨x₂, hx₂⟩⟩ heq
    simp only [shift, Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have hs1 : x₁.1.natAbs ≤ sMax := Finset.le_sup (f := fun x : Site => x.1.natAbs) hx₁
    have hs2 : x₂.1.natAbs ≤ sMax := Finset.le_sup (f := fun x : Site => x.1.natAbs) hx₂
    have hb_eq : (b₁ : ℕ) = (b₂ : ℕ) := by
      by_contra hne
      have hdiff : ((b₁ : ℤ) - (b₂ : ℤ)) * Mx = x₂.1 - x₁.1 := by linarith
      have hMx_pos : (0 : ℤ) < Mx := by omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((b₁ : ℤ) - (b₂ : ℤ)) ≤ -1 := by omega
        have : ((b₁ : ℤ) - (b₂ : ℤ)) * Mx ≤ -Mx := by nlinarith
        omega
      · have : 1 ≤ ((b₁ : ℤ) - (b₂ : ℤ)) := by omega
        have : Mx ≤ ((b₁ : ℤ) - (b₂ : ℤ)) * Mx := by nlinarith
        omega
    have hb : b₁ = b₂ := Fin.ext hb_eq
    subst hb
    have hx1_eq : x₁.1 = x₂.1 := by linarith
    exact Prod.ext rfl (Subtype.ext (Prod.ext hx1_eq h2))
  let T_dup : Finset Site := (Finset.univ : Finset (Fin q × T)).image shift
  have hshift_mem : ∀ p : Fin q × T, shift p ∈ T_dup := fun p =>
    Finset.mem_image_of_mem shift (Finset.mem_univ p)
  let eSite : Fin q × T ≃ T_dup :=
    Equiv.ofBijective (fun p => ⟨shift p, hshift_mem p⟩)
      ⟨fun p₁ p₂ h => hshift_inj (congrArg Subtype.val h),
       fun ⟨y, hy⟩ => by
         obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hy
         exact ⟨p, Subtype.ext hp⟩⟩
  let eMode : Fin q × MajoranaIdx T k₀ ≃ MajoranaIdx T_dup k₀ :=
    { toFun := fun ⟨b, ⟨⟨x, p⟩, s⟩⟩ => ((eSite (b, x), p), s)
      invFun := fun ⟨⟨y, p⟩, s⟩ => ((eSite.symm y).1, (((eSite.symm y).2, p), s))
      left_inv := fun ⟨b, ⟨⟨x, p⟩, s⟩⟩ => by simp
      right_inv := fun ⟨⟨y, p⟩, s⟩ => by simp }
  have hBt_real : Bᵀ.map star = Bᵀ := by
    ext u a; have h := congrFun (congrFun hB_real a) u
    simpa [Matrix.map_apply, Matrix.transpose_apply] using h
  have hEps_bound : ∀ ε : ℝ, 0 < ε → ε < 1 →
      let Cε : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ :=
        ((1 - ε : ℝ) : ℂ) • C + (ε : ℂ) • 1
      ‖pfaffianList (fun p₁ p₂ : Fin q × MajoranaIdx T k₀ =>
          (t p₁.1 p₂.1 : ℂ) * Cε p₁.2 p₂.2)
        (L.map fun p => Pi.single p (1 : ℂ))‖ ≤ 1 := by
    intro ε hε0 hε1 Cε
    let Dε : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ :=
      ((1 - ε : ℝ) : ℂ) • (1 - B * Bᵀ) + (ε : ℂ) • 1
    have hDε_herm : Dε.IsHermitian := by
      change (((1 - ε : ℝ) : ℂ) • (1 - B * Bᵀ) + (ε : ℂ) • 1)ᴴ = _
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hBBt_le_1.isHermitian.eq, RCLike.star_def,
        Complex.conj_ofReal, Complex.conj_ofReal]
    have hDε_pd : Dε.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hDε_herm, fun v hv => ?_⟩
      have hsum_pos : 0 < ∑ i, ‖v i‖ ^ 2 := by
        have hex : ∃ i, v i ≠ 0 := by
          by_contra hall; push Not at hall; exact hv (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
          (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ i₀))
      have hre1 : 0 ≤ (star v ⬝ᵥ ((1 - B * Bᵀ) *ᵥ v)).re := hBBt_le_1.re_dotProduct_nonneg v
      have hquad1 : (star v ⬝ᵥ ((1 : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ) *ᵥ v)).re =
          ∑ i, ‖v i‖ ^ 2 := by
        rw [Matrix.one_mulVec, ← sum_norm_sq_eq_dotProduct_d, Complex.ofReal_re]
      have hre_Dε : (star v ⬝ᵥ (Dε *ᵥ v)).re =
          (1 - ε) * (star v ⬝ᵥ ((1 - B * Bᵀ) *ᵥ v)).re + ε * ∑ i, ‖v i‖ ^ 2 := by
        simp only [Dε, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, hquad1]
      rw [Complex.pos_iff]
      refine ⟨?_, (isHermitian_dotProduct_mulVec_im hDε_herm v).symm⟩
      rw [hre_Dε]
      have h1_nn : 0 ≤ (1 - ε) * (star v ⬝ᵥ ((1 - B * Bᵀ) *ᵥ v)).re :=
        mul_nonneg (by linarith) hre1
      linarith [mul_pos hε0 hsum_pos]
    have hCε_psd : Cε.PosSemidef :=
      (hC_psd.smul (Complex.nonneg_iff.mpr ⟨by simp; linarith, rfl⟩)).add
        (Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨by simp; linarith, rfl⟩))
    have hDε_real : Dε.map star = Dε := by
      show (((1 - ε : ℝ) : ℂ) • (1 - B * Bᵀ) + (ε : ℂ) • 1).map star =
        (((1 - ε : ℝ) : ℂ) • (1 - B * Bᵀ) + (ε : ℂ) • 1)
      rw [map_star_add, map_star_smul, map_star_smul, map_star_sub, map_star_one, map_star_mul,
        hB_real, hBt_real, RCLike.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    let Sε := CFC.sqrt Dε
    obtain ⟨hSε_herm, hSε_sq, hSε_pd, hSε_ri, hSε_li⟩ := posDef_sqrt_props_d hDε_pd
    change Sε.IsHermitian at hSε_herm
    have hSε_real : Sε.map star = Sε := posSemidef_sqrt_real hDε_pd.posSemidef hDε_real
    have hSε_symm : Sεᵀ = Sε := by
      ext a b
      have h1 := congrFun (congrFun hSε_herm.eq a) b
      have h2 := congrFun (congrFun hSε_real b) a
      simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply] at h1 h2 ⊢
      rw [← h1, h2]
    have hSε_det : IsUnit Sε.det := (Matrix.isUnit_iff_isUnit_det Sε).mp hSε_pd.isUnit
    have hSεi_real : (Sε⁻¹).map star = Sε⁻¹ := by
      have h := (map_star_inv hSε_det).2; rwa [hSε_real] at h
    have hSεi_herm : (Sε⁻¹).IsHermitian := posDef_inv_isHermitian_d hSε_pd
    let Ctil : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ := Sε⁻¹ * Cε * Sε⁻¹
    have hCtil_psd : Ctil.PosSemidef := by
      have h := hCε_psd.conjTranspose_mul_mul_same Sε⁻¹
      simpa only [Ctil, hSεi_herm.eq] using h
    have hCtil_sym : Ctil + Ctil.map star = (2 : ℂ) • 1 := by
      have hCε_sym : Cε + Cε.map star = (2 : ℂ) • Dε := by
        have hCε_star : Cε.map star = ((1 - ε : ℝ) : ℂ) • C.map star + (ε : ℂ) • 1 := by
          show (((1 - ε : ℝ) : ℂ) • C + (ε : ℂ) • 1).map star = _
          rw [map_star_add, map_star_smul, map_star_smul, map_star_one]
          simp only [RCLike.star_def, Complex.conj_ofReal]
        rw [hCε_star]
        calc (((1 - ε : ℝ) : ℂ) • C + (ε : ℂ) • 1) +
              (((1 - ε : ℝ) : ℂ) • C.map star + (ε : ℂ) • 1)
            = ((1 - ε : ℝ) : ℂ) • (C + C.map star) + (2 : ℂ) • ((ε : ℂ) • 1) := by
              rw [smul_add, two_smul]; abel
          _ = (2 : ℂ) • (((1 - ε : ℝ) : ℂ) • (1 - B * Bᵀ) + (ε : ℂ) • 1) := by
              rw [hC_sym, smul_add, smul_comm ((1 - ε : ℝ) : ℂ) (2 : ℂ)]
      calc Ctil + Ctil.map star
          = Sε⁻¹ * (Cε + Cε.map star) * Sε⁻¹ := by
            simp only [Ctil, map_star_mul, hSεi_real, Matrix.mul_add, Matrix.add_mul]
        _ = (2 : ℂ) • (Sε⁻¹ * (Sε * Sε) * Sε⁻¹) := by
            rw [hCε_sym, hSε_sq, Matrix.mul_smul, Matrix.smul_mul]
        _ = (2 : ℂ) • 1 := by
            have h1 : Sε⁻¹ * (Sε * Sε) * Sε⁻¹ = 1 := by
              calc Sε⁻¹ * (Sε * Sε) * Sε⁻¹ = (Sε⁻¹ * Sε) * (Sε * Sε⁻¹) := by simp only [Matrix.mul_assoc]
                _ = 1 := by rw [hSε_li, hSε_ri, Matrix.mul_one]
            rw [h1]
    let C_dup : Matrix (MajoranaIdx T_dup k₀) (MajoranaIdx T_dup k₀) ℂ :=
      Matrix.of fun i j => if (eMode.symm i).1 = (eMode.symm j).1 then
        Ctil (eMode.symm i).2 (eMode.symm j).2 else 0
    have hCdup_psd : C_dup.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · change C_dupᴴ = C_dup
        ext i j
        simp only [C_dup, Matrix.conjTranspose_apply, Matrix.of_apply]
        by_cases h : (eMode.symm i).1 = (eMode.symm j).1
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h.symm hn),
              ite_eq_left_iff.mpr (fun hn => absurd h hn)]
          exact congrFun (congrFun hCtil_psd.isHermitian.eq (eMode.symm i).2) (eMode.symm j).2
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp.symm h),
              ite_eq_right_iff.mpr (fun hp => absurd hp h), star_zero]
      · have hquad : star v ⬝ᵥ (C_dup *ᵥ v) =
            ∑ b : Fin q, star (fun a => v (eMode (b, a))) ⬝ᵥ
              (Ctil *ᵥ (fun a => v (eMode (b, a)))) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
          rw [← eMode.sum_comp]
          simp_rw [← eMode.sum_comp]
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro a₁ _
          rw [Fintype.sum_prod_type]
          congr 1
          have hterm : ∀ b' : Fin q,
              (∑ a₂ : MajoranaIdx T k₀,
                C_dup (eMode (b, a₁)) (eMode (b', a₂)) * v (eMode (b', a₂))) =
              if b = b' then ∑ a₂ : MajoranaIdx T k₀,
                Ctil a₁ a₂ * v (eMode (b', a₂)) else 0 := by
            intro b'
            by_cases hbb : b = b'
            · simp only [hbb, ↓reduceIte]
              apply Finset.sum_congr rfl; intro a₂ _
              simp [C_dup]
            · simp only [hbb, ↓reduceIte]
              apply Finset.sum_eq_zero; intro a₂ _
              simp [C_dup, hbb]
          simp_rw [hterm]
          simp [Finset.sum_ite_eq]
        rw [hquad]
        exact Finset.sum_nonneg fun b _ =>
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp hCtil_psd).2 (fun a => v (eMode (b, a)))
    have hCdup_sym : C_dup + C_dup.map star = (2 : ℂ) • 1 := by
      ext i j
      simp only [C_dup, Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      by_cases h1 : (eMode.symm i).1 = (eMode.symm j).1
      · simp only [h1, ↓reduceIte]
        have h2 := congrFun (congrFun hCtil_sym (eMode.symm i).2) (eMode.symm j).2
        simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul] at h2
        rw [h2]
        by_cases hij : i = j
        · subst hij; simp
        · have h2ne : (eMode.symm i).2 ≠ (eMode.symm j).2 := by
            intro heq2; apply hij
            exact eMode.symm.injective (Prod.ext h1 heq2)
          simp [hij, h2ne]
      · have hij : i ≠ j := fun h => h1 (by rw [h])
        simp only [h1, hij, ↓reduceIte, star_zero, add_zero, mul_zero]
    obtain ⟨ρ_dup, hρdup_dens, _, hWick_dup⟩ :=
      exists_gaussian_state_of_twoPoint C_dup hCdup_psd hCdup_sym
    let vFun : Fin q × MajoranaIdx T k₀ → MajoranaIdx T_dup k₀ → ℂ :=
      fun p i => R p.1 (eMode.symm i).1 * Sε p.2 (eMode.symm i).2
    have hv_real : ∀ p i, star (vFun p i) = vFun p i := by
      intro p i
      have h1 : star (R p.1 (eMode.symm i).1) = R p.1 (eMode.symm i).1 :=
        congrFun (congrFun hR_real p.1) (eMode.symm i).1
      have h2 : star (Sε p.2 (eMode.symm i).2) = Sε p.2 (eMode.symm i).2 :=
        congrFun (congrFun hSε_real p.2) (eMode.symm i).2
      change star (R p.1 (eMode.symm i).1 * Sε p.2 (eMode.symm i).2) =
        R p.1 (eMode.symm i).1 * Sε p.2 (eMode.symm i).2
      rw [star_mul', h1, h2, mul_comm]
    have hv_opNorm : ∀ p : Fin q × MajoranaIdx T k₀, opNorm (linMajorana (vFun p)) ≤ 1 := by
      intro p
      have hψ_herm : (linMajorana (vFun p)).IsHermitian := by
        change (linMajorana (vFun p))ᴴ = linMajorana (vFun p)
        unfold linMajorana
        rw [Matrix.conjTranspose_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Matrix.conjTranspose_smul, hv_real p i, (majorana_isHermitian i).eq]
      have hψ_sq : linMajorana (vFun p) * linMajorana (vFun p) =
          (vFun p ⬝ᵥ vFun p) • (1 : ClOp T_dup k₀) := by
        have hanti := linMajorana_anticomm (vFun p) (vFun p)
        have h2 : (2 : ℂ) • (linMajorana (vFun p) * linMajorana (vFun p)) =
            (2 : ℂ) • ((vFun p ⬝ᵥ vFun p) • (1 : ClOp T_dup k₀)) := by
          rw [two_smul, hanti, smul_smul]
        exact smul_right_injective (ClOp T_dup k₀) (by norm_num : (2 : ℂ) ≠ 0) h2
      have hv_dot : vFun p ⬝ᵥ vFun p = Dε p.2 p.2 := by
        simp only [dotProduct, vFun]
        rw [← eMode.sum_comp, Fintype.sum_prod_type]
        have hfact : ∑ c : Fin q, ∑ a' : MajoranaIdx T k₀,
            (R p.1 c * Sε p.2 a') * (R p.1 c * Sε p.2 a') =
            (∑ c : Fin q, R p.1 c * R c p.1) * (∑ a' : MajoranaIdx T k₀, Sε p.2 a' * Sε a' p.2) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro c _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a' _
          have hRc : R c p.1 = R p.1 c := congrFun (congrFun hR_symm p.1) c
          have hSa : Sε a' p.2 = Sε p.2 a' := congrFun (congrFun hSε_symm p.2) a'
          rw [hRc, hSa]; ring
        have hsumR : ∑ c : Fin q, R p.1 c * R c p.1 = 1 := by
          have h := congrFun (congrFun hR_sq p.1) p.1
          simpa [Matrix.mul_apply, tC, ht_diag p.1] using h
        have hsumS : ∑ a' : MajoranaIdx T k₀, Sε p.2 a' * Sε a' p.2 = Dε p.2 p.2 := by
          have h := congrFun (congrFun hSε_sq p.2) p.2
          simpa [Matrix.mul_apply] using h
        simpa [Equiv.symm_apply_apply] using hfact.trans (by rw [hsumR, hsumS, one_mul])
      have hDε_diag_le : ‖Dε p.2 p.2‖ ≤ 1 := by
        have hre_ge : 0 ≤ (Dε p.2 p.2).re := by
          have h1 := hDε_pd.posSemidef.re_dotProduct_nonneg (Pi.single p.2 (1 : ℂ))
          have hval : star (Pi.single p.2 (1 : ℂ)) ⬝ᵥ (Dε *ᵥ Pi.single p.2 (1 : ℂ)) = Dε p.2 p.2 := by
            simp [dotProduct, Matrix.mulVec, Pi.single_apply]
          rwa [hval] at h1
        have him0 : (Dε p.2 p.2).im = 0 := by
          have h := congrFun (congrFun hDε_real p.2) p.2
          simp only [Matrix.map_apply, RCLike.star_def] at h
          exact Complex.conj_eq_iff_im.mp h
        have hBBt_nn : 0 ≤ ((B * Bᵀ) p.2 p.2).re := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Complex.re_sum]
          apply Finset.sum_nonneg; intro u _
          rw [Complex.mul_re, hB_im p.2 u, mul_zero, sub_zero]
          exact mul_self_nonneg _
        have hre_le : (Dε p.2 p.2).re ≤ 1 := by
          simp only [Dε, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
            smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.sub_re, Complex.one_re, zero_mul, sub_zero, mul_one]
          nlinarith
        have heq_r : Dε p.2 p.2 = ((Dε p.2 p.2).re : ℂ) := Complex.ext rfl him0
        rw [heq_r, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre_ge]
        exact hre_le
      apply opNorm_le_sqrt_of_conjTranspose_mul_self_d (linMajorana (vFun p)) (by norm_num)
      rw [hψ_herm.eq, hψ_sq, hv_dot, one_pow]
      change ‖Dε p.2 p.2 • (1 : ClOp T_dup k₀)‖ ≤ 1
      rw [norm_smul]
      calc ‖Dε p.2 p.2‖ * opNorm (1 : ClOp T_dup k₀)
          ≤ 1 * 1 := mul_le_mul hDε_diag_le opNorm_one_le_d (opNorm_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    have hbil : ∀ p₁ p₂ : Fin q × MajoranaIdx T k₀,
        Pi.single p₁ (1 : ℂ) ⬝ᵥ
          ((fun q₁ q₂ : Fin q × MajoranaIdx T k₀ => (t q₁.1 q₂.1 : ℂ) * Cε q₁.2 q₂.2) *ᵥ
            Pi.single p₂ (1 : ℂ)) =
        vFun p₁ ⬝ᵥ (C_dup *ᵥ vFun p₂) := by
      intro p₁ p₂
      have hlhs : Pi.single p₁ (1 : ℂ) ⬝ᵥ
          ((fun q₁ q₂ : Fin q × MajoranaIdx T k₀ => (t q₁.1 q₂.1 : ℂ) * Cε q₁.2 q₂.2) *ᵥ
            Pi.single p₂ (1 : ℂ)) = (t p₁.1 p₂.1 : ℂ) * Cε p₁.2 p₂.2 := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hlhs]
      symm
      simp only [dotProduct, Matrix.mulVec, vFun]
      rw [← eMode.sum_comp]
      simp_rw [← eMode.sum_comp]
      rw [Fintype.sum_prod_type]
      have hstep : ∀ c : Fin q,
          (∑ a₁ : MajoranaIdx T k₀, (R p₁.1 c * Sε p₁.2 a₁) *
            ∑ x : Fin q × MajoranaIdx T k₀,
              C_dup (eMode (c, a₁)) (eMode x) * (R p₂.1 x.1 * Sε p₂.2 x.2)) =
          (R p₁.1 c * R c p₂.1) *
            ∑ a₁ : MajoranaIdx T k₀, ∑ a₂ : MajoranaIdx T k₀,
              Sε p₁.2 a₁ * Ctil a₁ a₂ * Sε a₂ p₂.2 := by
        intro c
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a₁ _
        rw [Fintype.sum_prod_type]
        have hinner : ∑ c' : Fin q, ∑ a₂ : MajoranaIdx T k₀,
            C_dup (eMode (c, a₁)) (eMode (c', a₂)) * (R p₂.1 c' * Sε p₂.2 a₂) =
            ∑ a₂ : MajoranaIdx T k₀, Ctil a₁ a₂ * (R p₂.1 c * Sε p₂.2 a₂) := by
          have ht : ∀ c' : Fin q,
              (∑ a₂ : MajoranaIdx T k₀,
                C_dup (eMode (c, a₁)) (eMode (c', a₂)) * (R p₂.1 c' * Sε p₂.2 a₂)) =
              if c = c' then ∑ a₂ : MajoranaIdx T k₀, Ctil a₁ a₂ * (R p₂.1 c' * Sε p₂.2 a₂) else 0 := by
            intro c'
            by_cases hcc : c = c'
            · simp only [hcc, ↓reduceIte]; apply Finset.sum_congr rfl; intro a₂ _; simp [C_dup]
            · simp only [hcc, ↓reduceIte]; apply Finset.sum_eq_zero; intro a₂ _; simp [C_dup, hcc]
          simp_rw [ht]; simp [Finset.sum_ite_eq]
        rw [hinner, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a₂ _
        have hRc : R c p₂.1 = R p₂.1 c := congrFun (congrFun hR_symm p₂.1) c
        have hSa : Sε a₂ p₂.2 = Sε p₂.2 a₂ := congrFun (congrFun hSε_symm p₂.2) a₂
        rw [hRc, hSa]; ring
      have heq_sum : ∑ x : Fin q, ∑ y : MajoranaIdx T k₀,
          R p₁.1 (eMode.symm (eMode (x, y))).1 * Sε p₁.2 (eMode.symm (eMode (x, y))).2 *
            ∑ z : Fin q × MajoranaIdx T k₀,
              C_dup (eMode (x, y)) (eMode z) *
                (R p₂.1 (eMode.symm (eMode z)).1 * Sε p₂.2 (eMode.symm (eMode z)).2) =
          (∑ c : Fin q, R p₁.1 c * R c p₂.1) *
            (∑ a₁ : MajoranaIdx T k₀, ∑ a₂ : MajoranaIdx T k₀, Sε p₁.2 a₁ * Ctil a₁ a₂ * Sε a₂ p₂.2) := by
        simp only [Equiv.symm_apply_apply]
        simp_rw [hstep, ← Finset.sum_mul]
      rw [heq_sum]
      have hRR : ∑ c : Fin q, R p₁.1 c * R c p₂.1 = (t p₁.1 p₂.1 : ℂ) := by
        have h := congrFun (congrFun hR_sq p₁.1) p₂.1
        simpa [Matrix.mul_apply, tC] using h
      have hSC : ∑ a₁ : MajoranaIdx T k₀, ∑ a₂ : MajoranaIdx T k₀,
          Sε p₁.2 a₁ * Ctil a₁ a₂ * Sε a₂ p₂.2 = Cε p₁.2 p₂.2 := by
        have hmat : Sε * Ctil * Sε = Cε := by
          calc Sε * (Sε⁻¹ * Cε * Sε⁻¹) * Sε
              = (Sε * Sε⁻¹) * Cε * (Sε⁻¹ * Sε) := by simp only [Matrix.mul_assoc]
            _ = Cε := by rw [hSε_ri, hSε_li, Matrix.one_mul, Matrix.mul_one]
        have h := congrFun (congrFun hmat p₁.2) p₂.2
        rw [← h]
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hRR, hSC]
    have hpf_eq : pfaffianList (fun p₁ p₂ : Fin q × MajoranaIdx T k₀ =>
          (t p₁.1 p₂.1 : ℂ) * Cε p₁.2 p₂.2) (L.map fun p => Pi.single p (1 : ℂ)) =
        pfaffianList C_dup (L.map vFun) :=
      pfaffianList_congr_bilinear _ C_dup _ vFun hbil L.length L rfl
    rw [hpf_eq, ← hWick_dup (L.map vFun)]
    exact le_trans (norm_trace_density_mul_le hρdup_dens _)
      (opNorm_foldr_linMajorana_le_one (L.map vFun) fun c hc => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
        exact hv_opNorm p)
  -- Pass to the limit `ε = 1/(n+2) → 0⁺`
  let εn : ℕ → ℝ := fun n => (((n : ℝ) + 2))⁻¹
  have hεn_lim : Filter.Tendsto εn Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 2) |>.congr
        fun n => by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat])
  let Wmat : ℝ → Matrix (Fin q × MajoranaIdx T k₀) (Fin q × MajoranaIdx T k₀) ℂ :=
    fun ε p₁ p₂ => (t p₁.1 p₂.1 : ℂ) * ((((1 - ε : ℝ) : ℂ) • C + (ε : ℂ) • 1) p₁.2 p₂.2)
  have hWmat_cont : Continuous Wmat := by
    apply continuous_matrix; intro p₁ p₂
    simp only [Wmat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_const.mul
      (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
        ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const))
  have hW0 : Wmat 0 = fun p₁ p₂ : Fin q × MajoranaIdx T k₀ => (t p₁.1 p₂.1 : ℂ) * C p₁.2 p₂.2 := by
    ext p₁ p₂; simp [Wmat]
  have hlim : Filter.Tendsto (fun n => ‖pfaffianList (Wmat (εn n))
      (L.map fun p => Pi.single p (1 : ℂ))‖) Filter.atTop
      (nhds ‖pfaffianList (Wmat 0) (L.map fun p => Pi.single p (1 : ℂ))‖) :=
    (continuous_norm.comp ((continuous_pfaffianList _ _ rfl).comp hWmat_cont)).continuousAt.tendsto.comp
      hεn_lim
  rw [← hW0]
  exact le_of_tendsto hlim (Filter.Eventually.of_forall fun n => by
    have hε0 : 0 < εn n := inv_pos.mpr (by positivity)
    have hε1 : εn n < 1 := by
      have hgt : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact inv_lt_one_of_one_lt₀ hgt
    exact hEps_bound (εn n) hε0 hε1)

/-- **Lemma 6.2 (Exact Gaussian Stinespring Dilation)** for `sys : QuadraticMajoranaHam T k₀ r J lam`,
`β > 0`, and `K ⊆ T`:
1. `G_TT = tanh(β (i A₀)/2)`, `S_TT = sech(β (i A₀)/2)` (real), `W_TT = 1 + G_TT`.
2. `ρ_K^{(0)} = fermPartialTrace hKT (gibbsState β sys.H0) = gibbsState 1 (quadOp X_K)` with
   `X_K = twoAtanhMat G_KK`, `S_K = CFC.sqrt (1 - G_KK * G_KK)` (real, `PosDef`),
   `B = S_TK * S_K⁻¹` (real), `C = W_TT - B * W_KK * Bᵀ`.
3. `B * Bᵀ ≤ₗ 1`, `0 ≤ₗ C ≤ₗ 2 • (1 - B * Bᵀ)`, `C + C.map star = 2 • (1 - B * Bᵀ)`.
4. For any `W ⊆ K` and restricted real matrix `B_W a u = if u ∈ W then B a u else 0`,
   the whitened conditional expectation `Φ(X)` satisfies the exact Wick dilation identity,
   and for any finite block count `q : ℕ`, any real PSD Gram matrix `t : Matrix (Fin q) (Fin q) ℝ`
   with `t b b = 1`, and any list of `(block, mode)` pairs, the duplicated-field Pfaffian
   satisfies `‖pfaffianList (fun p₁ p₂ => (t p₁.1 p₂.1 : ℂ) * C p₁.2 p₂.2) L‖ ≤ 1` whenever
   every vector in `L` is a standard basis vector (single mode insertion). -/
theorem lemma_6_2_gaussian_stinespring_dilation
    {T K : Finset Site} {k₀ r : ℕ} {β J lam : ℝ}
    (hKT : K ⊆ T) (hβ : 0 < β)
    (sys : QuadraticMajoranaHam T k₀ r J lam) :
    let A0C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ := sys.A₀.map Complex.ofReal
    let X_T : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ := (β : ℂ) • (Complex.I • A0C)
    let E_T : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ := matExp (-X_T)
    let W_TT : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ := (2 : ℂ) • (1 + E_T)⁻¹
    let G_TT : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ := W_TT - 1
    let S_TT : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ :=
      (2 : ℂ) • matExp (((-(1 : ℝ) / 2) : ℂ) • X_T) * (1 + E_T)⁻¹
    let G_KK : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ :=
      G_TT.submatrix (liftMode hKT) (liftMode hKT)
    let W_KK : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ := 1 + G_KK
    let X_K : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ := twoAtanhMat G_KK
    let S_K : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ := CFC.sqrt (1 - G_KK * G_KK)
    let S_TK : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ :=
      fun a u => S_TT a (liftMode hKT u)
    let B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ := S_TK * S_K⁻¹
    let C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ := W_TT - B * W_KK * Bᵀ
    let ρ₀ : ClOp T k₀ := gibbsState β sys.H0
    let ρK₀ : ClOp K k₀ := fermPartialTrace hKT ρ₀
    (∀ a b, (S_TT a b).im = 0) ∧
    (∀ u v, (S_K u v).im = 0) ∧
    (∀ a u, (B a u).im = 0) ∧
    S_K.PosDef ∧
    ρK₀ = gibbsState 1 (quadOp X_K) ∧
    loewnerLe (B * Bᵀ) 1 ∧
    C.PosSemidef ∧
    loewnerLe C ((2 : ℂ) • (1 - B * Bᵀ)) ∧
    C + C.map star = (2 : ℂ) • (1 - B * Bᵀ) ∧
    (∀ (q : ℕ) (t : Matrix (Fin q) (Fin q) ℝ),
      (t.map Complex.ofReal).PosSemidef → (∀ b, t b b = 1) →
      ∀ (L : List (Fin q × MajoranaIdx T k₀)),
        ‖pfaffianList (fun p₁ p₂ : Fin q × MajoranaIdx T k₀ =>
            (t p₁.1 p₂.1 : ℂ) * C p₁.2 p₂.2)
          (L.map fun p => Pi.single p (1 : ℂ))‖ ≤ 1) := by
  intro A0C X_T E_T W_TT G_TT S_TT G_KK W_KK X_K S_K S_TK B C ρ₀ ρK₀
  -- Step 1: Basic properties of `X_T`
  have hA0C_skew : A0Cᵀ = -A0C := by
    ext a b
    have h := congrFun (congrFun sys.hSkew a) b
    simp only [A0C, Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply] at h ⊢
    exact_mod_cast h
  have hA0C_real : A0C.map star = A0C := by
    ext a b
    simp only [A0C, Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal]
  have hXT_skew : X_Tᵀ = -X_T := by
    simp only [X_T, Matrix.transpose_smul, hA0C_skew, smul_neg]
  have hXT_real_neg : X_T.map star = -X_T := by
    show ((β : ℂ) • (Complex.I • A0C)).map star = -((β : ℂ) • (Complex.I • A0C))
    rw [map_star_smul, map_star_smul, hA0C_real]
    simp only [RCLike.star_def, Complex.conj_ofReal, Complex.conj_I, neg_smul, smul_neg]
  have hXT_herm : X_T.IsHermitian := by
    change X_Tᴴ = X_T
    ext a b
    have h1 := congrFun (congrFun hXT_skew a) b
    have h2 := congrFun (congrFun hXT_real_neg b) a
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.neg_apply] at h1 h2 ⊢
    rw [h2, h1, neg_neg]
  have hXT_norm : opNorm X_T ≤ β * J := by
    change ‖(β : ℂ) • (Complex.I • A0C)‖ ≤ β * J
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ,
      Complex.norm_I, one_mul]
    exact mul_le_mul_of_nonneg_left sys.hNorm (le_of_lt hβ)
  -- Relate `quadOp X_T` and `sys.H0`, hence `ρ₀ = gibbsState 1 (quadOp X_T)`
  have hquadXT : quadOp X_T = (β : ℂ) • sys.H0 := by
    unfold quadOp QuadraticMajoranaHam.H0
    simp only [X_T, A0C, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [smul_smul, smul_smul, smul_smul]
    congr 1; ring
  have hρ₀_eq : ρ₀ = gibbsState 1 (quadOp X_T) := by
    simp only [ρ₀, gibbsState, gibbsUnnorm, hquadXT, neg_smul, one_smul, Complex.ofReal_one]
  -- Apply `gaussian_wick_theorem` to `X_T`
  obtain ⟨hρ₀_pd, hρ₀_dens, hρ₀_even, h1ET_det, hWTT_psd, hWTT_norm, hWick_T⟩ :=
    gaussian_wick_theorem hXT_herm hXT_skew
  -- Spectral properties of `E_T`, `W_TT`, `G_TT`, `S_TT`
  let U : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ :=
    (hXT_herm.eigenvectorUnitary : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hXT_herm.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hXT_herm.eigenvectorUnitary
  have hET_spec : E_T = U * Matrix.diagonal (fun i => (Real.exp (-hXT_herm.eigenvalues i) : ℂ)) * Uᴴ := by
    have hs := matExp_spectral hXT_herm (-1)
    simp only [neg_one_smul, neg_one_mul] at hs
    rw [show E_T = matExp (-X_T) from rfl, hs]
    congr 2; ext i j; simp only [Matrix.diagonal_apply]
    split_ifs
    · rw [← Complex.ofReal_neg, Complex.ofReal_exp]
    · rfl
  have h1ET_spec : 1 + E_T =
      U * Matrix.diagonal (fun i => ((1 + Real.exp (-hXT_herm.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
    rw [hET_spec]
    calc 1 + U * Matrix.diagonal (fun i => (Real.exp (-hXT_herm.eigenvalues i) : ℂ)) * Uᴴ
        = U * (1 : Matrix _ _ ℂ) * Uᴴ +
          U * Matrix.diagonal (fun i => (Real.exp (-hXT_herm.eigenvalues i) : ℂ)) * Uᴴ := by
          rw [Matrix.mul_one, hUU']
      _ = U * (1 + Matrix.diagonal (fun i => (Real.exp (-hXT_herm.eigenvalues i) : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_add, Matrix.add_mul]
      _ = U * Matrix.diagonal (fun i => ((1 + Real.exp (-hXT_herm.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
          congr 2; ext i j
          simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, Complex.ofReal_add,
            Complex.ofReal_one]
          split_ifs <;> simp
  have h1ET_inv : (1 + E_T)⁻¹ =
      U * Matrix.diagonal (fun i => (((1 + Real.exp (-hXT_herm.eigenvalues i) : ℝ) : ℂ))⁻¹) * Uᴴ := by
    have h := (unitary_conj_diagonal_inv hUU hUU'
      (d := fun i => ((1 + Real.exp (-hXT_herm.eigenvalues i) : ℝ) : ℂ))
      (fun i => by exact_mod_cast (ne_of_gt (add_pos zero_lt_one (Real.exp_pos _))))).2
    rwa [← h1ET_spec] at h
  have hWTT_spec : W_TT =
      U * Matrix.diagonal (fun i => ((2 / (1 + Real.exp (-hXT_herm.eigenvalues i)) : ℝ) : ℂ)) * Uᴴ := by
    simp only [W_TT, h1ET_inv]
    rw [smul_unitary_conj_diagonal]
    congr 2; ext i j; simp only [Matrix.diagonal_apply]
    split_ifs
    · push_cast; ring
    · rfl
  have hGTT_spec : G_TT =
      U * Matrix.diagonal (fun i => ((Real.tanh (hXT_herm.eigenvalues i / 2) : ℝ) : ℂ)) * Uᴴ := by
    have h1_eq : (1 : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ) = U * (1 : Matrix _ _ ℂ) * Uᴴ := by
      rw [Matrix.mul_one, hUU']
    calc G_TT = W_TT - 1 := rfl
      _ = U * (Matrix.diagonal (fun i => ((2 / (1 + Real.exp (-hXT_herm.eigenvalues i)) : ℝ) : ℂ)) - 1) * Uᴴ := by
          conv_lhs => rw [hWTT_spec, h1_eq]
          simp only [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i => ((Real.tanh (hXT_herm.eigenvalues i / 2) : ℝ) : ℂ)) * Uᴴ := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
            have hreal : 2 / (1 + Real.exp (-hXT_herm.eigenvalues i)) - 1 =
                Real.tanh (hXT_herm.eigenvalues i / 2) := by
              rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
              have hpos1 : 0 < 1 + Real.exp (-hXT_herm.eigenvalues i) := by positivity
              have hpos2 : 0 < Real.exp (hXT_herm.eigenvalues i / 2) +
                  Real.exp (-(hXT_herm.eigenvalues i / 2)) := by positivity
              rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
              rw [sub_eq_iff_eq_add, div_eq_iff (ne_of_gt hpos1)]
              have hmul : ((Real.exp (hXT_herm.eigenvalues i / 2) - Real.exp (-(hXT_herm.eigenvalues i / 2))) /
                  (Real.exp (hXT_herm.eigenvalues i / 2) + Real.exp (-(hXT_herm.eigenvalues i / 2))) + 1) *
                  (1 + Real.exp (-hXT_herm.eigenvalues i)) = 2 := by
                rw [div_add_one (ne_of_gt hpos2)]
                have hnum : (Real.exp (hXT_herm.eigenvalues i / 2) - Real.exp (-(hXT_herm.eigenvalues i / 2)) +
                    (Real.exp (hXT_herm.eigenvalues i / 2) + Real.exp (-(hXT_herm.eigenvalues i / 2)))) =
                    2 * Real.exp (hXT_herm.eigenvalues i / 2) := by ring
                rw [hnum, div_mul_eq_mul_div, div_eq_iff (ne_of_gt hpos2)]
                calc 2 * Real.exp (hXT_herm.eigenvalues i / 2) * (1 + Real.exp (-hXT_herm.eigenvalues i))
                    = 2 * Real.exp (hXT_herm.eigenvalues i / 2) +
                      2 * (Real.exp (hXT_herm.eigenvalues i / 2) * Real.exp (-hXT_herm.eigenvalues i)) := by ring
                  _ = 2 * Real.exp (hXT_herm.eigenvalues i / 2) +
                      2 * Real.exp (-(hXT_herm.eigenvalues i / 2)) := by
                      congr 2; rw [← Real.exp_add]; congr 1; ring
                  _ = 2 * (Real.exp (hXT_herm.eigenvalues i / 2) +
                      Real.exp (-(hXT_herm.eigenvalues i / 2))) := by ring
              exact hmul.symm
            exact_mod_cast hreal
          · simp [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  -- Step 2: `S_TT` is real (`S_TT.map star = S_TT`) and Hermitian, hence symmetric
  have hSTT_real : S_TT.map star = S_TT := by
    have hE_comm : Commute (matExp (((1 : ℝ) / 2 : ℂ) • X_T)) (matExp (-X_T)) := by
      have hc : Commute (((1 : ℝ) / 2 : ℂ) • X_T) (-X_T) := by
        simp [Commute, SemiconjBy]
      unfold matExp
      exact Matrix.exp_add_of_commute _ _ hc |>.symm.trans
        (by rw [add_comm]; exact Matrix.exp_add_of_commute _ _ hc.symm)
    have hE_half : matExp (((1 : ℝ) / 2 : ℂ) • X_T) * E_T =
        matExp (((-(1 : ℝ) / 2) : ℂ) • X_T) := by
      have hc : Commute (((1 : ℝ) / 2 : ℂ) • X_T) (-X_T) := by
        simp [Commute, SemiconjBy]
      rw [← matExp_add_comm hc]
      congr 1
      have hsc : ((1 : ℝ) / 2 : ℂ) • X_T + -X_T = (((-(1 : ℝ) / 2) : ℂ)) • X_T := by
        rw [← neg_one_smul ℂ X_T, ← add_smul]; congr 1; push_cast; ring
      exact hsc
    have h1ET_conj : (1 + E_T).map star = 1 + matExp X_T := by
      rw [map_star_add, map_star_one, show E_T = matExp (-X_T) from rfl, matExp_map_star]
      have hneg : (-X_T).map star = X_T := by
        ext a b
        have h := congrFun (congrFun hXT_real_neg a) b
        simp only [Matrix.map_apply, Matrix.neg_apply, star_neg] at h ⊢
        rw [h, neg_neg]
      rw [hneg]
    have hmul_ET : E_T * (1 + matExp X_T) = 1 + E_T := by
      rw [Matrix.mul_add, Matrix.mul_one, show E_T = matExp (-X_T) from rfl,
        (matExp_mul_neg X_T).2, add_comm]
    have h1EX_inv : (1 + matExp X_T)⁻¹ = (1 + E_T)⁻¹ * E_T := by
      have hdetX : IsUnit (1 + matExp X_T).det := by
        rw [← h1ET_conj]; exact (map_star_inv h1ET_det).1
      have hri := Matrix.mul_nonsing_inv (1 + matExp X_T) hdetX
      have hli := Matrix.nonsing_inv_mul (1 + E_T) h1ET_det
      calc (1 + matExp X_T)⁻¹
          = (1 + E_T)⁻¹ * ((1 + E_T) * (1 + matExp X_T)⁻¹) := by
            rw [← Matrix.mul_assoc, hli, Matrix.one_mul]
        _ = (1 + E_T)⁻¹ * (E_T * ((1 + matExp X_T) * (1 + matExp X_T)⁻¹)) := by
            rw [← hmul_ET, Matrix.mul_assoc]
        _ = (1 + E_T)⁻¹ * E_T := by rw [hri, Matrix.mul_one]
    have hET_comm_inv : E_T * (1 + E_T)⁻¹ = (1 + E_T)⁻¹ * E_T := by
      have h1 : E_T * (1 + E_T) = (1 + E_T) * E_T := by simp [Matrix.mul_add, Matrix.add_mul]
      have hri := Matrix.mul_nonsing_inv (1 + E_T) h1ET_det
      have hli := Matrix.nonsing_inv_mul (1 + E_T) h1ET_det
      calc E_T * (1 + E_T)⁻¹
          = (1 + E_T)⁻¹ * ((1 + E_T) * E_T) * (1 + E_T)⁻¹ := by
            rw [← Matrix.mul_assoc, hli, Matrix.one_mul]
        _ = (1 + E_T)⁻¹ * (E_T * (1 + E_T)) * (1 + E_T)⁻¹ := by rw [← h1]
        _ = (1 + E_T)⁻¹ * E_T := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hri, Matrix.mul_one]
    have hhalf_star : (matExp (((-(1 : ℝ) / 2) : ℂ) • X_T)).map star =
        matExp (((1 : ℝ) / 2 : ℂ) • X_T) := by
      rw [matExp_map_star, map_star_smul, hXT_real_neg]
      congr 1
      have hsc : star ((-(1 : ℝ) / 2 : ℂ)) = (-(1 : ℝ) / 2 : ℂ) := by simp
      rw [hsc, smul_neg, ← neg_smul]; congr 1; ring
    have h2star : star (2 : ℂ) = 2 := by simp
    simp only [S_TT]
    rw [map_star_mul, map_star_smul, h2star, hhalf_star, (map_star_inv h1ET_det).2,
      h1ET_conj, h1EX_inv, ← hET_comm_inv]
    calc (2 : ℂ) • matExp (((1 : ℝ) / 2 : ℂ) • X_T) * (E_T * (1 + E_T)⁻¹)
        = (2 : ℂ) • (matExp (((1 : ℝ) / 2 : ℂ) • X_T) * E_T) * (1 + E_T)⁻¹ := by
          simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = (2 : ℂ) • matExp (((-(1 : ℝ) / 2) : ℂ) • X_T) * (1 + E_T)⁻¹ := by rw [hE_half]
  have hSTT_im : ∀ a b, (S_TT a b).im = 0 := fun a b => by
    have h := congrFun (congrFun hSTT_real a) b
    simp only [Matrix.map_apply, RCLike.star_def] at h
    exact Complex.conj_eq_iff_im.mp h
  have hSTT_herm : S_TT.IsHermitian := by
    have h1 := matExp_spectral hXT_herm (-(1 : ℝ) / 2 : ℂ)
    let D1 : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ :=
      Matrix.diagonal (fun i => Complex.exp ((-(1 : ℝ) / 2 : ℂ) * ↑(hXT_herm.eigenvalues i)))
    let D2 : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ :=
      Matrix.diagonal (fun i => (↑(1 + Real.exp (-hXT_herm.eigenvalues i)))⁻¹)
    have hS_spec : S_TT =
        U * Matrix.diagonal (fun i =>
          ((2 * Real.exp (-(hXT_herm.eigenvalues i / 2)) /
            (1 + Real.exp (-hXT_herm.eigenvalues i)) : ℝ) : ℂ)) * Uᴴ := by
      calc S_TT = (2 : ℂ) • (U * D1 * Uᴴ) * (U * D2 * Uᴴ) := by
            show (2 : ℂ) • matExp (((-(1 : ℝ) / 2) : ℂ) • X_T) * (1 + E_T)⁻¹ = _
            rw [h1, h1ET_inv]
        _ = (2 : ℂ) • (U * (D1 * D2) * Uᴴ) := by
            rw [Matrix.smul_mul]
            congr 1
            calc U * D1 * Uᴴ * (U * D2 * Uᴴ)
                = U * D1 * (Uᴴ * U) * D2 * Uᴴ := by simp only [Matrix.mul_assoc]
              _ = U * (D1 * D2) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i =>
              ((2 * Real.exp (-(hXT_herm.eigenvalues i / 2)) /
                (1 + Real.exp (-hXT_herm.eigenvalues i)) : ℝ) : ℂ)) * Uᴴ := by
            simp only [D1, D2, Matrix.diagonal_mul_diagonal]
            rw [smul_unitary_conj_diagonal]
            congr 2; ext i j; simp only [Matrix.diagonal_apply]
            split_ifs
            · have hex : Complex.exp ((-(1 : ℝ) / 2 : ℂ) * ↑(hXT_herm.eigenvalues i)) =
                  (Real.exp (-(hXT_herm.eigenvalues i / 2)) : ℂ) := by
                symm; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
              rw [hex]; push_cast; ring
            · rfl
    rw [hS_spec]; exact unitary_conj_diagonal_isHermitian U _
  have hSTT_symm : S_TTᵀ = S_TT := by
    ext a b
    have h1 := congrFun (congrFun hSTT_herm.eq a) b
    have h2 := congrFun (congrFun hSTT_real b) a
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply] at h1 h2 ⊢
    rw [← h1, h2]
  -- Step 3: Properties of `G_TT`, `G_KK`, `W_KK`, `X_K`, `S_K`, `B`
  have hGTT_herm : G_TT.IsHermitian := by
    rw [hGTT_spec]; exact unitary_conj_diagonal_isHermitian U _
  have hWTT_map_star : W_TT.map star = W_TTᵀ := by
    ext a b
    have h : star (W_TT a b) = W_TT b a := congrFun (congrFun hWTT_psd.isHermitian.eq b) a
    exact h
  have hWTT_add_conj : W_TT + W_TT.map star = (2 : ℂ) • 1 := by
    have h1ET_conj : (1 + E_T).map star = 1 + matExp X_T := by
      rw [map_star_add, map_star_one, show E_T = matExp (-X_T) from rfl, matExp_map_star]
      have hneg : (-X_T).map star = X_T := by
        ext a b
        have h := congrFun (congrFun hXT_real_neg a) b
        simp only [Matrix.map_apply, Matrix.neg_apply, star_neg] at h ⊢
        rw [h, neg_neg]
      rw [hneg]
    have hmul_ET : E_T * (1 + matExp X_T) = 1 + E_T := by
      rw [Matrix.mul_add, Matrix.mul_one, show E_T = matExp (-X_T) from rfl,
        (matExp_mul_neg X_T).2, add_comm]
    have h1EX_inv : (1 + matExp X_T)⁻¹ = (1 + E_T)⁻¹ * E_T := by
      have hdetX : IsUnit (1 + matExp X_T).det := by
        rw [← h1ET_conj]; exact (map_star_inv h1ET_det).1
      have hri := Matrix.mul_nonsing_inv (1 + matExp X_T) hdetX
      have hli := Matrix.nonsing_inv_mul (1 + E_T) h1ET_det
      calc (1 + matExp X_T)⁻¹
          = (1 + E_T)⁻¹ * ((1 + E_T) * (1 + matExp X_T)⁻¹) := by
            rw [← Matrix.mul_assoc, hli, Matrix.one_mul]
        _ = (1 + E_T)⁻¹ * (E_T * ((1 + matExp X_T) * (1 + matExp X_T)⁻¹)) := by
            rw [← hmul_ET, Matrix.mul_assoc]
        _ = (1 + E_T)⁻¹ * E_T := by rw [hri, Matrix.mul_one]
    have hW_star : W_TT.map star = (2 : ℂ) • ((1 + E_T)⁻¹ * E_T) := by
      have h2s : star (2 : ℂ) = 2 := by simp
      rw [show W_TT = (2 : ℂ) • (1 + E_T)⁻¹ from rfl, map_star_smul, h2s,
        (map_star_inv h1ET_det).2, h1ET_conj, h1EX_inv]
    rw [hW_star, show W_TT = (2 : ℂ) • (1 + E_T)⁻¹ from rfl, ← smul_add]
    congr 1
    calc (1 + E_T)⁻¹ + (1 + E_T)⁻¹ * E_T
        = (1 + E_T)⁻¹ * (1 + E_T) := by rw [Matrix.mul_add, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul (1 + E_T) h1ET_det
  have hGTT_real_neg : G_TT.map star = -G_TT := by
    simp only [G_TT, map_star_sub, map_star_one]
    have h1 : W_TT.map star = (2 : ℂ) • 1 - W_TT := eq_sub_of_add_eq' hWTT_add_conj
    rw [h1, two_smul]; abel
  have hGTT_skew : G_TTᵀ = -G_TT := by
    ext a b
    have h1 := congrFun (congrFun hGTT_herm.eq b) a
    have h2 := congrFun (congrFun hGTT_real_neg a) b
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.neg_apply] at h1 h2 ⊢
    rw [← h1, h2]
  have hβJ0 : 0 ≤ β * J := mul_nonneg (le_of_lt hβ) sys.hJ
  have htanh_mono : ∀ x y : ℝ, x ≤ y → Real.tanh x ≤ Real.tanh y := by
    intro x y hxy
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.sinh_eq,
      Real.cosh_eq, Real.cosh_eq,
      div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0),
      div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hpx : 0 < Real.exp x + Real.exp (-x) := by positivity
    have hpy : 0 < Real.exp y + Real.exp (-y) := by positivity
    rw [div_le_div_iff₀ hpx hpy]
    have h1 : Real.exp (x - y) ≤ Real.exp (y - x) := Real.exp_le_exp.mpr (by linarith)
    have hprod1 : Real.exp x * Real.exp (-y) = Real.exp (x - y) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    have hprod2 : Real.exp (-x) * Real.exp y = Real.exp (y - x) := by
      rw [← Real.exp_add, add_comm, sub_eq_add_neg]
    have hprod3 : Real.exp x * Real.exp y = Real.exp (x + y) := (Real.exp_add x y).symm
    have hprod4 : Real.exp (-x) * Real.exp (-y) = Real.exp (-x - y) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    linarith [show (Real.exp x - Real.exp (-x)) * (Real.exp y + Real.exp (-y)) =
        Real.exp (x + y) + Real.exp (x - y) - Real.exp (y - x) - Real.exp (-x - y) by
      rw [← hprod3, ← hprod1, ← hprod2, ← hprod4]; ring,
      show (Real.exp y - Real.exp (-y)) * (Real.exp x + Real.exp (-x)) =
        Real.exp (x + y) + Real.exp (y - x) - Real.exp (x - y) - Real.exp (-x - y) by
      rw [← hprod3, ← hprod1, ← hprod2, ← hprod4]; ring]
  have htanh_nn : 0 ≤ Real.tanh (β * J / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hle : Real.exp (-(β * J / 2)) ≤ Real.exp (β * J / 2) := Real.exp_le_exp.mpr (by linarith)
    exact div_nonneg (by linarith) (by positivity)
  have htanh_lt1 : Real.tanh (β * J / 2) < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : 0 < (Real.exp (β * J / 2) + Real.exp (-(β * J / 2))) / 2 := by positivity
    rw [div_lt_one hpos]; linarith [Real.exp_pos (-(β * J / 2))]
  have hGTT_norm : opNorm G_TT ≤ Real.tanh (β * J / 2) := by
    rw [hGTT_spec]
    apply opNorm_unitary_conj_diagonal_le hUU _ htanh_nn
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs]
    have heig : |hXT_herm.eigenvalues i| ≤ β * J :=
      le_trans (hermitian_eigenvalue_abs_le_opNorm hXT_herm i) hXT_norm
    have habs : |Real.tanh (hXT_herm.eigenvalues i / 2)| = Real.tanh (|hXT_herm.eigenvalues i| / 2) := by
      by_cases h0 : 0 ≤ hXT_herm.eigenvalues i
      · rw [abs_of_nonneg h0, abs_of_nonneg]
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
        exact div_nonneg (by linarith [Real.exp_le_exp.mpr (by linarith : -(hXT_herm.eigenvalues i / 2) ≤ hXT_herm.eigenvalues i / 2)]) (by positivity)
      · push Not at h0
        rw [abs_of_neg h0]
        have hneg_t : Real.tanh (hXT_herm.eigenvalues i / 2) = -Real.tanh (-hXT_herm.eigenvalues i / 2) := by
          rw [neg_div, Real.tanh_neg, neg_neg]
        rw [hneg_t, abs_neg, abs_of_nonneg]
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
        exact div_nonneg (by linarith [Real.exp_le_exp.mpr (by linarith : -(-hXT_herm.eigenvalues i / 2) ≤ -hXT_herm.eigenvalues i / 2)]) (by positivity)
    rw [habs]
    exact htanh_mono _ _ (by linarith)
  have hGKK_herm : G_KK.IsHermitian := by
    change G_KKᴴ = G_KK
    ext u v
    have h := congrFun (congrFun hGTT_herm.eq (liftMode hKT u)) (liftMode hKT v)
    simpa [G_KK, Matrix.conjTranspose_apply, Matrix.submatrix_apply] using h
  have hGKK_skew : G_KKᵀ = -G_KK := by
    ext u v
    have h := congrFun (congrFun hGTT_skew (liftMode hKT u)) (liftMode hKT v)
    simpa [G_KK, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.neg_apply] using h
  have hGKK_real_neg : G_KK.map star = -G_KK := by
    ext u v
    have h := congrFun (congrFun hGTT_real_neg (liftMode hKT u)) (liftMode hKT v)
    simpa [G_KK, Matrix.map_apply, Matrix.submatrix_apply, Matrix.neg_apply] using h
  have hGKK_norm : opNorm G_KK ≤ Real.tanh (β * J / 2) :=
    le_trans (opNorm_submatrix_le G_TT (liftMode hKT) (liftMode_injective hKT)) hGTT_norm
  have hGKK_lt1 : opNorm G_KK < 1 := lt_of_le_of_lt hGKK_norm htanh_lt1
  -- Step 4: `1 - G_KK * G_KK` is real and `PosDef`, hence `S_K` is real and `PosDef`, and `B` is real
  have h1GG_pd : (1 - G_KK * G_KK).PosDef := by
    let UK : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ :=
      (hGKK_herm.eigenvectorUnitary : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ)
    have hUUK : UKᴴ * UK = 1 := by
      simpa [UK, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hGKK_herm.eigenvectorUnitary
    have hUUK' : UK * UKᴴ = 1 := by
      simpa [UK, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hGKK_herm.eigenvectorUnitary
    have hGspec : G_KK = UK * Matrix.diagonal (fun i => (hGKK_herm.eigenvalues i : ℂ)) * UKᴴ :=
      hermitian_spectral_eq hGKK_herm
    have h1GG_eq : 1 - G_KK * G_KK =
        UK * Matrix.diagonal (fun i => ((1 - (hGKK_herm.eigenvalues i) ^ 2 : ℝ) : ℂ)) * UKᴴ := by
      have hGG : G_KK * G_KK =
          UK * Matrix.diagonal (fun i => (((hGKK_herm.eigenvalues i) ^ 2 : ℝ) : ℂ)) * UKᴴ := by
        conv_lhs => rw [hGspec]
        calc UK * Matrix.diagonal (fun i => ↑(hGKK_herm.eigenvalues i)) * UKᴴ *
              (UK * Matrix.diagonal (fun i => ↑(hGKK_herm.eigenvalues i)) * UKᴴ)
            = UK * Matrix.diagonal (fun i => ↑(hGKK_herm.eigenvalues i)) * (UKᴴ * UK) *
              Matrix.diagonal (fun i => ↑(hGKK_herm.eigenvalues i)) * UKᴴ := by
              simp only [Matrix.mul_assoc]
          _ = UK * (Matrix.diagonal (fun i => ↑(hGKK_herm.eigenvalues i)) *
              Matrix.diagonal (fun i => ↑(hGKK_herm.eigenvalues i))) * UKᴴ := by
              rw [hUUK, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = UK * Matrix.diagonal (fun i => (((hGKK_herm.eigenvalues i) ^ 2 : ℝ) : ℂ)) * UKᴴ := by
              congr 2; rw [Matrix.diagonal_mul_diagonal]
              ext i j; simp only [Matrix.diagonal_apply]
              split_ifs
              · push_cast; ring
              · rfl
      rw [hGG]
      calc 1 - UK * Matrix.diagonal (fun i => (((hGKK_herm.eigenvalues i) ^ 2 : ℝ) : ℂ)) * UKᴴ
          = UK * (1 - Matrix.diagonal (fun i => (((hGKK_herm.eigenvalues i) ^ 2 : ℝ) : ℂ))) * UKᴴ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUUK']
        _ = UK * Matrix.diagonal (fun i => ((1 - (hGKK_herm.eigenvalues i) ^ 2 : ℝ) : ℂ)) * UKᴴ := by
            congr 2; ext i j
            simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
              Complex.ofReal_sub, Complex.ofReal_one]
            split_ifs <;> simp
    rw [h1GG_eq]
    apply unitary_conj_diagonal_posDef hUUK'
    intro i
    have hlt : |hGKK_herm.eigenvalues i| < 1 :=
      lt_of_le_of_lt (hermitian_eigenvalue_abs_le_opNorm hGKK_herm i) hGKK_lt1
    have hsq : (hGKK_herm.eigenvalues i) ^ 2 < 1 := by
      nlinarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2]
    linarith
  have h1GG_real : (1 - G_KK * G_KK).map star = 1 - G_KK * G_KK := by
    rw [map_star_sub, map_star_one, map_star_mul, hGKK_real_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  obtain ⟨hSK_herm, hSK_sq, hSK_pd, hSK_ri, hSK_li⟩ := posDef_sqrt_props_d h1GG_pd
  have hSK_real : S_K.map star = S_K := posSemidef_sqrt_real h1GG_pd.posSemidef h1GG_real
  have hSK_im : ∀ u v, (S_K u v).im = 0 := fun u v => by
    have h := congrFun (congrFun hSK_real u) v
    simp only [Matrix.map_apply, RCLike.star_def] at h
    exact Complex.conj_eq_iff_im.mp h
  have hSK_det : IsUnit S_K.det := (Matrix.isUnit_iff_isUnit_det S_K).mp hSK_pd.isUnit
  have hSKi_real : (S_K⁻¹).map star = S_K⁻¹ := by
    have h := (map_star_inv hSK_det).2
    rwa [hSK_real] at h
  have hSKi_herm : (S_K⁻¹).IsHermitian := posDef_inv_isHermitian_d hSK_pd
  have hSKi_symm : (S_K⁻¹)ᵀ = S_K⁻¹ := by
    ext u v
    have h1 := congrFun (congrFun hSKi_herm.eq u) v
    have h2 := congrFun (congrFun hSKi_real v) u
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply] at h1 h2 ⊢
    rw [← h1, h2]
  have hSTK_real : S_TK.map star = S_TK := by
    ext a u
    exact congrFun (congrFun hSTT_real a) (liftMode hKT u)
  have hB_real : B.map star = B := by
    simp only [B, map_star_mul, hSTK_real, hSKi_real]
  have hB_im : ∀ a u, (B a u).im = 0 := fun a u => by
    have h := congrFun (congrFun hB_real a) u
    simp only [Matrix.map_apply, RCLike.star_def] at h
    exact Complex.conj_eq_iff_im.mp h
  -- Step 5: `ρK₀ = gibbsState 1 (quadOp X_K)` via `twoAtanhMat_props` + `gaussian_wick_theorem`
  obtain ⟨hXK_herm, hXK_skew, _, _, hWK_eq⟩ :=
    twoAtanhMat_props hβJ0 hGKK_herm hGKK_skew hGKK_norm
  obtain ⟨_, _, _, _, _, _, hWick_K⟩ := gaussian_wick_theorem hXK_herm hXK_skew
  have hWKK_sub : ∀ u v : MajoranaIdx K k₀, W_KK u v = W_TT (liftMode hKT u) (liftMode hKT v) := by
    intro u v
    simp only [W_KK, G_KK, G_TT, Matrix.add_apply, Matrix.one_apply, Matrix.submatrix_apply,
      Matrix.sub_apply]
    by_cases huv : u = v
    · subst huv; simp
    · have hne : liftMode hKT u ≠ liftMode hKT v := fun h => huv (liftMode_injective hKT h)
      simp [huv, hne]
  have hρK₀_eq : ρK₀ = gibbsState 1 (quadOp X_K) := by
    conv_rhs => rw [clOp_monomial_expansion (gibbsState 1 (quadOp X_K))]
    unfold ρK₀ fermPartialTrace
    congr 1
    apply Finset.sum_congr rfl; intro I _
    congr 1
    rw [Matrix.trace_mul_comm (majoranaMonomial (liftModes hKT I))ᴴ ρ₀,
      Matrix.trace_mul_comm (majoranaMonomial I)ᴴ (gibbsState 1 (quadOp X_K)), hρ₀_eq,
      majoranaMonomial_conjTranspose_eq_foldr (liftModes hKT I),
      majoranaMonomial_conjTranspose_eq_foldr I,
      hWick_T, hWick_K, hWK_eq, majoranaOrderedList_liftModes hKT I, ← List.map_reverse,
      List.map_map]
    refine (pfaffianList_congr_bilinear W_TT W_KK
      (fun u => Pi.single (liftMode hKT u) (1 : ℂ))
      (fun u => Pi.single u (1 : ℂ)) (fun u v => ?_) _ (majoranaOrderedList I).reverse rfl)
    simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', hWKK_sub u v]
  -- Step 6: `C.PosSemidef`, `C + C.map star = 2 • (1 - B * Bᵀ)`, `C ≤ₗ 2(1 - B Bᵀ)`, `B Bᵀ ≤ₗ 1`
  have hWKK_pd : W_KK.PosDef := by
    let UK : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ :=
      (hGKK_herm.eigenvectorUnitary : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ)
    have hUUK' : UK * UKᴴ = 1 := by
      simpa [UK, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hGKK_herm.eigenvectorUnitary
    have hGspec : G_KK = UK * Matrix.diagonal (fun i => (hGKK_herm.eigenvalues i : ℂ)) * UKᴴ :=
      hermitian_spectral_eq hGKK_herm
    have hW_eq : W_KK = UK * Matrix.diagonal (fun i => ((1 + hGKK_herm.eigenvalues i : ℝ) : ℂ)) * UKᴴ := by
      calc W_KK = 1 + G_KK := rfl
        _ = UK * (1 + Matrix.diagonal (fun i => ↑(hGKK_herm.eigenvalues i))) * UKᴴ := by
            conv_lhs => rw [hGspec]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUUK']
        _ = UK * Matrix.diagonal (fun i => ((1 + hGKK_herm.eigenvalues i : ℝ) : ℂ)) * UKᴴ := by
            congr 2; ext i j
            simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply,
              Complex.ofReal_add, Complex.ofReal_one]
            split_ifs <;> simp
    rw [hW_eq]
    apply unitary_conj_diagonal_posDef hUUK'
    intro i
    have hlt : |hGKK_herm.eigenvalues i| < 1 :=
      lt_of_le_of_lt (hermitian_eigenvalue_abs_le_opNorm hGKK_herm i) hGKK_lt1
    linarith [(abs_lt.mp hlt).1]
  obtain ⟨hWKK_ri, hWKK_li⟩ := posDef_mul_inv_self_d hWKK_pd
  have hWKK_det : IsUnit W_KK.det := (Matrix.isUnit_iff_isUnit_det W_KK).mp hWKK_pd.isUnit
  have hWKKi_herm : W_KK⁻¹.IsHermitian := posDef_inv_isHermitian_d hWKK_pd
  -- Construct `Ω₀ = Z₀^{-1/2} matExp (-1/2 quadOp X_T)` with `Ω₀ᴴ = Ω₀`, `Ω₀ * Ω₀ = ρ₀`
  let H_T := quadOp X_T
  have hHT_herm : H_T.IsHermitian := quadOp_isHermitian hXT_herm
  have hZ0_pos : 0 < (gibbsUnnorm 1 H_T).trace.re ∧ (gibbsUnnorm 1 H_T).trace.im = 0 := by
    have hgU_pd : (gibbsUnnorm 1 H_T).PosDef := by
      have : gibbsUnnorm 1 H_T = matExp (-H_T) := by unfold gibbsUnnorm; simp
      rw [this]
      exact matExp_posDef_of_isHermitian (by change (-H_T)ᴴ = -H_T; rw [Matrix.conjTranspose_neg, hHT_herm.eq])
    have hdiag : ∀ σ : FockBasis T k₀,
        0 < (gibbsUnnorm 1 H_T σ σ).re ∧ (gibbsUnnorm 1 H_T σ σ).im = 0 := by
      intro σ
      have he : (Pi.single σ (1 : ℂ) : FockBasis T k₀ → ℂ) ≠ 0 := by
        intro h0; have := congrFun h0 σ; simp at this
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hgU_pd).2 he
      have hval : star (Pi.single σ (1 : ℂ)) ⬝ᵥ (gibbsUnnorm 1 H_T *ᵥ Pi.single σ (1 : ℂ)) =
          gibbsUnnorm 1 H_T σ σ := by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hval, Complex.pos_iff] at hpos
      exact ⟨hpos.1, hpos.2.symm⟩
    have hσ₀ : FockBasis T k₀ := fun _ => false
    refine ⟨?_, ?_⟩
    · simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      exact lt_of_lt_of_le (hdiag hσ₀).1
        (Finset.single_le_sum (f := fun σ => (gibbsUnnorm 1 H_T σ σ).re)
          (fun σ _ => le_of_lt (hdiag σ).1) (Finset.mem_univ hσ₀))
    · simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
      exact Finset.sum_eq_zero fun σ _ => (hdiag σ).2
  let Z0 : ℝ := (gibbsUnnorm 1 H_T).trace.re
  have hZ0_eq : (gibbsUnnorm 1 H_T).trace = (Z0 : ℂ) := Complex.ext rfl hZ0_pos.2
  let Ω₀ : ClOp T k₀ := ((Real.sqrt Z0 : ℝ) : ℂ)⁻¹ • matExp (((-(1 : ℝ) / 2) : ℂ) • H_T)
  have hΩ₀_herm : Ω₀.IsHermitian := by
    have hE_herm : (matExp (((-(1 : ℝ) / 2) : ℂ) • H_T)).IsHermitian := by
      have harg : (((-(1 : ℝ) / 2) : ℂ) • H_T).IsHermitian := by
        change (((-(1 : ℝ) / 2) : ℂ) • H_T)ᴴ = _
        rw [Matrix.conjTranspose_smul, hHT_herm.eq]; simp
      exact Matrix.IsHermitian.exp harg
    change Ω₀ᴴ = Ω₀
    simp only [Ω₀, Matrix.conjTranspose_smul, hE_herm.eq]
    congr 1; simp
  have hΩ₀_sq : Ω₀ * Ω₀ = gibbsState 1 H_T := by
    have hc : Commute (((-(1 : ℝ) / 2) : ℂ) • H_T) (((-(1 : ℝ) / 2) : ℂ) • H_T) := Commute.refl _
    have hsc2 : ((-(1 : ℝ) / 2) : ℂ) + ((-(1 : ℝ) / 2) : ℂ) = -1 := by push_cast; ring
    have hsum : (((-(1 : ℝ) / 2) : ℂ) • H_T) + (((-(1 : ℝ) / 2) : ℂ) • H_T) = -H_T := by
      rw [← add_smul, hsc2, neg_one_smul]
    have hsc : ((Real.sqrt Z0 : ℝ) : ℂ)⁻¹ * ((Real.sqrt Z0 : ℝ) : ℂ)⁻¹ = ((gibbsUnnorm 1 H_T).trace)⁻¹ := by
      rw [hZ0_eq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hZ0_pos.1)]
    calc Ω₀ * Ω₀
        = (((Real.sqrt Z0 : ℝ) : ℂ)⁻¹ * ((Real.sqrt Z0 : ℝ) : ℂ)⁻¹) •
            (matExp (((-(1 : ℝ) / 2) : ℂ) • H_T) * matExp (((-(1 : ℝ) / 2) : ℂ) • H_T)) := by
          simp only [Ω₀, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = ((gibbsUnnorm 1 H_T).trace)⁻¹ • matExp (-H_T) := by
          rw [hsc, ← matExp_add_comm hc, hsum]
      _ = gibbsState 1 H_T := by unfold gibbsState gibbsUnnorm; simp
  -- Two-point expectations in `gibbsState 1 H_T`
  have h2pt : ∀ a b : MajoranaIdx T k₀,
      (gibbsState 1 H_T * (majorana a * majorana b)).trace = W_TT a b := by
    intro a b
    have h := hWick_T [Pi.single a (1 : ℂ), Pi.single b (1 : ℂ)]
    simp only [List.foldr_cons, List.foldr_nil, Matrix.mul_one, linMajorana_single] at h
    rw [h, pfaffianList]
    simp only [List.length_cons, List.length_nil]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul, List.eraseIdx_zero,
      List.tail_cons, pfaffianList, mul_one]
    change Pi.single a (1 : ℂ) ⬝ᵥ (W_TT *ᵥ Pi.single b (1 : ℂ)) = W_TT a b
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have h2pt_half : ∀ c b : MajoranaIdx T k₀,
      (Ω₀ * majorana c * Ω₀ * majorana b).trace = S_TT c b := by
    intro c b
    have hconj := quadOp_conj_majorana hXT_skew ((1 : ℝ) / 2 : ℂ) c
    have hneg_half : -((1 : ℝ) / 2 : ℂ) = ((-(1 : ℝ) / 2) : ℂ) := by push_cast; ring
    have hΩ_eq : Ω₀ * majorana c * Ω₀ =
        gibbsState 1 H_T * (∑ d : MajoranaIdx T k₀,
          (matExp (((-(1 : ℝ) / 2) : ℂ) • X_T) c d) • majorana d) := by
      have h1 : matExp (((-(1 : ℝ) / 2) : ℂ) • H_T) * majorana c * matExp (((-(1 : ℝ) / 2) : ℂ) • H_T) =
          matExp (-H_T) * (matExp (((1 : ℝ) / 2 : ℂ) • H_T) * majorana c * matExp (((-(1 : ℝ) / 2) : ℂ) • H_T)) := by
        have hc : Commute (-H_T) (((1 : ℝ) / 2 : ℂ) • H_T) := by
          simp [Commute, SemiconjBy]
        have hsum : -H_T + ((1 : ℝ) / 2 : ℂ) • H_T = ((-(1 : ℝ) / 2) : ℂ) • H_T := by
          rw [← neg_one_smul ℂ H_T, ← add_smul]; congr 1; push_cast; ring
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← matExp_add_comm hc, hsum]
      have hsc : ((Real.sqrt Z0 : ℝ) : ℂ)⁻¹ * ((Real.sqrt Z0 : ℝ) : ℂ)⁻¹ = ((gibbsUnnorm 1 H_T).trace)⁻¹ := by
        rw [hZ0_eq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hZ0_pos.1)]
      calc Ω₀ * majorana c * Ω₀
          = (((Real.sqrt Z0 : ℝ) : ℂ)⁻¹ * ((Real.sqrt Z0 : ℝ) : ℂ)⁻¹) •
              (matExp (((-(1 : ℝ) / 2) : ℂ) • H_T) * majorana c * matExp (((-(1 : ℝ) / 2) : ℂ) • H_T)) := by
            simp only [Ω₀, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = gibbsState 1 H_T * (matExp (((1 : ℝ) / 2 : ℂ) • H_T) * majorana c * matExp (((-(1 : ℝ) / 2) : ℂ) • H_T)) := by
            rw [h1, hsc]; unfold gibbsState gibbsUnnorm; simp
        _ = gibbsState 1 H_T * (∑ d : MajoranaIdx T k₀,
              (matExp (((-(1 : ℝ) / 2) : ℂ) • X_T) c d) • majorana d) := by
            congr 1; rw [← hneg_half]; exact hconj
    rw [hΩ_eq, Matrix.mul_assoc, Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
    have hsum_eq : (∑ d : MajoranaIdx T k₀,
        (gibbsState 1 H_T * ((matExp (((-(1 : ℝ) / 2) : ℂ) • X_T) c d) • majorana d * majorana b)).trace) =
        ∑ d : MajoranaIdx T k₀, matExp (((-(1 : ℝ) / 2) : ℂ) • X_T) c d * W_TT d b := by
      apply Finset.sum_congr rfl; intro d _
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, h2pt d b]
    rw [hsum_eq]
    have hSTT_eq : S_TT = matExp (((-(1 : ℝ) / 2) : ℂ) • X_T) * W_TT := by
      simp only [S_TT, W_TT, Matrix.smul_mul, Matrix.mul_smul]
    rw [hSTT_eq, Matrix.mul_apply]
  -- Positivity of the 2×2 KMS quadratic form ⇒ Schur complement `M := W_TTᵀ - S_TK * W_KK⁻¹ * S_TKᵀ` is PSD
  have hKMS_quad : ∀ (u : MajoranaIdx T k₀ → ℂ) (w : MajoranaIdx K k₀ → ℂ),
      0 ≤ (star u ⬝ᵥ (W_TTᵀ *ᵥ u) + star u ⬝ᵥ (S_TK *ᵥ w) +
           star w ⬝ᵥ (S_TKᵀ *ᵥ u) + star w ⬝ᵥ (W_KK *ᵥ w)).re := by
    intro u w
    let Y : ClOp T k₀ := linMajorana u
    let Z : ClOp T k₀ := ∑ v : MajoranaIdx K k₀, w v • majorana (liftMode hKT v)
    let Op : ClOp T k₀ := Ω₀ * Y + Z * Ω₀
    have hOp_nn : 0 ≤ (Opᴴ * Op).trace.re := by
      have hpsd := Matrix.posSemidef_conjTranspose_mul_self Op
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      apply Finset.sum_nonneg; intro σ _
      have h1 := hpsd.re_dotProduct_nonneg (Pi.single σ (1 : ℂ))
      have hval : star (Pi.single σ (1 : ℂ)) ⬝ᵥ ((Opᴴ * Op) *ᵥ Pi.single σ (1 : ℂ)) =
          (Opᴴ * Op) σ σ := by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rwa [hval] at h1
    have hY_conj : Yᴴ = ∑ a : MajoranaIdx T k₀, star (u a) • majorana a := by
      simp only [Y, linMajorana, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
        (majorana_isHermitian _).eq]
    have hZ_conj : Zᴴ = ∑ v : MajoranaIdx K k₀, star (w v) • majorana (liftMode hKT v) := by
      simp only [Z, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
        (majorana_isHermitian _).eq]
    have hOp_conj : Opᴴ = Yᴴ * Ω₀ + Ω₀ * Zᴴ := by
      simp only [Op, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hΩ₀_herm.eq]
    have hT1 : (Yᴴ * Ω₀ * (Ω₀ * Y)).trace = star u ⬝ᵥ (W_TTᵀ *ᵥ u) := by
      calc (Yᴴ * Ω₀ * (Ω₀ * Y)).trace
          = (Yᴴ * ((gibbsState 1 H_T) * Y)).trace := by
            rw [← hΩ₀_sq]; simp only [Matrix.mul_assoc]
        _ = (gibbsState 1 H_T * (Y * Yᴴ)).trace := by
            rw [Matrix.trace_mul_comm Yᴴ (gibbsState 1 H_T * Y), Matrix.mul_assoc]
        _ = ∑ a, ∑ b, (u a * star (u b)) * W_TT a b := by
            rw [hY_conj]; unfold Y linMajorana
            rw [Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.mul_sum, Matrix.mul_sum, Matrix.trace_sum]
            apply Finset.sum_congr rfl; intro b _
            rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
              Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, h2pt a b]
            ring
        _ = star u ⬝ᵥ (W_TTᵀ *ᵥ u) := by
            rw [Finset.sum_comm]
            simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply,
              Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro a _; ring
    have hT4 : (Ω₀ * Zᴴ * (Z * Ω₀)).trace = star w ⬝ᵥ (W_KK *ᵥ w) := by
      calc (Ω₀ * Zᴴ * (Z * Ω₀)).trace
          = ((Ω₀ * Ω₀) * (Zᴴ * Z)).trace := by
            rw [Matrix.trace_mul_comm (Ω₀ * Zᴴ) (Z * Ω₀)]
            have h1 : Z * Ω₀ * (Ω₀ * Zᴴ) = Z * (Ω₀ * Ω₀) * Zᴴ := by simp only [Matrix.mul_assoc]
            rw [h1, Matrix.trace_mul_comm (Z * (Ω₀ * Ω₀)) Zᴴ]
            have h2 : Zᴴ * (Z * (Ω₀ * Ω₀)) = (Zᴴ * Z) * (Ω₀ * Ω₀) := by simp only [Matrix.mul_assoc]
            rw [h2, Matrix.trace_mul_comm]
        _ = (gibbsState 1 H_T * (Zᴴ * Z)).trace := by rw [hΩ₀_sq]
        _ = ∑ v₁, ∑ v₂, (star (w v₁) * w v₂) * W_KK v₁ v₂ := by
            rw [hZ_conj]; unfold Z
            rw [Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
            apply Finset.sum_congr rfl; intro v₁ _
            rw [Finset.mul_sum, Matrix.mul_sum, Matrix.trace_sum]
            apply Finset.sum_congr rfl; intro v₂ _
            rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
              Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
              h2pt, ← hWKK_sub]
            ring
        _ = star w ⬝ᵥ (W_KK *ᵥ w) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro v₁ _
            apply Finset.sum_congr rfl; intro v₂ _; ring
    have hT2 : (Yᴴ * Ω₀ * (Z * Ω₀)).trace = star u ⬝ᵥ (S_TK *ᵥ w) := by
      calc (Yᴴ * Ω₀ * (Z * Ω₀)).trace
          = (Ω₀ * Z * Ω₀ * Yᴴ).trace := by
            rw [Matrix.mul_assoc Yᴴ Ω₀ (Z * Ω₀), Matrix.trace_mul_comm Yᴴ]
            simp only [Matrix.mul_assoc]
        _ = ∑ v, ∑ b, (w v * star (u b)) * S_TT (liftMode hKT v) b := by
            rw [hY_conj]; unfold Z
            have hΩZ : Ω₀ * (∑ v : MajoranaIdx K k₀, w v • majorana (liftMode hKT v)) =
                ∑ v : MajoranaIdx K k₀, Ω₀ * (w v • majorana (liftMode hKT v)) := Matrix.mul_sum ..
            rw [hΩZ, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
            apply Finset.sum_congr rfl; intro v _
            rw [Matrix.mul_sum, Matrix.trace_sum]
            apply Finset.sum_congr rfl; intro b _
            have hterm_eq : (Ω₀ * (w v • majorana (liftMode hKT v)) * Ω₀ * (star (u b) • majorana b)).trace =
                w v * star (u b) * (Ω₀ * majorana (liftMode hKT v) * Ω₀ * majorana b).trace := by
              rw [Matrix.mul_smul Ω₀ (w v) (majorana (liftMode hKT v)),
                Matrix.smul_mul (w v), Matrix.smul_mul (w v),
                Matrix.mul_smul _ (star (u b)) (majorana b),
                Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
              ring
            rw [hterm_eq, h2pt_half (liftMode hKT v) b]
        _ = star u ⬝ᵥ (S_TK *ᵥ w) := by
            rw [Finset.sum_comm]
            simp only [dotProduct, Matrix.mulVec, S_TK, Pi.star_apply, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro v _
            have hsym : S_TT (liftMode hKT v) b = S_TT b (liftMode hKT v) :=
              congrFun (congrFun hSTT_symm b) (liftMode hKT v)
            rw [hsym]; ring
    have hT3 : (Ω₀ * Zᴴ * (Ω₀ * Y)).trace = star w ⬝ᵥ (S_TKᵀ *ᵥ u) := by
      calc (Ω₀ * Zᴴ * (Ω₀ * Y)).trace
          = ∑ v, ∑ a, (star (w v) * u a) * S_TT (liftMode hKT v) a := by
            rw [hZ_conj]; unfold Y linMajorana
            rw [Matrix.mul_sum, Finset.sum_mul, Matrix.trace_sum]
            apply Finset.sum_congr rfl; intro v _
            rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum]
            apply Finset.sum_congr rfl; intro a _
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
              Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc, h2pt_half (liftMode hKT v) a]
        _ = star w ⬝ᵥ (S_TKᵀ *ᵥ u) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply,
              Finset.mul_sum]
            apply Finset.sum_congr rfl; intro v _
            apply Finset.sum_congr rfl; intro a _
            have hsym : S_TT (liftMode hKT v) a = S_TT a (liftMode hKT v) :=
              congrFun (congrFun hSTT_symm a) (liftMode hKT v)
            change (star (w v) * u a) * S_TT (liftMode hKT v) a =
              star (w v) * (S_TT a (liftMode hKT v) * u a)
            rw [hsym]; ring
    have hexp : (Opᴴ * Op).trace =
        star u ⬝ᵥ (W_TTᵀ *ᵥ u) + star u ⬝ᵥ (S_TK *ᵥ w) +
        star w ⬝ᵥ (S_TKᵀ *ᵥ u) + star w ⬝ᵥ (W_KK *ᵥ w) := by
      rw [hOp_conj]
      simp only [Op, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, hT1, hT2, hT3, hT4]
      ring
    rwa [hexp] at hOp_nn
  let M_schur : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ := W_TTᵀ - S_TK * W_KK⁻¹ * S_TKᵀ
  have hM_herm : M_schur.IsHermitian := by
    change (W_TTᵀ - S_TK * W_KK⁻¹ * S_TKᵀ)ᴴ = W_TTᵀ - S_TK * W_KK⁻¹ * S_TKᵀ
    have hWTTt_herm : W_TTᵀ.IsHermitian := by
      rw [← hWTT_map_star]; exact (posSemidef_map_star hWTT_psd).isHermitian
    have hSTK_conj : S_TKᴴ = S_TKᵀ := by
      ext u a
      have h := congrFun (congrFun hSTK_real a) u
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply] using h
    have hSTKt_conj : S_TKᵀᴴ = S_TK := by
      rw [← hSTK_conj, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hWTTt_herm.eq, hSTKt_conj, hWKKi_herm.eq, hSTK_conj, Matrix.mul_assoc]
  have hM_psd : M_schur.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hM_herm, fun u => ?_⟩
    rw [Complex.nonneg_iff]
    refine ⟨?_, (isHermitian_dotProduct_mulVec_im hM_herm u).symm⟩
    have hq := hKMS_quad u (-(W_KK⁻¹ * S_TKᵀ) *ᵥ u)
    have hSTK_conj : S_TKᴴ = S_TKᵀ := by
      ext v a
      have h := congrFun (congrFun hSTK_real a) v
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply] using h
    have hstar_w : star (-(W_KK⁻¹ * S_TKᵀ) *ᵥ u) = -(star u ᵥ* (S_TK * W_KK⁻¹)) := by
      rw [Matrix.neg_mulVec, star_neg]
      congr 1
      have hconj : (W_KK⁻¹ * S_TKᵀ)ᴴ = S_TK * W_KK⁻¹ := by
        rw [Matrix.conjTranspose_mul, ← hSTK_conj, Matrix.conjTranspose_conjTranspose, hWKKi_herm.eq]
      conv_lhs => rw [← star_star u]
      rw [← Matrix.vecMul_conjTranspose, hconj]
    have hsimp : star u ⬝ᵥ (W_TTᵀ *ᵥ u) + star u ⬝ᵥ (S_TK *ᵥ (-(W_KK⁻¹ * S_TKᵀ) *ᵥ u)) +
        star (-(W_KK⁻¹ * S_TKᵀ) *ᵥ u) ⬝ᵥ (S_TKᵀ *ᵥ u) +
        star (-(W_KK⁻¹ * S_TKᵀ) *ᵥ u) ⬝ᵥ (W_KK *ᵥ (-(W_KK⁻¹ * S_TKᵀ) *ᵥ u)) =
        star u ⬝ᵥ (M_schur *ᵥ u) := by
      have h2 : star u ⬝ᵥ (S_TK *ᵥ (-(W_KK⁻¹ * S_TKᵀ) *ᵥ u)) =
          -(star u ⬝ᵥ ((S_TK * W_KK⁻¹ * S_TKᵀ) *ᵥ u)) := by
        rw [Matrix.neg_mulVec, Matrix.mulVec_neg, dotProduct_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have h3 : star (-(W_KK⁻¹ * S_TKᵀ) *ᵥ u) ⬝ᵥ (S_TKᵀ *ᵥ u) =
          -(star u ⬝ᵥ ((S_TK * W_KK⁻¹ * S_TKᵀ) *ᵥ u)) := by
        rw [hstar_w, neg_dotProduct, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      have h4 : star (-(W_KK⁻¹ * S_TKᵀ) *ᵥ u) ⬝ᵥ (W_KK *ᵥ (-(W_KK⁻¹ * S_TKᵀ) *ᵥ u)) =
          star u ⬝ᵥ ((S_TK * W_KK⁻¹ * S_TKᵀ) *ᵥ u) := by
        rw [hstar_w, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
          Matrix.mulVec_mulVec, ← Matrix.mul_assoc W_KK, hWKK_ri, Matrix.one_mul,
          ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      rw [h2, h3, h4]
      simp only [M_schur, Matrix.sub_mulVec, dotProduct_sub]
      ring
    rwa [hsimp] at hq
  -- Show `M_schur.map star = C`, hence `C.PosSemidef`!
  have hM_star_eq_C : M_schur.map star = C := by
    have hWKK_star : W_KK.map star = 1 - G_KK := by
      simp only [W_KK, map_star_add, map_star_one, hGKK_real_neg, sub_eq_add_neg]
    have hcomm_SK : Commute S_K (1 - G_KK) := by
      have hc : Commute (1 - G_KK * G_KK) (1 - G_KK) := by
        show (1 - G_KK * G_KK) * (1 - G_KK) = (1 - G_KK) * (1 - G_KK * G_KK)
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        abel
      show Commute (CFC.sqrt (1 - G_KK * G_KK)) (1 - G_KK)
      rw [CFC.sqrt_eq_cfc]
      exact Commute.cfc_nnreal hc NNReal.sqrt
    have hcomm_SKi : S_K⁻¹ * (1 - G_KK) = (1 - G_KK) * S_K⁻¹ := by
      calc S_K⁻¹ * (1 - G_KK)
          = S_K⁻¹ * ((1 - G_KK) * (S_K * S_K⁻¹)) := by rw [hSK_ri, Matrix.mul_one]
        _ = S_K⁻¹ * ((S_K * (1 - G_KK)) * S_K⁻¹) := by
            rw [← Matrix.mul_assoc (1 - G_KK), ← hcomm_SK.eq]
        _ = (S_K⁻¹ * S_K) * (1 - G_KK) * S_K⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (1 - G_KK) * S_K⁻¹ := by rw [hSK_li, Matrix.one_mul]
    have hWKKi_star : (W_KK⁻¹).map star = S_K⁻¹ * W_KK * S_K⁻¹ := by
      obtain ⟨hdet_s, hinv_s⟩ := map_star_inv hWKK_det
      rw [hinv_s]
      have hprod : (S_K⁻¹ * W_KK * S_K⁻¹) * W_KK.map star = 1 := by
        rw [hWKK_star]
        have hfact : W_KK * (1 - G_KK) = 1 - G_KK * G_KK := by
          simp only [W_KK, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
        calc (S_K⁻¹ * W_KK * S_K⁻¹) * (1 - G_KK)
            = S_K⁻¹ * (W_KK * (1 - G_KK)) * S_K⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, hcomm_SKi]; simp only [Matrix.mul_assoc]
          _ = S_K⁻¹ * (S_K * S_K) * S_K⁻¹ := by rw [hfact, hSK_sq]
          _ = (S_K⁻¹ * S_K) * (S_K * S_K⁻¹) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hSK_li, hSK_ri, Matrix.mul_one]
      calc (W_KK.map star)⁻¹
          = (S_K⁻¹ * W_KK * S_K⁻¹) * (W_KK.map star * (W_KK.map star)⁻¹) := by
            rw [← Matrix.mul_assoc, hprod, Matrix.one_mul]
        _ = S_K⁻¹ * W_KK * S_K⁻¹ := by rw [Matrix.mul_nonsing_inv _ hdet_s, Matrix.mul_one]
    have hWTTt_star : W_TTᵀ.map star = W_TT := by
      rw [← hWTT_map_star]; ext a b; simp [Matrix.map_apply]
    have hSTKt_star : S_TKᵀ.map star = S_TKᵀ := by
      ext u a
      have h := congrFun (congrFun hSTK_real a) u
      simpa [Matrix.map_apply, Matrix.transpose_apply] using h
    have hBt_eq : Bᵀ = S_K⁻¹ * S_TKᵀ := by
      simp only [B, Matrix.transpose_mul, hSKi_symm]
    simp only [M_schur, map_star_sub, map_star_mul, hWTTt_star, hSTK_real, hWKKi_star, hSTKt_star]
    simp only [C, B, hBt_eq, Matrix.mul_assoc]
  have hC_psd : C.PosSemidef := by
    rw [← hM_star_eq_C]; exact posSemidef_map_star hM_psd
  have hC_sym : C + C.map star = (2 : ℂ) • (1 - B * Bᵀ) := by
    have hWKK_add : W_KK + W_KK.map star = (2 : ℂ) • (1 : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ) := by
      simp only [W_KK, map_star_add, map_star_one, hGKK_real_neg, two_smul]; abel
    have hBt_real : Bᵀ.map star = Bᵀ := by
      ext u a; have h := congrFun (congrFun hB_real a) u
      simpa [Matrix.map_apply, Matrix.transpose_apply] using h
    calc C + C.map star
        = (W_TT + W_TT.map star) - B * (W_KK + W_KK.map star) * Bᵀ := by
          simp only [C, map_star_sub, map_star_mul, hB_real, hBt_real,
            Matrix.mul_add, Matrix.add_mul]
          abel
      _ = (2 : ℂ) • (1 : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ) -
            B * ((2 : ℂ) • (1 : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ)) * Bᵀ := by
          rw [hWTT_add_conj, hWKK_add]
      _ = (2 : ℂ) • (1 - B * Bᵀ) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← smul_sub]
  have hC_le_2 : loewnerLe C ((2 : ℂ) • (1 - B * Bᵀ)) := by
    unfold loewnerLe
    have hsub : (2 : ℂ) • (1 - B * Bᵀ) - C = C.map star := eq_sub_of_add_eq' hC_sym |>.symm
    rw [hsub]; exact posSemidef_map_star hC_psd
  have hBBt_le_1 : loewnerLe (B * Bᵀ) 1 := by
    unfold loewnerLe
    have h1 : 1 - B * Bᵀ = (((1 : ℝ) / 2 : ℝ) : ℂ) • (C + C.map star) := by
      rw [hC_sym, smul_smul]; norm_num
    rw [h1]
    exact (hC_psd.add (posSemidef_map_star hC_psd)).smul
      (Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩)
  exact ⟨hSTT_im, hSK_im, hB_im, hSK_pd, hρK₀_eq, hBBt_le_1, hC_psd, hC_le_2, hC_sym,
    fun q t ht_psd ht_diag L =>
      duplicated_field_pfaffian_bound B C hB_real hB_im hC_psd hC_sym hBBt_le_1 q t ht_psd ht_diag L⟩

end PerturbedThermalTriviality
