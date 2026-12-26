-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.MatrixBasics
public import PerturbedThermalTriviality.Proofs.CornerGeometry

/-!
# Section 6.5 (Proposition 6.6): Conjugated deletion-ratio bounds, Hadamard half-conjugation, and peeling

Self-contained proof of Proposition 6.6 for any finite-volume Hermitian parity-even polymer
gas `Z_U(λ) = ∑_{F ⊆ U} ∏_{P ∈ F} K_P(λ)` satisfying the insertion-level BKAR bound `(6.5)`:
1. Uniform conjugated deletion-ratio bound `‖T_w(U, V) - I‖ ≤ C₂ λ < 1/4` and strict
   positivity `Z_U(λ) > 0` by induction on `|U|`.
2. Half-conjugation bound `‖Z_{T,W}^{-1/2} γ_u Z_{T,W}^{1/2}‖ ≤ 4/3` via Hadamard's
   Three-Lines Theorem (`Mathlib.Analysis.Complex.Hadamard`).
3. Exponential decay `φ̃(d) ≤ 2 C₂ λ e^{-c₂ d / 2}` via the renewal inequality.
4. Peeling similarity `(QB)^{-1/2} P (QB)^{-1/2}` yielding the two-sided Loewner sandwich
   `(1 - C₄ e^{-c₃ g}) A ≤ₗ Z_{T,K}(λ) ≤ₗ (1 + C₄ e^{-c₃ g}) A` with no condition-number loss.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

attribute [local instance] Classical.propDecidable

namespace PerturbedThermalTriviality

/-- Anchor label type `T ⊔ K` for Section 6 polymers (perturbation centers in `T` vs boundary
Majorana modes in `K`), with ambient `ℓ¹`-distance between underlying sites. -/
abbrev B2Label (T K : Finset Site) (k₀ : ℕ) : Type :=
  T ⊕ MajoranaIdx K k₀

/-- Underlying lattice site of a Section 6 anchor label. -/
def b2LabelSite {T K : Finset Site} {k₀ : ℕ} : B2Label T K k₀ → Site
  | Sum.inl x => x.1
  | Sum.inr a => a.1.1.1

/-- Ambient `ℓ¹`-diameter of a finset of Section 6 labels. -/
def b2Diam {T K : Finset Site} {k₀ : ℕ} (P : Finset (B2Label T K k₀)) : ℕ :=
  l1Diam (P.image b2LabelSite)

/-- Ambient `ℓ¹`-distance between a label `w` and a finset of labels `S`. -/
def b2DistToSet {T K : Finset Site} {k₀ : ℕ}
    (w : B2Label T K k₀) (S : Finset (B2Label T K k₀)) : ℕ :=
  if h : S.Nonempty then
    (S.image fun u => l1Dist (b2LabelSite w) (b2LabelSite u)).min' (h.image _)
  else 0

/-! ### Spectral and similarity helper lemmas -/

private lemma sum_norm_sq_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℂ) :
    ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Complex.conj_mul']
  push_cast
  rfl

private lemma sum_norm_sq_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    ∑ i : ι, ‖(A *ᵥ v) i‖ ^ 2 = (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)).re := by
  have h1 : star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  rw [h1, ← sum_norm_sq_eq_dotProduct, Complex.ofReal_re]

private lemma opNorm_le_of_mulVec_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : ι → ℂ, ∑ i : ι, ‖(A *ᵥ v) i‖ ^ 2 ≤ C ^ 2 * ∑ i : ι, ‖v i‖ ^ 2) :
    opNorm A ≤ C := by
  change ‖A‖ ≤ C
  rw [Matrix.l2_opNorm_def]
  change ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ C
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  have hx : ‖x‖ ^ 2 = ∑ i : ι, ‖x.ofLp i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have hAx : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap x‖ ^ 2 =
      ∑ i : ι, ‖(A *ᵥ x.ofLp) i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  have hsq : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [hAx, mul_pow, hx]
    exact h x.ofLp
  nlinarith [norm_nonneg ((Matrix.toEuclideanLin A).toContinuousLinearMap x),
    mul_nonneg hC (norm_nonneg x)]

private lemma opNorm_le_sqrt_of_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : opNorm (Aᴴ * A) ≤ C ^ 2) :
    opNorm A ≤ C := by
  apply opNorm_le_of_mulVec_sq A hC
  intro v
  rw [sum_norm_sq_mulVec_eq]
  have h1 := le_trans (Complex.re_le_norm _) (norm_dotProduct_mulVec_le (Aᴴ * A) v)
  have hnonneg : 0 ≤ ∑ i : ι, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact le_trans h1 (mul_le_mul_of_nonneg_right h hnonneg)

private lemma opNorm_unitary_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) :
    opNorm U ≤ 1 := by
  apply opNorm_le_of_mulVec_sq U (by norm_num)
  intro v
  rw [sum_norm_sq_mulVec_eq, hU, Matrix.one_mulVec, ← sum_norm_sq_eq_dotProduct,
    Complex.ofReal_re]
  ring_nf
  rfl

private lemma opNorm_diagonal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i, ‖d i‖ ≤ C) :
    opNorm (Matrix.diagonal d) ≤ C := by
  apply opNorm_le_of_mulVec_sq (Matrix.diagonal d) hC
  intro v
  simp only [Matrix.mulVec_diagonal, norm_mul, mul_pow, Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  have hdi : ‖d i‖ ^ 2 ≤ C ^ 2 := by nlinarith [hd i, norm_nonneg (d i)]
  exact mul_le_mul_of_nonneg_right hdi (sq_nonneg _)

private lemma hermitian_opNorm_le_of_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (heig : ∀ i, |hH.eigenvalues i| ≤ C) :
    opNorm H ≤ C := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hspec : H = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hUU : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using this
  have hU1 : opNorm U ≤ 1 := opNorm_unitary_le_one hUU
  have hU1' : opNorm Uᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact hU1
  have hD : opNorm D ≤ C := by
    apply opNorm_diagonal_le _ hC
    intro i
    change ‖(hH.eigenvalues i : ℂ)‖ ≤ C
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact heig i
  rw [hspec]
  calc opNorm (U * D * Uᴴ)
      ≤ opNorm (U * D) * opNorm Uᴴ := opNorm_mul_le _ _
    _ ≤ (opNorm U * opNorm D) * opNorm Uᴴ :=
        mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
    _ ≤ (1 * C) * 1 := by
        gcongr
        · exact opNorm_nonneg _
        · exact opNorm_nonneg _
    _ = C := by ring

private lemma hermitian_opNorm_le_of_similar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H B S S_inv : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hS : S * S_inv = 1) (hSim : S_inv * H * S = B) :
    opNorm H ≤ opNorm B := by
  apply hermitian_opNorm_le_of_eigenvalues hH (opNorm_nonneg B)
  intro i
  let v : ι → ℂ := (hH.eigenvectorBasis i).ofLp
  have hv_eig : H *ᵥ v = (hH.eigenvalues i : ℂ) • v := hH.mulVec_eigenvectorBasis i
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have h2 : hH.eigenvectorBasis i = 0 := by
      ext k; exact congrFun h0 k
    rw [h2, norm_zero] at h1
    norm_num at h1
  let w : ι → ℂ := S_inv *ᵥ v
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hv_ne
    have : S *ᵥ w = v := by
      simp only [w, Matrix.mulVec_mulVec, hS, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at this
    exact this.symm
  have hw_eig : B *ᵥ w = (hH.eigenvalues i : ℂ) • w := by
    calc B *ᵥ w = (S_inv * H * S) *ᵥ (S_inv *ᵥ v) := by rw [← hSim]
      _ = (S_inv * H) *ᵥ ((S * S_inv) *ᵥ v) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = S_inv *ᵥ (H *ᵥ v) := by rw [hS, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      _ = S_inv *ᵥ ((hH.eigenvalues i : ℂ) • v) := by rw [hv_eig]
      _ = (hH.eigenvalues i : ℂ) • w := by rw [Matrix.mulVec_smul]
  let ew : EuclideanSpace ℂ ι := (WithLp.equiv 2 (ι → ℂ)).symm w
  have hew_pos : 0 < ‖ew‖ := by
    rw [norm_pos_iff]
    intro h0
    apply hw_ne
    ext k
    exact congrFun (congrArg WithLp.ofLp h0) k
  let LB : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    (Matrix.toEuclideanLin B).toContinuousLinearMap
  have hLB_eq : LB ew = (hH.eigenvalues i : ℂ) • ew := by
    ext k
    exact congrFun hw_eig k
  have hnormB : ‖LB‖ = opNorm B := by
    change ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ = ‖B‖
    rw [Matrix.l2_opNorm_def]; rfl
  have hle : ‖LB ew‖ ≤ opNorm B * ‖ew‖ := by
    rw [← hnormB]
    exact ContinuousLinearMap.le_opNorm LB ew
  rw [hLB_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs] at hle
  exact le_of_mul_le_mul_right hle hew_pos

private lemma posDef_mul_inv_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 := by
  have hu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  exact ⟨Matrix.mul_nonsing_inv A hu, Matrix.nonsing_inv_mul A hu⟩

private lemma posDef_sqrt_props {ι : Type*} [Fintype ι] [DecidableEq ι]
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
  obtain ⟨hS_ri, hS_li⟩ := posDef_mul_inv_self hS_pd
  obtain ⟨hA_ri, _⟩ := posDef_mul_inv_self hA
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

private lemma posDef_inv_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    A⁻¹.IsHermitian := by
  obtain ⟨hri, hli⟩ := posDef_mul_inv_self hA
  have h1 : A⁻¹ᴴ * A = 1 := by
    calc A⁻¹ᴴ * A = A⁻¹ᴴ * Aᴴ := by rw [hA.isHermitian.eq]
      _ = (A * A⁻¹)ᴴ := by rw [Matrix.conjTranspose_mul]
      _ = 1 := by rw [hri, Matrix.conjTranspose_one]
  change A⁻¹ᴴ = A⁻¹
  calc A⁻¹ᴴ = A⁻¹ᴴ * (A * A⁻¹) := by rw [hri, Matrix.mul_one]
    _ = (A⁻¹ᴴ * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ := by rw [h1, Matrix.one_mul]

/-- Hadamard Three-Lines half-conjugation bound (Proposition 6.6, Part (2)):
if `Z` is positive definite, `γ` is unitary (`‖γ‖ = 1`), and `‖Z⁻¹ * γ * Z‖ ≤ 16/9`,
then `‖(CFC.sqrt Z)⁻¹ * γ * CFC.sqrt Z‖ ≤ 4/3`. -/
theorem prop_6_6_part2_hadamard_half_conj
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z γ : Matrix ι ι ℂ)
    (hZ : Z.PosDef) (hγ : IsUnitaryMat γ)
    (h1 : opNorm (Z⁻¹ * γ * Z) ≤ (16 : ℝ) / 9) :
    opNorm ((CFC.sqrt Z)⁻¹ * γ * CFC.sqrt Z) ≤ (4 : ℝ) / 3 := by
  obtain ⟨hS_herm, hS_sq, hS_pd, hS_ri, hS_li, hS_inv_sq⟩ := posDef_sqrt_props hZ
  have hSi_herm : (CFC.sqrt Z)⁻¹.IsHermitian := posDef_inv_isHermitian hS_pd
  let S := CFC.sqrt Z
  let A := S⁻¹ * γ * S
  have hAA_herm : (Aᴴ * A).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  have hSim : S⁻¹ * (Aᴴ * A) * S = γᴴ * (Z⁻¹ * γ * Z) := by
    have hA_conj : Aᴴ = S * γᴴ * S⁻¹ := by
      simp only [A, S, Matrix.conjTranspose_mul, hS_herm.eq, hSi_herm.eq, Matrix.mul_assoc]
    rw [hA_conj]
    calc S⁻¹ * (S * γᴴ * S⁻¹ * (S⁻¹ * γ * S)) * S
        = (S⁻¹ * S) * γᴴ * (S⁻¹ * S⁻¹) * γ * (S * S) := by simp only [Matrix.mul_assoc]
      _ = γᴴ * Z⁻¹ * γ * Z := by rw [hS_li, Matrix.one_mul, hS_inv_sq, hS_sq]
      _ = γᴴ * (Z⁻¹ * γ * Z) := by simp only [Matrix.mul_assoc]
  have hnorm_AA : opNorm (Aᴴ * A) ≤ (4 / 3 : ℝ) ^ 2 := by
    have hsim_le : opNorm (Aᴴ * A) ≤ opNorm (γᴴ * (Z⁻¹ * γ * Z)) :=
      hermitian_opNorm_le_of_similar hAA_herm hS_ri hSim
    have hγ_le : opNorm γᴴ ≤ 1 := by
      rw [opNorm_conjTranspose]
      exact opNorm_unitary_le_one hγ
    calc opNorm (Aᴴ * A)
        ≤ opNorm (γᴴ * (Z⁻¹ * γ * Z)) := hsim_le
      _ ≤ opNorm γᴴ * opNorm (Z⁻¹ * γ * Z) := opNorm_mul_le _ _
      _ ≤ 1 * ((16 : ℝ) / 9) := mul_le_mul hγ_le h1 (opNorm_nonneg _) (by norm_num)
      _ = ((4 : ℝ) / 3) ^ 2 := by norm_num
  exact opNorm_le_sqrt_of_conjTranspose_mul_self A (by norm_num) hnorm_AA

/-- Peeling similarity lemma (Proposition 6.6, Part (4) core step):
if `Q, B, P > 0` are positive definite, `Q` and `B` commute (`Q * B = B * Q`), and
`‖Q⁻¹ * P * B⁻¹ - 1‖ ≤ e_g` with `0 ≤ e_g`, then
`(1 - e_g) • (Q * B) ≤ₗ P ≤ₗ (1 + e_g) • (Q * B)` with NO condition-number loss. -/
theorem prop_6_6_part4_peeling_similarity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q B P : Matrix ι ι ℂ) (e_g : ℝ)
    (hQ : Q.PosDef) (hB : B.PosDef) (hP : P.PosDef)
    (hComm : Q * B = B * Q)
    (hErr : opNorm (Q⁻¹ * P * B⁻¹ - 1) ≤ e_g) :
    loewnerLe (((1 - e_g : ℝ) : ℂ) • (Q * B)) P ∧
    loewnerLe P (((1 + e_g : ℝ) : ℂ) • (Q * B)) := by
  obtain ⟨hSQ_herm, hSQ_sq, hSQ_pd, hSQ_ri, hSQ_li, hSQ_inv_sq⟩ := posDef_sqrt_props hQ
  obtain ⟨hSB_herm, hSB_sq, hSB_pd, hSB_ri, hSB_li, hSB_inv_sq⟩ := posDef_sqrt_props hB
  have hSQi_herm : (CFC.sqrt Q)⁻¹.IsHermitian := posDef_inv_isHermitian hSQ_pd
  have hSBi_herm : (CFC.sqrt B)⁻¹.IsHermitian := posDef_inv_isHermitian hSB_pd
  let SQ := CFC.sqrt Q
  let SB := CFC.sqrt B
  have hComm_SQ_B : Commute SQ B := by
    show Commute (CFC.sqrt Q) B
    rw [CFC.sqrt_eq_cfc]
    exact Commute.cfc_nnreal hComm NNReal.sqrt
  have hComm_SQ_SB : SQ * SB = SB * SQ := by
    have h : Commute SB SQ := by
      show Commute (CFC.sqrt B) SQ
      rw [CFC.sqrt_eq_cfc]
      exact Commute.cfc_nnreal hComm_SQ_B.symm NNReal.sqrt
    exact h.symm.eq
  have hComm_SQi_SB : SQ⁻¹ * SB = SB * SQ⁻¹ := by
    calc SQ⁻¹ * SB = SQ⁻¹ * (SB * (SQ * SQ⁻¹)) := by rw [hSQ_ri, Matrix.mul_one]
      _ = SQ⁻¹ * ((SQ * SB) * SQ⁻¹) := by rw [← Matrix.mul_assoc SB, ← hComm_SQ_SB]
      _ = (SQ⁻¹ * SQ) * SB * SQ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = SB * SQ⁻¹ := by rw [hSQ_li, Matrix.one_mul]
  have hComm_SQ_SBi : SQ * SB⁻¹ = SB⁻¹ * SQ := by
    calc SQ * SB⁻¹ = (SB⁻¹ * SB) * SQ * SB⁻¹ := by rw [hSB_li, Matrix.one_mul]
      _ = SB⁻¹ * (SQ * SB) * SB⁻¹ := by simp only [Matrix.mul_assoc, hComm_SQ_SB]
      _ = SB⁻¹ * SQ * (SB * SB⁻¹) := by simp only [Matrix.mul_assoc]
      _ = SB⁻¹ * SQ := by rw [hSB_ri, Matrix.mul_one]
  have hComm_SQi_SBi : SQ⁻¹ * SB⁻¹ = SB⁻¹ * SQ⁻¹ := by
    calc SQ⁻¹ * SB⁻¹ = SQ⁻¹ * (SB⁻¹ * (SQ * SQ⁻¹)) := by rw [hSQ_ri, Matrix.mul_one]
      _ = SQ⁻¹ * ((SQ * SB⁻¹) * SQ⁻¹) := by rw [← Matrix.mul_assoc SB⁻¹, ← hComm_SQ_SBi]
      _ = (SQ⁻¹ * SQ) * SB⁻¹ * SQ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = SB⁻¹ * SQ⁻¹ := by rw [hSQ_li, Matrix.one_mul]
  let R := SQ * SB
  let R_inv := SB⁻¹ * SQ⁻¹
  have hR_herm : R.IsHermitian := by
    change (SQ * SB)ᴴ = SQ * SB
    rw [Matrix.conjTranspose_mul, hSB_herm.eq, hSQ_herm.eq, ← hComm_SQ_SB]
  have hRi_herm : R_inv.IsHermitian := by
    change (SB⁻¹ * SQ⁻¹)ᴴ = SB⁻¹ * SQ⁻¹
    rw [Matrix.conjTranspose_mul, hSQi_herm.eq, hSBi_herm.eq, hComm_SQi_SBi]
  have hR_sq : R * R = Q * B := by
    calc R * R = SQ * (SB * SQ) * SB := by simp only [R, Matrix.mul_assoc]
      _ = SQ * (SQ * SB) * SB := by rw [hComm_SQ_SB]
      _ = (SQ * SQ) * (SB * SB) := by simp only [Matrix.mul_assoc]
      _ = Q * B := by rw [hSQ_sq, hSB_sq]
  have hR_ri : R * R_inv = 1 := by
    calc R * R_inv = SQ * (SB * SB⁻¹) * SQ⁻¹ := by simp only [R, R_inv, Matrix.mul_assoc]
      _ = SQ * SQ⁻¹ := by rw [hSB_ri, Matrix.mul_one]
      _ = 1 := hSQ_ri
  have hR_li : R_inv * R = 1 := by
    calc R_inv * R = SB⁻¹ * (SQ⁻¹ * SQ) * SB := by simp only [R, R_inv, Matrix.mul_assoc]
      _ = SB⁻¹ * SB := by rw [hSQ_li, Matrix.mul_one]
      _ = 1 := hSB_li
  let M := R_inv * P * R_inv
  have hM_herm : M.IsHermitian := by
    change (R_inv * P * R_inv)ᴴ = R_inv * P * R_inv
    simp only [Matrix.conjTranspose_mul, hRi_herm.eq, hP.isHermitian.eq, Matrix.mul_assoc]
  have hM1_herm : (M - 1).IsHermitian := by
    change (M - 1)ᴴ = M - 1
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hM_herm.eq]
  let S := SB⁻¹ * SQ
  let S_inv := SQ⁻¹ * SB
  have hS_ri : S * S_inv = 1 := by
    calc S * S_inv = SB⁻¹ * (SQ * SQ⁻¹) * SB := by simp only [S, S_inv, Matrix.mul_assoc]
      _ = SB⁻¹ * SB := by rw [hSQ_ri, Matrix.mul_one]
      _ = 1 := hSB_li
  have hS_li : S_inv * S = 1 := by
    calc S_inv * S = SQ⁻¹ * (SB * SB⁻¹) * SQ := by simp only [S, S_inv, Matrix.mul_assoc]
      _ = SQ⁻¹ * SQ := by rw [hSB_ri, Matrix.mul_one]
      _ = 1 := hSQ_li
  have hSim : S_inv * (M - 1) * S = Q⁻¹ * P * B⁻¹ - 1 := by
    have hSimM : S_inv * M * S = Q⁻¹ * P * B⁻¹ := by
      calc S_inv * M * S
          = (SQ⁻¹ * SB) * (SB⁻¹ * SQ⁻¹ * P * (SB⁻¹ * SQ⁻¹)) * (SB⁻¹ * SQ) := rfl
        _ = (SQ⁻¹ * (SB * SB⁻¹) * SQ⁻¹) * P * (SB⁻¹ * (SQ⁻¹ * SB⁻¹) * SQ) := by
            simp only [Matrix.mul_assoc]
        _ = (SQ⁻¹ * SQ⁻¹) * P * (SB⁻¹ * (SB⁻¹ * SQ⁻¹) * SQ) := by
            rw [hSB_ri, Matrix.mul_one, hComm_SQi_SBi]
        _ = Q⁻¹ * P * (SB⁻¹ * SB⁻¹ * (SQ⁻¹ * SQ)) := by
            rw [hSQ_inv_sq]; simp only [Matrix.mul_assoc]
        _ = Q⁻¹ * P * B⁻¹ := by rw [hSQ_li, Matrix.mul_one, hSB_inv_sq]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hS_li, hSimM]
  have hnorm_M1 : opNorm (M - 1) ≤ e_g :=
    le_trans (hermitian_opNorm_le_of_similar hM1_herm hS_ri hSim) hErr
  have hb := hermitian_loewner_bounds hM1_herm
  have hRMR : Rᴴ * M * R = P := by
    rw [hR_herm.eq]
    calc R * (R_inv * P * R_inv) * R
        = (R * R_inv) * P * (R_inv * R) := by simp only [Matrix.mul_assoc]
      _ = P := by rw [hR_ri, hR_li, Matrix.one_mul, Matrix.mul_one]
  constructor
  · have h1 : loewnerLe (((1 - e_g : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) M := by
      have hlow : loewnerLe (((-e_g : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) (M - 1) := by
        apply loewnerLe_trans _ hb.1
        rw [loewnerLe]
        have hsub : ((-opNorm (M - 1) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
            ((-e_g : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
            (((e_g - opNorm (M - 1) : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ) := by
          rw [← sub_smul]; congr 1; push_cast; ring
        rw [hsub]
        exact Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨by simp; linarith, rfl⟩)
      unfold loewnerLe at hlow ⊢
      have heq : M - ((1 - e_g : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
          (M - 1) - ((-e_g : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
        have hsc : ((1 - e_g : ℝ) : ℂ) = (1 : ℂ) + ((-e_g : ℝ) : ℂ) := by push_cast; ring
        rw [hsc, add_smul, one_smul]; abel
      rw [heq]; exact hlow
    have h2 := loewnerLe_conj h1 R
    rw [hRMR, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hR_herm.eq, hR_sq] at h2
    exact h2
  · have h1 : loewnerLe M (((1 + e_g : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
      have hhi : loewnerLe (M - 1) (((e_g : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
        apply loewnerLe_trans hb.2
        rw [loewnerLe]
        have hsub : ((e_g : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
            ((opNorm (M - 1) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
            (((e_g - opNorm (M - 1) : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ) := by
          rw [← sub_smul]; congr 1; push_cast; ring
        rw [hsub]
        exact Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨by simp; linarith, rfl⟩)
      unfold loewnerLe at hhi ⊢
      have heq : ((1 + e_g : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - M =
          ((e_g : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (M - 1) := by
        have hsc : ((1 + e_g : ℝ) : ℂ) = (1 : ℂ) + ((e_g : ℝ) : ℂ) := by push_cast; ring
        rw [hsc, add_smul, one_smul]; abel
      rw [heq]; exact hhi
    have h2 := loewnerLe_conj h1 R
    rw [hRMR, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hR_herm.eq, hR_sq] at h2
    exact h2

/-! ### Peeling engine helper lemmas (Proposition 6.6, Parts (1) & (3)) -/

private lemma l1Dist_triangle (x y z : Site) :
    l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  unfold l1Dist
  have h1 : (x.1 - z.1).natAbs ≤ (x.1 - y.1).natAbs + (y.1 - z.1).natAbs := by
    have : x.1 - z.1 = (x.1 - y.1) + (y.1 - z.1) := by ring
    rw [this]; exact Int.natAbs_add_le _ _
  have h2 : (x.2 - z.2).natAbs ≤ (x.2 - y.2).natAbs + (y.2 - z.2).natAbs := by
    have : x.2 - z.2 = (x.2 - y.2) + (y.2 - z.2) := by ring
    rw [this]; exact Int.natAbs_add_le _ _
  omega

private lemma l1Dist_le_b2Diam {T K : Finset Site} {k₀ : ℕ}
    {P : Finset (B2Label T K k₀)} {w u : B2Label T K k₀}
    (hw : w ∈ P) (hu : u ∈ P) :
    l1Dist (b2LabelSite w) (b2LabelSite u) ≤ b2Diam P := by
  unfold b2Diam l1Diam
  have hw' : b2LabelSite w ∈ P.image b2LabelSite := Finset.mem_image_of_mem _ hw
  have hu' : b2LabelSite u ∈ P.image b2LabelSite := Finset.mem_image_of_mem _ hu
  exact le_trans (Finset.le_sup (f := fun y => l1Dist (b2LabelSite w) y) hu')
    (Finset.le_sup (f := fun x => (P.image b2LabelSite).sup fun y => l1Dist x y) hw')

private lemma opNorm_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    opNorm (1 : Matrix ι ι ℂ) ≤ 1 :=
  opNorm_unitary_le_one (by simp)

private lemma opNorm_le_one_add_of_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {r : ℝ} (h : opNorm (A - 1) ≤ r) :
    opNorm A ≤ 1 + r := by
  have hA : A = 1 + (A - 1) := by abel
  calc opNorm A = ‖(1 : Matrix ι ι ℂ) + (A - 1)‖ := by rw [← hA]; rfl
    _ ≤ opNorm (1 : Matrix ι ι ℂ) + opNorm (A - 1) := norm_add_le _ _
    _ ≤ 1 + r := add_le_add opNorm_one_le h

private lemma opNorm_inv_le_of_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} {r : ℝ} (hr : r < 1)
    (hAB : A * B = 1) (hsub : opNorm (A - 1) ≤ r) :
    opNorm B ≤ (1 - r)⁻¹ := by
  have hB : B = 1 - (A - 1) * B := by
    rw [Matrix.sub_mul, Matrix.one_mul, hAB]; abel
  have hle : opNorm B ≤ 1 + r * opNorm B := by
    calc opNorm B = ‖(1 : Matrix ι ι ℂ) - (A - 1) * B‖ := by rw [← hB]; rfl
      _ ≤ opNorm (1 : Matrix ι ι ℂ) + opNorm ((A - 1) * B) := norm_sub_le _ _
      _ ≤ 1 + opNorm (A - 1) * opNorm B := add_le_add opNorm_one_le (opNorm_mul_le _ _)
      _ ≤ 1 + r * opNorm B :=
          add_le_add (le_refl 1) (mul_le_mul_of_nonneg_right hsub (opNorm_nonneg _))
  have h1r : 0 < 1 - r := by linarith
  have hmul : (1 - r) * opNorm B ≤ 1 := by linarith
  have hres := (le_inv_mul_iff₀ h1r).mpr hmul
  rwa [mul_one] at hres

private lemma posDef_of_hermitian_and_inv_mul_close {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z₀ Z₁ : Matrix ι ι ℂ} (hZ₀ : Z₀.PosDef) (hZ₁ : Z₁.IsHermitian)
    (hclose : opNorm (Z₀⁻¹ * Z₁ - 1) < 1) :
    Z₁.PosDef := by
  obtain ⟨hS_herm, hS_sq, hS_pd, hS_ri, hS_li, hS_inv_sq⟩ := posDef_sqrt_props hZ₀
  let S := CFC.sqrt Z₀
  have hSi_herm : S⁻¹.IsHermitian := posDef_inv_isHermitian hS_pd
  let M := S⁻¹ * Z₁ * S⁻¹
  have hM_herm : M.IsHermitian := by
    change (S⁻¹ * Z₁ * S⁻¹)ᴴ = S⁻¹ * Z₁ * S⁻¹
    simp only [Matrix.conjTranspose_mul, hSi_herm.eq, hZ₁.eq, Matrix.mul_assoc]
  have hM1_herm : (M - 1).IsHermitian := by
    change (M - 1)ᴴ = M - 1
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hM_herm.eq]
  have hSim : S⁻¹ * (M - 1) * S = Z₀⁻¹ * Z₁ - 1 := by
    have hSimM : S⁻¹ * M * S = Z₀⁻¹ * Z₁ := by
      calc S⁻¹ * (S⁻¹ * Z₁ * S⁻¹) * S
          = (S⁻¹ * S⁻¹) * Z₁ * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
        _ = Z₀⁻¹ * Z₁ := by rw [hS_inv_sq, hS_li, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hS_li, hSimM]
  have hM1_lt : opNorm (M - 1) < 1 :=
    lt_of_le_of_lt (hermitian_opNorm_le_of_similar hM1_herm hS_ri hSim) hclose
  have hM_pd : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hM_herm, fun v hv => ?_⟩
    have hsum_pos : 0 < ∑ i : ι, ‖v i‖ ^ 2 := by
      have hex : ∃ i : ι, v i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
        (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ i₀))
    have hre_M1 : |(star v ⬝ᵥ ((M - 1) *ᵥ v)).re| ≤ opNorm (M - 1) * ∑ i : ι, ‖v i‖ ^ 2 :=
      le_trans (Complex.abs_re_le_norm _) (norm_dotProduct_mulVec_le (M - 1) v)
    have hquad1 : (star v ⬝ᵥ ((1 : Matrix ι ι ℂ) *ᵥ v)).re = ∑ i : ι, ‖v i‖ ^ 2 := by
      rw [Matrix.one_mulVec, ← sum_norm_sq_eq_dotProduct, Complex.ofReal_re]
    have hre_sub : (star v ⬝ᵥ ((M - 1) *ᵥ v)).re =
        (star v ⬝ᵥ (M *ᵥ v)).re - ∑ i : ι, ‖v i‖ ^ 2 := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hquad1]
    have hre_pos : 0 < (star v ⬝ᵥ (M *ᵥ v)).re := by
      have h1 := (abs_le.mp hre_M1).1
      rw [hre_sub] at h1
      nlinarith
    rw [Complex.pos_iff]
    exact ⟨hre_pos, (isHermitian_dotProduct_mulVec_im hM_herm v).symm⟩
  have hZ₁_eq : Z₁ = Sᴴ * M * S := by
    rw [hS_herm.eq]
    calc Z₁ = (S * S⁻¹) * Z₁ * (S⁻¹ * S) := by rw [hS_ri, hS_li, Matrix.one_mul, Matrix.mul_one]
      _ = S * (S⁻¹ * Z₁ * S⁻¹) * S := by simp only [Matrix.mul_assoc]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hZ₁, fun v hv => ?_⟩
  rw [hZ₁_eq]
  have hSv_ne : S *ᵥ v ≠ 0 := by
    intro h0
    apply hv
    have : S⁻¹ *ᵥ (S *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hS_li, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at this
    exact this.symm
  have hquad : star v ⬝ᵥ ((Sᴴ * M * S) *ᵥ v) = star (S *ᵥ v) ⬝ᵥ (M *ᵥ (S *ᵥ v)) := by
    calc star v ⬝ᵥ ((Sᴴ * M * S) *ᵥ v)
        = star v ⬝ᵥ (Sᴴ *ᵥ (M *ᵥ (S *ᵥ v))) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (star v ᵥ* Sᴴ) ⬝ᵥ (M *ᵥ (S *ᵥ v)) := Matrix.dotProduct_mulVec _ _ _
      _ = star (S *ᵥ v) ⬝ᵥ (M *ᵥ (S *ᵥ v)) := by rw [Matrix.vecMul_conjTranspose, star_star]
  rw [hquad]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hM_pd).2 hSv_ne

private lemma opNorm_inv_mul_sdiff_le {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (Z : Finset α → Matrix ι ι ℂ) (V₀ S : Finset α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hPD : ∀ A ⊆ V₀, (Z A).PosDef)
    (hT : ∀ A ⊆ V₀, ∀ u ∈ A, opNorm ((Z (A.erase u))⁻¹ * Z A - 1) ≤ r) :
    opNorm ((Z V₀)⁻¹ * Z (V₀ \ S)) ≤ (1 - r)⁻¹ ^ S.card := by
  have h1r_ge1 : 1 ≤ (1 - r)⁻¹ := by
    have h1r : 0 < 1 - r := by linarith
    exact (one_le_inv₀ h1r).mpr (by linarith)
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sdiff_empty, Finset.card_empty, pow_zero]
    rw [(posDef_mul_inv_self (hPD V₀ (Finset.Subset.refl _))).2]
    exact opNorm_one_le
  | @insert u S hu ih =>
    rw [Finset.card_insert_of_notMem hu, pow_succ]
    have hsdiff : V₀ \ insert u S = (V₀ \ S).erase u := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    rw [hsdiff]
    by_cases huW : u ∈ V₀ \ S
    · let W := V₀ \ S
      have hW_sub : W ⊆ V₀ := Finset.sdiff_subset
      have hWe_sub : W.erase u ⊆ V₀ := Finset.Subset.trans (Finset.erase_subset _ _) hW_sub
      obtain ⟨hW_ri, hW_li⟩ := posDef_mul_inv_self (hPD W hW_sub)
      obtain ⟨hWe_ri, hWe_li⟩ := posDef_mul_inv_self (hPD (W.erase u) hWe_sub)
      have hsplit : (Z V₀)⁻¹ * Z (W.erase u) =
          ((Z V₀)⁻¹ * Z W) * ((Z W)⁻¹ * Z (W.erase u)) := by
        calc (Z V₀)⁻¹ * Z (W.erase u)
            = (Z V₀)⁻¹ * (Z W * (Z W)⁻¹) * Z (W.erase u) := by rw [hW_ri, Matrix.mul_one]
          _ = ((Z V₀)⁻¹ * Z W) * ((Z W)⁻¹ * Z (W.erase u)) := by simp only [Matrix.mul_assoc]
      have hstep_inv : ((Z (W.erase u))⁻¹ * Z W) * ((Z W)⁻¹ * Z (W.erase u)) = 1 := by
        calc ((Z (W.erase u))⁻¹ * Z W) * ((Z W)⁻¹ * Z (W.erase u))
            = (Z (W.erase u))⁻¹ * (Z W * (Z W)⁻¹) * Z (W.erase u) := by simp only [Matrix.mul_assoc]
          _ = (Z (W.erase u))⁻¹ * Z (W.erase u) := by rw [hW_ri, Matrix.mul_one]
          _ = 1 := hWe_li
      have hstep : opNorm ((Z W)⁻¹ * Z (W.erase u)) ≤ (1 - r)⁻¹ :=
        opNorm_inv_le_of_sub_one hr1 hstep_inv (hT W hW_sub u huW)
      rw [hsplit]
      exact le_trans (opNorm_mul_le _ _)
        (mul_le_mul ih hstep (opNorm_nonneg _) (pow_nonneg (by linarith) _))
    · rw [Finset.erase_eq_of_notMem huW]
      calc opNorm ((Z V₀)⁻¹ * Z (V₀ \ S))
          ≤ (1 - r)⁻¹ ^ S.card := ih
        _ = (1 - r)⁻¹ ^ S.card * 1 := (mul_one _).symm
        _ ≤ (1 - r)⁻¹ ^ S.card * (1 - r)⁻¹ :=
            mul_le_mul_of_nonneg_left h1r_ge1 (pow_nonneg (by linarith) _)

private lemma opNorm_conj_sdiff_le {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (Z : Finset α → Matrix ι ι ℂ) (U₀ V₀ S : Finset α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hVU : V₀ ⊆ U₀)
    (hPD : ∀ A ⊆ U₀, (Z A).PosDef)
    (hT : ∀ A B u, B ⊆ A → A ⊆ U₀ → u ∈ A →
      opNorm ((Z (B.erase u))⁻¹ * (Z A * (Z (A.erase u))⁻¹) * Z (B.erase u) - 1) ≤ r) :
    opNorm ((Z (V₀ \ S))⁻¹ * (Z (U₀ \ S) * (Z U₀)⁻¹) * Z V₀) ≤
      ((1 - r)⁻¹ * (1 + r)) ^ S.card := by
  have h1r : 0 < 1 - r := by linarith
  have h1r_ge1 : 1 ≤ (1 - r)⁻¹ := (one_le_inv₀ h1r).mpr (by linarith)
  have hβ_ge1 : 1 ≤ (1 - r)⁻¹ * (1 + r) := by nlinarith
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sdiff_empty, Finset.card_empty, pow_zero]
    rw [(posDef_mul_inv_self (hPD U₀ (Finset.Subset.refl _))).1, Matrix.mul_one,
      (posDef_mul_inv_self (hPD V₀ hVU)).2]
    exact opNorm_one_le
  | @insert u S hu ih =>
    rw [Finset.card_insert_of_notMem hu, pow_succ]
    have hUs : U₀ \ insert u S = (U₀ \ S).erase u := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    have hVs : V₀ \ insert u S = (V₀ \ S).erase u := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    rw [hUs, hVs]
    let U₁ := U₀ \ S
    let V₁ := V₀ \ S
    have hU₁_sub : U₁ ⊆ U₀ := Finset.sdiff_subset
    have hV₁_subU₁ : V₁ ⊆ U₁ := Finset.sdiff_subset_sdiff hVU (Finset.Subset.refl _)
    have hV₁_sub : V₁ ⊆ U₀ := Finset.Subset.trans hV₁_subU₁ hU₁_sub
    have hU₁e_sub : U₁.erase u ⊆ U₀ := Finset.Subset.trans (Finset.erase_subset _ _) hU₁_sub
    have hV₁e_sub : V₁.erase u ⊆ U₀ := Finset.Subset.trans (Finset.erase_subset _ _) hV₁_sub
    obtain ⟨hU₁_ri, hU₁_li⟩ := posDef_mul_inv_self (hPD U₁ hU₁_sub)
    obtain ⟨hV₁_ri, hV₁_li⟩ := posDef_mul_inv_self (hPD V₁ hV₁_sub)
    obtain ⟨hU₁e_ri, hU₁e_li⟩ := posDef_mul_inv_self (hPD (U₁.erase u) hU₁e_sub)
    obtain ⟨hV₁e_ri, hV₁e_li⟩ := posDef_mul_inv_self (hPD (V₁.erase u) hV₁e_sub)
    have hsplit : (Z (V₁.erase u))⁻¹ * (Z (U₁.erase u) * (Z U₀)⁻¹) * Z V₀ =
        ((Z (V₁.erase u))⁻¹ * (Z (U₁.erase u) * (Z U₁)⁻¹) * Z V₁) *
        ((Z V₁)⁻¹ * (Z U₁ * (Z U₀)⁻¹) * Z V₀) := by
      calc (Z (V₁.erase u))⁻¹ * (Z (U₁.erase u) * (Z U₀)⁻¹) * Z V₀
          = (Z (V₁.erase u))⁻¹ * Z (U₁.erase u) * ((Z U₁)⁻¹ * Z U₁) * (Z U₀)⁻¹ * Z V₀ := by
            rw [hU₁_li, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Z (V₁.erase u))⁻¹ * (Z (U₁.erase u) * (Z U₁)⁻¹) * (Z V₁ * (Z V₁)⁻¹) *
            Z U₁ * (Z U₀)⁻¹ * Z V₀ := by
            rw [hV₁_ri, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = ((Z (V₁.erase u))⁻¹ * (Z (U₁.erase u) * (Z U₁)⁻¹) * Z V₁) *
            ((Z V₁)⁻¹ * (Z U₁ * (Z U₀)⁻¹) * Z V₀) := by simp only [Matrix.mul_assoc]
    have hF_le : opNorm ((Z (V₁.erase u))⁻¹ * (Z (U₁.erase u) * (Z U₁)⁻¹) * Z V₁) ≤
        (1 - r)⁻¹ * (1 + r) := by
      by_cases huU : u ∈ U₁
      · have hF_split : (Z (V₁.erase u))⁻¹ * (Z (U₁.erase u) * (Z U₁)⁻¹) * Z V₁ =
            ((Z (V₁.erase u))⁻¹ * (Z (U₁.erase u) * (Z U₁)⁻¹) * Z (V₁.erase u)) *
            ((Z (V₁.erase u))⁻¹ * Z V₁) := by
          calc (Z (V₁.erase u))⁻¹ * (Z (U₁.erase u) * (Z U₁)⁻¹) * Z V₁
              = (Z (V₁.erase u))⁻¹ * (Z (U₁.erase u) * (Z U₁)⁻¹) *
                (Z (V₁.erase u) * (Z (V₁.erase u))⁻¹) * Z V₁ := by
                rw [hV₁e_ri, Matrix.mul_one]
            _ = ((Z (V₁.erase u))⁻¹ * (Z (U₁.erase u) * (Z U₁)⁻¹) * Z (V₁.erase u)) *
                ((Z (V₁.erase u))⁻¹ * Z V₁) := by simp only [Matrix.mul_assoc]
        have hinv1 : ((Z (V₁.erase u))⁻¹ * (Z U₁ * (Z (U₁.erase u))⁻¹) * Z (V₁.erase u)) *
            ((Z (V₁.erase u))⁻¹ * (Z (U₁.erase u) * (Z U₁)⁻¹) * Z (V₁.erase u)) = 1 := by
          calc ((Z (V₁.erase u))⁻¹ * (Z U₁ * (Z (U₁.erase u))⁻¹) * Z (V₁.erase u)) *
                ((Z (V₁.erase u))⁻¹ * (Z (U₁.erase u) * (Z U₁)⁻¹) * Z (V₁.erase u))
              = (Z (V₁.erase u))⁻¹ * Z U₁ * (Z (U₁.erase u))⁻¹ *
                (Z (V₁.erase u) * (Z (V₁.erase u))⁻¹) * Z (U₁.erase u) * (Z U₁)⁻¹ *
                Z (V₁.erase u) := by simp only [Matrix.mul_assoc]
            _ = (Z (V₁.erase u))⁻¹ * Z U₁ * ((Z (U₁.erase u))⁻¹ * Z (U₁.erase u)) *
                (Z U₁)⁻¹ * Z (V₁.erase u) := by
                rw [hV₁e_ri, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (Z (V₁.erase u))⁻¹ * (Z U₁ * (Z U₁)⁻¹) * Z (V₁.erase u) := by
                rw [hU₁e_li, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hU₁_ri, Matrix.mul_one, hV₁e_li]
        have hb1 : opNorm ((Z (V₁.erase u))⁻¹ * (Z (U₁.erase u) * (Z U₁)⁻¹) * Z (V₁.erase u)) ≤
            (1 - r)⁻¹ :=
          opNorm_inv_le_of_sub_one hr1 hinv1 (hT U₁ V₁ u hV₁_subU₁ hU₁_sub huU)
        have hb2 : opNorm ((Z (V₁.erase u))⁻¹ * Z V₁) ≤ 1 + r := by
          by_cases huV : u ∈ V₁
          · have heq : (Z (V₁.erase u))⁻¹ * Z V₁ =
                (Z (V₁.erase u))⁻¹ * (Z V₁ * (Z (V₁.erase u))⁻¹) * Z (V₁.erase u) := by
              calc (Z (V₁.erase u))⁻¹ * Z V₁
                  = (Z (V₁.erase u))⁻¹ * Z V₁ * ((Z (V₁.erase u))⁻¹ * Z (V₁.erase u)) := by
                    rw [hV₁e_li, Matrix.mul_one]
                _ = (Z (V₁.erase u))⁻¹ * (Z V₁ * (Z (V₁.erase u))⁻¹) * Z (V₁.erase u) := by
                    simp only [Matrix.mul_assoc]
            rw [heq]
            exact opNorm_le_one_add_of_sub_one
              (hT V₁ V₁ u (Finset.Subset.refl _) hV₁_sub huV)
          · rw [Finset.erase_eq_of_notMem huV, hV₁_li]
            exact le_trans opNorm_one_le (by linarith)
        rw [hF_split]
        exact le_trans (opNorm_mul_le _ _)
          (mul_le_mul hb1 hb2 (opNorm_nonneg _) (by linarith))
      · have huV : u ∉ V₁ := fun h => huU (hV₁_subU₁ h)
        rw [Finset.erase_eq_of_notMem huU, Finset.erase_eq_of_notMem huV,
          hU₁_ri, Matrix.mul_one, hV₁_li]
        exact le_trans opNorm_one_le hβ_ge1
    rw [hsplit, mul_comm (((1 - r)⁻¹ * (1 + r)) ^ S.card)]
    exact le_trans (opNorm_mul_le _ _)
      (mul_le_mul hF_le ih (opNorm_nonneg _) (by linarith))

private lemma opNorm_conj_sdiff_sub_one_le {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (Z : Finset α → Matrix ι ι ℂ) (U' V' S : Finset α) {r η : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hη0 : 0 ≤ η)
    (hVU : V' ⊆ U') (hSV : S ⊆ V')
    (hPD : ∀ A, (Z A).PosDef)
    (hT : ∀ A B u, B ⊆ A → u ∈ A →
      opNorm ((Z (B.erase u))⁻¹ * (Z A * (Z (A.erase u))⁻¹) * Z (B.erase u) - 1) ≤ r)
    (hDiff : ∀ A B u, B ⊆ A → u ∈ B → A \ B = U' \ V' → u ∈ S →
      opNorm ((Z (B.erase u))⁻¹ * (Z A * (Z (A.erase u))⁻¹) * Z (B.erase u) -
              (Z (B.erase u))⁻¹ * Z B) ≤ η) :
    opNorm ((Z (V' \ S))⁻¹ * (Z (U' \ S) * (Z U')⁻¹) * Z V' - 1) ≤
      (S.card : ℝ) * ((1 - r)⁻¹ * (1 + r)) ^ S.card * (1 - r)⁻¹ * η := by
  have h1r : 0 < 1 - r := by linarith
  have h1r_ge1 : 1 ≤ (1 - r)⁻¹ := (one_le_inv₀ h1r).mpr (by linarith)
  have hβ_ge1 : 1 ≤ (1 - r)⁻¹ * (1 + r) := by nlinarith
  let β : ℝ := (1 - r)⁻¹ * (1 + r)
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sdiff_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    rw [(posDef_mul_inv_self (hPD U')).1, Matrix.mul_one,
      (posDef_mul_inv_self (hPD V')).2, sub_self]
    simp [opNorm]
  | @insert u S hu ih =>
    have hS_sub : S ⊆ V' := Finset.Subset.trans (Finset.subset_insert u S) hSV
    have huV' : u ∈ V' := hSV (Finset.mem_insert_self u S)
    have hDiff_S : ∀ A B v, B ⊆ A → v ∈ B → A \ B = U' \ V' → v ∈ S →
        opNorm ((Z (B.erase v))⁻¹ * (Z A * (Z (A.erase v))⁻¹) * Z (B.erase v) -
                (Z (B.erase v))⁻¹ * Z B) ≤ η :=
      fun A B v hBA hvB hAB hvS => hDiff A B v hBA hvB hAB (Finset.mem_insert_of_mem hvS)
    have ih' := ih hS_sub hDiff_S
    have hUs : U' \ insert u S = (U' \ S).erase u := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    have hVs : V' \ insert u S = (V' \ S).erase u := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    rw [hUs, hVs, Finset.card_insert_of_notMem hu, Nat.cast_add, Nat.cast_one, pow_succ]
    let U₁ := U' \ S
    let V₁ := V' \ S
    have hV₁_subU₁ : V₁ ⊆ U₁ := Finset.sdiff_subset_sdiff hVU (Finset.Subset.refl _)
    have huV₁ : u ∈ V₁ := Finset.mem_sdiff.mpr ⟨huV', hu⟩
    have huU₁ : u ∈ U₁ := hV₁_subU₁ huV₁
    have hU₁V₁_sdiff : U₁ \ V₁ = U' \ V' := by
      ext x
      simp only [U₁, V₁, Finset.mem_sdiff]
      constructor
      · intro ⟨⟨hxU, hxS⟩, hnot⟩
        exact ⟨hxU, fun hxV => hnot ⟨hxV, hxS⟩⟩
      · intro ⟨hxU, hxV⟩
        exact ⟨⟨hxU, fun hxS => hxV (hS_sub hxS)⟩, fun ⟨h, _⟩ => hxV h⟩
    obtain ⟨hU₁_ri, hU₁_li⟩ := posDef_mul_inv_self (hPD U₁)
    obtain ⟨hV₁_ri, hV₁_li⟩ := posDef_mul_inv_self (hPD V₁)
    obtain ⟨hU₁e_ri, hU₁e_li⟩ := posDef_mul_inv_self (hPD (U₁.erase u))
    obtain ⟨hV₁e_ri, hV₁e_li⟩ := posDef_mul_inv_self (hPD (V₁.erase u))
    let F := (Z (V₁.erase u))⁻¹ * (Z (U₁.erase u) * (Z U₁)⁻¹) * Z V₁
    let G := (Z V₁)⁻¹ * (Z U₁ * (Z U')⁻¹) * Z V'
    have hFG : (Z (V₁.erase u))⁻¹ * (Z (U₁.erase u) * (Z U')⁻¹) * Z V' = F * G := by
      calc (Z (V₁.erase u))⁻¹ * (Z (U₁.erase u) * (Z U')⁻¹) * Z V'
          = (Z (V₁.erase u))⁻¹ * Z (U₁.erase u) * ((Z U₁)⁻¹ * Z U₁) * (Z U')⁻¹ * Z V' := by
            rw [hU₁_li, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Z (V₁.erase u))⁻¹ * (Z (U₁.erase u) * (Z U₁)⁻¹) * (Z V₁ * (Z V₁)⁻¹) *
            Z U₁ * (Z U')⁻¹ * Z V' := by
            rw [hV₁_ri, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = F * G := by simp only [F, G, Matrix.mul_assoc]
    let Tu := (Z (V₁.erase u))⁻¹ * (Z U₁ * (Z (U₁.erase u))⁻¹) * Z (V₁.erase u)
    let Tu_inv := (Z (V₁.erase u))⁻¹ * (Z (U₁.erase u) * (Z U₁)⁻¹) * Z (V₁.erase u)
    let Tb := (Z (V₁.erase u))⁻¹ * Z V₁
    have hTu_ri : Tu * Tu_inv = 1 := by
      calc Tu * Tu_inv
          = (Z (V₁.erase u))⁻¹ * Z U₁ * (Z (U₁.erase u))⁻¹ *
            (Z (V₁.erase u) * (Z (V₁.erase u))⁻¹) * Z (U₁.erase u) * (Z U₁)⁻¹ *
            Z (V₁.erase u) := by simp only [Tu, Tu_inv, Matrix.mul_assoc]
        _ = (Z (V₁.erase u))⁻¹ * Z U₁ * ((Z (U₁.erase u))⁻¹ * Z (U₁.erase u)) *
            (Z U₁)⁻¹ * Z (V₁.erase u) := by
            rw [hV₁e_ri, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Z (V₁.erase u))⁻¹ * (Z U₁ * (Z U₁)⁻¹) * Z (V₁.erase u) := by
            rw [hU₁e_li, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hU₁_ri, Matrix.mul_one, hV₁e_li]
    have hTu_li : Tu_inv * Tu = 1 := by
      calc Tu_inv * Tu
          = (Z (V₁.erase u))⁻¹ * Z (U₁.erase u) * (Z U₁)⁻¹ *
            (Z (V₁.erase u) * (Z (V₁.erase u))⁻¹) * Z U₁ * (Z (U₁.erase u))⁻¹ *
            Z (V₁.erase u) := by simp only [Tu, Tu_inv, Matrix.mul_assoc]
        _ = (Z (V₁.erase u))⁻¹ * Z (U₁.erase u) * ((Z U₁)⁻¹ * Z U₁) *
            (Z (U₁.erase u))⁻¹ * Z (V₁.erase u) := by
            rw [hV₁e_ri, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Z (V₁.erase u))⁻¹ * (Z (U₁.erase u) * (Z (U₁.erase u))⁻¹) * Z (V₁.erase u) := by
            rw [hU₁_li, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hU₁e_ri, Matrix.mul_one, hV₁e_li]
    have hF_eq : F = Tu_inv * Tb := by
      calc F = (Z (V₁.erase u))⁻¹ * (Z (U₁.erase u) * (Z U₁)⁻¹) *
              (Z (V₁.erase u) * (Z (V₁.erase u))⁻¹) * Z V₁ := by
            rw [hV₁e_ri, Matrix.mul_one]
        _ = Tu_inv * Tb := by simp only [Tu_inv, Tb, Matrix.mul_assoc]
    have hTu_inv_norm : opNorm Tu_inv ≤ (1 - r)⁻¹ :=
      opNorm_inv_le_of_sub_one hr1 hTu_ri (hT U₁ V₁ u hV₁_subU₁ huU₁)
    have hTb_norm : opNorm Tb ≤ 1 + r := by
      have heq : Tb = (Z (V₁.erase u))⁻¹ * (Z V₁ * (Z (V₁.erase u))⁻¹) * Z (V₁.erase u) := by
        calc Tb = (Z (V₁.erase u))⁻¹ * Z V₁ * ((Z (V₁.erase u))⁻¹ * Z (V₁.erase u)) := by
              rw [hV₁e_li, Matrix.mul_one]
          _ = (Z (V₁.erase u))⁻¹ * (Z V₁ * (Z (V₁.erase u))⁻¹) * Z (V₁.erase u) := by
              simp only [Matrix.mul_assoc]
      rw [heq]
      exact opNorm_le_one_add_of_sub_one (hT V₁ V₁ u (Finset.Subset.refl _) huV₁)
    have hF_norm : opNorm F ≤ β := by
      rw [hF_eq]
      exact le_trans (opNorm_mul_le _ _)
        (mul_le_mul hTu_inv_norm hTb_norm (opNorm_nonneg _) (by linarith))
    have hF_sub1 : opNorm (F - 1) ≤ (1 - r)⁻¹ * η := by
      have heq : F - 1 = -(Tu_inv * (Tu - Tb)) := by
        rw [hF_eq, Matrix.mul_sub, hTu_li]; abel
      have hneg : opNorm (-(Tu_inv * (Tu - Tb))) = opNorm (Tu_inv * (Tu - Tb)) := norm_neg _
      rw [heq, hneg]
      have hdiff_le : opNorm (Tu - Tb) ≤ η :=
        hDiff U₁ V₁ u hV₁_subU₁ huV₁ hU₁V₁_sdiff (Finset.mem_insert_self u S)
      exact le_trans (opNorm_mul_le _ _)
        (mul_le_mul hTu_inv_norm hdiff_le (opNorm_nonneg _) (by linarith))
    have hdecomp : F * G - 1 = F * (G - 1) + (F - 1) := by
      rw [Matrix.mul_sub, Matrix.mul_one]; abel
    rw [hFG, hdecomp]
    have htri : opNorm (F * (G - 1) + (F - 1)) ≤ opNorm F * opNorm (G - 1) + opNorm (F - 1) :=
      le_trans (norm_add_le (F * (G - 1)) (F - 1))
        (add_le_add (opNorm_mul_le F (G - 1)) (le_refl (opNorm (F - 1))))
    have hβ_pow : 1 ≤ β ^ S.card * β := by
      have h1 : 1 ≤ β ^ S.card := one_le_pow₀ hβ_ge1
      nlinarith
    have hprod_nn : 0 ≤ (1 - r)⁻¹ * η := mul_nonneg (by linarith) hη0
    have h1 : opNorm F * opNorm (G - 1) ≤
        β * ((S.card : ℝ) * β ^ S.card * (1 - r)⁻¹ * η) :=
      mul_le_mul hF_norm ih' (opNorm_nonneg _) (by linarith)
    calc opNorm (F * (G - 1) + (F - 1))
        ≤ β * ((S.card : ℝ) * β ^ S.card * (1 - r)⁻¹ * η) + (1 - r)⁻¹ * η :=
          le_trans htri (add_le_add h1 hF_sub1)
      _ = (S.card : ℝ) * (β ^ S.card * β) * (1 - r)⁻¹ * η + 1 * ((1 - r)⁻¹ * η) := by ring
      _ ≤ (S.card : ℝ) * (β ^ S.card * β) * (1 - r)⁻¹ * η +
          (β ^ S.card * β) * ((1 - r)⁻¹ * η) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hβ_pow hprod_nn)
      _ = ((S.card : ℝ) + 1) * (β ^ S.card * β) * (1 - r)⁻¹ * η := by ring

/-- Core peeling engine taking the empty-set positivity base case `hZ_empty`. -/
private theorem prop_6_6_peeling_engine_aux
    {T K : Finset Site} {k₀ : ℕ}
    (C₂ c₂ lam₀ : ℝ)
    (hC₂ : 0 < C₂) (hc₂ : 0 < c₂)
    (hSmall1 : C₂ * lam₀ < (1 : ℝ) / 4)
    (Z : ℝ → Finset (B2Label T K k₀) → ClOp K k₀)
    (Kact : ℝ → Finset (B2Label T K k₀) → ClOp K k₀)
    (hZ_empty : ∀ lam ∈ Set.Icc 0 lam₀, (Z lam ∅).PosDef)
    (hZ_herm : ∀ lam ∈ Set.Icc 0 lam₀, ∀ U, (Z lam U).IsHermitian)
    (hZ_rec : ∀ lam ∈ Set.Icc 0 lam₀, ∀ U w, w ∈ U →
      Z lam U = Z lam (U.erase w) +
        ∑ P ∈ U.powerset.filter (fun P => w ∈ P), Kact lam P * Z lam (U \ P))
    (hK_comm : ∀ lam ∈ Set.Icc 0 lam₀, ∀ P V,
      Disjoint P V → Kact lam P * Z lam V = Z lam V * Kact lam P)
    (hK_bound : ∀ lam ∈ Set.Icc 0 lam₀, ∀ w : B2Label T K k₀, ∀ D : ℕ,
      ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter
          (fun P => w ∈ P ∧ D ≤ b2Diam P),
        opNorm (Kact lam P) * (4 : ℝ) ^ P.card ≤ C₂ * lam * Real.exp (-c₂ * (D : ℝ)))
    (hK_majorant : ∀ lam ∈ Set.Icc 0 lam₀, ∀ w : B2Label T K k₀,
      ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P),
        opNorm (Kact lam P) * (P.card : ℝ) * ((20 : ℝ) / 9) ^ P.card *
          Real.exp (c₂ * (b2Diam P : ℝ) / 2) ≤ (1 : ℝ) / 2) :
    ∀ lam ∈ Set.Icc 0 lam₀,
      (∀ U : Finset (B2Label T K k₀), (Z lam U).PosDef) ∧
      (∀ (U V : Finset (B2Label T K k₀)) (w : B2Label T K k₀),
        V ⊆ U → w ∈ U →
        let Tw := (Z lam (V.erase w))⁻¹ * (Z lam U * (Z lam (U.erase w))⁻¹) * Z lam (V.erase w)
        opNorm (Tw - 1) ≤ C₂ * lam) ∧
      (∀ (U V : Finset (B2Label T K k₀)) (w : B2Label T K k₀) (d : ℕ),
        V ⊆ U → w ∈ V → (∀ u ∈ U \ V, d ≤ l1Dist (b2LabelSite w) (b2LabelSite u)) →
        let Tw := (Z lam (V.erase w))⁻¹ * (Z lam U * (Z lam (U.erase w))⁻¹) * Z lam (V.erase w)
        let Tbase := (Z lam (V.erase w))⁻¹ * Z lam V
        opNorm (Tw - Tbase) ≤ 2 * C₂ * lam * Real.exp (-c₂ * (d : ℝ) / 2)) := by
  intro lam hlam
  set r : ℝ := C₂ * lam
  have hr0 : 0 ≤ r := mul_nonneg (le_of_lt hC₂) hlam.1
  have hr_lt : r < (1 : ℝ) / 4 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlam.2 (le_of_lt hC₂)) hSmall1
  have hr1 : r < 1 := by linarith
  have hinv_le : (1 - r)⁻¹ ≤ (4 : ℝ) / 3 := by
    have h1r : (3 : ℝ) / 4 < 1 - r := by linarith
    calc (1 - r)⁻¹ ≤ ((3 : ℝ) / 4)⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr (le_of_lt h1r)
      _ = 4 / 3 := by norm_num
  have h1r_add_le : 1 + r ≤ (5 : ℝ) / 4 := by linarith
  have hβ_le : (1 - r)⁻¹ * (1 + r) ≤ (5 : ℝ) / 3 := by
    calc (1 - r)⁻¹ * (1 + r) ≤ (4 / 3 : ℝ) * (5 / 4 : ℝ) :=
          mul_le_mul hinv_le h1r_add_le (by linarith) (by norm_num)
      _ = 5 / 3 := by norm_num
  -- Part (1): Strong induction on `n = U.card`
  have hPart1 : ∀ n : ℕ, ∀ U : Finset (B2Label T K k₀), U.card = n →
      (Z lam U).PosDef ∧
      (∀ (V : Finset (B2Label T K k₀)) (w : B2Label T K k₀),
        V ⊆ U → w ∈ U →
        opNorm ((Z lam (V.erase w))⁻¹ * (Z lam U * (Z lam (U.erase w))⁻¹) *
          Z lam (V.erase w) - 1) ≤ r) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro U hUcard
      by_cases hUempty : U = ∅
      · subst hUempty
        refine ⟨hZ_empty lam hlam, fun V w _ hw => absurd hw (Finset.notMem_empty w)⟩
      · have hTw_bound : ∀ (V : Finset (B2Label T K k₀)) (w : B2Label T K k₀),
            V ⊆ U → w ∈ U →
            opNorm ((Z lam (V.erase w))⁻¹ * (Z lam U * (Z lam (U.erase w))⁻¹) *
              Z lam (V.erase w) - 1) ≤ r := by
          intro V w hVU hwU
          let U' := U.erase w
          let V' := V.erase w
          have hU'_lt : U'.card < n := by
            rw [← hUcard]; exact Finset.card_erase_lt_of_mem hwU
          have hV'_subU' : V' ⊆ U' := Finset.erase_subset_erase w hVU
          have hPD_U' : ∀ A ⊆ U', (Z lam A).PosDef := fun A hA =>
            (ih A.card (lt_of_le_of_lt (Finset.card_le_card hA) hU'_lt) A rfl).1
          have hPD_V' : ∀ A ⊆ V', (Z lam A).PosDef := fun A hA =>
            hPD_U' A (Finset.Subset.trans hA hV'_subU')
          have hT_U' : ∀ A B u, B ⊆ A → A ⊆ U' → u ∈ A →
              opNorm ((Z lam (B.erase u))⁻¹ * (Z lam A * (Z lam (A.erase u))⁻¹) *
                Z lam (B.erase u) - 1) ≤ r := fun A B u hBA hAU' huA =>
            (ih A.card (lt_of_le_of_lt (Finset.card_le_card hAU') hU'_lt) A rfl).2 B u hBA huA
          have hT_V' : ∀ A ⊆ V', ∀ u ∈ A, opNorm ((Z lam (A.erase u))⁻¹ * Z lam A - 1) ≤ r := by
            intro A hAV' u huA
            have hA_subU' : A ⊆ U' := Finset.Subset.trans hAV' hV'_subU'
            have hAe_li := (posDef_mul_inv_self (hPD_U' (A.erase u)
              (Finset.Subset.trans (Finset.erase_subset _ _) hA_subU'))).2
            have heq : (Z lam (A.erase u))⁻¹ * Z lam A =
                (Z lam (A.erase u))⁻¹ * (Z lam A * (Z lam (A.erase u))⁻¹) * Z lam (A.erase u) := by
              calc (Z lam (A.erase u))⁻¹ * Z lam A
                  = (Z lam (A.erase u))⁻¹ * Z lam A * ((Z lam (A.erase u))⁻¹ * Z lam (A.erase u)) := by
                    rw [hAe_li, Matrix.mul_one]
                _ = (Z lam (A.erase u))⁻¹ * (Z lam A * (Z lam (A.erase u))⁻¹) * Z lam (A.erase u) := by
                    simp only [Matrix.mul_assoc]
            rw [heq]
            exact hT_U' A A u (Finset.Subset.refl _) hA_subU' huA
          obtain ⟨hU'_ri, hU'_li⟩ := posDef_mul_inv_self (hPD_U' U' (Finset.Subset.refl _))
          obtain ⟨hV'_ri, hV'_li⟩ := posDef_mul_inv_self (hPD_U' V' hV'_subU')
          have hexpand : (Z lam V')⁻¹ * (Z lam U * (Z lam U')⁻¹) * Z lam V' - 1 =
              ∑ P ∈ U.powerset.filter (fun P => w ∈ P),
                (Z lam V')⁻¹ * Kact lam P * Z lam (U \ P) * (Z lam U')⁻¹ * Z lam V' := by
            rw [hZ_rec lam hlam U w hwU, Matrix.add_mul, hU'_ri, Matrix.mul_add, Matrix.add_mul,
              Matrix.mul_one, hV'_li, add_sub_cancel_left]
            simp only [Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]
          rw [hexpand]
          have hterm_le : ∀ P ∈ U.powerset.filter (fun P => w ∈ P),
              opNorm ((Z lam V')⁻¹ * Kact lam P * Z lam (U \ P) * (Z lam U')⁻¹ * Z lam V') ≤
              opNorm (Kact lam P) * (4 : ℝ) ^ P.card := by
            intro P hP
            have hwP : w ∈ P := (Finset.mem_filter.mp hP).2
            let S := P.erase w
            have hS_card : S.card + 1 = P.card := Finset.card_erase_add_one hwP
            have hDisj : Disjoint P (V' \ S) := by
              rw [Finset.disjoint_left]
              intro x hxP hxVs
              have ⟨hxV', hxnotS⟩ := Finset.mem_sdiff.mp hxVs
              have hxw : x ≠ w := (Finset.mem_erase.mp hxV').1
              exact hxnotS (Finset.mem_erase.mpr ⟨hxw, hxP⟩)
            have hUsdiff : U \ P = U' \ S := by
              ext x
              simp only [U', S, Finset.mem_sdiff, Finset.mem_erase]
              constructor
              · intro ⟨hxU, hxP⟩
                exact ⟨⟨fun h => hxP (h ▸ hwP), hxU⟩, fun ⟨_, h⟩ => hxP h⟩
              · intro ⟨⟨hxw, hxU⟩, hnot⟩
                exact ⟨hxU, fun hxP => hnot ⟨hxw, hxP⟩⟩
            have hVs_pd := hPD_V' (V' \ S) Finset.sdiff_subset
            obtain ⟨hVs_ri, _⟩ := posDef_mul_inv_self hVs_pd
            have hfactor : (Z lam V')⁻¹ * Kact lam P * Z lam (U \ P) * (Z lam U')⁻¹ * Z lam V' =
                ((Z lam V')⁻¹ * Z lam (V' \ S)) * Kact lam P *
                ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V') := by
              rw [hUsdiff]
              calc (Z lam V')⁻¹ * Kact lam P * Z lam (U' \ S) * (Z lam U')⁻¹ * Z lam V'
                  = (Z lam V')⁻¹ * Kact lam P * (Z lam (V' \ S) * (Z lam (V' \ S))⁻¹) *
                    Z lam (U' \ S) * (Z lam U')⁻¹ * Z lam V' := by
                    rw [hVs_ri, Matrix.mul_one]
                _ = (Z lam V')⁻¹ * (Kact lam P * Z lam (V' \ S)) * (Z lam (V' \ S))⁻¹ *
                    Z lam (U' \ S) * (Z lam U')⁻¹ * Z lam V' := by simp only [Matrix.mul_assoc]
                _ = (Z lam V')⁻¹ * (Z lam (V' \ S) * Kact lam P) * (Z lam (V' \ S))⁻¹ *
                    Z lam (U' \ S) * (Z lam U')⁻¹ * Z lam V' := by rw [hK_comm lam hlam P (V' \ S) hDisj]
                _ = ((Z lam V')⁻¹ * Z lam (V' \ S)) * Kact lam P *
                    ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V') := by
                    simp only [Matrix.mul_assoc]
            rw [hfactor]
            have hb1 : opNorm ((Z lam V')⁻¹ * Z lam (V' \ S)) ≤ (4 / 3 : ℝ) ^ S.card :=
              le_trans (opNorm_inv_mul_sdiff_le (Z lam) V' S hr0 hr1 hPD_V' hT_V')
                (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hinv_le _)
            have hb2 : opNorm ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V') ≤
                (5 / 3 : ℝ) ^ S.card :=
              le_trans (opNorm_conj_sdiff_le (Z lam) U' V' S hr0 hr1 hV'_subU' hPD_U' hT_U')
                (pow_le_pow_left₀ (by positivity) hβ_le _)
            have hpow_le : (4 / 3 : ℝ) ^ S.card * (5 / 3 : ℝ) ^ S.card ≤ (4 : ℝ) ^ P.card := by
              rw [← mul_pow]
              have h1 : ((4 / 3 : ℝ) * (5 / 3 : ℝ)) ^ S.card ≤ (4 : ℝ) ^ S.card :=
                pow_le_pow_left₀ (by norm_num) (by norm_num) _
              have h2 : (4 : ℝ) ^ S.card ≤ (4 : ℝ) ^ P.card :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              exact le_trans h1 h2
            calc opNorm (((Z lam V')⁻¹ * Z lam (V' \ S)) * Kact lam P *
                    ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V'))
                ≤ opNorm (((Z lam V')⁻¹ * Z lam (V' \ S)) * Kact lam P) *
                  opNorm ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V') :=
                  opNorm_mul_le _ _
              _ ≤ (opNorm ((Z lam V')⁻¹ * Z lam (V' \ S)) * opNorm (Kact lam P)) *
                  opNorm ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V') :=
                  mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
              _ ≤ ((4 / 3 : ℝ) ^ S.card * opNorm (Kact lam P)) * (5 / 3 : ℝ) ^ S.card :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hb1 (opNorm_nonneg _)) hb2
                    (opNorm_nonneg _) (mul_nonneg (by positivity) (opNorm_nonneg _))
              _ = opNorm (Kact lam P) * ((4 / 3 : ℝ) ^ S.card * (5 / 3 : ℝ) ^ S.card) := by ring
              _ ≤ opNorm (Kact lam P) * (4 : ℝ) ^ P.card :=
                  mul_le_mul_of_nonneg_left hpow_le (opNorm_nonneg _)
          have hsub_fin : U.powerset.filter (fun P => w ∈ P) ⊆
              (Finset.univ : Finset (B2Label T K k₀)).powerset.filter
                (fun P => w ∈ P ∧ 0 ≤ b2Diam P) := by
            intro P hP
            simp only [Finset.mem_filter, Finset.mem_powerset] at hP ⊢
            exact ⟨Finset.subset_univ P, hP.2, Nat.zero_le _⟩
          calc opNorm (∑ P ∈ U.powerset.filter (fun P => w ∈ P),
                  (Z lam V')⁻¹ * Kact lam P * Z lam (U \ P) * (Z lam U')⁻¹ * Z lam V')
              ≤ ∑ P ∈ U.powerset.filter (fun P => w ∈ P),
                  opNorm ((Z lam V')⁻¹ * Kact lam P * Z lam (U \ P) * (Z lam U')⁻¹ * Z lam V') :=
                norm_sum_le _ _
            _ ≤ ∑ P ∈ U.powerset.filter (fun P => w ∈ P),
                  opNorm (Kact lam P) * (4 : ℝ) ^ P.card :=
                Finset.sum_le_sum hterm_le
            _ ≤ ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter
                  (fun P => w ∈ P ∧ 0 ≤ b2Diam P),
                  opNorm (Kact lam P) * (4 : ℝ) ^ P.card :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_fin
                  (fun P _ _ => mul_nonneg (opNorm_nonneg _) (by positivity))
            _ ≤ C₂ * lam * Real.exp (-c₂ * ((0 : ℕ) : ℝ)) := hK_bound lam hlam w 0
            _ = r := by simp [r]
        have hU_pd : (Z lam U).PosDef := by
          obtain ⟨w, hwU⟩ := Finset.ne_empty_iff_nonempty.mp hUempty
          have hU'_lt : (U.erase w).card < n := by
            rw [← hUcard]; exact Finset.card_erase_lt_of_mem hwU
          have hU'_pd : (Z lam (U.erase w)).PosDef := (ih (U.erase w).card hU'_lt (U.erase w) rfl).1
          have hU'_li := (posDef_mul_inv_self hU'_pd).2
          have hTwU := hTw_bound U w (Finset.Subset.refl U) hwU
          have heq : (Z lam (U.erase w))⁻¹ * (Z lam U * (Z lam (U.erase w))⁻¹) * Z lam (U.erase w) =
              (Z lam (U.erase w))⁻¹ * Z lam U := by
            calc (Z lam (U.erase w))⁻¹ * (Z lam U * (Z lam (U.erase w))⁻¹) * Z lam (U.erase w)
                = (Z lam (U.erase w))⁻¹ * Z lam U * ((Z lam (U.erase w))⁻¹ * Z lam (U.erase w)) := by
                  simp only [Matrix.mul_assoc]
              _ = (Z lam (U.erase w))⁻¹ * Z lam U := by rw [hU'_li, Matrix.mul_one]
          rw [heq] at hTwU
          exact posDef_of_hermitian_and_inv_mul_close hU'_pd (hZ_herm lam hlam U)
            (lt_of_le_of_lt hTwU hr1)
        exact ⟨hU_pd, hTw_bound⟩
  have hPD_all : ∀ U : Finset (B2Label T K k₀), (Z lam U).PosDef :=
    fun U => (hPart1 U.card U rfl).1
  have hT_all : ∀ (U V : Finset (B2Label T K k₀)) (w : B2Label T K k₀),
      V ⊆ U → w ∈ U →
      opNorm ((Z lam (V.erase w))⁻¹ * (Z lam U * (Z lam (U.erase w))⁻¹) *
        Z lam (V.erase w) - 1) ≤ r :=
    fun U V w hVU hwU => (hPart1 U.card U rfl).2 V w hVU hwU
  refine ⟨hPD_all, hT_all, ?_⟩
  -- Part (3): Exponential decay via finite maximizer of weighted difference
  let TwFn : Finset (B2Label T K k₀) → Finset (B2Label T K k₀) → B2Label T K k₀ → ClOp K k₀ :=
    fun U V w => (Z lam (V.erase w))⁻¹ * (Z lam U * (Z lam (U.erase w))⁻¹) * Z lam (V.erase w)
  let TbaseFn : Finset (B2Label T K k₀) → B2Label T K k₀ → ClOp K k₀ :=
    fun V w => (Z lam (V.erase w))⁻¹ * Z lam V
  let f : Finset (B2Label T K k₀) × Finset (B2Label T K k₀) × B2Label T K k₀ → ℝ :=
    fun p => opNorm (TwFn p.1 p.2.1 p.2.2 - TbaseFn p.2.1 p.2.2) *
      Real.exp (c₂ * (b2DistToSet p.2.2 (p.1 \ p.2.1) : ℝ) / 2)
  let Triples := (Finset.univ :
    Finset (Finset (B2Label T K k₀) × Finset (B2Label T K k₀) × B2Label T K k₀)).filter
    fun p => p.2.1 ⊆ p.1 ∧ p.2.2 ∈ p.2.1 ∧ (p.1 \ p.2.1).Nonempty
  have hM_bound : ∀ p ∈ Triples, f p ≤ 2 * r := by
    by_cases hne : Triples.Nonempty
    · obtain ⟨pmax, hpmax, hmax⟩ := Finset.exists_max_image Triples f hne
      set M : ℝ := f pmax
      have hM0 : 0 ≤ M := mul_nonneg (opNorm_nonneg _) (le_of_lt (Real.exp_pos _))
      have hleM : ∀ (U V : Finset (B2Label T K k₀)) (w : B2Label T K k₀),
          V ⊆ U → w ∈ V → (U \ V).Nonempty →
          opNorm (TwFn U V w - TbaseFn V w) ≤
            M * Real.exp (-c₂ * (b2DistToSet w (U \ V) : ℝ) / 2) := by
        intro U V w hVU hwV hUVne
        have hp : (U, V, w) ∈ Triples := by
          simp only [Triples, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hVU, hwV, hUVne⟩
        have hfp : f (U, V, w) ≤ M := hmax (U, V, w) hp
        have hexp_pos : 0 < Real.exp (c₂ * (b2DistToSet w (U \ V) : ℝ) / 2) := Real.exp_pos _
        have hmul : opNorm (TwFn U V w - TbaseFn V w) *
            Real.exp (c₂ * (b2DistToSet w (U \ V) : ℝ) / 2) ≤ M := hfp
        have heq_exp : Real.exp (-c₂ * (b2DistToSet w (U \ V) : ℝ) / 2) =
            (Real.exp (c₂ * (b2DistToSet w (U \ V) : ℝ) / 2))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [heq_exp]
        exact (le_mul_inv_iff₀ hexp_pos).mpr hmul
      -- Evaluate renewal inequality at pmax = (U*, V*, w*)
      rcases pmax with ⟨U, V, w⟩
      have hpmax' : V ⊆ U ∧ w ∈ V ∧ (U \ V).Nonempty := by
        simpa only [Triples, Finset.mem_filter, Finset.mem_univ, true_and] using hpmax
      obtain ⟨hVU, hwV, hUVne⟩ := hpmax'
      have hwU : w ∈ U := hVU hwV
      let U' := U.erase w
      let V' := V.erase w
      let d := b2DistToSet w (U \ V)
      have hV'_subU' : V' ⊆ U' := Finset.erase_subset_erase w hVU
      have hU'V'_sdiff : U' \ V' = U \ V := by
        ext x; simp only [U', V', Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · intro ⟨⟨hxw, hxU⟩, hnot⟩
          exact ⟨hxU, fun hxV => hnot ⟨hxw, hxV⟩⟩
        · intro ⟨hxU, hxV⟩
          exact ⟨⟨fun h => hxV (h ▸ hwV), hxU⟩, fun ⟨_, h⟩ => hxV h⟩
      obtain ⟨hU'_ri, hU'_li⟩ := posDef_mul_inv_self (hPD_all U')
      obtain ⟨hV'_ri, hV'_li⟩ := posDef_mul_inv_self (hPD_all V')
      have hTw_exp : TwFn U V w - 1 =
          ∑ P ∈ U.powerset.filter (fun P => w ∈ P),
            (Z lam V')⁻¹ * Kact lam P * Z lam (U \ P) * (Z lam U')⁻¹ * Z lam V' := by
        simp only [TwFn, U', V']
        rw [hZ_rec lam hlam U w hwU, Matrix.add_mul, hU'_ri, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_one, hV'_li, add_sub_cancel_left]
        simp only [Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]
      have hTb_exp : TbaseFn V w - 1 =
          ∑ P ∈ V.powerset.filter (fun P => w ∈ P),
            (Z lam V')⁻¹ * Kact lam P * Z lam (V \ P) := by
        simp only [TbaseFn, V']
        rw [hZ_rec lam hlam V w hwV, Matrix.mul_add, hV'_li, add_sub_cancel_left]
        simp only [Finset.mul_sum, Matrix.mul_assoc]
      have hsplit_sum : TwFn U V w - TbaseFn V w =
          (∑ P ∈ (U.powerset.filter (fun P => w ∈ P)).filter (fun P => ¬ P ⊆ V),
            (Z lam V')⁻¹ * Kact lam P * Z lam (U \ P) * (Z lam U')⁻¹ * Z lam V') +
          (∑ P ∈ V.powerset.filter (fun P => w ∈ P),
            (Z lam V')⁻¹ * Kact lam P * (Z lam (U \ P) * (Z lam U')⁻¹ * Z lam V' - Z lam (V \ P))) := by
        have hsub : TwFn U V w - TbaseFn V w = (TwFn U V w - 1) - (TbaseFn V w - 1) := by abel
        rw [hsub, hTw_exp, hTb_exp]
        have hpart := (Finset.sum_filter_add_sum_filter_not (U.powerset.filter (fun P => w ∈ P))
          (fun P => P ⊆ V)
          (fun P => (Z lam V')⁻¹ * Kact lam P * Z lam (U \ P) * (Z lam U')⁻¹ * Z lam V')).symm
        have hfilt_eq : (U.powerset.filter (fun P => w ∈ P)).filter (fun P => P ⊆ V) =
            V.powerset.filter (fun P => w ∈ P) := by
          ext P; simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨fun ⟨⟨_, hwP⟩, hPV⟩ => ⟨hPV, hwP⟩,
            fun ⟨hPV, hwP⟩ => ⟨⟨Finset.Subset.trans hPV hVU, hwP⟩, hPV⟩⟩
        rw [hpart, hfilt_eq, add_comm, add_sub_assoc, ← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl; intro P _
        simp only [Matrix.mul_sub, Matrix.mul_assoc]
      -- Bound first sum (polymers P intersecting U \ V)
      have hSum1 : opNorm (∑ P ∈ (U.powerset.filter (fun P => w ∈ P)).filter (fun P => ¬ P ⊆ V),
            (Z lam V')⁻¹ * Kact lam P * Z lam (U \ P) * (Z lam U')⁻¹ * Z lam V') ≤
          r * Real.exp (-c₂ * (d : ℝ) / 2) := by
        have hPD_V' : ∀ A ⊆ V', (Z lam A).PosDef := fun A _ => hPD_all A
        have hT_V' : ∀ A ⊆ V', ∀ u ∈ A, opNorm ((Z lam (A.erase u))⁻¹ * Z lam A - 1) ≤ r := by
          intro A _ u huA
          have hAe_li := (posDef_mul_inv_self (hPD_all (A.erase u))).2
          have heq : (Z lam (A.erase u))⁻¹ * Z lam A =
              (Z lam (A.erase u))⁻¹ * (Z lam A * (Z lam (A.erase u))⁻¹) * Z lam (A.erase u) := by
            calc (Z lam (A.erase u))⁻¹ * Z lam A
                = (Z lam (A.erase u))⁻¹ * Z lam A * ((Z lam (A.erase u))⁻¹ * Z lam (A.erase u)) := by
                  rw [hAe_li, Matrix.mul_one]
              _ = (Z lam (A.erase u))⁻¹ * (Z lam A * (Z lam (A.erase u))⁻¹) * Z lam (A.erase u) := by
                  simp only [Matrix.mul_assoc]
          rw [heq]
          exact hT_all A A u (Finset.Subset.refl _) huA
        have hterm1 : ∀ P ∈ (U.powerset.filter (fun P => w ∈ P)).filter (fun P => ¬ P ⊆ V),
            opNorm ((Z lam V')⁻¹ * Kact lam P * Z lam (U \ P) * (Z lam U')⁻¹ * Z lam V') ≤
            opNorm (Kact lam P) * (4 : ℝ) ^ P.card := by
          intro P hP
          have hwP : w ∈ P := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2
          let S := P.erase w
          have hS_card : S.card + 1 = P.card := Finset.card_erase_add_one hwP
          have hDisj : Disjoint P (V' \ S) := by
            rw [Finset.disjoint_left]
            intro x hxP hxVs
            have ⟨hxV', hxnotS⟩ := Finset.mem_sdiff.mp hxVs
            exact hxnotS (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxV').1, hxP⟩)
          have hUsdiff : U \ P = U' \ S := by
            ext x; simp only [U', S, Finset.mem_sdiff, Finset.mem_erase]
            constructor
            · intro ⟨hxU, hxP⟩; exact ⟨⟨fun h => hxP (h ▸ hwP), hxU⟩, fun ⟨_, h⟩ => hxP h⟩
            · intro ⟨⟨hxw, hxU⟩, hnot⟩; exact ⟨hxU, fun hxP => hnot ⟨hxw, hxP⟩⟩
          obtain ⟨hVs_ri, _⟩ := posDef_mul_inv_self (hPD_all (V' \ S))
          have hfactor : (Z lam V')⁻¹ * Kact lam P * Z lam (U \ P) * (Z lam U')⁻¹ * Z lam V' =
              ((Z lam V')⁻¹ * Z lam (V' \ S)) * Kact lam P *
              ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V') := by
            rw [hUsdiff]
            calc (Z lam V')⁻¹ * Kact lam P * Z lam (U' \ S) * (Z lam U')⁻¹ * Z lam V'
                = (Z lam V')⁻¹ * Kact lam P * (Z lam (V' \ S) * (Z lam (V' \ S))⁻¹) *
                  Z lam (U' \ S) * (Z lam U')⁻¹ * Z lam V' := by
                  rw [hVs_ri, Matrix.mul_one]
              _ = (Z lam V')⁻¹ * (Kact lam P * Z lam (V' \ S)) * (Z lam (V' \ S))⁻¹ *
                  Z lam (U' \ S) * (Z lam U')⁻¹ * Z lam V' := by simp only [Matrix.mul_assoc]
              _ = (Z lam V')⁻¹ * (Z lam (V' \ S) * Kact lam P) * (Z lam (V' \ S))⁻¹ *
                  Z lam (U' \ S) * (Z lam U')⁻¹ * Z lam V' := by rw [hK_comm lam hlam P (V' \ S) hDisj]
              _ = ((Z lam V')⁻¹ * Z lam (V' \ S)) * Kact lam P *
                  ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V') := by
                  simp only [Matrix.mul_assoc]
          rw [hfactor]
          have hb1 : opNorm ((Z lam V')⁻¹ * Z lam (V' \ S)) ≤ (4 / 3 : ℝ) ^ S.card :=
            le_trans (opNorm_inv_mul_sdiff_le (Z lam) V' S hr0 hr1 hPD_V' hT_V')
              (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hinv_le _)
          have hb2 : opNorm ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V') ≤
              (5 / 3 : ℝ) ^ S.card :=
            le_trans (opNorm_conj_sdiff_le (Z lam) U' V' S hr0 hr1 hV'_subU'
              (fun A _ => hPD_all A) (fun A B u hBA _ huA => hT_all A B u hBA huA))
              (pow_le_pow_left₀ (by positivity) hβ_le _)
          have hpow_le : (4 / 3 : ℝ) ^ S.card * (5 / 3 : ℝ) ^ S.card ≤ (4 : ℝ) ^ P.card := by
            rw [← mul_pow]
            exact le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
              (pow_le_pow_right₀ (by norm_num) (by omega))
          calc opNorm (((Z lam V')⁻¹ * Z lam (V' \ S)) * Kact lam P *
                  ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V'))
              ≤ opNorm (((Z lam V')⁻¹ * Z lam (V' \ S)) * Kact lam P) *
                opNorm ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V') :=
                opNorm_mul_le _ _
            _ ≤ (opNorm ((Z lam V')⁻¹ * Z lam (V' \ S)) * opNorm (Kact lam P)) *
                opNorm ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V') :=
                mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
            _ ≤ ((4 / 3 : ℝ) ^ S.card * opNorm (Kact lam P)) * (5 / 3 : ℝ) ^ S.card :=
                mul_le_mul (mul_le_mul_of_nonneg_right hb1 (opNorm_nonneg _)) hb2
                  (opNorm_nonneg _) (mul_nonneg (by positivity) (opNorm_nonneg _))
            _ = opNorm (Kact lam P) * ((4 / 3 : ℝ) ^ S.card * (5 / 3 : ℝ) ^ S.card) := by ring
            _ ≤ opNorm (Kact lam P) * (4 : ℝ) ^ P.card :=
                mul_le_mul_of_nonneg_left hpow_le (opNorm_nonneg _)
        have hsub1 : (U.powerset.filter (fun P => w ∈ P)).filter (fun P => ¬ P ⊆ V) ⊆
            (Finset.univ : Finset (B2Label T K k₀)).powerset.filter
              (fun P => w ∈ P ∧ d ≤ b2Diam P) := by
          intro P hP
          simp only [Finset.mem_filter, Finset.mem_powerset] at hP ⊢
          obtain ⟨⟨hPU, hwP⟩, hnotPV⟩ := hP
          refine ⟨Finset.subset_univ P, hwP, ?_⟩
          rw [Finset.not_subset] at hnotPV
          obtain ⟨u, huP, huV⟩ := hnotPV
          have huUV : u ∈ U \ V := Finset.mem_sdiff.mpr ⟨hPU huP, huV⟩
          have hd_le : d ≤ l1Dist (b2LabelSite w) (b2LabelSite u) := by
            simp only [d, b2DistToSet, hUVne, ↓reduceDIte]
            exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ huUV)
          exact le_trans hd_le (l1Dist_le_b2Diam hwP huP)
        have hexp_le : Real.exp (-c₂ * (d : ℝ)) ≤ Real.exp (-c₂ * (d : ℝ) / 2) := by
          apply Real.exp_le_exp.mpr
          have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          nlinarith
        calc opNorm (∑ P ∈ (U.powerset.filter (fun P => w ∈ P)).filter (fun P => ¬ P ⊆ V),
                (Z lam V')⁻¹ * Kact lam P * Z lam (U \ P) * (Z lam U')⁻¹ * Z lam V')
            ≤ ∑ P ∈ (U.powerset.filter (fun P => w ∈ P)).filter (fun P => ¬ P ⊆ V),
                opNorm ((Z lam V')⁻¹ * Kact lam P * Z lam (U \ P) * (Z lam U')⁻¹ * Z lam V') :=
              norm_sum_le _ _
          _ ≤ ∑ P ∈ (U.powerset.filter (fun P => w ∈ P)).filter (fun P => ¬ P ⊆ V),
                opNorm (Kact lam P) * (4 : ℝ) ^ P.card :=
              Finset.sum_le_sum hterm1
          _ ≤ ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter
                (fun P => w ∈ P ∧ d ≤ b2Diam P),
                opNorm (Kact lam P) * (4 : ℝ) ^ P.card :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub1
                (fun P _ _ => mul_nonneg (opNorm_nonneg _) (by positivity))
          _ ≤ r * Real.exp (-c₂ * (d : ℝ)) := hK_bound lam hlam w d
          _ ≤ r * Real.exp (-c₂ * (d : ℝ) / 2) := mul_le_mul_of_nonneg_left hexp_le hr0
      -- Bound second sum (polymers P ⊆ V with w ∈ P)
      have hSum2 : opNorm (∑ P ∈ V.powerset.filter (fun P => w ∈ P),
            (Z lam V')⁻¹ * Kact lam P * (Z lam (U \ P) * (Z lam U')⁻¹ * Z lam V' - Z lam (V \ P))) ≤
          ((1 : ℝ) / 2) * (M * Real.exp (-c₂ * (d : ℝ) / 2)) := by
        have hPD_V' : ∀ A ⊆ V', (Z lam A).PosDef := fun A _ => hPD_all A
        have hT_V' : ∀ A ⊆ V', ∀ u ∈ A, opNorm ((Z lam (A.erase u))⁻¹ * Z lam A - 1) ≤ r := by
          intro A _ u huA
          have hAe_li := (posDef_mul_inv_self (hPD_all (A.erase u))).2
          have heq : (Z lam (A.erase u))⁻¹ * Z lam A =
              (Z lam (A.erase u))⁻¹ * (Z lam A * (Z lam (A.erase u))⁻¹) * Z lam (A.erase u) := by
            calc (Z lam (A.erase u))⁻¹ * Z lam A
                = (Z lam (A.erase u))⁻¹ * Z lam A * ((Z lam (A.erase u))⁻¹ * Z lam (A.erase u)) := by
                  rw [hAe_li, Matrix.mul_one]
              _ = (Z lam (A.erase u))⁻¹ * (Z lam A * (Z lam (A.erase u))⁻¹) * Z lam (A.erase u) := by
                  simp only [Matrix.mul_assoc]
          rw [heq]
          exact hT_all A A u (Finset.Subset.refl _) huA
        have hterm2 : ∀ P ∈ V.powerset.filter (fun P => w ∈ P),
            opNorm ((Z lam V')⁻¹ * Kact lam P *
              (Z lam (U \ P) * (Z lam U')⁻¹ * Z lam V' - Z lam (V \ P))) ≤
            (opNorm (Kact lam P) * (P.card : ℝ) * ((20 : ℝ) / 9) ^ P.card *
              Real.exp (c₂ * (b2Diam P : ℝ) / 2)) * (M * Real.exp (-c₂ * (d : ℝ) / 2)) := by
          intro P hP
          have hPV : P ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
          have hwP : w ∈ P := (Finset.mem_filter.mp hP).2
          let S := P.erase w
          have hSV' : S ⊆ V' := Finset.erase_subset_erase w hPV
          have hS_card : S.card + 1 = P.card := Finset.card_erase_add_one hwP
          have hDisj : Disjoint P (V' \ S) := by
            rw [Finset.disjoint_left]
            intro x hxP hxVs
            have ⟨hxV', hxnotS⟩ := Finset.mem_sdiff.mp hxVs
            exact hxnotS (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxV').1, hxP⟩)
          have hUsdiff : U \ P = U' \ S := by
            ext x; simp only [U', S, Finset.mem_sdiff, Finset.mem_erase]
            constructor
            · intro ⟨hxU, hxP⟩; exact ⟨⟨fun h => hxP (h ▸ hwP), hxU⟩, fun ⟨_, h⟩ => hxP h⟩
            · intro ⟨⟨hxw, hxU⟩, hnot⟩; exact ⟨hxU, fun hxP => hnot ⟨hxw, hxP⟩⟩
          have hVsdiff : V \ P = V' \ S := by
            ext x; simp only [V', S, Finset.mem_sdiff, Finset.mem_erase]
            constructor
            · intro ⟨hxV, hxP⟩; exact ⟨⟨fun h => hxP (h ▸ hwP), hxV⟩, fun ⟨_, h⟩ => hxP h⟩
            · intro ⟨⟨hxw, hxV⟩, hnot⟩; exact ⟨hxV, fun hxP => hnot ⟨hxw, hxP⟩⟩
          obtain ⟨hVs_ri, hVs_li⟩ := posDef_mul_inv_self (hPD_all (V' \ S))
          have hfactor : (Z lam V')⁻¹ * Kact lam P *
              (Z lam (U \ P) * (Z lam U')⁻¹ * Z lam V' - Z lam (V \ P)) =
              ((Z lam V')⁻¹ * Z lam (V' \ S)) * Kact lam P *
              ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V' - 1) := by
            rw [hUsdiff, hVsdiff]
            calc (Z lam V')⁻¹ * Kact lam P *
                  (Z lam (U' \ S) * (Z lam U')⁻¹ * Z lam V' - Z lam (V' \ S))
                = (Z lam V')⁻¹ * Kact lam P *
                  (Z lam (V' \ S) * ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V' - 1)) := by
                  congr 1
                  rw [Matrix.mul_sub, Matrix.mul_one]
                  congr 1
                  calc Z lam (U' \ S) * (Z lam U')⁻¹ * Z lam V'
                      = (Z lam (V' \ S) * (Z lam (V' \ S))⁻¹) *
                        (Z lam (U' \ S) * (Z lam U')⁻¹ * Z lam V') := by rw [hVs_ri, Matrix.one_mul]
                    _ = Z lam (V' \ S) * ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V') := by
                        simp only [Matrix.mul_assoc]
              _ = (Z lam V')⁻¹ * (Kact lam P * Z lam (V' \ S)) *
                  ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V' - 1) := by
                  simp only [Matrix.mul_assoc]
              _ = ((Z lam V')⁻¹ * Z lam (V' \ S)) * Kact lam P *
                  ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V' - 1) := by
                  rw [hK_comm lam hlam P (V' \ S) hDisj]; simp only [Matrix.mul_assoc]
          rw [hfactor]
          let η : ℝ := M * Real.exp (-c₂ * (d : ℝ) / 2) * Real.exp (c₂ * (b2Diam P : ℝ) / 2)
          have hη0 : 0 ≤ η := by positivity
          have hDiff_S : ∀ A B u, B ⊆ A → u ∈ B → A \ B = U' \ V' → u ∈ S →
              opNorm ((Z lam (B.erase u))⁻¹ * (Z lam A * (Z lam (A.erase u))⁻¹) *
                Z lam (B.erase u) - (Z lam (B.erase u))⁻¹ * Z lam B) ≤ η := by
            intro A B u hBA huB hAB_eq huS
            have hAB_eq' : A \ B = U \ V := hAB_eq.trans hU'V'_sdiff
            have hAB_ne : (A \ B).Nonempty := hAB_eq'.symm ▸ hUVne
            have hle := hleM A B u hBA huB hAB_ne
            have hdist : d ≤ b2Diam P + b2DistToSet u (A \ B) := by
              have hmem_min : b2DistToSet u (A \ B) ∈
                  (A \ B).image (fun x => l1Dist (b2LabelSite u) (b2LabelSite x)) := by
                simp only [b2DistToSet, hAB_ne, ↓reduceDIte]
                exact Finset.min'_mem _ _
              obtain ⟨x, hxAB, hx_eq⟩ := Finset.mem_image.mp hmem_min
              have hxUV : x ∈ U \ V := hAB_eq' ▸ hxAB
              have hd_le_wx : d ≤ l1Dist (b2LabelSite w) (b2LabelSite x) := by
                simp only [d, b2DistToSet, hUVne, ↓reduceDIte]
                exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hxUV)
              have hwu : l1Dist (b2LabelSite w) (b2LabelSite u) ≤ b2Diam P :=
                l1Dist_le_b2Diam hwP (Finset.mem_of_mem_erase huS)
              have htri := l1Dist_triangle (b2LabelSite w) (b2LabelSite u) (b2LabelSite x)
              omega
            have hexp_le : Real.exp (-c₂ * (b2DistToSet u (A \ B) : ℝ) / 2) ≤
                Real.exp (-c₂ * (d : ℝ) / 2) * Real.exp (c₂ * (b2Diam P : ℝ) / 2) := by
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have hdist_r : (d : ℝ) ≤ (b2Diam P : ℝ) + (b2DistToSet u (A \ B) : ℝ) := by
                exact_mod_cast hdist
              nlinarith
            exact le_trans hle (by
              calc M * Real.exp (-c₂ * (b2DistToSet u (A \ B) : ℝ) / 2)
                  ≤ M * (Real.exp (-c₂ * (d : ℝ) / 2) * Real.exp (c₂ * (b2Diam P : ℝ) / 2)) :=
                    mul_le_mul_of_nonneg_left hexp_le hM0
                _ = η := by ring)
          have hb1 : opNorm ((Z lam V')⁻¹ * Z lam (V' \ S)) ≤ (4 / 3 : ℝ) ^ S.card :=
            le_trans (opNorm_inv_mul_sdiff_le (Z lam) V' S hr0 hr1 hPD_V' hT_V')
              (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hinv_le _)
          have hb2 : opNorm ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V' - 1) ≤
              (S.card : ℝ) * (5 / 3 : ℝ) ^ S.card * (4 / 3 : ℝ) * η := by
            have hraw := opNorm_conj_sdiff_sub_one_le (Z lam) U' V' S hr0 hr1 hη0 hV'_subU' hSV'
              hPD_all hT_all hDiff_S
            have hpow : ((1 - r)⁻¹ * (1 + r)) ^ S.card ≤ (5 / 3 : ℝ) ^ S.card :=
              pow_le_pow_left₀ (by positivity) hβ_le _
            calc opNorm ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V' - 1)
                ≤ (S.card : ℝ) * ((1 - r)⁻¹ * (1 + r)) ^ S.card * (1 - r)⁻¹ * η := hraw
              _ ≤ (S.card : ℝ) * (5 / 3 : ℝ) ^ S.card * (4 / 3 : ℝ) * η := by
                  gcongr
          have hconst : (4 / 3 : ℝ) ^ S.card * ((S.card : ℝ) * (5 / 3 : ℝ) ^ S.card * (4 / 3 : ℝ)) ≤
              (P.card : ℝ) * ((20 : ℝ) / 9) ^ P.card := by
            have hScard_le : (S.card : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast (by omega : S.card ≤ P.card)
            calc (4 / 3 : ℝ) ^ S.card * ((S.card : ℝ) * (5 / 3 : ℝ) ^ S.card * (4 / 3 : ℝ))
                = (S.card : ℝ) * (((4 / 3 : ℝ) * (5 / 3 : ℝ)) ^ S.card * (4 / 3 : ℝ)) := by
                  rw [mul_pow]; ring
              _ = (S.card : ℝ) * (((20 : ℝ) / 9) ^ S.card * (4 / 3 : ℝ)) := by norm_num
              _ ≤ (P.card : ℝ) * (((20 : ℝ) / 9) ^ S.card * ((20 : ℝ) / 9)) :=
                  mul_le_mul hScard_le
                    (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
                    (by positivity) (by positivity)
              _ = (P.card : ℝ) * ((20 : ℝ) / 9) ^ P.card := by
                  rw [← pow_succ, hS_card]
          calc opNorm (((Z lam V')⁻¹ * Z lam (V' \ S)) * Kact lam P *
                  ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V' - 1))
              ≤ opNorm (((Z lam V')⁻¹ * Z lam (V' \ S)) * Kact lam P) *
                opNorm ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V' - 1) :=
                opNorm_mul_le _ _
            _ ≤ (opNorm ((Z lam V')⁻¹ * Z lam (V' \ S)) * opNorm (Kact lam P)) *
                opNorm ((Z lam (V' \ S))⁻¹ * (Z lam (U' \ S) * (Z lam U')⁻¹) * Z lam V' - 1) :=
                mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
            _ ≤ ((4 / 3 : ℝ) ^ S.card * opNorm (Kact lam P)) *
                ((S.card : ℝ) * (5 / 3 : ℝ) ^ S.card * (4 / 3 : ℝ) * η) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hb1 (opNorm_nonneg _)) hb2
                  (opNorm_nonneg _) (mul_nonneg (by positivity) (opNorm_nonneg _))
            _ = opNorm (Kact lam P) *
                ((4 / 3 : ℝ) ^ S.card * ((S.card : ℝ) * (5 / 3 : ℝ) ^ S.card * (4 / 3 : ℝ))) * η := by
                ring
            _ ≤ opNorm (Kact lam P) * ((P.card : ℝ) * ((20 : ℝ) / 9) ^ P.card) * η :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hconst (opNorm_nonneg _)) hη0
            _ = (opNorm (Kact lam P) * (P.card : ℝ) * ((20 : ℝ) / 9) ^ P.card *
                  Real.exp (c₂ * (b2Diam P : ℝ) / 2)) * (M * Real.exp (-c₂ * (d : ℝ) / 2)) := by
                simp only [η]; ring
        have hsub2 : V.powerset.filter (fun P => w ∈ P) ⊆
            (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P) := by
          intro P hP
          simp only [Finset.mem_filter, Finset.mem_powerset] at hP ⊢
          exact ⟨Finset.subset_univ P, hP.2⟩
        calc opNorm (∑ P ∈ V.powerset.filter (fun P => w ∈ P),
                (Z lam V')⁻¹ * Kact lam P *
                (Z lam (U \ P) * (Z lam U')⁻¹ * Z lam V' - Z lam (V \ P)))
            ≤ ∑ P ∈ V.powerset.filter (fun P => w ∈ P),
                opNorm ((Z lam V')⁻¹ * Kact lam P *
                  (Z lam (U \ P) * (Z lam U')⁻¹ * Z lam V' - Z lam (V \ P))) :=
              norm_sum_le _ _
          _ ≤ ∑ P ∈ V.powerset.filter (fun P => w ∈ P),
                (opNorm (Kact lam P) * (P.card : ℝ) * ((20 : ℝ) / 9) ^ P.card *
                  Real.exp (c₂ * (b2Diam P : ℝ) / 2)) * (M * Real.exp (-c₂ * (d : ℝ) / 2)) :=
              Finset.sum_le_sum hterm2
          _ = (∑ P ∈ V.powerset.filter (fun P => w ∈ P),
                opNorm (Kact lam P) * (P.card : ℝ) * ((20 : ℝ) / 9) ^ P.card *
                  Real.exp (c₂ * (b2Diam P : ℝ) / 2)) * (M * Real.exp (-c₂ * (d : ℝ) / 2)) := by
              rw [← Finset.sum_mul]
          _ ≤ (∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P),
                opNorm (Kact lam P) * (P.card : ℝ) * ((20 : ℝ) / 9) ^ P.card *
                  Real.exp (c₂ * (b2Diam P : ℝ) / 2)) * (M * Real.exp (-c₂ * (d : ℝ) / 2)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun P _ _ =>
                mul_nonneg (mul_nonneg (mul_nonneg (opNorm_nonneg _) (Nat.cast_nonneg _))
                  (by positivity)) (by positivity))
          _ ≤ ((1 : ℝ) / 2) * (M * Real.exp (-c₂ * (d : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right (hK_majorant lam hlam w) (by positivity)
      have htot : opNorm (TwFn U V w - TbaseFn V w) ≤
          (r + (1 : ℝ) / 2 * M) * Real.exp (-c₂ * (d : ℝ) / 2) := by
        rw [hsplit_sum]
        calc opNorm _ ≤ _ + _ := norm_add_le _ _
          _ ≤ r * Real.exp (-c₂ * (d : ℝ) / 2) +
              ((1 : ℝ) / 2) * (M * Real.exp (-c₂ * (d : ℝ) / 2)) := add_le_add hSum1 hSum2
          _ = (r + (1 : ℝ) / 2 * M) * Real.exp (-c₂ * (d : ℝ) / 2) := by ring
      have hM_le : M ≤ r + (1 : ℝ) / 2 * M := by
        have hmul := mul_le_mul_of_nonneg_right htot
          (le_of_lt (Real.exp_pos (c₂ * (d : ℝ) / 2)))
        have hexp1 : Real.exp (-c₂ * (d : ℝ) / 2) * Real.exp (c₂ * (d : ℝ) / 2) = 1 := by
          rw [← Real.exp_add]; convert Real.exp_zero; ring
        have : M ≤ (r + (1 : ℝ) / 2 * M) *
            (Real.exp (-c₂ * (d : ℝ) / 2) * Real.exp (c₂ * (d : ℝ) / 2)) := by
          simpa only [M, f, d, mul_assoc] using hmul
        rw [hexp1, mul_one] at this
        exact this
      intro p hp
      exact le_trans (hmax p hp) (by linarith)
    · intro p hp
      exact absurd ⟨p, hp⟩ hne
  -- Conclude Part (3) for arbitrary `(U, V, w, d)`
  intro U V w d hVU hwV hdist
  by_cases hUVne : (U \ V).Nonempty
  · have hp : (U, V, w) ∈ Triples := by
      simp only [Triples, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hVU, hwV, hUVne⟩
    have hfp : f (U, V, w) ≤ 2 * r := hM_bound (U, V, w) hp
    have hd_le : d ≤ b2DistToSet w (U \ V) := by
      simp only [b2DistToSet, hUVne, ↓reduceDIte]
      exact Finset.le_min' _ _ _ fun y hy => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
        exact hdist u hu
    have hexp_pos : 0 < Real.exp (c₂ * (b2DistToSet w (U \ V) : ℝ) / 2) := Real.exp_pos _
    have hstep1 : opNorm (TwFn U V w - TbaseFn V w) ≤
        2 * r * Real.exp (-c₂ * (b2DistToSet w (U \ V) : ℝ) / 2) := by
      have heq_exp : Real.exp (-c₂ * (b2DistToSet w (U \ V) : ℝ) / 2) =
          (Real.exp (c₂ * (b2DistToSet w (U \ V) : ℝ) / 2))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [heq_exp]
      exact (le_mul_inv_iff₀ hexp_pos).mpr hfp
    have hexp_mono : Real.exp (-c₂ * (b2DistToSet w (U \ V) : ℝ) / 2) ≤
        Real.exp (-c₂ * (d : ℝ) / 2) := by
      apply Real.exp_le_exp.mpr
      have hd_r : (d : ℝ) ≤ (b2DistToSet w (U \ V) : ℝ) := by exact_mod_cast hd_le
      nlinarith
    have hgoal : opNorm (TwFn U V w - TbaseFn V w) ≤ 2 * r * Real.exp (-c₂ * (d : ℝ) / 2) :=
      le_trans hstep1 (mul_le_mul_of_nonneg_left hexp_mono (by linarith))
    simpa only [TwFn, TbaseFn, r, mul_assoc] using hgoal
  · have hUV : U = V := by
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hUVne
      exact Finset.Subset.antisymm hUVne hVU
    subst hUV
    have hV'_li := (posDef_mul_inv_self (hPD_all (U.erase w))).2
    have heq : TwFn U U w = TbaseFn U w := by
      simp only [TwFn, TbaseFn]
      calc (Z lam (U.erase w))⁻¹ * (Z lam U * (Z lam (U.erase w))⁻¹) * Z lam (U.erase w)
          = (Z lam (U.erase w))⁻¹ * Z lam U * ((Z lam (U.erase w))⁻¹ * Z lam (U.erase w)) := by
            simp only [Matrix.mul_assoc]
        _ = (Z lam (U.erase w))⁻¹ * Z lam U := by rw [hV'_li, Matrix.mul_one]
    change opNorm (TwFn U U w - TbaseFn U w) ≤ 2 * C₂ * lam * Real.exp (-c₂ * (d : ℝ) / 2)
    rw [heq, sub_self]
    have : (0 : ℝ) ≤ 2 * C₂ * lam * Real.exp (-c₂ * (d : ℝ) / 2) := by
      have := hlam.1
      positivity
    simpa [opNorm] using this

/-- Full Proposition 6.6 (Parts (1)–(4)): conjugated deletion-ratio induction, positivity,
half-conjugation, exponential decay `φ̃(d)`, and two-sided Loewner sandwich `(6.10)`
for any finite-volume Hermitian parity-even polymer gas obeying `(6.5)`. -/
theorem prop_6_6_peeling_engine
    {T K : Finset Site} {k₀ : ℕ}
    (C₂ c₂ lam₀ : ℝ)
    (hC₂ : 0 < C₂) (hc₂ : 0 < c₂) (hlam₀ : 0 < lam₀)
    (hSmall1 : C₂ * lam₀ < (1 : ℝ) / 4)
    (Z : ℝ → Finset (B2Label T K k₀) → ClOp K k₀)
    (Kact : ℝ → Finset (B2Label T K k₀) → ClOp K k₀)
    (hZ0 : ∀ U : Finset (B2Label T K k₀), Z 0 U = 1)
    (hZ_empty : ∀ lam ∈ Set.Icc 0 lam₀, Z lam ∅ = 1)
    (hZ_cont : ∀ U : Finset (B2Label T K k₀), ContinuousOn (fun lam => Z lam U) (Set.Icc 0 lam₀))
    (hZ_herm : ∀ lam ∈ Set.Icc 0 lam₀, ∀ U, (Z lam U).IsHermitian)
    (hZ_even : ∀ lam ∈ Set.Icc 0 lam₀, ∀ U, IsParityEven (Z lam U))
    (hZ_rec : ∀ lam ∈ Set.Icc 0 lam₀, ∀ U w, w ∈ U →
      Z lam U = Z lam (U.erase w) +
        ∑ P ∈ U.powerset.filter (fun P => w ∈ P), Kact lam P * Z lam (U \ P))
    (hK_comm : ∀ lam ∈ Set.Icc 0 lam₀, ∀ P V,
      Disjoint P V → Kact lam P * Z lam V = Z lam V * Kact lam P)
    (hK_bound : ∀ lam ∈ Set.Icc 0 lam₀, ∀ w : B2Label T K k₀, ∀ D : ℕ,
      ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter
          (fun P => w ∈ P ∧ D ≤ b2Diam P),
        opNorm (Kact lam P) * (4 : ℝ) ^ P.card ≤ C₂ * lam * Real.exp (-c₂ * (D : ℝ)))
    (hK_majorant : ∀ lam ∈ Set.Icc 0 lam₀, ∀ w : B2Label T K k₀,
      ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P),
        opNorm (Kact lam P) * (P.card : ℝ) * ((20 : ℝ) / 9) ^ P.card *
          Real.exp (c₂ * (b2Diam P : ℝ) / 2) ≤ (1 : ℝ) / 2) :
    ∀ lam ∈ Set.Icc 0 lam₀,
      (∀ U : Finset (B2Label T K k₀), (Z lam U).PosDef) ∧
      (∀ (U V : Finset (B2Label T K k₀)) (w : B2Label T K k₀),
        V ⊆ U → w ∈ U →
        let Tw := (Z lam (V.erase w))⁻¹ * (Z lam U * (Z lam (U.erase w))⁻¹) * Z lam (V.erase w)
        opNorm (Tw - 1) ≤ C₂ * lam) ∧
      (∀ (U V : Finset (B2Label T K k₀)) (w : B2Label T K k₀) (d : ℕ),
        V ⊆ U → w ∈ V → (∀ u ∈ U \ V, d ≤ l1Dist (b2LabelSite w) (b2LabelSite u)) →
        let Tw := (Z lam (V.erase w))⁻¹ * (Z lam U * (Z lam (U.erase w))⁻¹) * Z lam (V.erase w)
        let Tbase := (Z lam (V.erase w))⁻¹ * Z lam V
        opNorm (Tw - Tbase) ≤ 2 * C₂ * lam * Real.exp (-c₂ * (d : ℝ) / 2)) := by
  have _ := hlam₀
  have _ := hZ0
  have _ := hZ_cont
  have _ := hZ_even
  exact prop_6_6_peeling_engine_aux C₂ c₂ lam₀ hC₂ hc₂ hSmall1 Z Kact
    (fun lam hlam => hZ_empty lam hlam ▸ Matrix.PosDef.one)
    hZ_herm hZ_rec hK_comm hK_bound hK_majorant

end PerturbedThermalTriviality
