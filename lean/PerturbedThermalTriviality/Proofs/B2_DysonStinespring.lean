-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.MatrixBasics
public import PerturbedThermalTriviality.Proofs.MajoranaCAR
public import PerturbedThermalTriviality.Proofs.B2_CombesThomas
public import PerturbedThermalTriviality.Proofs.B2_Dilation
public import PerturbedThermalTriviality.Proofs.B2_Peeling
public import PerturbedThermalTriviality.Proofs.B2_Decay
public import PerturbedThermalTriviality.Proofs.B2_Lemma63
public import PerturbedThermalTriviality.Proofs.B2_PfaffianBKAR
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sets
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 6.4 (Part 2): Gaussian Stinespring Dilation, Symmetric Dyson Series, and Single-Insertion Decay

Bridges Lemma 6.3 (`B2_Dilation`) and Lemma 6.4(1) (`B2_Decay`) to the polymer gas of
Lemmas 6.5–6.6:
1. Exact Gaussian Stinespring dilation `stinespring_dilation_list` for any list of Majorana
   generators `L : List (MajoranaIdx T k₀)` via `pfaffianList_add` and `gaussian_wick_theorem`.
2. Symmetric time-ordered Dyson series `symmetric_dyson_expansion` on `[-β/2, β/2]^m`.
3. Single-insertion monomial records `InsRec T K k₀ r x`, their antisymmetrized equivalence to
   `dilationOp` at full boundary `K`, their exact adjoint-reversal involution (for Lemma 6.5),
   and their uniform exponential diameter decay `(6.3)` (`single_insertion_exp_decay`).
-/

@[expose] public section

set_option synthInstance.maxSize 1024

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

attribute [local instance] Classical.propDecidable

namespace PerturbedThermalTriviality

/-! ### 1. Exact Gaussian Stinespring Dilation on `List (MajoranaIdx T k₀)` -/

/-- Explicit Gaussian Stinespring dilation operator on `Cl(K)` for a list of `T`-Majoranas:
`Φ(γ_{a_1} ⋯ γ_{a_n}) = ∑_A gradedSign(A) * pfaffianList C (sublist L Aᶜ) • (B γ_K)_{sublist L A}`. -/
noncomputable def dilationOp {T K : Finset Site} {k₀ : ℕ}
    (B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ)
    (C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
    (L : List (MajoranaIdx T k₀)) : ClOp K k₀ :=
  ∑ A : Finset (Fin L.length),
    (gradedSign A * pfaffianList C ((sublistFinset L Aᶜ).map fun a => Pi.single a (1 : ℂ))) •
      (sublistFinset L A).foldr
        (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1

/-- Helper: trace of `(majoranaMonomial I)ᴴ * fermPartialTrace hKT X` equals trace of
`(majoranaMonomial (liftModes hKT I))ᴴ * X`. -/
lemma trace_monomial_mul_fermPartialTrace {T K : Finset Site} {k₀ : ℕ}
    (hKT : K ⊆ T) (X : ClOp T k₀) (I : Finset (MajoranaIdx K k₀)) :
    ((majoranaMonomial I)ᴴ * fermPartialTrace hKT X).trace =
      ((majoranaMonomial (liftModes hKT I))ᴴ * X).trace := by
  unfold fermPartialTrace
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
  rw [Finset.sum_eq_single I]
  · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, majoranaMonomial_trace_ortho,
      if_pos rfl, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), mul_one]
  · intro J _ hJI
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, majoranaMonomial_trace_ortho,
      if_neg (Ne.symm hJI), mul_zero]
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ _)) h

/-- Helper: `(majoranaMonomial I)ᴴ` as a foldr of `linMajorana (Pi.single a 1)` in reverse order. -/
lemma majoranaMonomial_conjTranspose_eq_foldr_l {Λ : Finset Site} {k₀ : ℕ}
    (I : Finset (MajoranaIdx Λ k₀)) :
    (majoranaMonomial I)ᴴ =
      ((majoranaOrderedList I).reverse.map fun a => Pi.single a (1 : ℂ)).foldr
        (fun c acc => linMajorana c * acc) 1 := by
  have hlist : ∀ (L : List (MajoranaIdx Λ k₀)),
      (L.foldr (fun a acc => majorana a * acc) 1)ᴴ =
      (L.reverse.map fun a => Pi.single a (1 : ℂ)).foldr (fun c acc => linMajorana c * acc) 1 := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldr_cons, Matrix.conjTranspose_mul, (majorana_isHermitian a).eq,
        List.reverse_cons, List.map_append, List.map_singleton, List.foldr_append, List.foldr_cons,
        List.foldr_nil, Matrix.mul_one]
      rw [ih]
      have hlin : linMajorana (Pi.single a (1 : ℂ)) = majorana a := by
        simp [linMajorana, Pi.single_apply]
      rw [hlin]
      -- `foldr (fun c acc => linMajorana c * acc) (majorana a) l = foldr ... 1 l * majorana a`
      have hpull : ∀ (l : List (MajoranaIdx Λ k₀ → ℂ)) (M : ClOp Λ k₀),
          l.foldr (fun c acc => linMajorana c * acc) M =
          l.foldr (fun c acc => linMajorana c * acc) 1 * M := by
        intro l M; induction l with
        | nil => simp
        | cons x xs ihx => simp only [List.foldr_cons, ihx, Matrix.mul_assoc]
      exact (hpull _ _).symm
  exact hlist (majoranaOrderedList I)

/-- Helper: `matExp (s • quadOp X) * foldr (linMajorana · * ·) 1 L * matExp ((-s) • quadOp X)`
acts by `matExp ((-s) • X)` on every vector in `L`. -/
lemma quadOp_conj_foldr_linMajorana {Λ : Finset Site} {k₀ : ℕ}
    {X : Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ}
    (hSkew : Xᵀ = -X) (s : ℂ) (L : List (MajoranaIdx Λ k₀ → ℂ)) :
    matExp (s • quadOp X) * L.foldr (fun c acc => linMajorana c * acc) 1 * matExp ((-s) • quadOp X) =
      (L.map fun c => c ᵥ* matExp ((-s) • X)).foldr (fun c acc => linMajorana c * acc) 1 := by
  have hinv : matExp ((-s) • quadOp X) * matExp (s • quadOp X) = 1 := by
    have hc : Commute ((-s) • quadOp X) (s • quadOp X) := ((Commute.refl _).smul_left _).smul_right _
    unfold matExp; rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have hinv' : matExp (s • quadOp X) * matExp ((-s) • quadOp X) = 1 := by
    have hc : Commute (s • quadOp X) ((-s) • quadOp X) := ((Commute.refl _).smul_left _).smul_right _
    unfold matExp; rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hsingle : ∀ c : MajoranaIdx Λ k₀ → ℂ,
      matExp (s • quadOp X) * linMajorana c * matExp ((-s) • quadOp X) =
        linMajorana (c ᵥ* matExp ((-s) • X)) := by
    intro c
    unfold linMajorana
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hstep : ∀ a, c a • (matExp (s • quadOp X) * majorana a * matExp ((-s) • quadOp X)) =
        ∑ b, (c a * matExp ((-s) • X) a b) • majorana b := fun a => by
      rw [quadOp_conj_majorana hSkew s a, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro b _; rw [smul_smul]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [← Finset.sum_smul]; rfl
  induction L with
  | nil => rw [List.foldr_nil, List.map_nil, List.foldr_nil, Matrix.mul_one]; exact hinv'
  | cons c cs ih =>
    simp only [List.foldr_cons, List.map_cons]
    calc matExp (s • quadOp X) * (linMajorana c * cs.foldr (fun c acc => linMajorana c * acc) 1) * matExp ((-s) • quadOp X)
        = (matExp (s • quadOp X) * linMajorana c * matExp ((-s) • quadOp X)) *
          (matExp (s • quadOp X) * cs.foldr (fun c acc => linMajorana c * acc) 1 * matExp ((-s) • quadOp X)) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (matExp ((-s) • quadOp X)) (matExp (s • quadOp X)), hinv, Matrix.one_mul]
      _ = linMajorana (c ᵥ* matExp ((-s) • X)) *
          (cs.map fun c => c ᵥ* matExp ((-s) • X)).foldr (fun c acc => linMajorana c * acc) 1 := by
          rw [hsingle c, ih]

/-- Helper: `CFC.sqrt (1 - G_KK * G_KK) = matExp ((-1/2) • X_K) * (1 + G_KK)`. -/
private lemma sk_eq_exp_mul_wkk {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G_KK X_K : Matrix κ κ ℂ} (hXK_herm : X_K.IsHermitian)
    (h1EK_det : IsUnit (1 + matExp (-X_K)).det)
    (hWK_eq : (2 : ℂ) • (1 + matExp (-X_K))⁻¹ = 1 + G_KK) :
    CFC.sqrt (1 - G_KK * G_KK) = matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) * (1 + G_KK) := by
  let E_K : Matrix κ κ ℂ := matExp (-X_K)
  change IsUnit (1 + E_K).det at h1EK_det
  change (2 : ℂ) • (1 + E_K)⁻¹ = 1 + G_KK at hWK_eq
  have hcomm : Commute (matExp (((-(1 : ℝ) / 2) : ℂ) • X_K)) (1 + E_K) := by
    have hc : Commute (((-(1 : ℝ) / 2) : ℂ) • X_K) (-X_K) := ((Commute.refl X_K).smul_left _).neg_right
    have hce : Commute (matExp (((-(1 : ℝ) / 2) : ℂ) • X_K)) E_K := by
      unfold E_K matExp
      rw [Commute, SemiconjBy, ← Matrix.exp_add_of_commute _ _ hc, add_comm, Matrix.exp_add_of_commute _ _ hc.symm]
    exact (Commute.one_right _).add_right hce
  have hcomm_inv : matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) * (1 + E_K)⁻¹ = (1 + E_K)⁻¹ * matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) := by
    calc matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) * (1 + E_K)⁻¹
        = (1 + E_K)⁻¹ * ((1 + E_K) * matExp (((-(1 : ℝ) / 2) : ℂ) • X_K)) * (1 + E_K)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1EK_det, Matrix.one_mul]
      _ = (1 + E_K)⁻¹ * (matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) * (1 + E_K)) * (1 + E_K)⁻¹ := by rw [← hcomm.eq]
      _ = (1 + E_K)⁻¹ * matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h1EK_det, Matrix.mul_one]
  have hR_sq : (matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) * (1 + G_KK)) * (matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) * (1 + G_KK)) =
      1 - G_KK * G_KK := by
    rw [← hWK_eq]
    have hhalf2 : matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) * matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) = E_K := by
      have hc : Commute (((-(1 : ℝ) / 2) : ℂ) • X_K) (((-(1 : ℝ) / 2) : ℂ) • X_K) := Commute.refl _
      have hs : (((-(1 : ℝ) / 2) : ℂ) • X_K) + (((-(1 : ℝ) / 2) : ℂ) • X_K) = -X_K := by rw [← add_smul]; norm_num
      unfold E_K matExp; rw [← Matrix.exp_add_of_commute _ _ hc, hs]
    have hG_eq : 1 - G_KK = (2 : ℂ) • ((1 + E_K)⁻¹ * E_K) := by
      have h1 : (2 : ℂ) • (1 + E_K)⁻¹ + (2 : ℂ) • ((1 + E_K)⁻¹ * E_K) = (2 : ℂ) • 1 := by
        rw [← smul_add]; congr 1
        calc (1 + E_K)⁻¹ + (1 + E_K)⁻¹ * E_K = (1 + E_K)⁻¹ * (1 + E_K) := by rw [Matrix.mul_add, Matrix.mul_one]
          _ = 1 := Matrix.nonsing_inv_mul _ h1EK_det
      have h2 : (1 + G_KK) + (1 - G_KK) = (2 : ℂ) • 1 := by rw [two_smul]; abel
      rw [← hWK_eq] at h2
      exact add_left_cancel (h2.trans h1.symm)
    have h1GG : 1 - G_KK * G_KK = (1 + G_KK) * (1 - G_KK) := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [h1GG, ← hWK_eq, hG_eq]
    calc (matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) * ((2 : ℂ) • (1 + E_K)⁻¹)) *
          (matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) * ((2 : ℂ) • (1 + E_K)⁻¹))
        = ((2 : ℂ) * (2 : ℂ)) • ((matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) * (1 + E_K)⁻¹) *
          (matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) * (1 + E_K)⁻¹)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      _ = ((2 : ℂ) * (2 : ℂ)) • (((1 + E_K)⁻¹ * matExp (((-(1 : ℝ) / 2) : ℂ) • X_K)) *
          (matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) * (1 + E_K)⁻¹)) := by
            congr 1; rw [hcomm_inv]
      _ = ((2 : ℂ) * (2 : ℂ)) • ((1 + E_K)⁻¹ * (E_K * (1 + E_K)⁻¹)) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (matExp (((-(1 : ℝ) / 2) : ℂ) • X_K)), hhalf2]
      _ = ((2 : ℂ) • (1 + E_K)⁻¹) * ((2 : ℂ) • ((1 + E_K)⁻¹ * E_K)) := by
            have hEc : E_K * (1 + E_K)⁻¹ = (1 + E_K)⁻¹ * E_K := by
              have hc : E_K * (1 + E_K) = (1 + E_K) * E_K := by simp [Matrix.mul_add, Matrix.add_mul]
              calc E_K * (1 + E_K)⁻¹ = (1 + E_K)⁻¹ * ((1 + E_K) * E_K) * (1 + E_K)⁻¹ := by
                    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1EK_det, Matrix.one_mul]
                _ = (1 + E_K)⁻¹ * (E_K * (1 + E_K)) * (1 + E_K)⁻¹ := by rw [← hc]
                _ = (1 + E_K)⁻¹ * E_K := by rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h1EK_det, Matrix.mul_one]
            rw [hEc]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have hR_psd : (matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) * (1 + G_KK)).PosSemidef := by
    let U : Matrix κ κ ℂ := hXK_herm.eigenvectorUnitary.1
    have hUU : Uᴴ * U = 1 := by simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hXK_herm.eigenvectorUnitary
    have hUU' : U * Uᴴ = 1 := by simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hXK_herm.eigenvectorUnitary
    have hE_spec : E_K = U * Matrix.diagonal (fun i => (Real.exp (-hXK_herm.eigenvalues i) : ℂ)) * Uᴴ :=
      hermitian_matExp_neg_spectral hXK_herm
    have hhalf_spec : matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) =
        U * Matrix.diagonal (fun i => (Real.exp (-(hXK_herm.eigenvalues i / 2)) : ℂ)) * Uᴴ := by
      have hU_unit : IsUnit U := by
        rw [Matrix.isUnit_iff_isUnit_det]
        exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hUU', Matrix.det_one]))
      have hU_inv : U⁻¹ = Uᴴ := by
        have hu := (Matrix.isUnit_iff_isUnit_det U).mp hU_unit
        calc U⁻¹ = U⁻¹ * (U * Uᴴ) := by rw [hUU', Matrix.mul_one]
          _ = (U⁻¹ * U) * Uᴴ := by rw [Matrix.mul_assoc]
          _ = Uᴴ := by rw [Matrix.nonsing_inv_mul U hu, Matrix.one_mul]
      have hspec : X_K = U * Matrix.diagonal (fun i => (hXK_herm.eigenvalues i : ℂ)) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hXK_herm.spectral_theorem
      have hsm : (((-(1 : ℝ) / 2) : ℂ) • X_K) = U * Matrix.diagonal (fun i => ((-(hXK_herm.eigenvalues i / 2) : ℝ) : ℂ)) * U⁻¹ := by
        rw [hU_inv]; conv_lhs => rw [hspec]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
        congr 2; ext i j; simp only [Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> push_cast <;> ring
      unfold matExp; rw [hsm, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, hU_inv]
      congr 2; ext i j; simp only [Matrix.diagonal_apply]; split_ifs
      · change (Pi.evalRingHom (fun _ => ℂ) i) (NormedSpace.exp _) = _
        rw [NormedSpace.map_exp (Pi.evalRingHom (fun _ => ℂ) i) (continuous_apply i),
          Pi.evalRingHom_apply, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
      · rfl
    have hWK_spec : (1 + G_KK) = U * Matrix.diagonal (fun i => ((2 * (1 + Real.exp (-hXK_herm.eigenvalues i))⁻¹ : ℝ) : ℂ)) * Uᴴ := by
      rw [← hWK_eq]
      have h1E : 1 + E_K = U * Matrix.diagonal (fun i => ((1 + Real.exp (-hXK_herm.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
        calc 1 + E_K = U * (1 : Matrix _ _ ℂ) * Uᴴ + U * Matrix.diagonal (fun i => (Real.exp (-hXK_herm.eigenvalues i) : ℂ)) * Uᴴ := by
              rw [hE_spec]; congr 1; rw [Matrix.mul_one, hUU']
          _ = U * (1 + Matrix.diagonal (fun i => (Real.exp (-hXK_herm.eigenvalues i) : ℂ))) * Uᴴ := by
              simp only [Matrix.mul_add, Matrix.add_mul]
          _ = U * Matrix.diagonal (fun i => ((1 + Real.exp (-hXK_herm.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
              congr 2; ext i j
              simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, Complex.ofReal_add, Complex.ofReal_one]
              split_ifs <;> simp
      let R := U * Matrix.diagonal (fun i => (((1 + Real.exp (-hXK_herm.eigenvalues i))⁻¹ : ℝ) : ℂ)) * Uᴴ
      have h1ER : (1 + E_K) * R = 1 := by
        rw [h1E]
        calc U * Matrix.diagonal _ * Uᴴ * R
            = U * (Matrix.diagonal _ * Matrix.diagonal _) * Uᴴ := by
              simp only [R, Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
          _ = U * 1 * Uᴴ := by
              congr 2; rw [Matrix.diagonal_mul_diagonal]
              ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
              split_ifs with h
              · subst h; rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
              · rfl
          _ = 1 := by rw [Matrix.mul_one, hUU']
      have hinv : (1 + E_K)⁻¹ = R := by
        calc (1 + E_K)⁻¹ = (1 + E_K)⁻¹ * ((1 + E_K) * R) := by rw [h1ER, Matrix.mul_one]
          _ = ((1 + E_K)⁻¹ * (1 + E_K)) * R := by rw [Matrix.mul_assoc]
          _ = R := by rw [Matrix.nonsing_inv_mul _ h1EK_det, Matrix.one_mul]
      rw [hinv]
      change (2 : ℂ) • (U * Matrix.diagonal _ * Uᴴ) = _
      calc (2 : ℂ) • (U * Matrix.diagonal (fun i => (((1 + Real.exp (-hXK_herm.eigenvalues i))⁻¹ : ℝ) : ℂ)) * Uᴴ)
          = ((2 : ℂ) • (U * Matrix.diagonal (fun i => (((1 + Real.exp (-hXK_herm.eigenvalues i))⁻¹ : ℝ) : ℂ)))) * Uᴴ :=
            (Matrix.smul_mul _ _ _).symm
        _ = (U * ((2 : ℂ) • Matrix.diagonal (fun i => (((1 + Real.exp (-hXK_herm.eigenvalues i))⁻¹ : ℝ) : ℂ)))) * Uᴴ := by
            rw [Matrix.mul_smul]
        _ = _ := by
            rw [← Matrix.diagonal_smul]; congr 2; ext i j
            simp only [Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul]
            split_ifs
            · push_cast; ring
            · simp
    have hprod_spec : matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) * (1 + G_KK) =
        U * Matrix.diagonal (fun i => ((Real.exp (-(hXK_herm.eigenvalues i / 2)) *
          (2 * (1 + Real.exp (-hXK_herm.eigenvalues i))⁻¹) : ℝ) : ℂ)) * Uᴴ := by
      rw [hhalf_spec, hWK_spec]
      calc U * Matrix.diagonal _ * Uᴴ * (U * Matrix.diagonal _ * Uᴴ)
          = U * (Matrix.diagonal _ * Matrix.diagonal _) * Uᴴ := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
        _ = U * Matrix.diagonal _ * Uᴴ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            ext i j; simp only [Matrix.diagonal_apply]
            split_ifs
            · push_cast; ring
            · simp
    rw [hprod_spec, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by
      change (U * Matrix.diagonal _ * Uᴴ)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      congr 2; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij, Complex.star_def, ← Complex.ofReal_exp], fun v => ?_⟩
    let diag_v : κ → ℂ := fun i => ((Real.exp (-(hXK_herm.eigenvalues i / 2)) *
        (2 * (1 + Real.exp (-hXK_herm.eigenvalues i))⁻¹) : ℝ) : ℂ)
    have hD : (Matrix.diagonal diag_v).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]; intro i
      exact Complex.nonneg_iff.mpr ⟨mul_nonneg (le_of_lt (Real.exp_pos _))
        (mul_nonneg (by norm_num) (inv_nonneg.mpr (by linarith [Real.exp_pos (-hXK_herm.eigenvalues i)]))), rfl⟩
    have hquad : star v ⬝ᵥ ((U * Matrix.diagonal diag_v * Uᴴ) *ᵥ v) =
        star (Uᴴ *ᵥ v) ⬝ᵥ (Matrix.diagonal diag_v *ᵥ (Uᴴ *ᵥ v)) := by
      calc star v ⬝ᵥ ((U * Matrix.diagonal diag_v * Uᴴ) *ᵥ v)
          = star v ⬝ᵥ (U *ᵥ (Matrix.diagonal diag_v *ᵥ (Uᴴ *ᵥ v))) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (star v ᵥ* U) ⬝ᵥ (Matrix.diagonal diag_v *ᵥ (Uᴴ *ᵥ v)) := Matrix.dotProduct_mulVec _ _ _
        _ = star (Uᴴ *ᵥ v) ⬝ᵥ (Matrix.diagonal diag_v *ᵥ (Uᴴ *ᵥ v)) := by
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    change 0 ≤ star v ⬝ᵥ ((U * Matrix.diagonal diag_v * Uᴴ) *ᵥ v)
    rw [hquad]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hD).2 (Uᴴ *ᵥ v)
  have h1GG_psd : (1 - G_KK * G_KK).PosSemidef := by
    let R_sk := matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) * (1 + G_KK)
    have hsym : R_skᴴ = R_sk := hR_psd.isHermitian.eq
    have hsq : R_skᴴ * R_sk = 1 - G_KK * G_KK := by rw [hsym]; exact hR_sq
    rw [← hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self R_sk
  exact (CFC.sqrt_eq_iff (1 - G_KK * G_KK) _ h1GG_psd.nonneg hR_psd.nonneg).mpr hR_sq

set_option maxHeartbeats 800000 in
/-- **Exact Gaussian Stinespring Dilation** on any list `L : List (MajoranaIdx T k₀)`:
`fermPartialTrace hKT (Ω₀ * γ_L * Ω₀) = Z₀ • (CFC.sqrt ρK₀ * dilationOp B C L * CFC.sqrt ρK₀)`. -/
theorem stinespring_dilation_list
    {T K : Finset Site} {k₀ r : ℕ} {β J lam : ℝ}
    (hKT : K ⊆ T) (hβ : 0 < β)
    (sys : QuadraticMajoranaHam T k₀ r J lam)
    (L : List (MajoranaIdx T k₀)) :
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
    let S_K : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ := CFC.sqrt (1 - G_KK * G_KK)
    let S_TK : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ :=
      fun a u => S_TT a (liftMode hKT u)
    let B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ := S_TK * S_K⁻¹
    let C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ := W_TT - B * W_KK * Bᵀ
    let ρK₀ : ClOp K k₀ := fermPartialTrace hKT (gibbsState β sys.H0)
    let Ω₀ : ClOp T k₀ := matExp (((-(β / 2) : ℝ) : ℂ) • sys.H0)
    fermPartialTrace hKT (Ω₀ * L.foldr (fun a acc => majorana a * acc) 1 * Ω₀) =
      (gibbsUnnorm β sys.H0).trace • (CFC.sqrt ρK₀ * dilationOp B C L * CFC.sqrt ρK₀) := by
  intro A0C X_T E_T W_TT G_TT S_TT G_KK W_KK S_K S_TK B C ρK₀ Ω₀
  let X_K := twoAtanhMat G_KK
  -- Basic properties of `X_T`, `G_KK`, `X_K`, `S_K`, `B`, `C`
  have hA0C_skew : A0Cᵀ = -A0C := by
    ext u v; have h := congrFun (congrFun sys.hSkew u) v
    simp only [A0C, Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply] at h ⊢
    exact_mod_cast h
  have hXT_skew : X_Tᵀ = -X_T := by simp only [X_T, Matrix.transpose_smul, hA0C_skew, smul_neg]
  have hXT_herm : X_T.IsHermitian := by
    change X_Tᴴ = X_T; ext u v; have h := congrFun (congrFun hA0C_skew u) v
    simp only [X_T, A0C, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.conj_I]
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    rw [show (sys.A₀ v u : ℂ) = -(sys.A₀ u v : ℂ) from h]; ring
  have hquadXT : quadOp X_T = (β : ℂ) • sys.H0 := by
    unfold quadOp QuadraticMajoranaHam.H0
    simp only [X_T, A0C, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
    rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
  have hΩ₀_eq : Ω₀ = matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X_T) := by
    simp only [Ω₀, hquadXT, smul_smul]; congr 2; push_cast; ring
  have hΩ₀_sq : Ω₀ * Ω₀ = gibbsUnnorm β sys.H0 := by
    rw [hΩ₀_eq]
    have hc : Commute (((-(1 : ℝ) / 2) : ℂ) • quadOp X_T) (((-(1 : ℝ) / 2) : ℂ) • quadOp X_T) := Commute.refl _
    have hs : (((-(1 : ℝ) / 2) : ℂ) • quadOp X_T) + (((-(1 : ℝ) / 2) : ℂ) • quadOp X_T) = -quadOp X_T := by
      rw [← add_smul]; norm_num
    unfold gibbsUnnorm matExp; rw [← Matrix.exp_add_of_commute _ _ hc, hs, hquadXT, neg_smul]
  have hρ₀_eq : gibbsState β sys.H0 = gibbsState 1 (quadOp X_T) := by
    simp only [gibbsState, gibbsUnnorm, hquadXT, neg_smul, one_smul, Complex.ofReal_one]
  obtain ⟨hρ₀_pd, _, _, h1ET_det, _, _, hWick_T⟩ := gaussian_wick_theorem hXT_herm hXT_skew
  change IsUnit (1 + E_T).det at h1ET_det
  obtain ⟨hSTT_im, hSK_im, hB_im, hSK_pd, hρK₀_eq, _, _, _, _, _⟩ :=
    lemma_6_2_gaussian_stinespring_dilation hKT hβ sys
  have hM0 : 0 ≤ β * J := mul_nonneg (le_of_lt hβ) sys.hJ
  have hXT_norm : opNorm X_T ≤ β * J := by
    change ‖(β : ℂ) • (Complex.I • A0C)‖ ≤ β * J
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ, Complex.norm_I, one_mul]
    exact mul_le_mul_of_nonneg_left sys.hNorm (le_of_lt hβ)
  have hGTT_norm : opNorm G_TT ≤ Real.tanh (β * J / 2) :=
    (spectral_opNorm_B0_and_GTT hXT_herm hM0 hXT_norm).2.2
  have hGTT_herm : G_TT.IsHermitian := by
    have hW := (gaussian_wick_theorem hXT_herm hXT_skew).2.2.2.2.1.isHermitian
    change (W_TT - 1)ᴴ = W_TT - 1; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hW.eq]
  have hGTT_skew : G_TTᵀ = -G_TT := by
    -- From `W_TT + W_TTᵀ = 2 • 1`
    have hET_tr : E_Tᵀ = matExp X_T := by
      simp only [E_T, matExp_transpose_eq, Matrix.transpose_neg, hXT_skew, neg_neg]
    have hET_mul : E_T * matExp X_T = 1 := by
      have hc : Commute (-X_T) X_T := (Commute.refl X_T).neg_left
      unfold E_T matExp; rw [← Matrix.exp_add_of_commute _ _ hc, neg_add_cancel, NormedSpace.exp_zero]
    have hE_li : matExp X_T * E_T = 1 := by
      have hc : Commute X_T (-X_T) := (Commute.refl X_T).neg_right
      unfold E_T matExp; rw [← Matrix.exp_add_of_commute _ _ hc, add_neg_cancel, NormedSpace.exp_zero]
    have hinv_tr : ((1 + E_T)⁻¹)ᵀ = (1 + E_T)⁻¹ * E_T := by
      have hfac : E_T * (1 + matExp X_T) = 1 + E_T := by rw [Matrix.mul_add, Matrix.mul_one, hET_mul, add_comm]
      have h2 : (1 + matExp X_T) * ((1 + E_T)⁻¹ * E_T) = 1 := by
        calc (1 + matExp X_T) * ((1 + E_T)⁻¹ * E_T)
            = matExp X_T * ((E_T * (1 + matExp X_T)) * ((1 + E_T)⁻¹ * E_T)) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (matExp X_T) E_T, hE_li, Matrix.one_mul]
          _ = matExp X_T * E_T := by rw [hfac, ← Matrix.mul_assoc (1 + E_T), Matrix.mul_nonsing_inv (1 + E_T) h1ET_det, Matrix.one_mul]
          _ = 1 := hE_li
      have htr_mul : ((1 + E_T)⁻¹)ᵀ * (1 + matExp X_T) = 1 := by
        calc ((1 + E_T)⁻¹)ᵀ * (1 + matExp X_T)
            = ((1 + E_T)⁻¹)ᵀ * (1 + E_T)ᵀ := by rw [Matrix.transpose_add, Matrix.transpose_one, hET_tr]
          _ = ((1 + E_T) * (1 + E_T)⁻¹)ᵀ := (Matrix.transpose_mul _ _).symm
          _ = 1 := by rw [Matrix.mul_nonsing_inv _ h1ET_det, Matrix.transpose_one]
      calc ((1 + E_T)⁻¹)ᵀ = ((1 + E_T)⁻¹)ᵀ * ((1 + matExp X_T) * ((1 + E_T)⁻¹ * E_T)) := by rw [h2, Matrix.mul_one]
        _ = (((1 + E_T)⁻¹)ᵀ * (1 + matExp X_T)) * ((1 + E_T)⁻¹ * E_T) := by rw [Matrix.mul_assoc]
        _ = (1 + E_T)⁻¹ * E_T := by rw [htr_mul, Matrix.one_mul]
    have hW_add : W_TT + W_TTᵀ = (2 : ℂ) • 1 := by
      simp only [W_TT, Matrix.transpose_smul, hinv_tr, ← smul_add]
      congr 1
      calc (1 + E_T)⁻¹ + (1 + E_T)⁻¹ * E_T = (1 + E_T)⁻¹ * (1 + E_T) := by rw [Matrix.mul_add, Matrix.mul_one]
        _ = 1 := Matrix.nonsing_inv_mul _ h1ET_det
    exact eq_neg_of_add_eq_zero_right (by
      simp only [G_TT, Matrix.transpose_sub, Matrix.transpose_one]
      have : (W_TT - 1) + (W_TTᵀ - 1) = (W_TT + W_TTᵀ) - (2 : ℂ) • 1 := by rw [two_smul]; abel
      rw [this, hW_add, sub_self])
  have hlift_inj : Function.Injective (liftMode (k₀ := k₀) hKT) := fun u v h => by
    rcases u with ⟨⟨⟨ux, hux⟩, ui⟩, us⟩; rcases v with ⟨⟨⟨vx, hvx⟩, vi⟩, vs⟩
    simp only [liftMode, Prod.mk.injEq, Subtype.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
  have hGKK_herm : G_KK.IsHermitian := by
    change G_KKᴴ = G_KK; ext u v; exact congrFun (congrFun hGTT_herm.eq _) _
  have hGKK_skew : G_KKᵀ = -G_KK := by
    ext u v; exact congrFun (congrFun hGTT_skew _) _
  have hGKK_norm : opNorm G_KK ≤ Real.tanh (β * J / 2) :=
    le_trans (opNorm_submatrix_le G_TT ⟨liftMode hKT, hlift_inj⟩) hGTT_norm
  obtain ⟨hXK_herm, hXK_skew, _, h1EK_det, hWK_eq⟩ := twoAtanhMat_props hM0 hGKK_herm hGKK_skew hGKK_norm
  obtain ⟨hρK_pd, _, _, _, _, _, hWick_K⟩ := gaussian_wick_theorem hXK_herm hXK_skew
  -- Express `CFC.sqrt ρK₀ = Z_K^{-1/2} • matExp ((-1/2) • quadOp X_K)` via `sqrt_gibbsState_quadOp`!
  obtain ⟨Z_K, hZK_pos_real, hsqrtK_raw⟩ := sqrt_gibbsState_quadOp hXK_herm hXK_skew
  have hsqrtK : CFC.sqrt ρK₀ = ((Real.sqrt Z_K : ℝ) : ℂ)⁻¹ • matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X_K) := by
    dsimp only [ρK₀]; rw [hρK₀_eq]; exact hsqrtK_raw
  have hZK_pos : 0 < Z_K ∧ True := ⟨hZK_pos_real, trivial⟩
  have hZK_eq : (gibbsUnnorm 1 (quadOp X_K)).trace = (Z_K : ℂ) := by
    have hsq : CFC.sqrt (gibbsState 1 (quadOp X_K)) * CFC.sqrt (gibbsState 1 (quadOp X_K)) = gibbsState 1 (quadOp X_K) :=
      CFC.sqrt_mul_sqrt_self _ hρK_pd.posSemidef.nonneg
    rw [hsqrtK_raw, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hsq
    have hsc : ((Real.sqrt Z_K : ℝ) : ℂ)⁻¹ * ((Real.sqrt Z_K : ℝ) : ℂ)⁻¹ = ((Z_K : ℂ))⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hZK_pos_real)]
    have hexp_sq : matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X_K) * matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X_K) =
        gibbsUnnorm 1 (quadOp X_K) := by
      have hc : Commute (((-(1 : ℝ) / 2) : ℂ) • quadOp X_K) (((-(1 : ℝ) / 2) : ℂ) • quadOp X_K) := Commute.refl _
      have hs : (((-(1 : ℝ) / 2) : ℂ) • quadOp X_K) + (((-(1 : ℝ) / 2) : ℂ) • quadOp X_K) = -quadOp X_K := by
        rw [← add_smul]; norm_num
      unfold gibbsUnnorm matExp; rw [← Matrix.exp_add_of_commute _ _ hc, hs]; simp
    rw [hsc, hexp_sq] at hsq
    have htr := congrArg Matrix.trace hsq
    have htr1 : (gibbsState 1 (quadOp X_K)).trace = 1 := (gaussian_wick_theorem hXK_herm hXK_skew).2.1.2
    rw [Matrix.trace_smul, smul_eq_mul, htr1] at htr
    have hZne : (Z_K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hZK_pos_real)
    calc (gibbsUnnorm 1 (quadOp X_K)).trace = (Z_K : ℂ) * (((Z_K : ℂ))⁻¹ * (gibbsUnnorm 1 (quadOp X_K)).trace) := by
          rw [← mul_assoc, mul_inv_cancel₀ hZne, one_mul]
      _ = (Z_K : ℂ) := by rw [htr, mul_one]
  -- Identify `S_K = matExp ((-1/2) • X_K) * W_KK`
  have hSK_eq : S_K = matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) * W_KK :=
    sk_eq_exp_mul_wkk hXK_herm h1EK_det hWK_eq
  -- Verify equality in `Cl(K)` via `clOp_monomial_expansion`: test against every `(majoranaMonomial I)ᴴ`!
  conv_lhs => rw [clOp_monomial_expansion (fermPartialTrace hKT (Ω₀ * L.foldr (fun a acc => majorana a * acc) 1 * Ω₀))]
  conv_rhs => rw [clOp_monomial_expansion ((gibbsUnnorm β sys.H0).trace • (CFC.sqrt ρK₀ * dilationOp B C L * CFC.sqrt ρK₀))]
  congr 1; apply Finset.sum_congr rfl; intro I _; congr 1
  rw [trace_monomial_mul_fermPartialTrace, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  -- Evaluate LHS trace = `Z₀ * pfaffianList W_TT (L_shifted ++ L_K_lifted)`
  have hZ0_eq : (gibbsUnnorm β sys.H0).trace = (gibbsUnnorm 1 (quadOp X_T)).trace := by
    simp only [gibbsUnnorm, hquadXT, neg_smul, one_smul, Complex.ofReal_one]
  have hLHS_tr : ((majoranaMonomial (liftModes hKT I))ᴴ * (Ω₀ * L.foldr (fun a acc => majorana a * acc) 1 * Ω₀)).trace =
      (gibbsUnnorm β sys.H0).trace *
        pfaffianList W_TT
          ((L.map fun a => (Pi.single a (1 : ℂ) : MajoranaIdx T k₀ → ℂ) ᵥ* matExp (((-(1 : ℝ) / 2) : ℂ) • X_T)) ++
           ((majoranaOrderedList I).reverse.map fun u => Pi.single (liftMode hKT u) (1 : ℂ))) := by
    have hZ0_ne : (gibbsUnnorm β sys.H0).trace ≠ 0 := by
      rw [hZ0_eq]
      have h1 := (gaussian_wick_theorem hXT_herm hXT_skew).2.1.2
      simp only [gibbsState, Matrix.trace_smul, smul_eq_mul] at h1
      exact right_ne_zero_of_mul_eq_one h1
    have hΩ_inv : matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_T) * Ω₀ = 1 := by
      rw [hΩ₀_eq]
      have hc : Commute (((1 : ℝ) / 2 : ℂ) • quadOp X_T) (((-(1 : ℝ) / 2) : ℂ) • quadOp X_T) :=
        ((Commute.refl _).smul_left _).smul_right _
      have hs : (((1 : ℝ) / 2 : ℂ) • quadOp X_T) + (((-(1 : ℝ) / 2) : ℂ) • quadOp X_T) = 0 := by rw [← add_smul]; norm_num
      unfold matExp; rw [← Matrix.exp_add_of_commute _ _ hc, hs, NormedSpace.exp_zero]
    have hL_lin : L.foldr (fun a acc => majorana a * acc) 1 =
        (L.map fun a => (Pi.single a (1 : ℂ) : MajoranaIdx T k₀ → ℂ)).foldr (fun c acc => linMajorana c * acc) 1 := by
      induction L with
      | nil => simp
      | cons a t ih => simp only [List.foldr_cons, List.map_cons, ih, show linMajorana (Pi.single a (1 : ℂ)) = majorana a by simp [linMajorana, Pi.single_apply]]
    have hcyc : ((majoranaMonomial (liftModes hKT I))ᴴ * (Ω₀ * L.foldr (fun a acc => majorana a * acc) 1 * Ω₀)).trace =
        (gibbsUnnorm β sys.H0).trace *
          (gibbsState 1 (quadOp X_T) *
            ((matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_T) * L.foldr (fun a acc => majorana a * acc) 1 * Ω₀) *
              (majoranaMonomial (liftModes hKT I))ᴴ)).trace := by
      rw [← hρ₀_eq, gibbsState, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      rw [← mul_assoc ((gibbsUnnorm β sys.H0).trace), mul_inv_cancel₀ hZ0_ne, one_mul, ← hΩ₀_sq]
      calc ((majoranaMonomial (liftModes hKT I))ᴴ * (Ω₀ * L.foldr (fun a acc => majorana a * acc) 1 * Ω₀)).trace
          = ((Ω₀ * L.foldr (fun a acc => majorana a * acc) 1 * Ω₀) * (majoranaMonomial (liftModes hKT I))ᴴ).trace :=
            Matrix.trace_mul_comm _ _
        _ = (Ω₀ * (L.foldr (fun a acc => majorana a * acc) 1 * Ω₀ * (majoranaMonomial (liftModes hKT I))ᴴ)).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((Ω₀ * (matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_T) * Ω₀)) *
              (L.foldr (fun a acc => majorana a * acc) 1 * Ω₀ * (majoranaMonomial (liftModes hKT I))ᴴ)).trace := by
            have h1 : Ω₀ * (matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_T) * Ω₀) = Ω₀ := by rw [hΩ_inv, Matrix.mul_one]
            rw [h1]
        _ = (Ω₀ * Ω₀ * (matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_T) * L.foldr (fun a acc => majorana a * acc) 1 * Ω₀ *
              (majoranaMonomial (liftModes hKT I))ᴴ)).trace := by
            have hcomm : Ω₀ * matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_T) = matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_T) * Ω₀ := by
              rw [hΩ₀_eq]
              have hc : Commute (((-(1 : ℝ) / 2) : ℂ) • quadOp X_T) (((1 : ℝ) / 2 : ℂ) • quadOp X_T) :=
                ((Commute.refl _).smul_left _).smul_right _
              unfold matExp; rw [← Matrix.exp_add_of_commute _ _ hc, add_comm, Matrix.exp_add_of_commute _ _ hc.symm]
            have h1 : Ω₀ * (matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_T) * Ω₀) =
                (Ω₀ * Ω₀) * matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_T) := by
              calc Ω₀ * (matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_T) * Ω₀)
                  = (Ω₀ * matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_T)) * Ω₀ := (Matrix.mul_assoc ..).symm
                _ = matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_T) * (Ω₀ * Ω₀) := by rw [hcomm, Matrix.mul_assoc]
                _ = (Ω₀ * Ω₀) * matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_T) := by
                    rw [← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc]
            rw [h1]; simp only [Matrix.mul_assoc]
    rw [hcyc]; congr 1
    have hconj : matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_T) * L.foldr (fun a acc => majorana a * acc) 1 * Ω₀ =
        (L.map fun a => (Pi.single a (1 : ℂ) : MajoranaIdx T k₀ → ℂ) ᵥ* matExp (((-(1 : ℝ) / 2) : ℂ) • X_T)).foldr
          (fun c acc => linMajorana c * acc) 1 := by
      rw [hL_lin, hΩ₀_eq, show ((-(1 : ℝ) / 2) : ℂ) = -((1 : ℝ) / 2 : ℂ) by push_cast; ring,
        quadOp_conj_foldr_linMajorana hXT_skew ((1 : ℝ) / 2 : ℂ), List.map_map]
      rfl
    have hfold_app : ∀ (l₁ l₂ : List (MajoranaIdx T k₀ → ℂ)),
        l₁.foldr (fun c acc => linMajorana c * acc) 1 * l₂.foldr (fun c acc => linMajorana c * acc) 1 =
        (l₁ ++ l₂).foldr (fun c acc => linMajorana c * acc) 1 := fun l₁ l₂ => by
      induction l₁ with
      | nil => simp
      | cons x xs ih => simp only [List.foldr_cons, List.cons_append, Matrix.mul_assoc, ih]
    rw [hconj, majoranaMonomial_conjTranspose_eq_foldr_l (liftModes hKT I), hfold_app, hWick_T]
    rw [majoranaOrderedList_liftModes_eq hKT I, ← List.map_reverse, List.map_map]; rfl
  -- Helper: `pfaffianList` depends only on strictly upper-triangular contractions `i < j`.
  have hpf_congr_upper : ∀ {κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂]
      (W₁ : Matrix κ₁ κ₁ ℂ) (W₂ : Matrix κ₂ κ₂ ℂ)
      (n : ℕ) (L₁ : List (κ₁ → ℂ)) (L₂ : List (κ₂ → ℂ))
      (h1 : L₁.length = n) (h2 : L₂.length = n),
      (∀ (i j : ℕ) (hi : i < n) (hj : j < n), i < j →
        L₁[i]'(h1 ▸ hi) ⬝ᵥ (W₁ *ᵥ L₁[j]'(h1 ▸ hj)) =
        L₂[i]'(h2 ▸ hi) ⬝ᵥ (W₂ *ᵥ L₂[j]'(h2 ▸ hj))) →
      pfaffianList W₁ L₁ = pfaffianList W₂ L₂ := by
    intro κ₁ κ₂ _ _ W₁ W₂ n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro L₁ L₂ h1 h2 hpair
      cases L₁ with
      | nil =>
        cases L₂ with
        | nil => simp [pfaffianList]
        | cons _ _ => simp at h1 h2; omega
      | cons c₁ cs₁ =>
        cases L₂ with
        | nil => simp at h1 h2; omega
        | cons c₂ cs₂ =>
          rw [pfaffianList, pfaffianList]
          have hlen_cs : cs₁.length = cs₂.length := by simp at h1 h2; omega
          refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro k _; exact ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro j _
            have h0j : c₁ ⬝ᵥ (W₁ *ᵥ cs₁[j.1]'j.2) = c₂ ⬝ᵥ (W₂ *ᵥ cs₂[j.1]'(by omega)) := by
              have h := hpair 0 (j.1 + 1) (by simp at h1; omega) (by simp at h1; omega) (by omega)
              simpa using h
            have hlt : (cs₁.eraseIdx j.1).length < n := by
              rw [List.length_eraseIdx_of_lt j.2]; simp at h1; omega
            have hrec : pfaffianList W₁ (cs₁.eraseIdx j.1) = pfaffianList W₂ (cs₂.eraseIdx j.1) := by
              apply ih (cs₁.eraseIdx j.1).length hlt _ _ rfl
                (by rw [List.length_eraseIdx_of_lt j.2, List.length_eraseIdx_of_lt (by omega), hlen_cs])
              intro i k hi hk hik
              have hlen_e : (cs₁.eraseIdx j.1).length = cs₁.length - 1 := List.length_eraseIdx_of_lt j.2
              by_cases hij : i < j.1 <;> by_cases hkj : k < j.1
              · rw [List.getElem_eraseIdx, dif_pos hij, List.getElem_eraseIdx, dif_pos hkj,
                  List.getElem_eraseIdx, dif_pos hij, List.getElem_eraseIdx, dif_pos hkj]
                have h := hpair (i + 1) (k + 1) (by simp at h1; omega) (by simp at h1; omega) (by omega)
                simpa using h
              · rw [List.getElem_eraseIdx, dif_pos hij, List.getElem_eraseIdx, dif_neg hkj,
                  List.getElem_eraseIdx, dif_pos hij, List.getElem_eraseIdx, dif_neg hkj]
                have h := hpair (i + 1) (k + 2) (by simp at h1; omega) (by simp at h1; omega) (by omega)
                simpa using h
              · omega
              · rw [List.getElem_eraseIdx, dif_neg hij, List.getElem_eraseIdx, dif_neg hkj,
                  List.getElem_eraseIdx, dif_neg hij, List.getElem_eraseIdx, dif_neg hkj]
                have h := hpair (i + 2) (k + 2) (by simp at h1; omega) (by simp at h1; omega) (by omega)
                simpa using h
            simp only [Fin.getElem_fin] at h0j ⊢
            rw [h0j, hrec]
  -- Evaluate RHS trace = `∑ A, gradedSign A * pfaffianList C (sublist L Aᶜ) * pfaffianList W_KK (B_shifted_A ++ L_K)`
  have hRHS_tr : ((majoranaMonomial I)ᴴ * (CFC.sqrt ρK₀ * dilationOp B C L * CFC.sqrt ρK₀)).trace =
      ∑ A : Finset (Fin L.length),
        gradedSign A * pfaffianList C ((sublistFinset L Aᶜ).map fun a => Pi.single a (1 : ℂ)) *
          pfaffianList W_KK
            (((sublistFinset L A).map fun a => (B a) ᵥ* matExp (((-(1 : ℝ) / 2) : ℂ) • X_K)) ++
             ((majoranaOrderedList I).reverse.map fun u => Pi.single u (1 : ℂ))) := by
    let ΩK := matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X_K)
    have hΩK_sq : ΩK * ΩK = gibbsUnnorm 1 (quadOp X_K) := by
      have hc : Commute (((-(1 : ℝ) / 2) : ℂ) • quadOp X_K) (((-(1 : ℝ) / 2) : ℂ) • quadOp X_K) := Commute.refl _
      have hs : (((-(1 : ℝ) / 2) : ℂ) • quadOp X_K) + (((-(1 : ℝ) / 2) : ℂ) • quadOp X_K) = -quadOp X_K := by
        rw [← add_smul]; norm_num
      unfold ΩK gibbsUnnorm matExp; rw [← Matrix.exp_add_of_commute _ _ hc, hs]
      congr 1; simp [neg_one_smul]
    have hΩK_inv : matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_K) * ΩK = 1 := by
      have hc : Commute (((1 : ℝ) / 2 : ℂ) • quadOp X_K) (((-(1 : ℝ) / 2) : ℂ) • quadOp X_K) :=
        ((Commute.refl _).smul_left _).smul_right _
      have hs : (((1 : ℝ) / 2 : ℂ) • quadOp X_K) + (((-(1 : ℝ) / 2) : ℂ) • quadOp X_K) = 0 := by rw [← add_smul]; norm_num
      unfold ΩK matExp; rw [← Matrix.exp_add_of_commute _ _ hc, hs, NormedSpace.exp_zero]
    have hΩK_comm : ΩK * matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_K) = matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_K) * ΩK := by
      have hc : Commute (((-(1 : ℝ) / 2) : ℂ) • quadOp X_K) (((1 : ℝ) / 2 : ℂ) • quadOp X_K) :=
        ((Commute.refl _).smul_left _).smul_right _
      unfold ΩK matExp; rw [← Matrix.exp_add_of_commute _ _ hc, add_comm, Matrix.exp_add_of_commute _ _ hc.symm]
    have hsc_ZK : ((Real.sqrt Z_K : ℝ) : ℂ)⁻¹ * ((Real.sqrt Z_K : ℝ) : ℂ)⁻¹ = ((gibbsUnnorm 1 (quadOp X_K)).trace)⁻¹ := by
      rw [hZK_eq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hZK_pos.1)]
    have hcycK : ∀ X : ClOp K k₀,
        ((majoranaMonomial I)ᴴ * (CFC.sqrt ρK₀ * X * CFC.sqrt ρK₀)).trace =
          (gibbsState 1 (quadOp X_K) *
            ((matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_K) * X * ΩK) * (majoranaMonomial I)ᴴ)).trace := fun X => by
      simp only [hsqrtK, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsc_ZK, gibbsState,
        Matrix.trace_smul, smul_eq_mul, ← hΩK_sq]
      congr 1
      calc ((majoranaMonomial I)ᴴ * (ΩK * X * ΩK)).trace
          = ((ΩK * X * ΩK) * (majoranaMonomial I)ᴴ).trace := Matrix.trace_mul_comm _ _
        _ = ((ΩK * (matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_K) * ΩK)) * (X * ΩK * (majoranaMonomial I)ᴴ)).trace := by
            have h1 : ΩK * (matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_K) * ΩK) = ΩK := by rw [hΩK_inv, Matrix.mul_one]
            rw [h1]; simp only [Matrix.mul_assoc]
        _ = (ΩK * ΩK * ((matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_K) * X * ΩK) * (majoranaMonomial I)ᴴ)).trace := by
            have h1 : ΩK * (matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_K) * ΩK) =
                (ΩK * ΩK) * matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_K) := by
              calc ΩK * (matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_K) * ΩK)
                  = (ΩK * matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_K)) * ΩK := (Matrix.mul_assoc ..).symm
                _ = matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_K) * (ΩK * ΩK) := by rw [hΩK_comm, Matrix.mul_assoc]
                _ = (ΩK * ΩK) * matExp (((1 : ℝ) / 2 : ℂ) • quadOp X_K) := by
                    rw [← Matrix.mul_assoc, ← hΩK_comm, Matrix.mul_assoc, ← hΩK_comm, Matrix.mul_assoc]
            rw [h1]; simp only [Matrix.mul_assoc]
    rw [hcycK]; unfold dilationOp
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul]
    apply Finset.sum_congr rfl; intro A _
    congr 1
    have hfold_B : ∀ (l : List (MajoranaIdx T k₀)),
        l.foldr (fun a acc => ∑ u : MajoranaIdx K k₀, B a u • (majorana u * acc)) 1 =
        (l.map fun a => B a).foldr (fun c acc => linMajorana c * acc) 1 := fun l => by
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.foldr_cons, List.map_cons, ih, linMajorana, Matrix.sum_mul, Matrix.smul_mul]
    have hfold_appK : ∀ (l₁ l₂ : List (MajoranaIdx K k₀ → ℂ)),
        l₁.foldr (fun c acc => linMajorana c * acc) 1 * l₂.foldr (fun c acc => linMajorana c * acc) 1 =
        (l₁ ++ l₂).foldr (fun c acc => linMajorana c * acc) 1 := fun l₁ l₂ => by
      induction l₁ with
      | nil => simp
      | cons x xs ih => simp only [List.foldr_cons, List.cons_append, Matrix.mul_assoc, ih]
    rw [hfold_B, show ΩK = matExp ((-((1 : ℝ) / 2 : ℂ)) • quadOp X_K) by unfold ΩK; congr 2; push_cast; ring,
      quadOp_conj_foldr_linMajorana hXK_skew ((1 : ℝ) / 2 : ℂ),
      majoranaMonomial_conjTranspose_eq_foldr_l I, hfold_appK, hWick_K]
    dsimp only [W_KK]; rw [hWK_eq, List.map_map]
    congr 1; congr 1; apply List.map_congr_left; intro a _
    simp only [Function.comp_apply]; congr 2; push_cast; ring; rfl
  -- Now match LHS and RHS using `pfaffianList_add` on `MajoranaIdx T k₀ ⊕ MajoranaIdx K k₀`!
  rw [hLHS_tr, hRHS_tr]; congr 1
  -- Matrix identities for upper-triangular blocks
  have hWTT_conj : matExp (((-(1 : ℝ) / 2) : ℂ) • X_T) * W_TT * (matExp (((-(1 : ℝ) / 2) : ℂ) • X_T))ᵀ = W_TT := by
    have htr : (matExp (((-(1 : ℝ) / 2) : ℂ) • X_T))ᵀ = matExp (((1 : ℝ) / 2 : ℂ) • X_T) := by
      rw [matExp_transpose_eq, Matrix.transpose_smul, hXT_skew, smul_neg, ← neg_smul]; congr 2; push_cast; ring
    have hinv : matExp (((-(1 : ℝ) / 2) : ℂ) • X_T) * matExp (((1 : ℝ) / 2 : ℂ) • X_T) = 1 := by
      have hc : Commute (((-(1 : ℝ) / 2) : ℂ) • X_T) (((1 : ℝ) / 2 : ℂ) • X_T) :=
        ((Commute.refl _).smul_left _).smul_right _
      have hs : (((-(1 : ℝ) / 2) : ℂ) • X_T) + (((1 : ℝ) / 2 : ℂ) • X_T) = 0 := by rw [← add_smul]; norm_num
      unfold matExp; rw [← Matrix.exp_add_of_commute _ _ hc, hs, NormedSpace.exp_zero]
    have hcomm : W_TT * matExp (((1 : ℝ) / 2 : ℂ) • X_T) = matExp (((1 : ℝ) / 2 : ℂ) • X_T) * W_TT := by
      have hcE : Commute (1 + E_T) (matExp (((1 : ℝ) / 2 : ℂ) • X_T)) := by
        have hc : Commute (-X_T) (((1 : ℝ) / 2 : ℂ) • X_T) := ((Commute.refl X_T).smul_right _).neg_left
        have hce : Commute E_T (matExp (((1 : ℝ) / 2 : ℂ) • X_T)) := by
          unfold E_T matExp
          rw [Commute, SemiconjBy, ← Matrix.exp_add_of_commute _ _ hc, add_comm, Matrix.exp_add_of_commute _ _ hc.symm]
        exact (Commute.one_left _).add_left hce
      simp only [W_TT, Matrix.smul_mul, Matrix.mul_smul]; congr 1
      calc (1 + E_T)⁻¹ * matExp (((1 : ℝ) / 2 : ℂ) • X_T)
          = (1 + E_T)⁻¹ * (matExp (((1 : ℝ) / 2 : ℂ) • X_T) * (1 + E_T)) * (1 + E_T)⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h1ET_det, Matrix.mul_one]
        _ = (1 + E_T)⁻¹ * ((1 + E_T) * matExp (((1 : ℝ) / 2 : ℂ) • X_T)) * (1 + E_T)⁻¹ := by rw [← hcE.eq]
        _ = matExp (((1 : ℝ) / 2 : ℂ) • X_T) * (1 + E_T)⁻¹ := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1ET_det, Matrix.one_mul]
    rw [htr, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hSTT_eq : matExp (((-(1 : ℝ) / 2) : ℂ) • X_T) * W_TT = S_TT := by
    simp only [W_TT, S_TT, Matrix.mul_smul, Matrix.smul_mul]
  have hWKK_conj : matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) * W_KK * (matExp (((-(1 : ℝ) / 2) : ℂ) • X_K))ᵀ = W_KK := by
    have htr : (matExp (((-(1 : ℝ) / 2) : ℂ) • X_K))ᵀ = matExp (((1 : ℝ) / 2 : ℂ) • X_K) := by
      rw [matExp_transpose_eq, Matrix.transpose_smul, hXK_skew, smul_neg, ← neg_smul]; congr 2; push_cast; ring
    have hinv : matExp (((-(1 : ℝ) / 2) : ℂ) • X_K) * matExp (((1 : ℝ) / 2 : ℂ) • X_K) = 1 := by
      have hc : Commute (((-(1 : ℝ) / 2) : ℂ) • X_K) (((1 : ℝ) / 2 : ℂ) • X_K) :=
        ((Commute.refl _).smul_left _).smul_right _
      have hs : (((-(1 : ℝ) / 2) : ℂ) • X_K) + (((1 : ℝ) / 2 : ℂ) • X_K) = 0 := by rw [← add_smul]; norm_num
      unfold matExp; rw [← Matrix.exp_add_of_commute _ _ hc, hs, NormedSpace.exp_zero]
    have hcomm : W_KK * matExp (((1 : ℝ) / 2 : ℂ) • X_K) = matExp (((1 : ℝ) / 2 : ℂ) • X_K) * W_KK := by
      dsimp only [W_KK]; rw [← hWK_eq]
      have hcE : Commute (1 + matExp (-X_K)) (matExp (((1 : ℝ) / 2 : ℂ) • X_K)) := by
        have hc : Commute (-X_K) (((1 : ℝ) / 2 : ℂ) • X_K) := ((Commute.refl X_K).smul_right _).neg_left
        have hce : Commute (matExp (-X_K)) (matExp (((1 : ℝ) / 2 : ℂ) • X_K)) := by
          unfold matExp
          rw [Commute, SemiconjBy, ← Matrix.exp_add_of_commute _ _ hc, add_comm, Matrix.exp_add_of_commute _ _ hc.symm]
        exact (Commute.one_left _).add_left hce
      simp only [Matrix.smul_mul, Matrix.mul_smul]; congr 1
      calc (1 + matExp (-X_K))⁻¹ * matExp (((1 : ℝ) / 2 : ℂ) • X_K)
          = (1 + matExp (-X_K))⁻¹ * (matExp (((1 : ℝ) / 2 : ℂ) • X_K) * (1 + matExp (-X_K))) * (1 + matExp (-X_K))⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h1EK_det, Matrix.mul_one]
        _ = (1 + matExp (-X_K))⁻¹ * ((1 + matExp (-X_K)) * matExp (((1 : ℝ) / 2 : ℂ) • X_K)) * (1 + matExp (-X_K))⁻¹ := by rw [← hcE.eq]
        _ = matExp (((1 : ℝ) / 2 : ℂ) • X_K) * (1 + matExp (-X_K))⁻¹ := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1EK_det, Matrix.one_mul]
    rw [htr, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hBSK_eq : B * S_K = S_TK := by
    have hdet : IsUnit S_K.det := (Matrix.isUnit_iff_isUnit_det S_K).mp hSK_pd.isUnit
    simp only [B, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  -- Define `M₁, M₂` on `MajoranaIdx T k₀ ⊕ MajoranaIdx K k₀`
  have hsingle_dot : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (a b : ι),
      (Pi.single a (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single b (1 : ℂ)) = M a b := fun M a b => by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  let α := MajoranaIdx T k₀ ⊕ MajoranaIdx K k₀
  let M₁ : Matrix α α ℂ := Matrix.of fun x y => match x, y with
    | Sum.inl a, Sum.inl b => (B * W_KK * Bᵀ) a b
    | Sum.inl a, Sum.inr u => S_TK a u
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr u, Sum.inr v => W_KK u v
  let M₂ : Matrix α α ℂ := Matrix.of fun x y => match x, y with
    | Sum.inl a, Sum.inl b => C a b
    | _, _ => 0
  let LK : List (MajoranaIdx K k₀) := (majoranaOrderedList I).reverse
  let xs : List α := L.map Sum.inl ++ LK.map Sum.inr
  let xsV : List (α → ℂ) := xs.map fun x => Pi.single x (1 : ℂ)
  -- Step A: `pfaffianList W_TT (L_shift ++ LK_lifted) = pfaffianList (M₁ + M₂) xsV`
  have hStepA :
      pfaffianList W_TT
        ((L.map fun a => (Pi.single a (1 : ℂ) : MajoranaIdx T k₀ → ℂ) ᵥ* matExp (((-(1 : ℝ) / 2) : ℂ) • X_T)) ++
         (LK.map fun u => Pi.single (liftMode hKT u) (1 : ℂ))) =
      pfaffianList (M₁ + M₂) xsV := by
    apply hpf_congr_upper W_TT (M₁ + M₂) (L.length + LK.length) _ _ (by simp) (by simp [xsV, xs])
    intro i j hi hj hij
    have hRHS_ij : xsV[i]'(by simp [xsV, xs]; omega) ⬝ᵥ ((M₁ + M₂) *ᵥ xsV[j]'(by simp [xsV, xs]; omega)) =
        (M₁ + M₂) (xs[i]'(by simp [xs]; omega)) (xs[j]'(by simp [xs]; omega)) := by
      simp only [xsV, List.getElem_map]; exact hsingle_dot (M₁ + M₂) _ _
    rw [hRHS_ij]
    by_cases hiL : i < L.length <;> by_cases hjL : j < L.length
    · have hxi : xs[i]'(by simp [xs]; omega) = Sum.inl (L[i]'hiL) := by
        simp only [xs]; rw [List.getElem_append_left (by rw [List.length_map]; exact hiL), List.getElem_map]
      have hxj : xs[j]'(by simp [xs]; omega) = Sum.inl (L[j]'hjL) := by
        simp only [xs]; rw [List.getElem_append_left (by rw [List.length_map]; exact hjL), List.getElem_map]
      rw [hxi, hxj, List.getElem_append_left (by simp only [List.length_map]; exact hiL),
        List.getElem_append_left (by simp only [List.length_map]; exact hjL)]
      simp only [List.getElem_map, Matrix.add_apply, M₁, M₂, Matrix.of_apply]
      have hCadd : (B * W_KK * Bᵀ) (L[i]'hiL) (L[j]'hjL) + C (L[i]'hiL) (L[j]'hjL) = W_TT (L[i]'hiL) (L[j]'hjL) := by
        simp [C]
      rw [hCadd]; conv_rhs => rw [← hWTT_conj]
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply, Matrix.transpose_apply,
        Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _; ring
    · have hxi : xs[i]'(by simp [xs]; omega) = Sum.inl (L[i]'hiL) := by
        simp only [xs]; rw [List.getElem_append_left (by rw [List.length_map]; exact hiL), List.getElem_map]
      have hxj : xs[j]'(by simp [xs]; omega) = Sum.inr (LK[j - L.length]'(by omega)) := by
        simp only [xs]; rw [List.getElem_append_right (by rw [List.length_map]; omega), List.getElem_map]
        simp only [List.length_map]
      rw [hxi, hxj, List.getElem_append_left (by simp only [List.length_map]; exact hiL),
        List.getElem_append_right (by simp only [List.length_map]; omega)]
      simp only [List.length_map, List.getElem_map, Matrix.add_apply, M₁, M₂, Matrix.of_apply, add_zero]
      have hS : S_TK (L[i]'hiL) (LK[j - L.length]'(by omega)) =
          (matExp (((-(1 : ℝ) / 2) : ℂ) • X_T) * W_TT) (L[i]'hiL) (liftMode hKT (LK[j - L.length]'(by omega))) := by
        rw [hSTT_eq]
      rw [hS]
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply,
        Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · omega
    · have hxi : xs[i]'(by simp [xs]; omega) = Sum.inr (LK[i - L.length]'(by omega)) := by
        simp only [xs]; rw [List.getElem_append_right (by rw [List.length_map]; omega), List.getElem_map]
        simp only [List.length_map]
      have hxj : xs[j]'(by simp [xs]; omega) = Sum.inr (LK[j - L.length]'(by omega)) := by
        simp only [xs]; rw [List.getElem_append_right (by rw [List.length_map]; omega), List.getElem_map]
        simp only [List.length_map]
      rw [hxi, hxj, List.getElem_append_right (by simp only [List.length_map]; omega),
        List.getElem_append_right (by simp only [List.length_map]; omega)]
      simp only [List.length_map, List.getElem_map, Matrix.add_apply, M₁, M₂, Matrix.of_apply, add_zero]
      simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hW_eq : W_KK (LK[i - L.length]'(by omega)) (LK[j - L.length]'(by omega)) =
          W_TT (liftMode hKT (LK[i - L.length]'(by omega))) (liftMode hKT (LK[j - L.length]'(by omega))) := by
        simp only [W_KK, G_KK, G_TT, Matrix.add_apply, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply]
        by_cases h1 : LK[i - L.length]'(by omega) = LK[j - L.length]'(by omega)
        · have h2 : liftMode hKT (LK[i - L.length]'(by omega)) = liftMode hKT (LK[j - L.length]'(by omega)) :=
            congrArg (liftMode hKT) h1
          simp only [h1, h2, ↓reduceIte]; ring
        · have h2 : liftMode hKT (LK[i - L.length]'(by omega)) ≠ liftMode hKT (LK[j - L.length]'(by omega)) :=
            fun h => h1 (hlift_inj h)
          simp only [h1, h2, ↓reduceIte]; ring
      rw [hW_eq]
  rw [hStepA, pfaffianList_add M₁ M₂ xsV]
  -- Step B: Only subsets `A' : Finset (Fin xsV.length)` containing all `j ≥ L.length` have nonzero `pfaffianList M₂ (sublistFinset xsV A'ᶜ)`.
  have hM2_zero_of_inr : ∀ (l : List (α → ℂ)),
      (∃ u : MajoranaIdx K k₀, (Pi.single (Sum.inr u) (1 : ℂ) : α → ℂ) ∈ l) →
      pfaffianList M₂ l = 0 := by
    have haux : ∀ (n : ℕ) (l : List (α → ℂ)), l.length = n →
        (∃ v ∈ l, ∀ w, v ⬝ᵥ (M₂ *ᵥ w) = 0 ∧ w ⬝ᵥ (M₂ *ᵥ v) = 0) →
        pfaffianList M₂ l = 0 := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro l hlen ⟨v, hvl, hv0⟩
        cases l with
        | nil => simp at hvl
        | cons c₀ cs =>
          rw [pfaffianList]
          rcases List.mem_cons.mp hvl with rfl | hvcs
          · exact Finset.sum_eq_zero fun j _ => by rw [(hv0 _).1, mul_zero, zero_mul]
          · apply Finset.sum_eq_zero; intro j _
            simp only [Fin.getElem_fin]
            by_cases heq : cs[j.1]'j.2 = v
            · rw [heq, (hv0 c₀).2, mul_zero, zero_mul]
            · have hv_er : v ∈ cs.eraseIdx j.1 := by
                rcases List.getElem_of_mem hvcs with ⟨i, hi, rfl⟩
                have hij : i ≠ j.1 := fun h => heq (by subst h; rfl)
                rcases lt_or_gt_of_ne hij with hlt | hgt
                · have h1 : (cs.eraseIdx j.1)[i]'(by rw [List.length_eraseIdx_of_lt j.2]; omega) = cs[i] := by
                    rw [List.getElem_eraseIdx, dif_pos hlt]
                  rw [← h1]; exact List.getElem_mem _
                · have h1 : (cs.eraseIdx j.1)[i - 1]'(by rw [List.length_eraseIdx_of_lt j.2]; omega) = cs[i] := by
                    rw [List.getElem_eraseIdx, dif_neg (by omega)]; congr 1; omega
                  rw [← h1]; exact List.getElem_mem _
              have hlt : (cs.eraseIdx j.1).length < n := by
                rw [List.length_eraseIdx_of_lt j.2]; simp at hlen; omega
              rw [ih _ hlt (cs.eraseIdx j.1) rfl ⟨v, hv_er, hv0⟩, mul_zero]
    intro l ⟨u, hu⟩
    have hM2_l : ∀ y : α, M₂ (Sum.inr u) y = 0 := fun y => by cases y <;> rfl
    have hM2_r : ∀ x : α, M₂ x (Sum.inr u) = 0 := fun x => by cases x <;> rfl
    refine haux l.length l rfl ⟨Pi.single (Sum.inr u) 1, hu, fun w => ⟨?_, ?_⟩⟩
    · simp [dotProduct, Matrix.mulVec, Pi.single_apply, hM2_l]
    · simp [dotProduct, Matrix.mulVec, Pi.single_apply, hM2_r]
  -- Bijection between `A : Finset (Fin L.length)` and `A' = {i < L.length | i ∈ A} ∪ {j ≥ L.length}`
  have hxsV_len : xsV.length = L.length + LK.length := by simp [xsV, xs]
  let liftA : Finset (Fin L.length) → Finset (Fin xsV.length) := fun A =>
    Finset.univ.filter fun j => if h : j.1 < L.length then (⟨j.1, h⟩ : Fin L.length) ∈ A else True
  have hsum_restrict :
      ∑ A' : Finset (Fin xsV.length),
        gradedSign A' * pfaffianList M₁ (sublistFinset xsV A') * pfaffianList M₂ (sublistFinset xsV A'ᶜ) =
      ∑ A ∈ Finset.univ.image liftA,
        gradedSign A * pfaffianList M₁ (sublistFinset xsV A) * pfaffianList M₂ (sublistFinset xsV Aᶜ) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro A' _ hnot
    have hex : ∃ j : Fin xsV.length, L.length ≤ j.1 ∧ j ∉ A' := by
      by_contra hall; push Not at hall
      let A0 : Finset (Fin L.length) := Finset.univ.filter fun i => (⟨i.1, by omega⟩ : Fin xsV.length) ∈ A'
      apply hnot; rw [Finset.mem_image]; refine ⟨A0, Finset.mem_univ _, ?_⟩
      ext j; simp only [liftA, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : j.1 < L.length
      · simp [hj, A0]
      · simp [hj]; exact hall j (by omega)
    rcases hex with ⟨j, hjge, hjnot⟩
    have hjc : j ∈ A'ᶜ := Finset.mem_compl.mpr hjnot
    have hmem : xsV[j.1]'j.2 ∈ sublistFinset xsV A'ᶜ := by
      unfold sublistFinset
      rw [List.mem_filterMap]
      exact ⟨j, List.mem_finRange j, by simp [hjc]⟩
    have hval : xsV[j.1]'j.2 = Pi.single (Sum.inr (LK[j.1 - L.length]'(by omega))) (1 : ℂ) := by
      simp only [xsV, xs, List.getElem_map]
      rw [List.getElem_append_right (by rw [List.length_map]; exact hjge), List.getElem_map]
      simp only [List.length_map]
    rw [hM2_zero_of_inr _ ⟨LK[j.1 - L.length]'(by omega), hval ▸ hmem⟩, mul_zero]
  rw [hsum_restrict]
  have hliftA_inj : Function.Injective liftA := by
    intro A₁ A₂ heq
    ext i
    have h1 := Finset.ext_iff.mp heq ⟨i.1, by omega⟩
    simpa [liftA, i.2] using h1
  rw [Finset.sum_image (fun _ _ _ _ h => hliftA_inj h)]
  apply Finset.sum_congr rfl; intro A _
  -- Step C: Match each summand for `A`!
  have hsub_compl : sublistFinset xsV (liftA A)ᶜ =
      (sublistFinset L Aᶜ).map fun a => (Pi.single (Sum.inl a) (1 : ℂ) : α → ℂ) := by
    have htake_eq : (List.finRange xsV.length).take L.length =
        (List.finRange L.length).map fun j => ⟨j.1, by omega⟩ := by
      apply List.ext_getElem (by simp; omega)
      intro k hk1 hk2; ext; simp [List.getElem_take, List.getElem_finRange]
    have htake : ((List.finRange xsV.length).take L.length).filterMap
        (fun i => if i ∈ (liftA A)ᶜ then some (xsV[i.1]'i.2) else none) =
        (sublistFinset L Aᶜ).map fun a => (Pi.single (Sum.inl a) (1 : ℂ) : α → ℂ) := by
      unfold sublistFinset
      rw [htake_eq, List.filterMap_map, List.map_filterMap]
      congr 1; funext j
      have hmem : (⟨j.1, by omega⟩ : Fin xsV.length) ∈ (liftA A)ᶜ ↔ j ∈ Aᶜ := by simp [liftA, j.2]
      have hget : xsV[j.1]'(by omega) = (Pi.single (Sum.inl (L[j.1]'j.2)) (1 : ℂ) : α → ℂ) := by
        simp only [xsV, xs, List.getElem_map]
        rw [List.getElem_append_left (by simp [j.2]), List.getElem_map]
      by_cases h : j ∈ Aᶜ
      · simp only [Function.comp_apply, h, hmem.mpr h, ↓reduceIte, Option.map_some, Fin.getElem_fin, hget]
      · simp only [Function.comp_apply, h, mt hmem.mp h, ↓reduceIte, Option.map_none]
    have htail : ((List.finRange xsV.length).drop L.length).filterMap
        (fun i => if i ∈ (liftA A)ᶜ then some (xsV[i.1]'i.2) else none) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro j hj
      have hge : L.length ≤ j.1 := by
        rcases List.getElem_of_mem hj with ⟨k, hk, rfl⟩
        simp [List.getElem_drop, List.getElem_finRange]
      have hnot : j ∉ (liftA A)ᶜ := by simp [liftA, show ¬ j.1 < L.length by omega]
      simp [hnot]
    unfold sublistFinset
    have hsplit_fr : List.finRange xsV.length = (List.finRange xsV.length).take L.length ++ (List.finRange xsV.length).drop L.length :=
      (List.take_append_drop L.length _).symm
    conv_lhs => rw [hsplit_fr, List.filterMap_append]
    exact (congrArg₂ (· ++ ·) htake htail).trans (List.append_nil _)
  have hM2_eq : pfaffianList M₂ (sublistFinset xsV (liftA A)ᶜ) =
      pfaffianList C ((sublistFinset L Aᶜ).map fun a => Pi.single a (1 : ℂ)) := by
    rw [hsub_compl]
    apply hpf_congr_upper M₂ C (sublistFinset L Aᶜ).length _ _ (by simp) (by simp)
    intro i j hi hj _
    simp only [List.getElem_map, hsingle_dot, M₂, Matrix.of_apply]
  have hsub_A : sublistFinset xsV (liftA A) =
      ((sublistFinset L A).map fun a => (Pi.single (Sum.inl a) (1 : ℂ) : α → ℂ)) ++
      (LK.map fun u => (Pi.single (Sum.inr u) (1 : ℂ) : α → ℂ)) := by
    have htake_eq : (List.finRange xsV.length).take L.length =
        (List.finRange L.length).map fun j => ⟨j.1, by omega⟩ := by
      apply List.ext_getElem (by simp; omega)
      intro k hk1 hk2; ext; simp [List.getElem_take, List.getElem_finRange]
    have htake : ((List.finRange xsV.length).take L.length).filterMap
        (fun i => if i ∈ liftA A then some (xsV[i.1]'i.2) else none) =
        (sublistFinset L A).map fun a => (Pi.single (Sum.inl a) (1 : ℂ) : α → ℂ) := by
      unfold sublistFinset
      rw [htake_eq, List.filterMap_map, List.map_filterMap]
      congr 1; funext j
      have hmem : (⟨j.1, by omega⟩ : Fin xsV.length) ∈ liftA A ↔ j ∈ A := by simp [liftA, j.2]
      have hget : xsV[j.1]'(by omega) = (Pi.single (Sum.inl (L[j.1]'j.2)) (1 : ℂ) : α → ℂ) := by
        simp only [xsV, xs, List.getElem_map]
        rw [List.getElem_append_left (by simp [j.2]), List.getElem_map]
      by_cases h : j ∈ A
      · simp only [Function.comp_apply, h, hmem.mpr h, ↓reduceIte, Option.map_some, Fin.getElem_fin, hget]
      · simp only [Function.comp_apply, h, mt hmem.mp h, ↓reduceIte, Option.map_none]
    have htail : ((List.finRange xsV.length).drop L.length).filterMap
        (fun i => if i ∈ liftA A then some (xsV[i.1]'i.2) else none) =
        LK.map fun u => (Pi.single (Sum.inr u) (1 : ℂ) : α → ℂ) := by
      have hdrop_eq : (List.finRange xsV.length).drop L.length =
          (List.finRange LK.length).map fun j => ⟨L.length + j.1, by omega⟩ := by
        apply List.ext_getElem (by simp; omega)
        intro k hk1 hk2; ext; simp [List.getElem_drop, List.getElem_finRange]
      rw [hdrop_eq, List.filterMap_map]
      have hfm : ((List.finRange LK.length).filterMap
          ((fun i : Fin xsV.length => if i ∈ liftA A then some (xsV[i.1]'i.2) else none) ∘
            fun j : Fin LK.length => (⟨L.length + j.1, by omega⟩ : Fin xsV.length))) =
          (List.finRange LK.length).map fun j => (Pi.single (Sum.inr (LK[j.1]'j.2)) (1 : ℂ) : α → ℂ) := by
        have hstep : ((fun i : Fin xsV.length => if i ∈ liftA A then some (xsV[i.1]'i.2) else none) ∘
            fun j : Fin LK.length => (⟨L.length + j.1, by omega⟩ : Fin xsV.length)) =
            fun j : Fin LK.length => some (Pi.single (Sum.inr (LK[j.1]'j.2)) (1 : ℂ) : α → ℂ) := by
          funext j
          have hmem : (⟨L.length + j.1, by omega⟩ : Fin xsV.length) ∈ liftA A := by
            simp [liftA, show ¬ L.length + j.1 < L.length by omega]
          have hget : xsV[L.length + j.1]'(by omega) = (Pi.single (Sum.inr (LK[j.1]'j.2)) (1 : ℂ) : α → ℂ) := by
            simp only [xsV, xs, List.getElem_map]
            rw [List.getElem_append_right (by simp), List.getElem_map]; simp
          simp only [Function.comp_apply, hmem, ↓reduceIte, hget]
        rw [hstep]
        have hsome_map : ∀ {β γ : Type} (f : β → γ) (l : List β), l.filterMap (fun x => some (f x)) = l.map f := by
          intro β γ f l; induction l with | nil => rfl | cons x xs ih => simp [ih]
        exact hsome_map _ _
      rw [hfm]
      apply List.ext_getElem (by simp)
      intro k hk1 hk2; simp
    unfold sublistFinset
    have hsplit_fr : List.finRange xsV.length = (List.finRange xsV.length).take L.length ++ (List.finRange xsV.length).drop L.length :=
      (List.take_append_drop L.length _).symm
    conv_lhs => rw [hsplit_fr, List.filterMap_append]
    exact congrArg₂ (· ++ ·) htake htail
  have hM1_eq : pfaffianList M₁ (sublistFinset xsV (liftA A)) =
      pfaffianList W_KK
        (((sublistFinset L A).map fun a => (B a) ᵥ* matExp (((-(1 : ℝ) / 2) : ℂ) • X_K)) ++
         (LK.map fun u => Pi.single u (1 : ℂ))) := by
    rw [hsub_A]
    let LA := sublistFinset L A
    change pfaffianList M₁ ((LA.map _) ++ _) = pfaffianList W_KK ((LA.map _) ++ _)
    apply hpf_congr_upper M₁ W_KK (LA.length + LK.length) _ _ (by simp) (by simp)
    intro i j hi hj hij
    by_cases hiA : i < LA.length <;> by_cases hjA : j < LA.length
    · rw [List.getElem_append_left (by simp only [List.length_map]; exact hiA),
        List.getElem_append_left (by simp only [List.length_map]; exact hjA),
        List.getElem_append_left (by simp only [List.length_map]; exact hiA),
        List.getElem_append_left (by simp only [List.length_map]; exact hjA)]
      simp only [List.getElem_map, hsingle_dot, M₁, Matrix.of_apply]
      let EK := matExp (((-(1 : ℝ) / 2) : ℂ) • X_K)
      have hrow : ∀ a : MajoranaIdx T k₀, (B a) ᵥ* EK = (B * EK) a := fun _ => rfl
      have hquad : ∀ a b : MajoranaIdx T k₀,
          ((B * EK) a) ⬝ᵥ (W_KK *ᵥ (B * EK) b) = ((B * EK) * W_KK * (B * EK)ᵀ) a b := fun a b => by
        let M := B * EK
        change M a ⬝ᵥ (W_KK *ᵥ M b) = (M * W_KK * Mᵀ) a b
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring
      rw [hrow, hrow, hquad]
      have hmat : (B * EK) * W_KK * (B * EK)ᵀ = B * W_KK * Bᵀ := by
        rw [Matrix.transpose_mul]
        calc B * EK * W_KK * (EKᵀ * Bᵀ)
            = B * (EK * W_KK * EKᵀ) * Bᵀ := by simp only [Matrix.mul_assoc]
          _ = B * W_KK * Bᵀ := by rw [hWKK_conj]
      rw [hmat]
    · rw [List.getElem_append_left (by simp only [List.length_map]; exact hiA),
        List.getElem_append_right (by simp only [List.length_map]; omega),
        List.getElem_append_left (by simp only [List.length_map]; exact hiA),
        List.getElem_append_right (by simp only [List.length_map]; omega)]
      simp only [List.length_map, List.getElem_map, hsingle_dot, M₁, Matrix.of_apply]
      rw [← hBSK_eq, hSK_eq]
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _; ring
    · omega
    · rw [List.getElem_append_right (by simp only [List.length_map]; omega),
        List.getElem_append_right (by simp only [List.length_map]; omega),
        List.getElem_append_right (by simp only [List.length_map]; omega),
        List.getElem_append_right (by simp only [List.length_map]; omega)]
      simp only [List.length_map, List.getElem_map, hsingle_dot, M₁, Matrix.of_apply]
  rw [hM2_eq, hM1_eq]
  by_cases hEven : Even Aᶜ.card
  · have hgs : gradedSign (liftA A) = gradedSign A := by
      unfold gradedSign
      let S := Finset.univ.filter fun p : Fin xsV.length × Fin xsV.length =>
        p.1 ∈ liftA A ∧ p.2 ∉ liftA A ∧ p.2 < p.1
      let S1 := S.filter fun p => p.1.1 < L.length
      let S2 := S.filter fun p => ¬ p.1.1 < L.length
      have hcard_split : S.card = S1.card + S2.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter, S1, S2]; tauto
        · rw [Finset.disjoint_left]; intro p h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hS1_card : S1.card = (Finset.univ.filter fun p : Fin L.length × Fin L.length =>
          p.1 ∈ A ∧ p.2 ∉ A ∧ p.2 < p.1).card := by
        refine Finset.card_bij (fun p hp =>
          have h1 : p.1.1 < L.length := (Finset.mem_filter.mp hp).2
          have h2 : p.2.1 < L.length := lt_trans (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.2 h1
          (⟨p.1.1, h1⟩, ⟨p.2.1, h2⟩)) ?_ ?_ ?_
        · intro p hp
          have hS := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have h1 : p.1.1 < L.length := (Finset.mem_filter.mp hp).2
          have h2 : p.2.1 < L.length := lt_trans hS.2.2 h1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
          refine ⟨?_, ?_, hS.2.2⟩
          · simpa [liftA, h1] using hS.1
          · simpa [liftA, h2] using hS.2.1
        · intro p₁ hp₁ p₂ hp₂ h
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val h1)) (Fin.ext (by simpa using congrArg Fin.val h2))
        · intro q hq
          have hq' := (Finset.mem_filter.mp hq).2
          refine ⟨(⟨q.1.1, by have := q.1.2; omega⟩, ⟨q.2.1, by have := q.2.2; omega⟩), ?_, by ext <;> rfl⟩
          simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and, liftA, q.1.2, q.2.2,
            ↓reduceDIte, Fin.lt_def]
          exact ⟨⟨hq'.1, hq'.2.1, hq'.2.2⟩, trivial⟩
      have hS2_card : S2.card = LK.length * Aᶜ.card := by
        rw [← Fintype.card_fin LK.length, ← Finset.card_univ, ← Finset.card_product]
        refine Finset.card_bij (fun p hp =>
          have hS := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have h1 : L.length ≤ p.1.1 := by have := (Finset.mem_filter.mp hp).2; omega
          have h2 : p.2.1 < L.length := by
            by_contra hge; exact hS.2.1 (by simp [liftA, hge])
          (⟨p.1.1 - L.length, by have := p.1.2; omega⟩, ⟨p.2.1, h2⟩)) ?_ ?_ ?_
        · intro p hp
          have hS := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have h2 : p.2.1 < L.length := by
            by_contra hge; exact hS.2.1 (by simp [liftA, hge])
          simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_compl]
          simpa [liftA, h2] using hS.2.1
        · intro p₁ hp₁ p₂ hp₂ h
          have h1 : L.length ≤ p₁.1.1 := by have := (Finset.mem_filter.mp hp₁).2; omega
          have h2 : L.length ≤ p₂.1.1 := by have := (Finset.mem_filter.mp hp₂).2; omega
          rcases Prod.mk.inj h with ⟨ha, hb⟩
          have ha' : p₁.1.1 = p₂.1.1 := by have := congrArg Fin.val ha; simp at this; omega
          have hb' : p₁.2.1 = p₂.2.1 := by simpa using congrArg Fin.val hb
          exact Prod.ext (Fin.ext ha') (Fin.ext hb')
        · intro ⟨k, j⟩ hkj
          have hj : j ∉ A := Finset.mem_compl.mp (Finset.mem_product.mp hkj).2
          refine ⟨(⟨L.length + k.1, by have := k.2; omega⟩, ⟨j.1, by have := j.2; omega⟩), ?_, by ext <;> simp⟩
          simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and, liftA,
            show ¬ L.length + k.1 < L.length by omega, j.2, ↓reduceDIte, Fin.lt_def]
          exact ⟨⟨hj, by have := j.2; omega⟩, not_false⟩
      change (-1 : ℂ) ^ S.card = _
      rw [hcard_split, hS1_card, hS2_card, pow_add]
      rcases hEven with ⟨m, hm⟩
      rw [hm, show LK.length * (m + m) = 2 * (LK.length * m) by ring, pow_mul]
      norm_num
    rw [hgs]; ring
  · have hOdd : Odd ((sublistFinset L Aᶜ).map fun a => (Pi.single a (1 : ℂ) : MajoranaIdx T k₀ → ℂ)).length := by
      rw [List.length_map, sublistFinset_length]; exact Nat.not_even_iff_odd.mp hEven
    rw [pfaffianList_odd_zero C _ _ rfl hOdd]; ring

/-! ### 2. Symmetric Time-Ordered Dyson Expansion on `[-β/2, β/2]^m` -/

/-- Symmetric imaginary-time cube `[-β/2, β/2]^m`. -/
noncomputable def symDysonCube (β : ℝ) (m : ℕ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc (-(β / 2)) (β / 2))

/-- Canonical decreasing time-ordering permutation of `s : Fin m → ℝ`.
Whenever `s` is injective, `timeSortPerm s` is the unique permutation `σ` with
`a < b → s (σ b) < s (σ a)`. -/
noncomputable def timeSortPerm {m : ℕ} (s : Fin m → ℝ) : Equiv.Perm (Fin m) :=
  if h : ∃ σ : Equiv.Perm (Fin m), ∀ a b : Fin m, a < b → s (σ b) < s (σ a)
  then Classical.choose h
  else 1

lemma exists_strictAnti_perm_of_injective {m : ℕ} {s : Fin m → ℝ} (hs : Function.Injective s) :
    ∃ σ : Equiv.Perm (Fin m), ∀ a b : Fin m, a < b → s (σ b) < s (σ a) := by
  let S : Finset ℝ := Finset.univ.image s
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective _ hs, Finset.card_fin]
  let eInc : Fin m ≃o S := S.orderIsoOfFin hcard
  let f : Fin m → Fin m := fun i =>
    have hmem : (eInc i.rev : ℝ) ∈ S := (eInc i.rev).2
    Classical.choose (Finset.mem_image.mp hmem)
  have hf_val : ∀ i : Fin m, s (f i) = (eInc i.rev : ℝ) := fun i =>
    (Classical.choose_spec (Finset.mem_image.mp (eInc i.rev).2)).2
  have hf_inj : Function.Injective f := fun a b hab => by
    have h1 : (eInc a.rev : ℝ) = (eInc b.rev : ℝ) := by rw [← hf_val a, ← hf_val b, hab]
    have h2 : a.rev = b.rev := eInc.injective (Subtype.ext h1)
    exact Fin.rev_injective h2
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun a b hab => ?_⟩
  simp only [Equiv.ofBijective_apply, hf_val]
  have hrev : b.rev < a.rev := Fin.rev_lt_rev.mpr hab
  exact eInc.strictMono hrev

lemma strictAnti_perm_unique {m : ℕ} {s : Fin m → ℝ} {σ₁ σ₂ : Equiv.Perm (Fin m)}
    (h₁ : ∀ a b : Fin m, a < b → s (σ₁ b) < s (σ₁ a))
    (h₂ : ∀ a b : Fin m, a < b → s (σ₂ b) < s (σ₂ a)) : σ₁ = σ₂ := by
  let τ : Equiv.Perm (Fin m) := σ₁⁻¹ * σ₂
  have hmono : StrictMono τ := fun a b hab => by
    have hlt : s (σ₂ b) < s (σ₂ a) := h₂ a b hab
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have : b = a := τ.injective heq
      exact ne_of_lt hab this.symm
    · have h1 := h₁ (τ b) (τ a) hgt
      simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
      linarith
  have hid : τ = 1 := by
    have hle : ∀ i : Fin m, i ≤ τ i := by
      cases m with
      | zero => intro i; exact Fin.elim0 i
      | succ m' =>
        intro i
        induction i using Fin.induction with
        | zero => exact Fin.zero_le _
        | succ k ih =>
          have hlt := hmono (Fin.castSucc_lt_succ (i := k))
          exact Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt))
    have hge : ∀ i : Fin m, τ i ≤ i := fun i => by
      by_contra hlt; push Not at hlt
      have hcard_lt : (Finset.univ.filter fun j : Fin m => i < j).card <
          (Finset.univ.filter fun j : Fin m => i < τ j).card := by
        refine Finset.card_lt_card ⟨fun j hj => ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact lt_of_lt_of_le hj (hle j)
        · intro hsub
          have hi : i ∈ Finset.univ.filter fun j : Fin m => i < τ j :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          exact lt_irrefl i (Finset.mem_filter.mp (hsub hi)).2
      have hcard_eq : (Finset.univ.filter fun j : Fin m => i < τ j).card =
          (Finset.univ.filter fun j : Fin m => i < j).card := by
        refine Finset.card_bij (fun j _ => τ j) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        · intro a _ b _ h; exact τ.injective h
        · intro k hk
          refine ⟨τ⁻¹ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [show τ (τ⁻¹ k) = k from Equiv.apply_symm_apply τ k]; exact (Finset.mem_filter.mp hk).2
          · exact Equiv.apply_symm_apply τ k
      omega
    ext i; exact le_antisymm (hge i) (hle i)
  exact eq_of_inv_mul_eq_one hid

lemma timeSortPerm_strictAnti {m : ℕ} {s : Fin m → ℝ} (hs : Function.Injective s) :
    ∀ a b : Fin m, a < b → s (timeSortPerm s b) < s (timeSortPerm s a) := by
  have hex := exists_strictAnti_perm_of_injective hs
  unfold timeSortPerm; rw [dif_pos hex]
  exact Classical.choose_spec hex

lemma timeSortPerm_eq_of_strictAnti {m : ℕ} {s : Fin m → ℝ} {σ : Equiv.Perm (Fin m)}
    (hσ : ∀ a b : Fin m, a < b → s (σ b) < s (σ a)) : timeSortPerm s = σ := by
  have hex : ∃ τ : Equiv.Perm (Fin m), ∀ a b : Fin m, a < b → s (τ b) < s (τ a) := ⟨σ, hσ⟩
  unfold timeSortPerm; rw [dif_pos hex]
  exact strictAnti_perm_unique (Classical.choose_spec hex) hσ

lemma timeSortPerm_comp_perm {m : ℕ} {s : Fin m → ℝ} (hs : Function.Injective s)
    (τ : Equiv.Perm (Fin m)) :
    timeSortPerm (s ∘ τ) = τ⁻¹ * timeSortPerm s := by
  apply timeSortPerm_eq_of_strictAnti
  intro a b hab
  simp only [Function.comp_apply, Equiv.Perm.coe_mul, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  exact timeSortPerm_strictAnti hs a b hab

/-- Order-reversing permutation `i ↦ i.rev` on `Fin m`. -/
def finRevPerm (m : ℕ) : Equiv.Perm (Fin m) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

lemma timeSortPerm_neg {m : ℕ} {s : Fin m → ℝ} (hs : Function.Injective s) :
    timeSortPerm (fun j => -s j) = timeSortPerm s * finRevPerm m := by
  apply timeSortPerm_eq_of_strictAnti
  intro a b hab
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, finRevPerm, Equiv.coe_fn_mk, neg_lt_neg_iff]
  exact timeSortPerm_strictAnti hs b.rev a.rev (Fin.rev_lt_rev.mpr hab)

/-- Simplex of strictly decreasing `m`-tuples in `[-β/2, β/2]` ordered by `σ`. -/
def symDysonSimplex (β : ℝ) {m : ℕ} (σ : Equiv.Perm (Fin m)) : Set (Fin m → ℝ) :=
  {s ∈ symDysonCube β m | ∀ a b : Fin m, a < b → s (σ b) < s (σ a)}

/-- Diagonal of `m`-tuples with a repeated coordinate has Lebesgue measure zero. -/
lemma volume_dyson_diag_zero (m : ℕ) :
    MeasureTheory.volume {s : Fin m → ℝ | ¬ Function.Injective s} = 0 := by
  have hsub : {s : Fin m → ℝ | ¬ Function.Injective s} ⊆
      ⋃ p ∈ (Finset.univ.filter fun p : Fin m × Fin m => p.1 ≠ p.2), {s : Fin m → ℝ | s p.1 = s p.2} := by
    intro s hs
    simp only [Set.mem_setOf_eq, Function.Injective, not_forall] at hs
    rcases hs with ⟨i, j, heq, hne⟩
    exact Set.mem_iUnion₂.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, heq⟩
  refine MeasureTheory.measure_mono_null hsub ?_
  let S : Set (Fin m × Fin m) := (Finset.univ.filter fun p : Fin m × Fin m => p.1 ≠ p.2 : Finset (Fin m × Fin m))
  change MeasureTheory.volume (⋃ p ∈ S, {s : Fin m → ℝ | s p.1 = s p.2}) = 0
  rw [MeasureTheory.measure_biUnion_null_iff (Finset.countable_toSet _)]
  intro p hp
  have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
  let kerH : Submodule ℝ (Fin m → ℝ) := LinearMap.ker
    ({ toFun := fun s : Fin m → ℝ => s p.1 - s p.2
       map_add' := fun x y => by simp; ring
       map_smul' := fun r x => by simp; ring } : (Fin m → ℝ) →ₗ[ℝ] ℝ)
  have hker_eq : {s : Fin m → ℝ | s p.1 = s p.2} = (kerH : Set (Fin m → ℝ)) := by
    ext s; simp [kerH, sub_eq_zero]
  have hker_ne : kerH ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single p.1 (1 : ℝ) : Fin m → ℝ) ∈ kerH := htop ▸ Submodule.mem_top
    have h0 : (Pi.single p.1 (1 : ℝ) : Fin m → ℝ) p.1 - (Pi.single p.1 (1 : ℝ) : Fin m → ℝ) p.2 = 0 := hmem
    simp [Pi.single_apply, Ne.symm hne] at h0
  rw [hker_eq]
  exact MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume kerH hker_ne

/-- Iterated simplex integral `J_m(τ) = ∫_{-β/2}^τ ds_1 ⋯ ∫_{-β/2}^{s_{m-1}} ds_m V(s_1)⋯V(s_m)`. -/
noncomputable def iterSimplexInt {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V_ev : ℝ → Matrix κ κ ℂ) (a : ℝ) : ℕ → ℝ → Matrix κ κ ℂ
  | 0, _ => 1
  | m + 1, τ => ∫ s in a..τ, V_ev s * iterSimplexInt V_ev a m s

/-- Remainder `R_m(τ)` in the iterated FTC Dyson expansion of `F(τ)`. -/
noncomputable def iterSimplexRem {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V_ev F : ℝ → Matrix κ κ ℂ) (a : ℝ) : ℕ → ℝ → Matrix κ κ ℂ
  | 0, τ => F τ
  | m + 1, τ => ∫ s in a..τ, V_ev s * iterSimplexRem V_ev F a m s

/-- **Symmetric Dyson Expansion** on `[-β/2, β/2]^m`:
`gibbsUnnorm β (H₀ + V) = ∑' m, ((-1)^m / m!) • ∫_{[-β/2, β/2]^m} Ω₀ * T(V(s_0)⋯V(s_{m-1})) * Ω₀`. -/
theorem symmetric_dyson_expansion {κ : Type*} [Fintype κ] [DecidableEq κ]
    (H₀ V : Matrix κ κ ℂ) {β : ℝ} (hβ : 0 < β) :
    let Ω₀ := matExp (((-(β / 2) : ℝ) : ℂ) • H₀)
    let V_ev : ℝ → Matrix κ κ ℂ := fun s => matExp ((s : ℂ) • H₀) * V * matExp ((-s : ℂ) • H₀)
    HasSum
      (fun m : ℕ =>
        (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) •
          ∫ s in symDysonCube β m,
            Ω₀ * ((List.finRange m).foldr
              (fun j acc => V_ev (s (timeSortPerm s j)) * acc) 1) * Ω₀)
      (gibbsUnnorm β (H₀ + V)) := by
  intro Ω₀ V_ev
  let a : ℝ := -(β / 2)
  let b : ℝ := β / 2
  have hab : a ≤ b := by simp only [a, b]; linarith
  have hba : b - a = β := by simp only [a, b]; ring
  let F : ℝ → Matrix κ κ ℂ := fun τ =>
    matExp ((τ : ℂ) • H₀) * matExp ((-((τ + β / 2 : ℝ) : ℂ)) • (H₀ + V)) * matExp (((β / 2 : ℝ) : ℂ) • H₀)
  -- Step 1: Derivative of `t ↦ matExp ((t : ℂ) • A)` is `A * matExp ((t : ℂ) • A)` (and `matExp ((t : ℂ) • A) * A`).
  have hExp_deriv : ∀ (A : Matrix κ κ ℂ) (t : ℝ),
      HasDerivAt (fun τ : ℝ => matExp ((τ : ℂ) • A)) (matExp ((t : ℂ) • A) * A) t ∧
      HasDerivAt (fun τ : ℝ => matExp ((τ : ℂ) • A)) (A * matExp ((t : ℂ) • A)) t := by
    intro A t
    have h0 : HasDerivAt (fun h : ℝ => matExp ((h : ℂ) • A)) A 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hrem : Filter.Tendsto (fun h : ℝ => h⁻¹ • (matExp ((h : ℂ) • A) - 1 - (h : ℂ) • A))
          (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        let K : ℝ := ‖A‖ ^ 2 * Real.exp ‖A‖ + 1
        refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε (by positivity)), fun h hh hdist => ?_⟩
        rw [dist_zero_right, Real.norm_eq_abs] at hdist
        have hh_ne : h ≠ 0 := hh
        have hh_le1 : |h| ≤ 1 := le_trans (le_of_lt hdist) (min_le_left _ _)
        have hh_lt : |h| < ε / K := lt_of_lt_of_le hdist (min_le_right _ _)
        rw [dist_zero_right]
        have hbd : ‖matExp ((h : ℂ) • A) - 1 - (h : ℂ) • A‖ ≤ |h| ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖) := by
          have hsum := NormedSpace.expSeries_summable (𝕂 := ℂ) ((h : ℂ) • A)
          have hsub : matExp ((h : ℂ) • A) - 1 - (h : ℂ) • A =
              ∑' n : ℕ, (((n + 2).factorial : ℂ)⁻¹) • ((h : ℂ) • A) ^ (n + 2) := by
            unfold matExp; rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]; dsimp only
            have h1 := hsum.sum_add_tsum_nat_add 2
            simp only [NormedSpace.expSeries_apply_eq] at h1
            rw [← h1, Finset.sum_range_succ, Finset.sum_range_one]
            simp; abel
          rw [hsub]
          have hdom : Summable (fun n : ℕ => |h| ^ 2 * (‖A‖ ^ 2 * (‖A‖ ^ n / (n.factorial : ℝ)))) :=
            ((Real.summable_pow_div_factorial ‖A‖).mul_left (‖A‖ ^ 2)).mul_left (|h| ^ 2)
          have hterm : ∀ n : ℕ, ‖(((n + 2).factorial : ℂ)⁻¹) • ((h : ℂ) • A) ^ (n + 2)‖ ≤
              |h| ^ 2 * (‖A‖ ^ 2 * (‖A‖ ^ n / (n.factorial : ℝ))) := fun n => by
            rw [norm_smul, norm_inv, Complex.norm_natCast, smul_pow, norm_smul, norm_pow,
              Complex.norm_real, Real.norm_eq_abs]
            have hpow : |h| ^ (n + 2) ≤ |h| ^ 2 := by
              rw [pow_add]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) hh_le1)
            have hA : ‖A ^ (n + 2)‖ ≤ ‖A‖ ^ 2 * ‖A‖ ^ n := by
              calc ‖A ^ (n + 2)‖ ≤ ‖A‖ ^ (n + 2) := opNorm_pow_le_d A (n + 2)
                _ = ‖A‖ ^ 2 * ‖A‖ ^ n := by rw [pow_add, mul_comm]
            have hfac : (((n + 2).factorial : ℝ))⁻¹ ≤ (n.factorial : ℝ)⁻¹ :=
              inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))
                (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
            calc (((n + 2).factorial : ℝ))⁻¹ * (|h| ^ (n + 2) * ‖A ^ (n + 2)‖)
                ≤ (n.factorial : ℝ)⁻¹ * (|h| ^ 2 * (‖A‖ ^ 2 * ‖A‖ ^ n)) := by gcongr
              _ = |h| ^ 2 * (‖A‖ ^ 2 * (‖A‖ ^ n / (n.factorial : ℝ))) := by rw [div_eq_mul_inv]; ring
          calc ‖∑' n : ℕ, (((n + 2).factorial : ℂ)⁻¹) • ((h : ℂ) • A) ^ (n + 2)‖
              ≤ ∑' n : ℕ, ‖(((n + 2).factorial : ℂ)⁻¹) • ((h : ℂ) • A) ^ (n + 2)‖ :=
                norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hdom)
            _ ≤ ∑' n : ℕ, |h| ^ 2 * (‖A‖ ^ 2 * (‖A‖ ^ n / (n.factorial : ℝ))) :=
                Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hdom) hdom
            _ = |h| ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖) := by
                rw [tsum_mul_left, tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
                simp only [smul_eq_mul, div_eq_inv_mul]
        rw [norm_smul, Real.norm_eq_abs, abs_inv]
        have hlt1 : |h| * (‖A‖ ^ 2 * Real.exp ‖A‖) < ε := by
          have : |h| * K < ε := (lt_div_iff₀ (by positivity)).mp hh_lt
          nlinarith [abs_nonneg h]
        calc |h|⁻¹ * ‖matExp ((h : ℂ) • A) - 1 - (h : ℂ) • A‖
            ≤ |h|⁻¹ * (|h| ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖)) := mul_le_mul_of_nonneg_left hbd (by positivity)
          _ = |h| * (‖A‖ ^ 2 * Real.exp ‖A‖) := by field_simp [hh_ne]
          _ < ε := hlt1
      have hfinal := hrem.add_const A; rw [zero_add] at hfinal
      refine hfinal.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hne : h ≠ 0 := Set.mem_compl_singleton_iff.mp hh
      have hinv_c : (h : ℝ)⁻¹ • ((h : ℂ) • A) = A := by
        change (((h⁻¹ : ℝ) : ℂ) • ((h : ℂ) • A)) = A
        rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one, one_smul]
      rw [zero_add, Complex.ofReal_zero, zero_smul, show matExp (0 : Matrix κ κ ℂ) = 1 from NormedSpace.exp_zero,
        smul_sub, smul_sub, hinv_c]
      abel
    have hcomm : matExp ((t : ℂ) • A) * A = A * matExp ((t : ℂ) • A) := by
      have h1 : Commute ((t : ℂ) • A) A := (Commute.refl A).smul_left _
      unfold matExp; exact (Commute.exp_left h1).eq
    have hL : HasDerivAt (fun τ : ℝ => matExp ((τ : ℂ) • A)) (matExp ((t : ℂ) • A) * A) t := by
      let L : Matrix κ κ ℂ →L[ℝ] Matrix κ κ ℂ := LinearMap.toContinuousLinearMap
        { toFun := fun M => matExp ((t : ℂ) • A) * M
          map_add' := fun _ _ => Matrix.mul_add _ _ _
          map_smul' := fun r M => by simp [Matrix.mul_smul] }
      let fsub : ℝ → ℝ := fun τ => τ - t
      have h1 : HasDerivAt (fun h : ℝ => L (matExp ((h : ℂ) • A))) (L A) (fsub t) := by
        have : fsub t = 0 := sub_self t
        rw [this]; exact L.hasFDerivAt.comp_hasDerivAt 0 h0
      have hsub : HasDerivAt fsub 1 t := (hasDerivAt_id t).sub_const t
      have hcomp := h1.scomp t hsub
      simp only [one_smul] at hcomp
      refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)
      change matExp ((τ : ℂ) • A) = matExp ((t : ℂ) • A) * matExp (((τ - t : ℝ) : ℂ) • A)
      have hc : Commute ((t : ℂ) • A) (((τ - t : ℝ) : ℂ) • A) := ((Commute.refl A).smul_left _).smul_right _
      unfold matExp; rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul, ← Complex.ofReal_add, add_sub_cancel]
    exact ⟨hL, hcomm ▸ hL⟩
  -- Step 2: `F'(τ) = -V_ev τ * F τ` and `F a = 1`.
  have hF_a : F a = 1 := by
    have hsum : a + β / 2 = 0 := by simp [a]
    simp only [F, hsum, Complex.ofReal_zero, neg_zero, zero_smul]
    have hc : Commute ((a : ℂ) • H₀) (((β / 2 : ℝ) : ℂ) • H₀) := ((Commute.refl H₀).smul_left _).smul_right _
    unfold matExp; rw [NormedSpace.exp_zero, Matrix.mul_one, ← Matrix.exp_add_of_commute _ _ hc,
      ← add_smul, ← Complex.ofReal_add, hsum, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
  have hF_deriv : ∀ τ : ℝ, HasDerivAt F (-V_ev τ * F τ) τ := by
    intro τ
    have hd1 : HasDerivAt (fun t : ℝ => matExp ((t : ℂ) • H₀)) (matExp ((τ : ℂ) • H₀) * H₀) τ :=
      (hExp_deriv H₀ τ).1
    have hd2 : HasDerivAt (fun t : ℝ => matExp ((-((t + β / 2 : ℝ) : ℂ)) • (H₀ + V)))
        (-(H₀ + V) * matExp ((-((τ + β / 2 : ℝ) : ℂ)) • (H₀ + V))) τ := by
      have hlin : HasDerivAt (fun t : ℝ => -(t + β / 2)) (-1) τ :=
        ((hasDerivAt_id τ).add_const (β / 2)).neg
      have h2 := (hExp_deriv (H₀ + V) (-(τ + β / 2))).2.scomp τ hlin
      change HasDerivAt (fun t : ℝ => matExp (((-(t + β / 2) : ℝ) : ℂ) • (H₀ + V))) _ τ at h2
      have hfn : (fun t : ℝ => matExp (((-(t + β / 2) : ℝ) : ℂ) • (H₀ + V))) =
          fun t : ℝ => matExp ((-((t + β / 2 : ℝ) : ℂ)) • (H₀ + V)) := by
        ext t; simp [Complex.ofReal_neg]
      rw [hfn] at h2
      have hval : (-1 : ℝ) • ((H₀ + V) * matExp (((-(τ + β / 2) : ℝ) : ℂ) • (H₀ + V))) =
          -(H₀ + V) * matExp ((-((τ + β / 2 : ℝ) : ℂ)) • (H₀ + V)) := by
        rw [neg_one_smul, ← Matrix.neg_mul, Complex.ofReal_neg]
      rwa [hval] at h2
    have hd12 := hd1.mul hd2
    have hd123 := hd12.mul_const (matExp (((β / 2 : ℝ) : ℂ) • H₀))
    have hinv_τ : matExp ((-τ : ℂ) • H₀) * matExp ((τ : ℂ) • H₀) = 1 := by
      have hc : Commute ((-τ : ℂ) • H₀) ((τ : ℂ) • H₀) := ((Commute.refl H₀).smul_left _).smul_right _
      unfold matExp; rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    have hval : (matExp ((τ : ℂ) • H₀) * H₀ * matExp ((-((τ + β / 2 : ℝ) : ℂ)) • (H₀ + V)) +
        matExp ((τ : ℂ) • H₀) * (-(H₀ + V) * matExp ((-((τ + β / 2 : ℝ) : ℂ)) • (H₀ + V)))) *
        matExp (((β / 2 : ℝ) : ℂ) • H₀) = -V_ev τ * F τ := by
      have hcancel : matExp ((τ : ℂ) • H₀) * H₀ * matExp ((-((τ + β / 2 : ℝ) : ℂ)) • (H₀ + V)) +
          matExp ((τ : ℂ) • H₀) * (-(H₀ + V) * matExp ((-((τ + β / 2 : ℝ) : ℂ)) • (H₀ + V))) =
          -(matExp ((τ : ℂ) • H₀) * V * matExp ((-((τ + β / 2 : ℝ) : ℂ)) • (H₀ + V))) := by
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      rw [hcancel]
      simp only [V_ev, F, Matrix.neg_mul, Matrix.mul_assoc]
      congr 1
      rw [← Matrix.mul_assoc (matExp ((-τ : ℂ) • H₀)) (matExp ((τ : ℂ) • H₀)), hinv_τ, Matrix.one_mul]
    rwa [hval] at hd123
  -- Step 3: Continuity and uniform bounds on `[a, b]`.
  have hVev_cont : Continuous V_ev :=
    ((continuous_matExp.comp (Complex.continuous_ofReal.smul continuous_const)).mul continuous_const).mul
      (continuous_matExp.comp (Complex.continuous_ofReal.neg.smul continuous_const))
  have hF_cont : Continuous F :=
    ((continuous_matExp.comp (Complex.continuous_ofReal.smul continuous_const)).mul
      (continuous_matExp.comp (((Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).neg).smul continuous_const))).mul
      continuous_const
  let MV : ℝ := Real.exp (β * ‖H₀‖) * ‖V‖
  let MF : ℝ := Real.exp (β * ‖H₀‖ + β * ‖H₀ + V‖)
  have hMV_nonneg : 0 ≤ MV := by positivity
  have hMF_nonneg : 0 ≤ MF := by positivity
  have hVev_bd : ∀ s ∈ Set.Icc a b, ‖V_ev s‖ ≤ MV := fun s hs => by
    have habs : |s| ≤ β / 2 := abs_le.mpr hs
    have h1 : ‖matExp ((s : ℂ) • H₀)‖ ≤ Real.exp ((β / 2) * ‖H₀‖) := by
      calc ‖matExp ((s : ℂ) • H₀)‖ ≤ Real.exp ‖(s : ℂ) • H₀‖ := opNorm_matExp_le _
        _ = Real.exp (|s| * ‖H₀‖) := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ Real.exp ((β / 2) * ‖H₀‖) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right habs (norm_nonneg _))
    have h2 : ‖matExp ((-s : ℂ) • H₀)‖ ≤ Real.exp ((β / 2) * ‖H₀‖) := by
      calc ‖matExp ((-s : ℂ) • H₀)‖ ≤ Real.exp ‖(-s : ℂ) • H₀‖ := opNorm_matExp_le _
        _ = Real.exp (|s| * ‖H₀‖) := by rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ Real.exp ((β / 2) * ‖H₀‖) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right habs (norm_nonneg _))
    calc ‖V_ev s‖ ≤ ‖matExp ((s : ℂ) • H₀) * V‖ * ‖matExp ((-s : ℂ) • H₀)‖ := norm_mul_le _ _
      _ ≤ (‖matExp ((s : ℂ) • H₀)‖ * ‖V‖) * ‖matExp ((-s : ℂ) • H₀)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (Real.exp ((β / 2) * ‖H₀‖) * ‖V‖) * Real.exp ((β / 2) * ‖H₀‖) := by gcongr
      _ = MV := by simp only [MV]; rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
  have hF_bd : ∀ τ ∈ Set.Icc a b, ‖F τ‖ ≤ MF := fun τ hτ => by
    have habs : |τ| ≤ β / 2 := abs_le.mpr hτ
    have hsum_abs : |τ + β / 2| ≤ β := by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
    have h1 : ‖matExp ((τ : ℂ) • H₀)‖ ≤ Real.exp ((β / 2) * ‖H₀‖) := by
      calc ‖matExp ((τ : ℂ) • H₀)‖ ≤ Real.exp ‖(τ : ℂ) • H₀‖ := opNorm_matExp_le _
        _ = Real.exp (|τ| * ‖H₀‖) := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ Real.exp ((β / 2) * ‖H₀‖) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right habs (norm_nonneg _))
    have h2 : ‖matExp ((-((τ + β / 2 : ℝ) : ℂ)) • (H₀ + V))‖ ≤ Real.exp (β * ‖H₀ + V‖) := by
      calc ‖matExp ((-((τ + β / 2 : ℝ) : ℂ)) • (H₀ + V))‖ ≤ Real.exp ‖(-((τ + β / 2 : ℝ) : ℂ)) • (H₀ + V)‖ := opNorm_matExp_le _
        _ = Real.exp (|τ + β / 2| * ‖H₀ + V‖) := by rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ Real.exp (β * ‖H₀ + V‖) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsum_abs (norm_nonneg _))
    have h3 : ‖matExp (((β / 2 : ℝ) : ℂ) • H₀)‖ ≤ Real.exp ((β / 2) * ‖H₀‖) := by
      calc ‖matExp (((β / 2 : ℝ) : ℂ) • H₀)‖ ≤ Real.exp ‖((β / 2 : ℝ) : ℂ) • H₀‖ := opNorm_matExp_le _
        _ = Real.exp ((β / 2) * ‖H₀‖) := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    calc ‖F τ‖ ≤ (‖matExp ((τ : ℂ) • H₀)‖ * ‖matExp ((-((τ + β / 2 : ℝ) : ℂ)) • (H₀ + V))‖) * ‖matExp (((β / 2 : ℝ) : ℂ) • H₀)‖ :=
          le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (Real.exp ((β / 2) * ‖H₀‖) * Real.exp (β * ‖H₀ + V‖)) * Real.exp ((β / 2) * ‖H₀‖) := by gcongr
      _ = MF := by simp only [MF]; rw [mul_right_comm, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  -- Step 4: Iterated FTC identity `F τ = ∑_{m < N} (-1)^m • iterSimplexInt V_ev a m τ + (-1)^N • iterSimplexRem V_ev F a N τ`
  have hIter_cont : ∀ m : ℕ, Continuous (iterSimplexInt V_ev a m) ∧ Continuous (iterSimplexRem V_ev F a m) := by
    intro m; induction m with
    | zero => exact ⟨continuous_const, hF_cont⟩
    | succ m ih =>
      refine ⟨?_, ?_⟩
      · exact intervalIntegral.continuous_primitive (fun u v => (hVev_cont.mul ih.1).intervalIntegrable u v) a
      · exact intervalIntegral.continuous_primitive (fun u v => (hVev_cont.mul ih.2).intervalIntegrable u v) a
  have hFTC_base : ∀ τ : ℝ, F τ = 1 - ∫ s in a..τ, V_ev s * F s := fun τ => by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := fun s => -V_ev s * F s)
      (fun s _ => hF_deriv s) (((hVev_cont.neg).mul hF_cont).intervalIntegrable a τ)
    rw [hF_a] at h
    have hneg : ∫ s in a..τ, -V_ev s * F s = -∫ s in a..τ, V_ev s * F s := by
      simp only [Matrix.neg_mul, intervalIntegral.integral_neg]
    rw [hneg] at h
    calc F τ = (F τ - 1) + 1 := by abel
      _ = (-∫ s in a..τ, V_ev s * F s) + 1 := by rw [← h]
      _ = 1 - ∫ s in a..τ, V_ev s * F s := by abel
  have hIter_eq : ∀ (N : ℕ) (τ : ℝ),
      F τ = (∑ m ∈ Finset.range N, ((-1 : ℂ) ^ m) • iterSimplexInt V_ev a m τ) +
            ((-1 : ℂ) ^ N) • iterSimplexRem V_ev F a N τ := by
    intro N
    induction N with
    | zero => intro τ; simp [iterSimplexRem]
    | succ N ih =>
      intro τ
      rw [Finset.sum_range_succ, add_assoc]
      have hrem_step : ∀ (k : ℕ) (t : ℝ),
          iterSimplexRem V_ev F a k t = iterSimplexInt V_ev a k t - iterSimplexRem V_ev F a (k + 1) t := by
        intro k
        induction k with
        | zero => intro t; exact hFTC_base t
        | succ k ihk =>
          intro t
          change ∫ s in a..t, V_ev s * iterSimplexRem V_ev F a k s =
            (∫ s in a..t, V_ev s * iterSimplexInt V_ev a k s) -
            ∫ s in a..t, V_ev s * iterSimplexRem V_ev F a (k + 1) s
          have h1 : (fun s => V_ev s * iterSimplexRem V_ev F a k s) =
              fun s => V_ev s * iterSimplexInt V_ev a k s - V_ev s * iterSimplexRem V_ev F a (k + 1) s := by
            ext s; rw [ihk s, Matrix.mul_sub]
          conv_lhs => rw [h1]
          exact intervalIntegral.integral_sub
            ((hVev_cont.mul (hIter_cont k).1).intervalIntegrable a t)
            ((hVev_cont.mul (hIter_cont (k + 1)).2).intervalIntegrable a t)
      rw [ih τ, hrem_step N τ, smul_sub, pow_succ, mul_neg_one, neg_smul, sub_eq_add_neg]
  have hPoly_cont : ∀ (C_const : ℝ) (N : ℕ),
      Continuous (fun s : ℝ => MV * (C_const * (MV * (s - a)) ^ N / (N.factorial : ℝ))) := fun C_const N =>
    continuous_const.mul ((continuous_const.mul ((continuous_const.mul (continuous_id.sub continuous_const)).pow N)).div_const _)
  have hPoly_int : ∀ (C_const : ℝ) (N : ℕ) (τ : ℝ),
      ∫ s in a..τ, MV * (C_const * (MV * (s - a)) ^ N / (N.factorial : ℝ)) =
        C_const * (MV * (τ - a)) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
    intro C_const N τ
    have hderiv : ∀ s ∈ Set.uIcc a τ,
        HasDerivAt (fun x : ℝ => C_const * (MV * (x - a)) ^ (N + 1) / ((N + 1).factorial : ℝ))
          (MV * (C_const * (MV * (s - a)) ^ N / (N.factorial : ℝ))) s := fun s _ => by
      have h1 : HasDerivAt (fun x : ℝ => MV * (x - a)) MV s := by
        simpa using ((hasDerivAt_id s).sub_const a).const_mul MV
      have hpow_d : ∀ k : ℕ, HasDerivAt (fun x : ℝ => (MV * (x - a)) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * (MV * (s - a)) ^ k * MV) s := fun k => by
        induction k with
        | zero => simpa using h1
        | succ k ihk =>
          have h := ihk.mul h1
          have hfn : ((fun x : ℝ => (MV * (x - a)) ^ (k + 1)) * fun x : ℝ => MV * (x - a)) =
              fun x : ℝ => (MV * (x - a)) ^ (k + 2) := by ext x; simp [pow_succ]
          rw [hfn] at h
          convert h using 1; push_cast; ring
      have h2 := (hpow_d N).const_mul C_const |>.div_const (((N + 1).factorial : ℝ))
      convert h2 using 1
      rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N),
        Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)]
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hPoly_cont C_const N).intervalIntegrable a τ)
    simp only [sub_self, mul_zero, zero_pow (Nat.succ_ne_zero N), zero_div, sub_zero] at heq
    exact heq
  have hRem_bound : ∀ (N : ℕ) (τ : ℝ), τ ∈ Set.Icc a b →
      ‖iterSimplexRem V_ev F a N τ‖ ≤ MF * (MV * (τ - a)) ^ N / (N.factorial : ℝ) := by
    intro N
    induction N with
    | zero => intro τ hτ; simp only [iterSimplexRem, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]; exact hF_bd τ hτ
    | succ N ih =>
      intro τ hτ
      have haτ : a ≤ τ := hτ.1
      have hsub : Set.Icc a τ ⊆ Set.Icc a b := fun s hs => ⟨hs.1, le_trans hs.2 hτ.2⟩
      have hle_int : ‖∫ s in a..τ, V_ev s * iterSimplexRem V_ev F a N s‖ ≤
          ∫ s in a..τ, MV * (MF * (MV * (s - a)) ^ N / (N.factorial : ℝ)) := by
        calc ‖∫ s in a..τ, V_ev s * iterSimplexRem V_ev F a N s‖
            ≤ ∫ s in a..τ, ‖V_ev s * iterSimplexRem V_ev F a N s‖ :=
              intervalIntegral.norm_integral_le_integral_norm haτ
          _ ≤ ∫ s in a..τ, MV * (MF * (MV * (s - a)) ^ N / (N.factorial : ℝ)) := by
              refine intervalIntegral.integral_mono_on haτ
                ((hVev_cont.mul (hIter_cont N).2).norm.intervalIntegrable a τ)
                ((hPoly_cont MF N).intervalIntegrable a τ) fun s hs => ?_
              calc ‖V_ev s * iterSimplexRem V_ev F a N s‖
                  ≤ ‖V_ev s‖ * ‖iterSimplexRem V_ev F a N s‖ := norm_mul_le _ _
                _ ≤ MV * (MF * (MV * (s - a)) ^ N / (N.factorial : ℝ)) :=
                    mul_le_mul (hVev_bd s (hsub hs)) (ih s (hsub hs)) (norm_nonneg _) hMV_nonneg
      exact (hPoly_int MF N τ) ▸ hle_int
  have hInt_bound : ∀ (N : ℕ) (τ : ℝ), τ ∈ Set.Icc a b →
      ‖iterSimplexInt V_ev a N τ‖ ≤ 1 * (MV * (τ - a)) ^ N / (N.factorial : ℝ) := by
    intro N
    induction N with
    | zero => intro τ _; simp only [iterSimplexInt, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]; exact opNorm_one_le_d
    | succ N ih =>
      intro τ hτ
      have haτ : a ≤ τ := hτ.1
      have hsub : Set.Icc a τ ⊆ Set.Icc a b := fun s hs => ⟨hs.1, le_trans hs.2 hτ.2⟩
      have hle_int : ‖∫ s in a..τ, V_ev s * iterSimplexInt V_ev a N s‖ ≤
          ∫ s in a..τ, MV * (1 * (MV * (s - a)) ^ N / (N.factorial : ℝ)) := by
        calc ‖∫ s in a..τ, V_ev s * iterSimplexInt V_ev a N s‖
            ≤ ∫ s in a..τ, ‖V_ev s * iterSimplexInt V_ev a N s‖ :=
              intervalIntegral.norm_integral_le_integral_norm haτ
          _ ≤ ∫ s in a..τ, MV * (1 * (MV * (s - a)) ^ N / (N.factorial : ℝ)) := by
              refine intervalIntegral.integral_mono_on haτ
                ((hVev_cont.mul (hIter_cont N).1).norm.intervalIntegrable a τ)
                ((hPoly_cont 1 N).intervalIntegrable a τ) fun s hs => ?_
              calc ‖V_ev s * iterSimplexInt V_ev a N s‖
                  ≤ ‖V_ev s‖ * ‖iterSimplexInt V_ev a N s‖ := norm_mul_le _ _
                _ ≤ MV * (1 * (MV * (s - a)) ^ N / (N.factorial : ℝ)) :=
                    mul_le_mul (hVev_bd s (hsub hs)) (ih s (hsub hs)) (norm_nonneg _) hMV_nonneg
      exact (hPoly_int 1 N τ) ▸ hle_int
  have hHasSum_F : HasSum (fun m : ℕ => ((-1 : ℂ) ^ m) • iterSimplexInt V_ev a m b) (F b) := by
    have hsumm : Summable (fun m : ℕ => ((-1 : ℂ) ^ m) • iterSimplexInt V_ev a m b) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
        (Real.summable_pow_div_factorial (MV * β)))
      rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have h := hInt_bound m b ⟨hab, le_refl b⟩
      rwa [hba, one_mul] at h
    have htend_F : Filter.Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, ((-1 : ℂ) ^ m) • iterSimplexInt V_ev a m b)
        Filter.atTop (nhds (F b)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have htend : Filter.Tendsto (fun N : ℕ => MF * (MV * β) ^ N / (N.factorial : ℝ)) Filter.atTop (nhds 0) := by
        have h0 := (Real.summable_pow_div_factorial (MV * β)).tendsto_atTop_zero
        simpa [mul_div_assoc] using h0.const_mul MF
      rcases (Metric.tendsto_atTop.mp htend) ε hε with ⟨N₀, hN₀⟩
      refine ⟨N₀, fun N hN => ?_⟩
      rw [dist_eq_norm, hIter_eq N b]
      have hsub : (∑ m ∈ Finset.range N, ((-1 : ℂ) ^ m) • iterSimplexInt V_ev a m b) -
          ((∑ m ∈ Finset.range N, ((-1 : ℂ) ^ m) • iterSimplexInt V_ev a m b) +
            ((-1 : ℂ) ^ N) • iterSimplexRem V_ev F a N b) =
          -(((-1 : ℂ) ^ N) • iterSimplexRem V_ev F a N b) := by abel
      rw [hsub, norm_neg, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hbd := hRem_bound N b ⟨hab, le_refl b⟩
      rw [hba] at hbd
      have hlt := hN₀ N hN
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hlt
      exact lt_of_le_of_lt hbd hlt
    have heq_tsum : (∑' m : ℕ, ((-1 : ℂ) ^ m) • iterSimplexInt V_ev a m b) = F b :=
      tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat htend_F
    exact heq_tsum ▸ hsumm.hasSum
  -- Step 5: Match `iterSimplexInt V_ev a m b` with `(m.factorial : ℂ)⁻¹ • ∫_{symDysonCube β m} time-ordered product`!
  have hSimplex_eq : ∀ m : ℕ,
      iterSimplexInt V_ev a m b =
        ((m.factorial : ℂ))⁻¹ •
          ∫ s in symDysonCube β m,
            (List.finRange m).foldr (fun j acc => V_ev (s (timeSortPerm s j)) * acc) 1 := by
    intro m
    -- First show `iterSimplexInt V_ev a m τ = ∫ s in {s ∈ [a, τ]^m | strictly decreasing}, ∏ V_ev (s j)`!
    let decSimplex : (k : ℕ) → ℝ → Set (Fin k → ℝ) := fun k τ =>
      {s : Fin k → ℝ | (∀ j : Fin k, a ≤ s j ∧ s j ≤ τ) ∧ ∀ i j : Fin k, i < j → s j < s i}
    have hdec_meas : ∀ (k : ℕ) (τ : ℝ), MeasurableSet (decSimplex k τ) := fun k τ => by
      have h1 : MeasurableSet {s : Fin k → ℝ | ∀ j : Fin k, a ≤ s j ∧ s j ≤ τ} := by
        have : {s : Fin k → ℝ | ∀ j : Fin k, a ≤ s j ∧ s j ≤ τ} =
            ⋂ j : Fin k, (fun s : Fin k → ℝ => s j) ⁻¹' Set.Icc a τ := by ext s; simp
        rw [this]; exact MeasurableSet.iInter fun j => measurableSet_Icc.preimage (measurable_pi_apply j)
      have h2 : MeasurableSet {s : Fin k → ℝ | ∀ i j : Fin k, i < j → s j < s i} := by
        have : {s : Fin k → ℝ | ∀ i j : Fin k, i < j → s j < s i} =
            ⋂ p ∈ (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2),
              {s : Fin k → ℝ | s p.2 < s p.1} := by
          ext s; simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h p hp => h p.1 p.2 hp, fun h i j hij => h (i, j) hij⟩
        rw [this]
        exact MeasurableSet.biInter (Finset.countable_toSet _) fun p _ =>
          isOpen_lt (continuous_apply p.2) (continuous_apply p.1) |>.measurableSet
      exact h1.inter h2
    have hIter_dec : ∀ (k : ℕ) (τ : ℝ), a ≤ τ →
        iterSimplexInt V_ev a k τ =
          ∫ s in decSimplex k τ, (List.finRange k).foldr (fun j acc => V_ev (s j) * acc) 1 := by
      intro k
      induction k with
      | zero =>
        intro τ _
        have huniv : decSimplex 0 τ = Set.univ := by ext s; simp [decSimplex]
        have hvol0 : MeasureTheory.volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
          rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ => Set.univ) by ext; simp,
            MeasureTheory.volume_pi_pi]; simp
        rw [huniv, MeasureTheory.setIntegral_univ, iterSimplexInt]
        simp only [List.finRange_zero, List.foldr_nil, MeasureTheory.integral_const,
          MeasureTheory.measureReal_def, hvol0, ENNReal.toReal_one, one_smul]
      | succ k ih =>
        intro τ haτ
        rw [iterSimplexInt]
        have hfold_succ : ∀ s : Fin (k + 1) → ℝ,
            (List.finRange (k + 1)).foldr (fun j acc => V_ev (s j) * acc) 1 =
            V_ev (s 0) * (List.finRange k).foldr (fun j acc => V_ev (s j.succ) * acc) 1 := fun s => by
          rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
        simp_rw [hfold_succ]
        -- Use `MeasureTheory.volume_preserving_piFinSuccAbove` (at `0 : Fin (k + 1)`) + Fubini!
        let e0 : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
        have hmp : MeasureTheory.MeasurePreserving e0 MeasureTheory.volume
            (MeasureTheory.volume.prod MeasureTheory.volume) :=
          MeasureTheory.volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
        let S_prod : Set (ℝ × (Fin k → ℝ)) :=
          {p | (a ≤ p.1 ∧ p.1 ≤ τ) ∧ p.2 ∈ decSimplex k p.1 ∧ (∀ j : Fin k, p.2 j < p.1)}
        have hpre : e0 ⁻¹' S_prod = decSimplex (k + 1) τ := by
          ext s; simp only [Set.mem_preimage, S_prod, decSimplex, Set.mem_setOf_eq, e0,
            MeasurableEquiv.piFinSuccAbove_apply]
          constructor
          · rintro ⟨⟨ha0, h0τ⟩, ⟨hsub, hanti⟩, hlt0⟩
            refine ⟨Fin.cases ⟨ha0, h0τ⟩ (fun j => ⟨(hsub j).1, le_trans (hsub j).2 h0τ⟩), ?_⟩
            intro i j hij
            revert j
            refine Fin.cases ?_ (fun i' => ?_) i
            · intro j hij; refine Fin.cases (fun h => absurd h (lt_irrefl 0)) (fun j' _ => hlt0 j') j hij
            · intro j hij; refine Fin.cases (fun h => absurd h (Fin.not_lt_zero _))
                (fun j' hij' => hanti i' j' (Fin.succ_lt_succ_iff.mp hij')) j hij
          · rintro ⟨hbd, hanti⟩
            refine ⟨hbd 0, ⟨⟨fun j => ⟨(hbd j.succ).1, le_of_lt (hanti 0 j.succ (Fin.succ_pos j))⟩,
              fun i j hij => hanti i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)⟩,
              fun j => hanti 0 j.succ (Fin.succ_pos j)⟩⟩
        rw [← hpre]
        have hstep_emb := hmp.setIntegral_preimage_emb e0.measurableEmbedding
          (fun p : ℝ × (Fin k → ℝ) => V_ev p.1 * (List.finRange k).foldr (fun j acc => V_ev (p.2 j) * acc) 1) S_prod
        change _ = ∫ s in e0 ⁻¹' S_prod,
          (fun p : ℝ × (Fin k → ℝ) => V_ev p.1 * (List.finRange k).foldr (fun j acc => V_ev (p.2 j) * acc) 1) (e0 s)
        rw [hstep_emb]
        have hS_meas : MeasurableSet S_prod := by
          have := (hdec_meas (k + 1) τ).preimage e0.symm.measurable
          rwa [show e0.symm ⁻¹' decSimplex (k + 1) τ = S_prod by rw [← hpre]; ext p; simp] at this
        -- Rewrite set integral on `S_prod` via `S_prod.indicator` and `MeasureTheory.integral_prod`!
        rw [← MeasureTheory.integral_indicator hS_meas]
        have hint_prod : MeasureTheory.Integrable
            (S_prod.indicator fun p : ℝ × (Fin k → ℝ) =>
              V_ev p.1 * (List.finRange k).foldr (fun j acc => V_ev (p.2 j) * acc) 1)
            (MeasureTheory.volume.prod MeasureTheory.volume) := by
          have hsub_box : S_prod ⊆ Set.Icc a τ ×ˢ Set.pi Set.univ (fun _ : Fin k => Set.Icc a τ) := by
            rintro ⟨x, y⟩ ⟨hx, ⟨hy, _⟩, _⟩
            exact ⟨hx, fun j _ => ⟨(hy j).1, le_trans (hy j).2 hx.2⟩⟩
          have hbox_fin : (MeasureTheory.volume.prod MeasureTheory.volume)
              (Set.Icc a τ ×ˢ Set.pi Set.univ (fun _ : Fin k => Set.Icc a τ)) < ⊤ := by
            rw [MeasureTheory.Measure.prod_prod, Real.volume_Icc, MeasureTheory.volume_pi_pi]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
          have hcont_f : Continuous (fun p : ℝ × (Fin k → ℝ) =>
              V_ev p.1 * (List.finRange k).foldr (fun j acc => V_ev (p.2 j) * acc) 1) := by
            refine (hVev_cont.comp continuous_fst).mul ?_
            have hfold_c : ∀ l : List (Fin k), Continuous (fun y : Fin k → ℝ =>
                l.foldr (fun j acc => V_ev (y j) * acc) 1) := fun l => by
              induction l with
              | nil => exact continuous_const
              | cons j js ihj => exact (hVev_cont.comp (continuous_apply j)).mul ihj
            exact (hfold_c (List.finRange k)).comp continuous_snd
          have hcomp_box : IsCompact (Set.Icc a τ ×ˢ Set.pi Set.univ (fun _ : Fin k => Set.Icc a τ)) :=
            isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
          exact (hcont_f.continuousOn.integrableOn_compact hcomp_box).mono_set hsub_box |>.integrable_indicator hS_meas
        rw [MeasureTheory.integral_prod _ hint_prod]
        rw [intervalIntegral.integral_of_le haτ]
        have hIoc_eq : ∫ x in Set.Ioc a τ, V_ev x * iterSimplexInt V_ev a k x =
            ∫ x in Set.Icc a τ, V_ev x * iterSimplexInt V_ev a k x :=
          MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc
        rw [hIoc_eq, ← MeasureTheory.integral_indicator measurableSet_Icc]
        congr 1; funext x
        by_cases hx : x ∈ Set.Icc a τ
        · rw [Set.indicator_of_mem hx, ih x hx.1]
          have hslice : (fun y : Fin k → ℝ => S_prod.indicator
              (fun p : ℝ × (Fin k → ℝ) => V_ev p.1 * (List.finRange k).foldr (fun j acc => V_ev (p.2 j) * acc) 1) (x, y)) =
              (decSimplex k x ∩ {y | ∀ j : Fin k, y j < x}).indicator
                (fun y => V_ev x * (List.finRange k).foldr (fun j acc => V_ev (y j) * acc) 1) := by
            ext y; by_cases hy : y ∈ decSimplex k x ∩ {y | ∀ j : Fin k, y j < x}
            · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show (x, y) ∈ S_prod from ⟨hx, hy.1, hy.2⟩)]
            · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show (x, y) ∉ S_prod from fun h => hy ⟨h.2.1, h.2.2⟩)]
          rw [hslice]
          have hmeas_lt : MeasurableSet {y : Fin k → ℝ | ∀ j : Fin k, y j < x} := by
            have : {y : Fin k → ℝ | ∀ j : Fin k, y j < x} = ⋂ j : Fin k, (fun y : Fin k → ℝ => y j) ⁻¹' Set.Iio x := by
              ext y; simp
            rw [this]; exact MeasurableSet.iInter fun j => measurableSet_Iio.preimage (measurable_pi_apply j)
          rw [MeasureTheory.integral_indicator ((hdec_meas k x).inter hmeas_lt)]
          -- Note `decSimplex k x ∩ {∀ j, y j < x}` differs from `decSimplex k x` on a null set `{∃ j, y j = x}`!
          have hae : (decSimplex k x ∩ {y : Fin k → ℝ | ∀ j : Fin k, y j < x} : Set (Fin k → ℝ)) =ᵐ[MeasureTheory.volume]
              decSimplex k x := by
            have hdiff : decSimplex k x \ (decSimplex k x ∩ {y | ∀ j : Fin k, y j < x}) ⊆
                ⋃ j : Fin k, {y : Fin k → ℝ | y j = x} := by
              intro y ⟨hy1, hy2⟩
              simp only [Set.mem_inter_iff, hy1, true_and, Set.mem_setOf_eq, not_forall, not_lt] at hy2
              rcases hy2 with ⟨j, hjge⟩
              exact Set.mem_iUnion.mpr ⟨j, le_antisymm (hy1.1 j).2 hjge⟩
            have hnull : MeasureTheory.volume (decSimplex k x \ (decSimplex k x ∩ {y | ∀ j : Fin k, y j < x})) = 0 := by
              refine MeasureTheory.measure_mono_null hdiff (MeasureTheory.measure_iUnion_null fun j => ?_)
              have hpre_eq : {y : Fin k → ℝ | y j = x} = Set.pi Set.univ (fun i => if i = j then {x} else Set.univ) := by
                ext y; simp [Set.mem_pi]
              rw [hpre_eq, MeasureTheory.volume_pi_pi]
              exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
            exact MeasureTheory.ae_eq_set.mpr ⟨MeasureTheory.measure_mono_null (Set.diff_eq_empty.mpr Set.inter_subset_left ▸ Set.Subset.rfl) MeasureTheory.measure_empty, hnull⟩
          rw [MeasureTheory.setIntegral_congr_set hae]
          let Lx : Matrix κ κ ℂ →L[ℝ] Matrix κ κ ℂ := LinearMap.toContinuousLinearMap
            { toFun := fun M => V_ev x * M, map_add' := fun _ _ => Matrix.mul_add _ _ _,
              map_smul' := fun r M => by simp [Complex.real_smul, Matrix.mul_smul] }
          have hint_y : MeasureTheory.IntegrableOn
              (fun y : Fin k → ℝ => (List.finRange k).foldr (fun j acc => V_ev (y j) * acc) 1)
              (decSimplex k x) MeasureTheory.volume := by
            have hcont_y : Continuous (fun y : Fin k → ℝ => (List.finRange k).foldr (fun j acc => V_ev (y j) * acc) 1) := by
              have hfold_c : ∀ l : List (Fin k), Continuous (fun y : Fin k → ℝ =>
                  l.foldr (fun j acc => V_ev (y j) * acc) 1) := fun l => by
                induction l with
                | nil => exact continuous_const
                | cons j js ihj => exact (hVev_cont.comp (continuous_apply j)).mul ihj
              exact hfold_c (List.finRange k)
            have hsub_c : decSimplex k x ⊆ Set.pi Set.univ (fun _ : Fin k => Set.Icc a x) :=
              fun y hy j _ => (Set.mem_setOf_eq.mp hy).1 j
            exact (hcont_y.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub_c
          exact (Lx.integral_comp_comm hint_y).symm
        · rw [Set.indicator_of_notMem hx]
          have h0 : ∀ y : Fin k → ℝ, S_prod.indicator
              (fun p : ℝ × (Fin k → ℝ) => V_ev p.1 * (List.finRange k).foldr (fun j acc => V_ev (p.2 j) * acc) 1) (x, y) = 0 :=
            fun y => Set.indicator_of_notMem (show (x, y) ∉ S_prod from fun h => hx h.1) _
          simp [h0]
    -- Now partition `symDysonCube β m` into the `m!` simplices `symDysonSimplex β σ` up to the null diagonal!
    have hpart_ae : (symDysonCube β m : Set (Fin m → ℝ)) =ᵐ[MeasureTheory.volume]
        ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), symDysonSimplex β σ := by
      have hsub1 : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), symDysonSimplex β σ) ⊆ symDysonCube β m := by
        intro s hs; rcases Set.mem_iUnion₂.mp hs with ⟨σ, _, hσ⟩; exact hσ.1
      have hdiff_sub : symDysonCube β m \ (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), symDysonSimplex β σ) ⊆
          {s : Fin m → ℝ | ¬ Function.Injective s} := by
        intro s ⟨hs_cube, hs_not⟩ hs_inj
        rcases exists_strictAnti_perm_of_injective hs_inj with ⟨σ, hσ⟩
        exact hs_not (Set.mem_biUnion (Finset.mem_univ σ) ⟨hs_cube, hσ⟩)
      exact MeasureTheory.ae_eq_set.mpr ⟨MeasureTheory.measure_mono_null hdiff_sub (volume_dyson_diag_zero m),
        MeasureTheory.measure_mono_null (Set.diff_eq_empty.mpr hsub1 ▸ Set.Subset.rfl) MeasureTheory.measure_empty⟩
    have hdisj_simp : ∀ σ₁ σ₂ : Equiv.Perm (Fin m), σ₁ ≠ σ₂ → Disjoint (symDysonSimplex β σ₁) (symDysonSimplex β σ₂) := by
      intro σ₁ σ₂ hne
      rw [Set.disjoint_left]; intro s h1 h2
      exact hne (strictAnti_perm_unique h1.2 h2.2)
    have hmeas_simp : ∀ σ : Equiv.Perm (Fin m), MeasurableSet (symDysonSimplex β σ) := fun σ => by
      have h1 : MeasurableSet (symDysonCube β m) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
      have h2 : MeasurableSet {s : Fin m → ℝ | ∀ a b : Fin m, a < b → s (σ b) < s (σ a)} := by
        have : {s : Fin m → ℝ | ∀ a b : Fin m, a < b → s (σ b) < s (σ a)} =
            ⋂ p ∈ (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2),
              {s : Fin m → ℝ | s (σ p.2) < s (σ p.1)} := by
          ext s; simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h p hp => h p.1 p.2 hp, fun h i j hij => h (i, j) hij⟩
        rw [this]
        exact MeasurableSet.biInter (Finset.countable_toSet _) fun p _ =>
          isOpen_lt (continuous_apply (σ p.2)) (continuous_apply (σ p.1)) |>.measurableSet
      exact h1.inter h2
    have hcont_perm : ∀ σ : Equiv.Perm (Fin m), Continuous (fun s : Fin m → ℝ =>
        (List.finRange m).foldr (fun j acc => V_ev (s (σ j)) * acc) 1) := fun σ => by
      have hfold_c : ∀ l : List (Fin m), Continuous (fun s : Fin m → ℝ =>
          l.foldr (fun j acc => V_ev (s (σ j)) * acc) 1) := fun l => by
        induction l with
        | nil => exact continuous_const
        | cons j js ihj => exact (hVev_cont.comp (continuous_apply (σ j))).mul ihj
      exact hfold_c (List.finRange m)
    have hint_simp : ∀ σ : Equiv.Perm (Fin m), MeasureTheory.IntegrableOn
        (fun s : Fin m → ℝ => (List.finRange m).foldr (fun j acc => V_ev (s (timeSortPerm s j)) * acc) 1)
        (symDysonSimplex β σ) MeasureTheory.volume := fun σ => by
      have hcongr : Set.EqOn
          (fun s : Fin m → ℝ => (List.finRange m).foldr (fun j acc => V_ev (s (timeSortPerm s j)) * acc) 1)
          (fun s : Fin m → ℝ => (List.finRange m).foldr (fun j acc => V_ev (s (σ j)) * acc) 1)
          (symDysonSimplex β σ) := fun s hs => by dsimp only; rw [timeSortPerm_eq_of_strictAnti hs.2]
      have hsub_s : symDysonSimplex β σ ⊆ symDysonCube β m := fun _ hs => (Set.mem_setOf_eq.mp hs).1
      have hint_σ : MeasureTheory.IntegrableOn
          (fun s : Fin m → ℝ => (List.finRange m).foldr (fun j acc => V_ev (s (σ j)) * acc) 1)
          (symDysonSimplex β σ) MeasureTheory.volume :=
        ((hcont_perm σ).continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub_s
      exact hint_σ.congr_fun hcongr.symm (hmeas_simp σ)
    have heach_eq : ∀ σ : Equiv.Perm (Fin m),
        ∫ s in symDysonSimplex β σ,
          (List.finRange m).foldr (fun j acc => V_ev (s (timeSortPerm s j)) * acc) 1 =
        iterSimplexInt V_ev a m b := fun σ => by
      have hcongr : Set.EqOn
          (fun s : Fin m → ℝ => (List.finRange m).foldr (fun j acc => V_ev (s (timeSortPerm s j)) * acc) 1)
          (fun s : Fin m → ℝ => (List.finRange m).foldr (fun j acc => V_ev (s (σ j)) * acc) 1)
          (symDysonSimplex β σ) := fun s hs => by dsimp only; rw [timeSortPerm_eq_of_strictAnti hs.2]
      rw [MeasureTheory.setIntegral_congr_fun (hmeas_simp σ) hcongr]
      -- Coordinate permutation `s ↦ s ∘ σ` is volume-preserving and maps `symDysonSimplex β σ` to `decSimplex m b`!
      let eσ : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ⁻¹
      have heσ_apply : ∀ s j, eσ s j = s (σ j) := fun s j => by
        change Equiv.piCongrLeft (fun _ => ℝ) σ⁻¹ s j = s (σ j)
        rw [Equiv.piCongrLeft_apply_eq_cast]; simp
      have hmp : MeasureTheory.MeasurePreserving eσ MeasureTheory.volume MeasureTheory.volume := by
        refine ⟨eσ.measurable, ?_⟩
        symm; apply MeasureTheory.Measure.pi_eq; intro s hs
        rw [MeasureTheory.Measure.map_apply eσ.measurable (MeasurableSet.univ_pi hs)]
        have hpre_pi : eσ ⁻¹' Set.pi Set.univ s = Set.pi Set.univ (fun i => s (σ⁻¹ i)) := by
          ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, heσ_apply]
          exact ⟨fun h i => by simpa using h (σ⁻¹ i), fun h j => by simpa using h (σ j)⟩
        rw [hpre_pi, MeasureTheory.volume_pi_pi]
        exact Equiv.prod_comp σ⁻¹ (fun i => MeasureTheory.volume (s i))
      have hpre : eσ ⁻¹' decSimplex m b = symDysonSimplex β σ := by
        ext s; simp only [Set.mem_preimage, decSimplex, symDysonSimplex, symDysonCube, Set.mem_setOf_eq,
          Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, heσ_apply]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun j => by simpa using h1 (σ⁻¹ j), h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun j => h1 (σ j), h2⟩
      rw [← hpre, hIter_dec m b hab]
      have hfn : (fun s : Fin m → ℝ => (List.finRange m).foldr (fun j acc => V_ev (s (σ j)) * acc) 1) =
          fun s : Fin m → ℝ => (fun u : Fin m → ℝ => (List.finRange m).foldr (fun j acc => V_ev (u j) * acc) 1) (eσ s) := by
        funext s; simp only [heσ_apply]
      rw [hfn]
      exact hmp.setIntegral_preimage_emb eσ.measurableEmbedding
        (fun u : Fin m → ℝ => (List.finRange m).foldr (fun j acc => V_ev (u j) * acc) 1) (decSimplex m b)
    rw [MeasureTheory.setIntegral_congr_set hpart_ae,
      MeasureTheory.integral_biUnion_finset Finset.univ (fun σ _ => hmeas_simp σ)
        (fun σ₁ _ σ₂ _ hne => hdisj_simp σ₁ σ₂ hne) (fun σ _ => hint_simp σ)]
    simp_rw [heach_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_smul]
  -- Step 6: Sandwich `HasSum` with `Ω₀ * (·) * Ω₀`!
  let conjΩ : Matrix κ κ ℂ →L[ℝ] Matrix κ κ ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M => Ω₀ * M * Ω₀
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r X => by simp [Complex.real_smul, Matrix.mul_smul, Matrix.smul_mul] }
  have hΩF : conjΩ (F b) = gibbsUnnorm β (H₀ + V) := by
    change Ω₀ * (matExp (((β / 2 : ℝ) : ℂ) • H₀) * matExp ((-((β / 2 + β / 2 : ℝ) : ℂ)) • (H₀ + V)) *
      matExp (((β / 2 : ℝ) : ℂ) • H₀)) * Ω₀ = gibbsUnnorm β (H₀ + V)
    have hinvL : Ω₀ * matExp (((β / 2 : ℝ) : ℂ) • H₀) = 1 := by
      have hc : Commute (((-(β / 2) : ℝ) : ℂ) • H₀) (((β / 2 : ℝ) : ℂ) • H₀) := ((Commute.refl H₀).smul_left _).smul_right _
      unfold Ω₀ matExp; rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul, ← Complex.ofReal_add, neg_add_cancel,
        Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
    have hinvR : matExp (((β / 2 : ℝ) : ℂ) • H₀) * Ω₀ = 1 := by
      have hc : Commute (((β / 2 : ℝ) : ℂ) • H₀) (((-(β / 2) : ℝ) : ℂ) • H₀) := ((Commute.refl H₀).smul_left _).smul_right _
      unfold Ω₀ matExp; rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul, ← Complex.ofReal_add, add_neg_cancel,
        Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
    calc Ω₀ * (matExp (((β / 2 : ℝ) : ℂ) • H₀) * matExp ((-((β / 2 + β / 2 : ℝ) : ℂ)) • (H₀ + V)) *
          matExp (((β / 2 : ℝ) : ℂ) • H₀)) * Ω₀
        = (Ω₀ * matExp (((β / 2 : ℝ) : ℂ) • H₀)) * matExp ((-((β / 2 + β / 2 : ℝ) : ℂ)) • (H₀ + V)) *
          (matExp (((β / 2 : ℝ) : ℂ) • H₀) * Ω₀) := by simp only [Matrix.mul_assoc]
      _ = matExp ((-((β : ℝ) : ℂ)) • (H₀ + V)) := by
          rw [hinvL, hinvR, Matrix.one_mul, Matrix.mul_one, show β / 2 + β / 2 = β by ring]
      _ = gibbsUnnorm β (H₀ + V) := by unfold gibbsUnnorm; simp [neg_smul]
  have hHasSum_Ω : HasSum (fun m : ℕ => conjΩ (((-1 : ℂ) ^ m) • iterSimplexInt V_ev a m b)) (conjΩ (F b)) :=
    hHasSum_F.map conjΩ.toAddMonoidHom conjΩ.continuous
  rw [hΩF] at hHasSum_Ω
  refine hHasSum_Ω.congr_fun fun m => ?_
  symm
  change conjΩ (((-1 : ℂ) ^ m) • iterSimplexInt V_ev a m b) = _
  rw [hSimplex_eq m, smul_smul]
  have hsmul : conjΩ ((((-1 : ℂ) ^ m) * ((m.factorial : ℂ))⁻¹) •
      ∫ s in symDysonCube β m, (List.finRange m).foldr (fun j acc => V_ev (s (timeSortPerm s j)) * acc) 1) =
      (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) •
        conjΩ (∫ s in symDysonCube β m, (List.finRange m).foldr (fun j acc => V_ev (s (timeSortPerm s j)) * acc) 1) := by
    change Ω₀ * ((((-1 : ℂ) ^ m) * ((m.factorial : ℂ))⁻¹) • _) * Ω₀ =
      (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) • (Ω₀ * _ * Ω₀)
    rw [Matrix.mul_smul, Matrix.smul_mul, div_eq_mul_inv]
  rw [hsmul]; congr 1
  -- Pull `conjΩ` inside the cube integral!
  have hint_cube : MeasureTheory.IntegrableOn
      (fun s : Fin m → ℝ => (List.finRange m).foldr (fun j acc => V_ev (s (timeSortPerm s j)) * acc) 1)
      (symDysonCube β m) MeasureTheory.volume := by
    have hpart_ae' : (symDysonCube β m : Set (Fin m → ℝ)) =ᵐ[MeasureTheory.volume]
        ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), symDysonSimplex β σ := by
      have hsub1 : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), symDysonSimplex β σ) ⊆ symDysonCube β m := by
        intro s hs; rcases Set.mem_iUnion₂.mp hs with ⟨σ, _, hσ⟩; exact hσ.1
      have hdiff_sub : symDysonCube β m \ (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), symDysonSimplex β σ) ⊆
          {s : Fin m → ℝ | ¬ Function.Injective s} := by
        intro s ⟨hs_cube, hs_not⟩ hs_inj
        rcases exists_strictAnti_perm_of_injective hs_inj with ⟨σ, hσ⟩
        exact hs_not (Set.mem_biUnion (Finset.mem_univ σ) ⟨hs_cube, hσ⟩)
      exact MeasureTheory.ae_eq_set.mpr ⟨MeasureTheory.measure_mono_null hdiff_sub (volume_dyson_diag_zero m),
        MeasureTheory.measure_mono_null (Set.diff_eq_empty.mpr hsub1 ▸ Set.Subset.rfl) MeasureTheory.measure_empty⟩
    rw [MeasureTheory.integrableOn_congr_set_ae hpart_ae', MeasureTheory.integrableOn_finset_iUnion]
    intro σ _
    have hmeas_σ : MeasurableSet (symDysonSimplex β σ) := by
      have h1 : MeasurableSet (symDysonCube β m) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
      have h2 : MeasurableSet {s : Fin m → ℝ | ∀ a b : Fin m, a < b → s (σ b) < s (σ a)} := by
        have : {s : Fin m → ℝ | ∀ a b : Fin m, a < b → s (σ b) < s (σ a)} =
            ⋂ p ∈ (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2),
              {s : Fin m → ℝ | s (σ p.2) < s (σ p.1)} := by
          ext s; simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h p hp => h p.1 p.2 hp, fun h i j hij => h (i, j) hij⟩
        rw [this]
        exact MeasurableSet.biInter (Finset.countable_toSet _) fun p _ =>
          isOpen_lt (continuous_apply (σ p.2)) (continuous_apply (σ p.1)) |>.measurableSet
      exact h1.inter h2
    have hcont_σ : Continuous (fun s : Fin m → ℝ => (List.finRange m).foldr (fun j acc => V_ev (s (σ j)) * acc) 1) := by
      have hfold_c : ∀ l : List (Fin m), Continuous (fun s : Fin m → ℝ => l.foldr (fun j acc => V_ev (s (σ j)) * acc) 1) := fun l => by
        induction l with
        | nil => exact continuous_const
        | cons j js ihj => exact (hVev_cont.comp (continuous_apply (σ j))).mul ihj
      exact hfold_c (List.finRange m)
    have hcongr_σ : Set.EqOn
        (fun s : Fin m → ℝ => (List.finRange m).foldr (fun j acc => V_ev (s (σ j)) * acc) 1)
        (fun s : Fin m → ℝ => (List.finRange m).foldr (fun j acc => V_ev (s (timeSortPerm s j)) * acc) 1)
        (symDysonSimplex β σ) := fun s hs => by dsimp only; rw [timeSortPerm_eq_of_strictAnti hs.2]
    have hsub_s : symDysonSimplex β σ ⊆ symDysonCube β m := fun _ hs => hs.1
    exact (((hcont_σ.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
      hsub_s).congr_fun hcongr_σ hmeas_σ)
  exact (conjΩ.integral_comp_comm hint_cube).symm

/-! ### 3. Single-Insertion Records (`InsRec`), Reversal Involution, Dilation Expansion, and `(6.3)` Decay -/

/-- Per-site scaled perturbation `λ V̂_x` at site `x : Λ`. -/
noncomputable def QuadraticMajoranaHam.V_site {Λ : Finset Site} {k₀ r : ℕ} {J lam : ℝ}
    (sys : QuadraticMajoranaHam Λ k₀ r J lam) (x : Λ) : ClOp Λ k₀ :=
  (lam : ℂ) • sys.V_hat x

lemma QuadraticMajoranaHam.V_site_herm {Λ : Finset Site} {k₀ r : ℕ} {J lam : ℝ}
    (sys : QuadraticMajoranaHam Λ k₀ r J lam) (x : Λ) :
    (sys.V_site x).IsHermitian := by
  change ((lam : ℂ) • sys.V_hat x)ᴴ = (lam : ℂ) • sys.V_hat x
  rw [Matrix.conjTranspose_smul, show star (lam : ℂ) = (lam : ℂ) by simp, (sys.hV_herm x).eq]

lemma QuadraticMajoranaHam.V_site_even {Λ : Finset Site} {k₀ r : ℕ} {J lam : ℝ}
    (sys : QuadraticMajoranaHam Λ k₀ r J lam) (x : Λ) :
    IsParityEven (sys.V_site x) := by
  unfold IsParityEven QuadraticMajoranaHam.V_site
  rw [Matrix.mul_smul, Matrix.smul_mul, sys.hV_even x]

lemma QuadraticMajoranaHam.V_site_supp {Λ : Finset Site} {k₀ r : ℕ} {J lam : ℝ}
    (sys : QuadraticMajoranaHam Λ k₀ r J lam) (x : Λ) :
    IsFermSupportedOn (l1Ball Λ r x.1) (sys.V_site x) :=
  Submodule.smul_mem _ _ (sys.hV_supp x)

lemma QuadraticMajoranaHam.V_site_norm {Λ : Finset Site} {k₀ r : ℕ} {J lam : ℝ}
    (sys : QuadraticMajoranaHam Λ k₀ r J lam) (x : Λ) :
    opNorm (sys.V_site x) ≤ lam := by
  unfold QuadraticMajoranaHam.V_site opNorm
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg sys.hlam]
  exact le_trans (mul_le_mul_of_nonneg_left (sys.hV_norm x) sys.hlam) (by rw [mul_one])

/-- Single-insertion record at site `x : T`:
- `I ⊆ modesOf T k₀ (l1Ball T r x)` of even cardinality `2k`,
- `J ⊆ MajoranaIdx K k₀` of cardinality `p ≤ |I|` (physical boundary modes),
- `b : Fin (|I| - |J|) → MajoranaIdx T k₀` (auxiliary modes contracted via `C`). -/
abbrev InsRec (T K : Finset Site) (k₀ r : ℕ) (x : T) : Type :=
  Σ (I : {I : Finset (MajoranaIdx T k₀) // I ⊆ modesOf T k₀ (l1Ball T r x.1) ∧ Even I.card}),
  Σ (J : {J : Finset (MajoranaIdx K k₀) // J.card ≤ I.1.card}),
    (Fin (I.1.card - J.1.card) → MajoranaIdx T k₀)

namespace InsRec

def p {T K : Finset Site} {k₀ r : ℕ} {x : T} (α : InsRec T K k₀ r x) : ℕ := α.2.1.1.card
def q {T K : Finset Site} {k₀ r : ℕ} {x : T} (α : InsRec T K k₀ r x) : ℕ := α.1.1.card - α.2.1.1.card

/-- Label set `L(x, α) = {inl x} ∪ {inr u | u ∈ J}` in `B2Label T K k₀`. -/
def labels {T K : Finset Site} {k₀ r : ℕ} (x : T) (α : InsRec T K k₀ r x) :
    Finset (B2Label T K k₀) :=
  insert (Sum.inl x) (α.2.1.1.image Sum.inr)

/-- Physical Majorana monomial `γ_J ∈ Cl(K)`. -/
noncomputable def physOp {T K : Finset Site} {k₀ r : ℕ} {x : T} (α : InsRec T K k₀ r x) :
    ClOp K k₀ :=
  majoranaMonomial α.2.1.1

/-- Ordered list of auxiliary `T`-Majorana indices contracted by `C`. -/
def auxModes {T K : Finset Site} {k₀ r : ℕ} {x : T} (α : InsRec T K k₀ r x) :
    List (MajoranaIdx T k₀) :=
  (List.finRange α.q).map α.2.2

/-- Reversal involution on auxiliary slots (used for Hermiticity in Lemma 6.5). -/
def rev {T K : Finset Site} {k₀ r : ℕ} {x : T} (α : InsRec T K k₀ r x) : InsRec T K k₀ r x :=
  ⟨α.1, α.2.1, fun i => α.2.2 i.rev⟩

@[simp] lemma rev_rev {T K : Finset Site} {k₀ r : ℕ} {x : T} (α : InsRec T K k₀ r x) :
    α.rev.rev = α := by
  rcases α with ⟨I, J, b⟩
  simp only [rev, Sigma.mk.inj_iff, heq_eq_eq, true_and]
  funext i; simp

@[simp] lemma rev_p {T K : Finset Site} {k₀ r : ℕ} {x : T} (α : InsRec T K k₀ r x) :
    α.rev.p = α.p := rfl

@[simp] lemma rev_q {T K : Finset Site} {k₀ r : ℕ} {x : T} (α : InsRec T K k₀ r x) :
    α.rev.q = α.q := rfl

@[simp] lemma rev_labels {T K : Finset Site} {k₀ r : ℕ} (x : T) (α : InsRec T K k₀ r x) :
    α.rev.labels x = α.labels x := rfl

lemma rev_auxModes {T K : Finset Site} {k₀ r : ℕ} {x : T} (α : InsRec T K k₀ r x) :
    α.rev.auxModes = α.auxModes.reverse := by
  rcases α with ⟨I, J, b⟩
  unfold auxModes rev q
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_map, List.length_finRange, List.length_reverse] at hi1 hi2
    rw [List.getElem_map, List.getElem_reverse, List.getElem_map]
    simp only [List.getElem_finRange]
    congr 1; ext; simp [Fin.rev]; omega

/-- Imaginary-time single-particle propagator `E(s) = exp(-i s A₀)`. -/
noncomputable def evMat {T : Finset Site} {k₀ r : ℕ} {J_ham lam : ℝ}
    (sys : QuadraticMajoranaHam T k₀ r J_ham lam) (s : ℝ) :
    Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ :=
  matExp (((-s : ℂ) * Complex.I) • (sys.A₀.map Complex.ofReal))

/-- Antisymmetrized single-insertion scalar weight `c(x, s, α)`. -/
noncomputable def coeff {T K : Finset Site} {k₀ r : ℕ} {J_ham lam : ℝ}
    (sys : QuadraticMajoranaHam T k₀ r J_ham lam)
    (B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ)
    (x : T) (s : ℝ) (α : InsRec T K k₀ r x) : ℂ :=
  let I := α.1.1
  let J := α.2.1.1
  let b := α.2.2
  let p := J.card
  let q := I.card - J.card
  let hlenI : (majoranaOrderedList I).length = I.card := mol_length I
  let hlenJ : (majoranaOrderedList J).length = p := mol_length J
  let cI : ℂ := ((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial I)ᴴ * sys.V_site x).trace
  let E := evMat sys s
  let EB := E * B
  ((q.factorial : ℂ))⁻¹ * cI *
    ∑ π : Equiv.Perm (Fin I.card), ((π.sign : ℤ) : ℂ) *
      (∏ j : Fin p, EB ((majoranaOrderedList I)[(π ⟨j.1, by have : J.card ≤ I.card := α.2.1.2; omega⟩).1]'(by rw [hlenI]; exact (π _).2))
                       ((majoranaOrderedList J)[j.1]'(by rw [hlenJ]; exact j.2))) *
      (∏ j : Fin q, E ((majoranaOrderedList I)[(π ⟨p + j.1, by have : J.card ≤ I.card := α.2.1.2; omega⟩).1]'(by rw [hlenI]; exact (π _).2))
                      (b j))

lemma p_add_q_even {T K : Finset Site} {k₀ r : ℕ} {x : T} (α : InsRec T K k₀ r x) :
    Even (α.p + α.q) := by
  unfold p q; rw [Nat.add_sub_of_le α.2.1.2]; exact α.1.2.2

lemma coeff_continuous {T K : Finset Site} {k₀ r : ℕ} {J_ham lam : ℝ}
    (sys : QuadraticMajoranaHam T k₀ r J_ham lam)
    (B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ)
    (x : T) (α : InsRec T K k₀ r x) :
    Continuous (fun s : ℝ => α.coeff sys B x s) := by
  unfold coeff evMat
  have hE_cont : Continuous (fun s : ℝ => matExp (((-s : ℂ) * Complex.I) • (sys.A₀.map Complex.ofReal))) :=
    continuous_matExp.comp (((Complex.continuous_ofReal.neg).mul continuous_const).smul continuous_const)
  have hEB_entry : ∀ a u, Continuous (fun s : ℝ => (matExp (((-s : ℂ) * Complex.I) • (sys.A₀.map Complex.ofReal)) * B) a u) := fun a u => by
    change Continuous fun s : ℝ => ∑ c : MajoranaIdx T k₀, matExp (((-s : ℂ) * Complex.I) • (sys.A₀.map Complex.ofReal)) a c * B c u
    exact continuous_sum_aux Finset.univ _ fun c _ => ((continuous_mat_entry a c).comp hE_cont).mul continuous_const
  have hcont_prod : ∀ {ι : Type} (S : Finset ι) (f : ι → ℝ → ℂ),
      (∀ i ∈ S, Continuous (f i)) → Continuous fun s : ℝ => ∏ i ∈ S, f i s := fun S f hf => by
    induction S using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a t hat iht =>
      have hfn : (fun s : ℝ => ∏ i ∈ insert a t, f i s) = fun s => f a s * ∏ i ∈ t, f i s := by
        funext s; exact Finset.prod_insert hat
      rw [hfn]; exact (hf a (Finset.mem_insert_self _ _)).mul (iht fun i hi => hf i (Finset.mem_insert_of_mem hi))
  refine continuous_const.mul (continuous_sum_aux Finset.univ _ fun π _ => ?_)
  refine (continuous_const.mul (hcont_prod Finset.univ _ fun j _ => hEB_entry _ _)).mul
    (hcont_prod Finset.univ _ fun j _ => (continuous_mat_entry _ _).comp hE_cont)

end InsRec

/-- Inter-insertion graded sign `(-1) ^ (∑_{a < b} q_a * p_b)` arising from moving all physical
Majorana modes past all earlier auxiliary Majorana modes. -/
def interSign {T K : Finset Site} {k₀ r m : ℕ}
    (recs : Fin m → Σ x : T, InsRec T K k₀ r x) : ℂ :=
  (-1 : ℂ) ^ (∑ a : Fin m, ∑ b : Fin m, if a < b then (recs a).2.q * (recs b).2.p else 0)

lemma interSign_rev {T K : Finset Site} {k₀ r m : ℕ}
    (recs : Fin m → Σ x : T, InsRec T K k₀ r x) :
    interSign (fun j => ⟨(recs j.rev).1, (recs j.rev).2.rev⟩) = interSign recs := by
  unfold interSign
  have hmod :
      (∑ a : Fin m, ∑ b : Fin m, if a < b then (recs a.rev).2.q * (recs b.rev).2.p else 0) % 2 =
      (∑ a : Fin m, ∑ b : Fin m, if a < b then (recs a).2.q * (recs b).2.p else 0) % 2 := by
    have hbij :
        (∑ a : Fin m, ∑ b : Fin m, if a < b then (recs a.rev).2.q * (recs b.rev).2.p else 0) =
        ∑ a : Fin m, ∑ b : Fin m, if a < b then (recs b).2.q * (recs a).2.p else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_bij (fun b _ => b.rev) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.rev_injective h) (fun b _ => ⟨b.rev, Finset.mem_univ _, Fin.rev_rev b⟩)
        fun b _ => ?_
      refine Finset.sum_bij (fun a _ => a.rev) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.rev_injective h) (fun a _ => ⟨a.rev, Finset.mem_univ _, Fin.rev_rev a⟩)
        fun a _ => ?_
      simp [Fin.rev_lt_rev]
    rw [hbij]
    have hsum_mod : ∀ (S : Finset (Fin m)) (f g : Fin m → ℕ),
        (∀ x ∈ S, f x % 2 = g x % 2) → (∑ x ∈ S, f x) % 2 = (∑ x ∈ S, g x) % 2 := by
      intro S f g hfg
      induction S using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        have h1 := hfg x (Finset.mem_insert_self _ _)
        have h2 := ih (fun y hy => hfg y (Finset.mem_insert_of_mem hy))
        omega
    refine hsum_mod Finset.univ _ _ fun a _ => hsum_mod Finset.univ _ _ fun b _ => ?_
    split_ifs
    · have ha : (recs a).2.p % 2 = (recs a).2.q % 2 := by
        rcases (recs a).2.p_add_q_even with ⟨k, hk⟩; omega
      have hb : (recs b).2.p % 2 = (recs b).2.q % 2 := by
        rcases (recs b).2.p_add_q_even with ⟨k, hk⟩; omega
      rw [Nat.mul_mod ((recs b).2.q), Nat.mul_mod ((recs a).2.q), ← ha, ← hb, mul_comm]
    · rfl
  have hpow_mod : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := fun a b h => by
    rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add, pow_mul, pow_mul]; norm_num
  exact hpow_mod _ _ hmod

/-- Adjoint of a Majorana monomial: `(majoranaMonomial I)ᴴ = (-1)^{|I|(|I|-1)/2} • majoranaMonomial I`. -/
lemma majoranaMonomial_conjTranspose_eq {Λ : Finset Site} {k₀ : ℕ}
    (I : Finset (MajoranaIdx Λ k₀)) :
    (majoranaMonomial I)ᴴ = ((-1 : ℂ) ^ (I.card * (I.card - 1) / 2)) • majoranaMonomial I := by
  have hlist : ∀ (L : List (MajoranaIdx Λ k₀)), L.Nodup →
      (L.foldr (fun a acc => majorana a * acc) 1)ᴴ =
        ((-1 : ℂ) ^ (L.length * (L.length - 1) / 2)) • L.foldr (fun a acc => majorana a * acc) 1 := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a t ih =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨hat, hndt⟩
      simp only [List.foldr_cons, Matrix.conjTranspose_mul, (majorana_isHermitian a).eq, ih hndt,
        Matrix.smul_mul]
      -- Move `majorana a` past `t.foldr ...` using `majorana_anticomm` since `a ∉ t`!
      have hcomm_t : ∀ (l : List (MajoranaIdx Λ k₀)), a ∉ l →
          l.foldr (fun b acc => majorana b * acc) 1 * majorana a =
            ((-1 : ℂ) ^ l.length) • (majorana a * l.foldr (fun b acc => majorana b * acc) 1) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons b bs ihb =>
          intro hnot
          have hne : b ≠ a := fun h => hnot (h ▸ List.mem_cons_self)
          have hnot' : a ∉ bs := fun h => hnot (List.mem_cons_of_mem _ h)
          simp only [List.foldr_cons, List.length_cons, Matrix.mul_assoc, ihb hnot', Matrix.mul_smul,
            pow_succ']
          have hanti : majorana b * majorana a = -(majorana a * majorana b) :=
            eq_neg_of_add_eq_zero_left (by simpa [hne] using majorana_anticomm b a)
          rw [← Matrix.mul_assoc (majorana b) (majorana a), hanti, Matrix.neg_mul,
            smul_neg, ← neg_smul, neg_one_mul, Matrix.mul_assoc]
      rw [hcomm_t t hat, smul_smul, ← pow_add]
      congr 1; congr 1
      simp only [List.length_cons, Nat.add_sub_cancel]
      have hdiv : (t.length + 1) * t.length / 2 = t.length * (t.length - 1) / 2 + t.length := by
        cases hlen : t.length with
        | zero => simp
        | succ m =>
          have h1 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
          rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
          simp [Nat.mul_comm]
      omega
  unfold majoranaMonomial
  rw [hlist (majoranaOrderedList I) (mol_nodup I), mol_length I]

/-- Sign of the permutation on `Fin n` that fixes `0..p-1` and reverses `p..n-1`. -/
lemma sign_revTail_perm {n p : ℕ} (hp : p ≤ n) :
    let q := n - p
    let revTail : Equiv.Perm (Fin n) :=
      { toFun := fun i => if h : i.1 < p then i else ⟨p + (n - 1 - i.1), by omega⟩
        invFun := fun i => if h : i.1 < p then i else ⟨p + (n - 1 - i.1), by omega⟩
        left_inv := fun i => by
          ext; dsimp only
          by_cases h : i.1 < p
          · simp only [h, ↓reduceDIte]
          · simp only [h, ↓reduceDIte, show ¬ p + (n - 1 - i.1) < p by omega]; omega
        right_inv := fun i => by
          ext; dsimp only
          by_cases h : i.1 < p
          · simp only [h, ↓reduceDIte]
          · simp only [h, ↓reduceDIte, show ¬ p + (n - 1 - i.1) < p by omega]; omega }
    ((revTail.sign : ℤ) : ℂ) = (-1 : ℂ) ^ (q * (q - 1) / 2) := by
  intro q revTail
  have hmod : (q / 2) % 2 = (q * (q - 1) / 2) % 2 := by
    have hgen : ∀ k : ℕ, (k / 2) % 2 = (k * (k - 1) / 2) % 2 := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        match k with
        | 0 | 1 | 2 | 3 => decide
        | k' + 4 =>
          have h1 : (k' + 4) / 2 = k' / 2 + 2 := by omega
          have h2 : (k' + 4) * (k' + 4 - 1) = k' * (k' - 1) + 4 * (2 * k' + 3) := by
            cases k' with
            | zero => decide
            | succ r =>
              rw [show r + 1 + 4 - 1 = r + 4 by omega, show r + 1 - 1 = r by omega]; ring
          have h3 : (k' + 4) * (k' + 4 - 1) / 2 = k' * (k' - 1) / 2 + 2 * (2 * k' + 3) := by
            rw [h2, show 4 * (2 * k' + 3) = 2 * (2 * (2 * k' + 3)) by ring, Nat.add_mul_div_left _ _ (by norm_num)]
          rw [h1, h3]; have := ih k' (by omega); omega
    exact hgen q
  have hprod : revTail = (List.finRange (q / 2)).foldr
      (fun j acc => Equiv.swap (⟨p + j.1, by have := j.2; omega⟩ : Fin n) ⟨p + (q - 1 - j.1), by have := j.2; omega⟩ * acc) 1 := by
    have hpref : ∀ (k : ℕ) (hk : k ≤ q / 2) (i : Fin n),
        ((List.finRange k).foldr
          (fun j acc => Equiv.swap (⟨p + j.1, by have := j.2; omega⟩ : Fin n) ⟨p + (q - 1 - j.1), by have := j.2; omega⟩ * acc) 1) i =
        if h : p ≤ i.1 ∧ (i.1 - p < k ∨ n - 1 - i.1 < k) then ⟨p + (n - 1 - i.1), by omega⟩ else i := by
      intro k
      induction k with
      | zero => intro _ i; simp
      | succ k ih =>
        intro hk i
        have hfr_succ : List.finRange (k + 1) = (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
          apply List.ext_getElem (by simp)
          intro r hr1 hr2
          by_cases hrk : r < k
          · rw [List.getElem_finRange, List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_finRange]; rfl
          · have hr_eq : r = k := by simp at hr1; omega
            subst hr_eq; rw [List.getElem_finRange, List.getElem_append_right (by simp)]; simp [Fin.last]
        rw [hfr_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, mul_one, List.foldr_map]
        have hfold_mul : ∀ (l : List (Fin k)) (g : Equiv.Perm (Fin n)),
            l.foldr (fun j acc => Equiv.swap (⟨p + j.1, by have := j.2; omega⟩ : Fin n) ⟨p + (q - 1 - j.1), by have := j.2; omega⟩ * acc) g =
            (l.foldr (fun j acc => Equiv.swap (⟨p + j.1, by have := j.2; omega⟩ : Fin n) ⟨p + (q - 1 - j.1), by have := j.2; omega⟩ * acc) 1) * g := by
          intro l g; induction l with
          | nil => simp
          | cons a t iht => simp only [List.foldr_cons, iht, mul_assoc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [hfold_mul, Equiv.Perm.coe_mul, Function.comp_apply, ih (by omega)]
        set a : Fin n := ⟨p + k, by omega⟩
        set b : Fin n := ⟨p + (q - 1 - k), by omega⟩
        by_cases hia : i = a
        · subst hia
          rw [Equiv.swap_apply_left]
          have hnot : ¬ (p ≤ b.1 ∧ (b.1 - p < k ∨ n - 1 - b.1 < k)) := by simp [b, q]; omega
          have hyes : p ≤ a.1 ∧ (a.1 - p < k + 1 ∨ n - 1 - a.1 < k + 1) := by simp [a]
          rw [dif_neg hnot, dif_pos hyes]; ext; simp [a, b, q]; omega
        · by_cases hib : i = b
          · subst hib
            rw [Equiv.swap_apply_right]
            have hnot : ¬ (p ≤ a.1 ∧ (a.1 - p < k ∨ n - 1 - a.1 < k)) := by simp [a]; omega
            have hyes : p ≤ b.1 ∧ (b.1 - p < k + 1 ∨ n - 1 - b.1 < k + 1) := by simp [b, q]; omega
            rw [dif_neg hnot, dif_pos hyes]; ext; simp [a, b, q]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
            have hne1 : i.1 ≠ p + k := fun h => hia (Fin.ext h)
            have hne2 : i.1 ≠ p + (q - 1 - k) := fun h => hib (Fin.ext h)
            have hiff : (p ≤ i.1 ∧ (i.1 - p < k ∨ n - 1 - i.1 < k)) ↔
                (p ≤ i.1 ∧ (i.1 - p < k + 1 ∨ n - 1 - i.1 < k + 1)) := by
              have := i.2; omega
            by_cases h1 : p ≤ i.1 ∧ (i.1 - p < k ∨ n - 1 - i.1 < k)
            · rw [dif_pos h1, dif_pos (hiff.mp h1)]
            · rw [dif_neg h1, dif_neg (fun h2 => h1 (hiff.mpr h2))]
    ext i
    rw [hpref (q / 2) (le_refl _) i]
    simp only [revTail, Equiv.coe_fn_mk]
    by_cases hi : i.1 < p
    · rw [dif_pos hi, dif_neg (by omega)]
    · rw [dif_neg hi]
      by_cases hmid : p ≤ i.1 ∧ (i.1 - p < q / 2 ∨ n - 1 - i.1 < q / 2)
      · rw [dif_pos hmid]
      · rw [dif_neg hmid]; have := i.2; dsimp only [q] at *; omega
  have hsign_fold : ∀ (k : ℕ) (hk : k ≤ q / 2),
      ((((List.finRange k).foldr
        (fun j acc => Equiv.swap (⟨p + j.1, by have := j.2; omega⟩ : Fin n) ⟨p + (q - 1 - j.1), by have := j.2; omega⟩ * acc) 1).sign : ℤ) : ℂ) =
      (-1 : ℂ) ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hfr_succ : List.finRange (k + 1) = (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
        apply List.ext_getElem (by simp)
        intro r hr1 hr2
        by_cases hrk : r < k
        · rw [List.getElem_finRange, List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_finRange]; rfl
        · have hr_eq : r = k := by simp at hr1; omega
          subst hr_eq; rw [List.getElem_finRange, List.getElem_append_right (by simp)]; simp [Fin.last]
      rw [hfr_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, mul_one, List.foldr_map]
      have hfold_mul : ∀ (l : List (Fin k)) (g : Equiv.Perm (Fin n)),
          l.foldr (fun j acc => Equiv.swap (⟨p + j.1, by have := j.2; omega⟩ : Fin n) ⟨p + (q - 1 - j.1), by have := j.2; omega⟩ * acc) g =
          (l.foldr (fun j acc => Equiv.swap (⟨p + j.1, by have := j.2; omega⟩ : Fin n) ⟨p + (q - 1 - j.1), by have := j.2; omega⟩ * acc) 1) * g := by
        intro l g; induction l with
        | nil => simp
        | cons a t iht => simp only [List.foldr_cons, iht, mul_assoc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [hfold_mul, map_mul, Units.val_mul, Int.cast_mul, ih (by omega)]
      have hne : (⟨p + k, by omega⟩ : Fin n) ≠ ⟨p + (q - 1 - k), by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      rw [Equiv.Perm.sign_swap hne, pow_succ]; norm_num
  rw [hprod, hsign_fold (q / 2) (le_refl _)]
  have hpow_mod : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := fun a b h => by
    rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add, pow_mul, pow_mul]; norm_num
  exact hpow_mod _ _ hmod

/-- Exact single-insertion adjoint-reversal identity for Lemma 6.5 (Hermiticity). -/
lemma insRec_rev_coeff_physOp
    {T K : Finset Site} {k₀ r : ℕ} {J_ham lam : ℝ}
    (sys : QuadraticMajoranaHam T k₀ r J_ham lam)
    {B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ}
    (hB_real : ∀ a u, (B a u).im = 0)
    (x : T) (s : ℝ) (α : InsRec T K k₀ r x) :
    star (α.coeff sys B x s) • (α.physOp)ᴴ =
      ((-1 : ℂ) ^ α.q) • (α.rev.coeff sys B x (-s) • α.rev.physOp) := by
  let I := α.1.1
  let J := α.2.1.1
  -- 1) `star cI = (-1)^{|I|/2} * cI`
  have hcI_star :
      star (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial I)ᴴ * sys.V_site x).trace) =
      ((-1 : ℂ) ^ (I.card * (I.card - 1) / 2)) *
        (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial I)ᴴ * sys.V_site x).trace) := by
    have htr_star : star ((majoranaMonomial I)ᴴ * sys.V_site x).trace =
        ((majoranaMonomial I) * sys.V_site x).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (sys.V_site_herm x).eq, Matrix.trace_mul_comm]
    rw [star_mul', star_inv₀, star_pow, show star (2 : ℂ) = 2 by simp, htr_star]
    have hself : majoranaMonomial I = ((-1 : ℂ) ^ (I.card * (I.card - 1) / 2)) • (majoranaMonomial I)ᴴ := by
      rw [majoranaMonomial_conjTranspose_eq, smul_smul, ← pow_add, ← two_mul, pow_mul]; norm_num
    conv_lhs => rw [hself]
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring
  -- 2) `star (evMat sys s a b) = evMat sys (-s) a b`
  have hE_star : ∀ a b, star (InsRec.evMat sys s a b) = InsRec.evMat sys (-s) a b := by
    have hmat_conj : ∀ (M : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ),
        (matExp M).map star = matExp (M.map star) := by
      intro M
      let φ : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ →+ Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ :=
        ⟨⟨fun X => X.map star, by ext i j; simp⟩, fun X Y => by ext i j; simp⟩
      have hcont : Continuous φ := by
        change Continuous (fun (X : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ) (i j : MajoranaIdx T k₀) => star (X i j))
        rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
        exact Complex.continuous_conj.comp (continuous_mat_entry i j)
      have hpow : ∀ n : ℕ, (M ^ n).map star = (M.map star) ^ n := fun n => by
        induction n with
        | zero => ext i j; simp [Matrix.one_apply]
        | succ n ih =>
          rw [pow_succ, pow_succ, ← ih]; ext i j
          simp [Matrix.mul_apply, map_sum, map_mul]
      have hsumM : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • M ^ k) := by
        simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) M
      unfold matExp; rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      dsimp only
      change φ (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • M ^ k) = _
      rw [← (hsumM.hasSum.map φ hcont).tsum_eq]
      refine tsum_congr fun k => ?_
      change (((k.factorial : ℂ)⁻¹) • M ^ k).map star = _
      ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, star_mul', star_inv₀,
        show star ((k.factorial : ℂ)) = (k.factorial : ℂ) from Complex.conj_natCast _]
      rw [← hpow k]; rfl
    intro a b
    have hM : ((((-s : ℂ) * Complex.I) • (sys.A₀.map Complex.ofReal)).map star) =
        (((-(-s) : ℂ) * Complex.I) • (sys.A₀.map Complex.ofReal)) := by
      ext i j; simp [RCLike.star_def, Complex.conj_ofReal, Complex.conj_I]
    have h := congrFun (congrFun (hmat_conj (((-s : ℂ) * Complex.I) • (sys.A₀.map Complex.ofReal))) a) b
    simpa only [InsRec.evMat, Matrix.map_apply, hM, Complex.ofReal_neg] using h
  have hEB_star : ∀ a u, star ((InsRec.evMat sys s * B) a u) = (InsRec.evMat sys (-s) * B) a u := fun a u => by
    simp only [Matrix.mul_apply, star_sum, star_mul', hE_star]
    apply Finset.sum_congr rfl; intro c _
    rw [show star (B c u) = B c u from Complex.ext (by simp) (by simp [hB_real c u])]
  -- 3) Reindex `π ↦ π * revTail` in `D(-s, I, J, b)`
  let revTail : Equiv.Perm (Fin I.card) :=
    { toFun := fun i => if h : i.1 < J.card then i else ⟨J.card + (I.card - 1 - i.1), by have := α.2.1.2; omega⟩
      invFun := fun i => if h : i.1 < J.card then i else ⟨J.card + (I.card - 1 - i.1), by have := α.2.1.2; omega⟩
      left_inv := fun i => by ext; by_cases h : i.1 < J.card <;> simp [h]; have := α.2.1.2; omega
      right_inv := fun i => by ext; by_cases h : i.1 < J.card <;> simp [h]; have := α.2.1.2; omega }
  have hD_star :
      star (∑ π : Equiv.Perm (Fin I.card), ((π.sign : ℤ) : ℂ) *
        (∏ j : Fin J.card, (InsRec.evMat sys s * B)
          ((majoranaOrderedList I)[(π ⟨j.1, by have := α.2.1.2; have := j.2; dsimp only [I, J] at *; omega⟩).1]'(by rw [mol_length]; exact (π _).2))
          ((majoranaOrderedList J)[j.1]'(by rw [mol_length]; exact j.2))) *
        (∏ j : Fin (I.card - J.card), InsRec.evMat sys s
          ((majoranaOrderedList I)[(π ⟨J.card + j.1, by have := α.2.1.2; have := j.2; dsimp only [I, J] at *; omega⟩).1]'(by rw [mol_length]; exact (π _).2))
          (α.2.2 j))) =
      ((-1 : ℂ) ^ ((I.card - J.card) * ((I.card - J.card) - 1) / 2)) *
      (∑ π : Equiv.Perm (Fin I.card), ((π.sign : ℤ) : ℂ) *
        (∏ j : Fin J.card, (InsRec.evMat sys (-s) * B)
          ((majoranaOrderedList I)[(π ⟨j.1, by have := α.2.1.2; have := j.2; dsimp only [I, J] at *; omega⟩).1]'(by rw [mol_length]; exact (π _).2))
          ((majoranaOrderedList J)[j.1]'(by rw [mol_length]; exact j.2))) *
        (∏ j : Fin (I.card - J.card), InsRec.evMat sys (-s)
          ((majoranaOrderedList I)[(π ⟨J.card + j.1, by have := α.2.1.2; have := j.2; dsimp only [I, J] at *; omega⟩).1]'(by rw [mol_length]; exact (π _).2))
          (α.2.2 j.rev))) := by
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun π _ => π * revTail) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => mul_right_cancel h) (fun π _ => ⟨π * revTail⁻¹, Finset.mem_univ _, by simp⟩)
      fun π _ => ?_
    simp only [star_mul', star_prod, hEB_star, hE_star, show star ((π.sign : ℤ) : ℂ) = ((π.sign : ℤ) : ℂ) by simp]
    have hsign_rt : ((revTail.sign : ℤ) : ℂ) = (-1 : ℂ) ^ ((I.card - J.card) * ((I.card - J.card) - 1) / 2) := sign_revTail_perm α.2.1.2
    rw [map_mul, Units.val_mul, Int.cast_mul, hsign_rt]
    have hprod1 : ∀ j : Fin J.card,
        (π * revTail) ⟨j.1, by have := α.2.1.2; have := j.2; dsimp only [I, J] at *; omega⟩ =
        π ⟨j.1, by have := α.2.1.2; have := j.2; dsimp only [I, J] at *; omega⟩ := fun j => by
      simp [revTail, j.2]
    have hprod2 :
        (∏ j : Fin (I.card - J.card), InsRec.evMat sys (-s)
          ((majoranaOrderedList I)[((π * revTail) ⟨J.card + j.1, by have := α.2.1.2; have := j.2; dsimp only [I, J] at *; omega⟩).1]'(by rw [mol_length]; exact ((π * revTail) _).2))
          (α.2.2 j.rev)) =
        ∏ j : Fin (I.card - J.card), InsRec.evMat sys (-s)
          ((majoranaOrderedList I)[(π ⟨J.card + j.1, by have := α.2.1.2; have := j.2; dsimp only [I, J] at *; omega⟩).1]'(by rw [mol_length]; exact (π _).2))
          (α.2.2 j) := by
      refine Finset.prod_bij (fun j _ => j.rev) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.rev_injective h) (fun j _ => ⟨j.rev, Finset.mem_univ _, Fin.rev_rev j⟩)
        fun j _ => ?_
      congr 2
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, revTail, Equiv.coe_fn_mk,
          show ¬ J.card + j.1 < J.card by omega, ↓reduceDIte]
        congr 2; ext; simp only [Fin.rev]; have := α.2.1.2; have := j.2; dsimp only [I, J] at *; omega
    simp_rw [hprod1]; rw [hprod2]
    have hsq : ((-1 : ℂ) ^ ((I.card - J.card) * ((I.card - J.card) - 1) / 2)) *
        ((-1 : ℂ) ^ ((I.card - J.card) * ((I.card - J.card) - 1) / 2)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc ((π.sign : ℤ) : ℂ) * _ * _
        = (((-1 : ℂ) ^ ((I.card - J.card) * ((I.card - J.card) - 1) / 2)) *
            ((-1 : ℂ) ^ ((I.card - J.card) * ((I.card - J.card) - 1) / 2))) * (((π.sign : ℤ) : ℂ) * _ * _) := by
          rw [hsq, one_mul]
      _ = _ := by ring
  -- 4) Combine all three signs: `I(I-1)/2 + q(q-1)/2 + p(p-1)/2 ≡ q (mod 2)`!
  unfold InsRec.coeff InsRec.physOp InsRec.rev
  rw [star_mul', star_mul', star_inv₀, show star (((I.card - J.card).factorial : ℂ)) = ((I.card - J.card).factorial : ℂ) from Complex.conj_natCast _]
  change ((((α.q.factorial : ℂ))⁻¹ * star (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial I)ᴴ * sys.V_site x).trace)) *
      star (∑ π : Equiv.Perm (Fin I.card), ((π.sign : ℤ) : ℂ) *
        (∏ j : Fin J.card, (InsRec.evMat sys s * B)
          ((majoranaOrderedList I)[(π ⟨j.1, by have := α.2.1.2; have := j.2; dsimp only [I, J] at *; omega⟩).1]'(by rw [mol_length]; exact (π _).2))
          ((majoranaOrderedList J)[j.1]'(by rw [mol_length]; exact j.2))) *
        (∏ j : Fin (I.card - J.card), InsRec.evMat sys s
          ((majoranaOrderedList I)[(π ⟨J.card + j.1, by have := α.2.1.2; have := j.2; dsimp only [I, J] at *; omega⟩).1]'(by rw [mol_length]; exact (π _).2))
          (α.2.2 j)))) • (majoranaMonomial J)ᴴ = _
  rw [hcI_star, hD_star, majoranaMonomial_conjTranspose_eq J, smul_smul, smul_smul]
  congr 1
  have hparity : (I.card * (I.card - 1) / 2 + α.q * (α.q - 1) / 2 + α.p * (α.p - 1) / 2) % 2 = α.q % 2 := by
    have hgen : ∀ k : ℕ, (k * (k - 1) / 2) % 2 = (k / 2) % 2 := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        match k with
        | 0 | 1 | 2 | 3 => decide
        | k' + 4 =>
          have h1 : (k' + 4) / 2 = k' / 2 + 2 := by omega
          have h2 : (k' + 4) * (k' + 4 - 1) = k' * (k' - 1) + 4 * (2 * k' + 3) := by
            cases k' with
            | zero => decide
            | succ r =>
              rw [show r + 1 + 4 - 1 = r + 4 by omega, show r + 1 - 1 = r by omega]; ring
          have h3 : (k' + 4) * (k' + 4 - 1) / 2 = k' * (k' - 1) / 2 + 2 * (2 * k' + 3) := by
            rw [h2, show 4 * (2 * k' + 3) = 2 * (2 * (2 * k' + 3)) by ring, Nat.add_mul_div_left _ _ (by norm_num)]
          rw [h1, h3]; have := ih k' (by omega); omega
    have hsum_pq : α.p + α.q = I.card := Nat.add_sub_of_le α.2.1.2
    rcases α.1.2.2 with ⟨k, hk⟩
    have hI := hgen I.card
    have hq := hgen α.q
    have hp := hgen α.p
    dsimp only [InsRec.p, InsRec.q, I, J] at *
    omega
  have hpow_eq : ((-1 : ℂ) ^ (I.card * (I.card - 1) / 2)) * ((-1 : ℂ) ^ (α.q * (α.q - 1) / 2)) *
      ((-1 : ℂ) ^ (α.p * (α.p - 1) / 2)) = (-1 : ℂ) ^ α.q := by
    rw [← pow_add, ← pow_add]
    have hpow_mod : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := fun a b h => by
      rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add, pow_mul, pow_mul]; norm_num
    exact hpow_mod _ _ hparity
  dsimp only [InsRec.p, InsRec.q, I, J] at hpow_eq ⊢
  rw [← hpow_eq]; ring

/-- Local perturbation coefficient bound `‖c_{x, I}‖ ≤ lam`, plus vanishing outside `l1Ball r x`
or on odd-cardinality subsets `I`. -/
lemma sysV_monomial_coeff_props
    {T : Finset Site} {k₀ r : ℕ} {J_ham lam : ℝ}
    (sys : QuadraticMajoranaHam T k₀ r J_ham lam) (x : T) (I : Finset (MajoranaIdx T k₀)) :
    let cI : ℂ := ((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial I)ᴴ * sys.V_site x).trace
    (¬ I ⊆ modesOf T k₀ (l1Ball T r x.1) → cI = 0) ∧
    (¬ Even I.card → cI = 0) ∧
    ‖cI‖ ≤ lam := by
  intro cI
  refine ⟨?_, ?_, ?_⟩
  · intro hnot
    simp only [cI]
    have htr0 : ((majoranaMonomial I)ᴴ * sys.V_site x).trace = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ (sys.V_site_supp x)
      · intro M hM
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hM) with ⟨J, hJ, rfl⟩
        have hne : I ≠ J := fun h => hnot (h ▸ Finset.mem_powerset.mp hJ)
        rw [majoranaMonomial_trace_ortho, if_neg hne]
      · simp
      · intro U V _ _ hU hV; rw [Matrix.mul_add, Matrix.trace_add, hU, hV, add_zero]
      · intro c U _ hU; rw [Matrix.mul_smul, Matrix.trace_smul, hU, smul_zero]
    rw [htr0, mul_zero]
  · intro hnot
    have hOdd : Odd I.card := Nat.not_even_iff_odd.mp hnot
    simp only [cI]
    rcases Finset.nonempty_of_ne_empty (s := I) (fun h => hnot (by rw [h]; exact Even.zero)) with ⟨a₀, _⟩
    have hpar_I : parityOp * (majoranaMonomial I)ᴴ * parityOp = -((majoranaMonomial I)ᴴ) := by
      have h1 := parityOp_conj_monomial I
      have hneg1 : (-1 : ℂ) ^ I.card = -1 := hOdd.neg_one_pow
      rw [hneg1, neg_one_smul] at h1
      have h2 := congrArg Matrix.conjTranspose h1
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_neg,
        (parityOp_props a₀).1.eq, ← Matrix.mul_assoc] at h2
      exact h2
    have htr_neg : ((majoranaMonomial I)ᴴ * sys.V_site x).trace = -((majoranaMonomial I)ᴴ * sys.V_site x).trace := by
      have hPsq : (parityOp (Λ := T) (k₀ := k₀)) * parityOp = 1 := (parityOp_props a₀).2.1
      have hPeven : parityOp * sys.V_site x = sys.V_site x * parityOp := sys.V_site_even x
      calc ((majoranaMonomial I)ᴴ * sys.V_site x).trace
          = ((majoranaMonomial I)ᴴ * sys.V_site x * (parityOp * parityOp)).trace := by rw [hPsq, Matrix.mul_one]
        _ = (parityOp * (majoranaMonomial I)ᴴ * sys.V_site x * parityOp).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = ((parityOp * (majoranaMonomial I)ᴴ * parityOp) * sys.V_site x).trace := by
            simp only [Matrix.mul_assoc]; rw [← hPeven, ← Matrix.mul_assoc]
        _ = -((majoranaMonomial I)ᴴ * sys.V_site x).trace := by rw [hpar_I, Matrix.neg_mul, Matrix.trace_neg]
    have htr0 : ((majoranaMonomial I)ᴴ * sys.V_site x).trace = 0 := by
      have h2 : (2 : ℂ) * ((majoranaMonomial I)ᴴ * sys.V_site x).trace = 0 := by
        linear_combination htr_neg
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [htr0, mul_zero]
  · simp only [cI, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
    have hcard : (Fintype.card (FockBasis T k₀) : ℝ) = (2 : ℝ) ^ (k₀ * T.card) := by
      simp only [FockBasis, FermPairIdx, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod,
        Fintype.card_coe, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
    have htr_le : ‖((majoranaMonomial I)ᴴ * sys.V_site x).trace‖ ≤
        (2 : ℝ) ^ (k₀ * T.card) * opNorm ((majoranaMonomial I)ᴴ * sys.V_site x) := by
      calc ‖((majoranaMonomial I)ᴴ * sys.V_site x).trace‖
          ≤ ∑ σ : FockBasis T k₀, ‖((majoranaMonomial I)ᴴ * sys.V_site x) σ σ‖ := norm_sum_le _ _
        _ ≤ ∑ _σ : FockBasis T k₀, opNorm ((majoranaMonomial I)ᴴ * sys.V_site x) :=
            Finset.sum_le_sum fun σ _ => norm_entry_le_opNorm_d _ σ σ
        _ = (2 : ℝ) ^ (k₀ * T.card) * opNorm ((majoranaMonomial I)ᴴ * sys.V_site x) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have hU_norm : opNorm ((majoranaMonomial I)ᴴ) ≤ 1 := by
      have hU : (majoranaMonomial I)ᴴ * majoranaMonomial I = 1 := majoranaMonomial_isUnitary I
      have hdet : IsUnit (majoranaMonomial I).det := by
        rw [isUnit_iff_ne_zero]
        exact right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hU, Matrix.det_one])
      have hU2 : majoranaMonomial I * (majoranaMonomial I)ᴴ = 1 := by
        have hinv : (majoranaMonomial I)ᴴ = (majoranaMonomial I)⁻¹ := by
          calc (majoranaMonomial I)ᴴ = (majoranaMonomial I)ᴴ * (majoranaMonomial I * (majoranaMonomial I)⁻¹) := by
                rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
            _ = ((majoranaMonomial I)ᴴ * majoranaMonomial I) * (majoranaMonomial I)⁻¹ := by rw [Matrix.mul_assoc]
            _ = (majoranaMonomial I)⁻¹ := by rw [hU, Matrix.one_mul]
        rw [hinv, Matrix.mul_nonsing_inv _ hdet]
      change ‖(majoranaMonomial I)ᴴ‖ ≤ 1
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [one_mul]
      let L_u := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (majoranaMonomial I)ᴴ
      change ‖L_u v‖ ≤ ‖v‖
      have hsq : ‖L_u v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have hdot : ∀ w : FockBasis T k₀ → ℂ, (∑ σ, ‖w σ‖ ^ 2 : ℝ) = (star w ⬝ᵥ w).re := fun w => by
          simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
          apply Finset.sum_congr rfl; intro σ _
          rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
        have heq1 : (L_u v).ofLp = (majoranaMonomial I)ᴴ *ᵥ v.ofLp := rfl
        rw [heq1, hdot, hdot]
        have hquad : star ((majoranaMonomial I)ᴴ *ᵥ v.ofLp) ⬝ᵥ ((majoranaMonomial I)ᴴ *ᵥ v.ofLp) =
            star v.ofLp ⬝ᵥ v.ofLp := by
          calc star ((majoranaMonomial I)ᴴ *ᵥ v.ofLp) ⬝ᵥ ((majoranaMonomial I)ᴴ *ᵥ v.ofLp)
              = (star v.ofLp ᵥ* (majoranaMonomial I)) ⬝ᵥ ((majoranaMonomial I)ᴴ *ᵥ v.ofLp) := by
                rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
            _ = star v.ofLp ⬝ᵥ ((majoranaMonomial I * (majoranaMonomial I)ᴴ) *ᵥ v.ofLp) := by
                rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
            _ = star v.ofLp ⬝ᵥ v.ofLp := by rw [hU2, Matrix.one_mulVec]
        rw [hquad]
      nlinarith [norm_nonneg (L_u v), norm_nonneg v]
    have hprod_norm : opNorm ((majoranaMonomial I)ᴴ * sys.V_site x) ≤ lam :=
      le_trans (norm_mul_le _ _) (le_trans (mul_le_mul hU_norm (sys.V_site_norm x) (opNorm_nonneg _) zero_le_one) (by rw [one_mul]))
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k₀ * T.card) := by positivity
    calc ((2 : ℝ) ^ (k₀ * T.card))⁻¹ * ‖((majoranaMonomial I)ᴴ * sys.V_site x).trace‖
        ≤ ((2 : ℝ) ^ (k₀ * T.card))⁻¹ * ((2 : ℝ) ^ (k₀ * T.card) * lam) :=
          mul_le_mul_of_nonneg_left (le_trans htr_le (mul_le_mul_of_nonneg_left hprod_norm (le_of_lt h2pos))) (by positivity)
      _ = lam := by field_simp [ne_of_gt h2pos]

set_option maxHeartbeats 800000 in
/-- **Equation (6.3): Uniform Exponential Single-Insertion Weight Decay.**
For fixed `(k₀, r, β, J)`, there exist geometry-free `κ₀ > 0` and `C₀' > 0` such that
for every `K ⊆ T`, `sys`, `x : T`, and `s ∈ [-β/2, β/2]`,
`∑ α : InsRec T K k₀ r x, ‖α.coeff sys B x s‖ * exp(κ₀ * (∑_{u ∈ J} d(x, u) + ∑_j d(x, b_j))) ≤ C₀' * lam`. -/
theorem single_insertion_exp_decay
    (k₀ r : ℕ) (β J : ℝ) (hk₀ : 1 ≤ k₀) (hβ : 0 < β) (hJ : 0 ≤ J) :
    ∃ (κ₀ C₀' : ℝ), 0 < κ₀ ∧ 0 < C₀' ∧
      ∀ (T K : Finset Site) (hKT : K ⊆ T) (lam : ℝ)
        (sys : QuadraticMajoranaHam T k₀ r J lam) (x : T) (s : ℝ),
        s ∈ Set.Icc (-(β / 2)) (β / 2) →
        let A0C := sys.A₀.map Complex.ofReal
        let X_T := (β : ℂ) • (Complex.I • A0C)
        let E_T := matExp (-X_T)
        let W_TT := (2 : ℂ) • (1 + E_T)⁻¹
        let G_TT := W_TT - 1
        let S_TT := (2 : ℂ) • matExp (((-(1 : ℝ) / 2) : ℂ) • X_T) * (1 + E_T)⁻¹
        let G_KK := G_TT.submatrix (liftMode hKT) (liftMode hKT)
        let S_K := CFC.sqrt (1 - G_KK * G_KK)
        let B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ :=
          (Matrix.of fun a u => S_TT a (liftMode hKT u)) * S_K⁻¹
        ∑ α : InsRec T K k₀ r x,
          ‖α.coeff sys B x s‖ *
            Real.exp (κ₀ * ((∑ u ∈ α.2.1.1, (l1Dist x.1 u.1.1.1 : ℝ)) +
                            (∑ j : Fin α.q, (l1Dist x.1 (α.2.2 j).1.1.1 : ℝ)))) ≤ C₀' * lam := by
  obtain ⟨α_dec, C_dec, hαdec_pos, hCdec_pos, hDecay⟩ :=
    lemma_6_3_part1_decay k₀ r β J hk₀ hβ hJ
  obtain ⟨C_E, hCE_pos, hExpDec⟩ := exp_imag_time_decay k₀ r β J hβ hJ
  -- `E(s)` decays at rate `1` with constant `C_E`, `B` decays at rate `α_dec` with constant `C_dec`.
  -- So `E(s) * B` decays at rate `α_EB := min (1/2) (α_dec/2)`!
  let α_EB : ℝ := min (1 / 2) (α_dec / 2)
  have hαEB_pos : 0 < α_EB := lt_min (by norm_num) (by positivity)
  let κ₀ : ℝ := α_EB / 2
  have hκ₀_pos : 0 < κ₀ := by positivity
  let L_EB : ℝ := (2 * k₀ : ℝ) * (2 / (1 - Real.exp (-α_EB))) ^ 2
  have hLEB_pos : 0 < L_EB := by
    have : 0 < 1 - Real.exp (-α_EB) := by have := Real.exp_lt_one_iff.mpr (show -α_EB < 0 by linarith); linarith
    positivity
  let C_EB : ℝ := C_E * C_dec * L_EB
  have hCEB_pos : 0 < C_EB := by positivity
  let L_κ₀ : ℝ := (2 * k₀ : ℝ) * (2 / (1 - Real.exp (-κ₀))) ^ 2
  have hLκ₀_pos : 0 < L_κ₀ := by
    have : 0 < 1 - Real.exp (-κ₀) := by have := Real.exp_lt_one_iff.mpr (show -κ₀ < 0 by linarith); linarith
    positivity
  let M₁ : ℝ := max (C_EB * Real.exp (κ₀ * (r : ℝ)) * L_κ₀) (C_E * Real.exp (κ₀ * (r : ℝ)) * L_κ₀) + 1
  have hM₁_ge1 : 1 ≤ M₁ := by
    have h1 : 0 ≤ C_EB * Real.exp (κ₀ * (r : ℝ)) * L_κ₀ := by positivity
    linarith [le_max_left (C_EB * Real.exp (κ₀ * (r : ℝ)) * L_κ₀) (C_E * Real.exp (κ₀ * (r : ℝ)) * L_κ₀)]
  let N_max : ℕ := 2 * k₀ * (2 * r + 1) ^ 2
  let C₀' : ℝ := (2 : ℝ) ^ N_max * (N_max + 1 : ℝ) * (N_max.factorial : ℝ) * M₁ ^ N_max
  have hC₀'_pos : 0 < C₀' := by positivity
  refine ⟨κ₀, C₀', hκ₀_pos, hC₀'_pos, ?_⟩
  intro T K hKT lam sys x s hs A0C X_T E_T W_TT G_TT S_TT G_KK S_K B
  have hB_dec : ∀ (a : MajoranaIdx T k₀) (u : MajoranaIdx K k₀),
      ‖B a u‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist a.1.1.1 u.1.1.1 : ℝ)) :=
    (hDecay T K hKT lam sys).2.2.2.2.2.1
  have hE_dec : ∀ (a b : MajoranaIdx T k₀),
      ‖InsRec.evMat sys s a b‖ ≤ C_E * Real.exp (-(l1Dist a.1.1.1 b.1.1.1 : ℝ)) := fun a b => by
    have h := hExpDec T lam sys s (abs_le.mpr hs) a b
    unfold InsRec.evMat
    rw [← smul_smul]
    exact h
  have hEB_dec : ∀ (a : MajoranaIdx T k₀) (u : MajoranaIdx K k₀),
      ‖(InsRec.evMat sys s * B) a u‖ ≤ C_EB * Real.exp (-α_EB * (l1Dist a.1.1.1 u.1.1.1 : ℝ)) := by
    intro a u
    calc ‖(InsRec.evMat sys s * B) a u‖
        ≤ ∑ c : MajoranaIdx T k₀, ‖InsRec.evMat sys s a c‖ * ‖B c u‖ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun c _ => by rw [norm_mul])
      _ ≤ ∑ c : MajoranaIdx T k₀, (C_E * Real.exp (-(l1Dist a.1.1.1 c.1.1.1 : ℝ))) *
            (C_dec * Real.exp (-α_dec * (l1Dist c.1.1.1 u.1.1.1 : ℝ))) :=
          Finset.sum_le_sum fun c _ => mul_le_mul (hE_dec a c) (hB_dec c u) (norm_nonneg _) (by positivity)
      _ ≤ ∑ c : MajoranaIdx T k₀, (C_E * C_dec * Real.exp (-α_EB * (l1Dist a.1.1.1 u.1.1.1 : ℝ))) *
            Real.exp (-α_EB * (l1Dist a.1.1.1 c.1.1.1 : ℝ)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have htri : (l1Dist a.1.1.1 u.1.1.1 : ℝ) ≤ (l1Dist a.1.1.1 c.1.1.1 : ℝ) + (l1Dist c.1.1.1 u.1.1.1 : ℝ) := by
            exact_mod_cast l1Dist_tri a.1.1.1 c.1.1.1 u.1.1.1
          have h1 : α_EB ≤ 1 / 2 := min_le_left _ _
          have h2 : α_EB ≤ α_dec / 2 := min_le_right _ _
          have hexp : Real.exp (-(l1Dist a.1.1.1 c.1.1.1 : ℝ)) * Real.exp (-α_dec * (l1Dist c.1.1.1 u.1.1.1 : ℝ)) ≤
              Real.exp (-α_EB * (l1Dist a.1.1.1 u.1.1.1 : ℝ)) * Real.exp (-α_EB * (l1Dist a.1.1.1 c.1.1.1 : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ (l1Dist a.1.1.1 c.1.1.1 : ℝ) from Nat.cast_nonneg _,
              show (0 : ℝ) ≤ (l1Dist c.1.1.1 u.1.1.1 : ℝ) from Nat.cast_nonneg _])
          calc (C_E * Real.exp (-(l1Dist a.1.1.1 c.1.1.1 : ℝ))) * (C_dec * Real.exp (-α_dec * (l1Dist c.1.1.1 u.1.1.1 : ℝ)))
              = C_E * C_dec * (Real.exp (-(l1Dist a.1.1.1 c.1.1.1 : ℝ)) * Real.exp (-α_dec * (l1Dist c.1.1.1 u.1.1.1 : ℝ))) := by ring
            _ ≤ C_E * C_dec * (Real.exp (-α_EB * (l1Dist a.1.1.1 u.1.1.1 : ℝ)) * Real.exp (-α_EB * (l1Dist a.1.1.1 c.1.1.1 : ℝ))) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = _ := by ring
      _ = C_E * C_dec * Real.exp (-α_EB * (l1Dist a.1.1.1 u.1.1.1 : ℝ)) *
            ∑ c : MajoranaIdx T k₀, Real.exp (-α_EB * (l1Dist a.1.1.1 c.1.1.1 : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ C_E * C_dec * Real.exp (-α_EB * (l1Dist a.1.1.1 u.1.1.1 : ℝ)) * L_EB :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_l1Dist_majorana_le T k₀ a.1.1.1 hαEB_pos) (by positivity)
      _ = C_EB * Real.exp (-α_EB * (l1Dist a.1.1.1 u.1.1.1 : ℝ)) := by simp only [C_EB]; ring
  -- Single-mode weighted sums bounded by `M₁`:
  have hsum_EB : ∀ a : MajoranaIdx T k₀, a ∈ modesOf T k₀ (l1Ball T r x.1) →
      ∑ u : MajoranaIdx K k₀, ‖(InsRec.evMat sys s * B) a u‖ * Real.exp (κ₀ * (l1Dist x.1 u.1.1.1 : ℝ)) ≤ M₁ := by
    intro a ha
    have hax : l1Dist x.1 a.1.1.1 ≤ r := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2
    calc ∑ u : MajoranaIdx K k₀, ‖(InsRec.evMat sys s * B) a u‖ * Real.exp (κ₀ * (l1Dist x.1 u.1.1.1 : ℝ))
        ≤ ∑ u : MajoranaIdx K k₀, (C_EB * Real.exp (κ₀ * (r : ℝ))) * Real.exp (-κ₀ * (l1Dist a.1.1.1 u.1.1.1 : ℝ)) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have htri : (l1Dist x.1 u.1.1.1 : ℝ) ≤ (r : ℝ) + (l1Dist a.1.1.1 u.1.1.1 : ℝ) := by
            have := l1Dist_tri x.1 a.1.1.1 u.1.1.1; exact_mod_cast le_trans this (Nat.add_le_add_right hax _)
          calc ‖(InsRec.evMat sys s * B) a u‖ * Real.exp (κ₀ * (l1Dist x.1 u.1.1.1 : ℝ))
              ≤ (C_EB * Real.exp (-α_EB * (l1Dist a.1.1.1 u.1.1.1 : ℝ))) * Real.exp (κ₀ * (l1Dist x.1 u.1.1.1 : ℝ)) :=
                mul_le_mul_of_nonneg_right (hEB_dec a u) (le_of_lt (Real.exp_pos _))
            _ = C_EB * Real.exp (κ₀ * (l1Dist x.1 u.1.1.1 : ℝ) - α_EB * (l1Dist a.1.1.1 u.1.1.1 : ℝ)) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ C_EB * Real.exp (κ₀ * (r : ℝ) - κ₀ * (l1Dist a.1.1.1 u.1.1.1 : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simp only [κ₀]; nlinarith)) (le_of_lt hCEB_pos)
            _ = (C_EB * Real.exp (κ₀ * (r : ℝ))) * Real.exp (-κ₀ * (l1Dist a.1.1.1 u.1.1.1 : ℝ)) := by
                rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]; congr 2; ring
      _ = (C_EB * Real.exp (κ₀ * (r : ℝ))) * ∑ u : MajoranaIdx K k₀, Real.exp (-κ₀ * (l1Dist a.1.1.1 u.1.1.1 : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (C_EB * Real.exp (κ₀ * (r : ℝ))) * L_κ₀ :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_l1Dist_majorana_le K k₀ a.1.1.1 hκ₀_pos) (by positivity)
      _ ≤ M₁ := by linarith [le_max_left (C_EB * Real.exp (κ₀ * (r : ℝ)) * L_κ₀) (C_E * Real.exp (κ₀ * (r : ℝ)) * L_κ₀)]
  have hsum_E : ∀ a : MajoranaIdx T k₀, a ∈ modesOf T k₀ (l1Ball T r x.1) →
      ∑ b : MajoranaIdx T k₀, ‖InsRec.evMat sys s a b‖ * Real.exp (κ₀ * (l1Dist x.1 b.1.1.1 : ℝ)) ≤ M₁ := by
    intro a ha
    have hax : l1Dist x.1 a.1.1.1 ≤ r := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2
    have hκ1 : 2 * κ₀ ≤ 1 := by simp only [κ₀, α_EB]; linarith [min_le_left (1 / 2 : ℝ) (α_dec / 2)]
    calc ∑ b : MajoranaIdx T k₀, ‖InsRec.evMat sys s a b‖ * Real.exp (κ₀ * (l1Dist x.1 b.1.1.1 : ℝ))
        ≤ ∑ b : MajoranaIdx T k₀, (C_E * Real.exp (κ₀ * (r : ℝ))) * Real.exp (-κ₀ * (l1Dist a.1.1.1 b.1.1.1 : ℝ)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          have htri : (l1Dist x.1 b.1.1.1 : ℝ) ≤ (r : ℝ) + (l1Dist a.1.1.1 b.1.1.1 : ℝ) := by
            have := l1Dist_tri x.1 a.1.1.1 b.1.1.1; exact_mod_cast le_trans this (Nat.add_le_add_right hax _)
          calc ‖InsRec.evMat sys s a b‖ * Real.exp (κ₀ * (l1Dist x.1 b.1.1.1 : ℝ))
              ≤ (C_E * Real.exp (-(l1Dist a.1.1.1 b.1.1.1 : ℝ))) * Real.exp (κ₀ * (l1Dist x.1 b.1.1.1 : ℝ)) :=
                mul_le_mul_of_nonneg_right (hE_dec a b) (le_of_lt (Real.exp_pos _))
            _ = C_E * Real.exp (κ₀ * (l1Dist x.1 b.1.1.1 : ℝ) - (l1Dist a.1.1.1 b.1.1.1 : ℝ)) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ C_E * Real.exp (κ₀ * (r : ℝ) - κ₀ * (l1Dist a.1.1.1 b.1.1.1 : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (l1Dist a.1.1.1 b.1.1.1)])) (le_of_lt hCE_pos)
            _ = (C_E * Real.exp (κ₀ * (r : ℝ))) * Real.exp (-κ₀ * (l1Dist a.1.1.1 b.1.1.1 : ℝ)) := by
                rw [sub_eq_add_neg, Real.exp_add, mul_assoc]; congr 2; ring
      _ = (C_E * Real.exp (κ₀ * (r : ℝ))) * ∑ b : MajoranaIdx T k₀, Real.exp (-κ₀ * (l1Dist a.1.1.1 b.1.1.1 : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (C_E * Real.exp (κ₀ * (r : ℝ))) * L_κ₀ :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_l1Dist_majorana_le T k₀ a.1.1.1 hκ₀_pos) (by positivity)
      _ ≤ M₁ := by linarith [le_max_right (C_EB * Real.exp (κ₀ * (r : ℝ)) * L_κ₀) (C_E * Real.exp (κ₀ * (r : ℝ)) * L_κ₀)]
  -- Bound `card (modesOf T k₀ (l1Ball T r x.1)) ≤ N_max`
  have hmodes_card : (modesOf T k₀ (l1Ball T r x.1)).card ≤ N_max := by
    have hball : (l1Ball T r x.1).card ≤ (2 * r + 1) ^ 2 := card_l1Ball_le T r x.1
    have hcard_eq : (modesOf T k₀ (l1Ball T r x.1)).card ≤ 2 * k₀ * (l1Ball T r x.1).card := by
      let emb : MajoranaIdx T k₀ → Site × Fin k₀ × Fin 2 := fun a => (a.1.1.1, a.1.2, a.2)
      have hinj : Function.Injective emb := fun a b h => by
        rcases a with ⟨⟨⟨ax, hax⟩, ai⟩, as⟩; rcases b with ⟨⟨⟨bx, hbx⟩, bi⟩, bs⟩
        simp only [emb, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
      have hsub : (modesOf T k₀ (l1Ball T r x.1)).image emb ⊆
          (l1Ball T r x.1) ×ˢ ((Finset.univ : Finset (Fin k₀)) ×ˢ (Finset.univ : Finset (Fin 2))) := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ha).2, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      calc (modesOf T k₀ (l1Ball T r x.1)).card
          = ((modesOf T k₀ (l1Ball T r x.1)).image emb).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ ((l1Ball T r x.1) ×ˢ ((Finset.univ : Finset (Fin k₀)) ×ˢ (Finset.univ : Finset (Fin 2)))).card := Finset.card_le_card hsub
        _ = 2 * k₀ * (l1Ball T r x.1).card := by simp [Finset.card_product]; ring
    exact le_trans hcard_eq (Nat.mul_le_mul_left _ hball)
  -- Sum over `α = ⟨I, J, b⟩`:
  rw [Fintype.sum_sigma]
  have hI_bound : ∀ I : {I : Finset (MajoranaIdx T k₀) // I ⊆ modesOf T k₀ (l1Ball T r x.1) ∧ Even I.card},
      ∑ Jb : Σ (J : {J : Finset (MajoranaIdx K k₀) // J.card ≤ I.1.card}), (Fin (I.1.card - J.1.card) → MajoranaIdx T k₀),
        ‖InsRec.coeff sys B x s ⟨I, Jb⟩‖ *
          Real.exp (κ₀ * ((∑ u ∈ Jb.1.1, (l1Dist x.1 u.1.1.1 : ℝ)) +
                          (∑ j : Fin (I.1.card - Jb.1.1.card), (l1Dist x.1 (Jb.2 j).1.1.1 : ℝ)))) ≤
      (N_max + 1 : ℝ) * (N_max.factorial : ℝ) * M₁ ^ N_max * lam := by
    intro I
    have hIcard_le : I.1.card ≤ N_max := le_trans (Finset.card_le_card I.2.1) hmodes_card
    have hcI_le : ‖((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial I.1)ᴴ * sys.V_site x).trace‖ ≤ lam :=
      (sysV_monomial_coeff_props sys x I.1).2.2
    -- Split the sum over `J` by cardinality `p ∈ range (I.card + 1)`, and embed `{J | |J| = p}` into `Fin p → MajoranaIdx K k₀`!
    rw [Fintype.sum_sigma]
    have hsplit_p :
        (∑ J : {J : Finset (MajoranaIdx K k₀) // J.card ≤ I.1.card},
          ∑ b : Fin (I.1.card - J.1.card) → MajoranaIdx T k₀,
            ‖InsRec.coeff sys B x s ⟨I, ⟨J, b⟩⟩‖ *
              Real.exp (κ₀ * ((∑ u ∈ J.1, (l1Dist x.1 u.1.1.1 : ℝ)) +
                              (∑ j : Fin (I.1.card - J.1.card), (l1Dist x.1 (b j).1.1.1 : ℝ))))) ≤
        ∑ p ∈ Finset.range (I.1.card + 1),
          (I.1.card.factorial : ℝ) * M₁ ^ I.1.card * lam := by
      -- Fiber over `J.1.card`
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun J : {J : Finset (MajoranaIdx K k₀) // J.card ≤ I.1.card} => J.1.card)
        (t := Finset.range (I.1.card + 1)) (fun J _ => Finset.mem_range.mpr (Nat.lt_succ_of_le J.2))]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_le : p ≤ I.1.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      let q := I.1.card - p
      -- For each `J` of size `p` and `b : Fin q → T_mode`, bound `‖coeff‖ * exp(...)` by `lam * ∑_π (∏_j ‖EB‖ e^{κ₀ d}) (∏_j ‖E‖ e^{κ₀ d})`
      have hterm_le : ∀ J : {J : Finset (MajoranaIdx K k₀) // J.card ≤ I.1.card}, J.1.card = p →
          ∀ b : Fin (I.1.card - J.1.card) → MajoranaIdx T k₀,
          ‖InsRec.coeff sys B x s ⟨I, ⟨J, b⟩⟩‖ *
            Real.exp (κ₀ * ((∑ u ∈ J.1, (l1Dist x.1 u.1.1.1 : ℝ)) +
                            (∑ j : Fin (I.1.card - J.1.card), (l1Dist x.1 (b j).1.1.1 : ℝ)))) ≤
          lam * ∑ π : Equiv.Perm (Fin I.1.card),
            (∏ j : Fin J.1.card, ‖(InsRec.evMat sys s * B)
              ((majoranaOrderedList I.1)[(π ⟨j.1, by have := J.2; omega⟩).1]'(by rw [mol_length]; exact (π _).2))
              ((majoranaOrderedList J.1)[j.1]'(by rw [mol_length]; exact j.2))‖ *
              Real.exp (κ₀ * (l1Dist x.1 ((majoranaOrderedList J.1)[j.1]'(by rw [mol_length]; exact j.2)).1.1.1 : ℝ))) *
            (∏ j : Fin (I.1.card - J.1.card), ‖InsRec.evMat sys s
              ((majoranaOrderedList I.1)[(π ⟨J.1.card + j.1, by have := J.2; omega⟩).1]'(by rw [mol_length]; exact (π _).2))
              (b j)‖ * Real.exp (κ₀ * (l1Dist x.1 (b j).1.1.1 : ℝ))) := by
        intro J hJp b
        have hinv_le1 : ‖(((I.1.card - J.1.card).factorial : ℂ))⁻¹‖ ≤ 1 := by
          rw [norm_inv, Complex.norm_natCast]
          exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.factorial_pos _))
        have hsum_J : ∑ u ∈ J.1, (l1Dist x.1 u.1.1.1 : ℝ) =
            ∑ j : Fin J.1.card, (l1Dist x.1 ((majoranaOrderedList J.1)[j.1]'(by rw [mol_length]; exact j.2)).1.1.1 : ℝ) := by
          symm
          refine Finset.sum_bij (fun j _ => (majoranaOrderedList J.1)[j.1]'(by rw [mol_length]; exact j.2))
            (fun j _ => mol_mem.mp (List.getElem_mem _))
            (fun j₁ _ j₂ _ heq => Fin.ext ((List.Nodup.getElem_inj_iff (mol_nodup J.1)).mp heq))
            (fun u hu => by
              rcases List.getElem_of_mem (mol_mem.mpr hu) with ⟨k, hk, rfl⟩
              exact ⟨⟨k, by rw [← mol_length J.1]; exact hk⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        have hexp_split : Real.exp (κ₀ * ((∑ u ∈ J.1, (l1Dist x.1 u.1.1.1 : ℝ)) +
            (∑ j : Fin (I.1.card - J.1.card), (l1Dist x.1 (b j).1.1.1 : ℝ)))) =
            (∏ j : Fin J.1.card, Real.exp (κ₀ * (l1Dist x.1 ((majoranaOrderedList J.1)[j.1]'(by rw [mol_length]; exact j.2)).1.1.1 : ℝ))) *
            (∏ j : Fin (I.1.card - J.1.card), Real.exp (κ₀ * (l1Dist x.1 (b j).1.1.1 : ℝ))) := by
          rw [hsum_J, mul_add, Real.exp_add, Finset.mul_sum, Finset.mul_sum, Real.exp_sum, Real.exp_sum]
        unfold InsRec.coeff
        rw [norm_mul, norm_mul, hexp_split]
        have hD_le :
            ‖∑ π : Equiv.Perm (Fin I.1.card), ((π.sign : ℤ) : ℂ) *
              (∏ j : Fin J.1.card, (InsRec.evMat sys s * B)
                ((majoranaOrderedList I.1)[(π ⟨j.1, by have := J.2; omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                ((majoranaOrderedList J.1)[j.1]'(by rw [mol_length]; exact j.2))) *
              (∏ j : Fin (I.1.card - J.1.card), InsRec.evMat sys s
                ((majoranaOrderedList I.1)[(π ⟨J.1.card + j.1, by have := J.2; omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                (b j))‖ ≤
            ∑ π : Equiv.Perm (Fin I.1.card),
              (∏ j : Fin J.1.card, ‖(InsRec.evMat sys s * B)
                ((majoranaOrderedList I.1)[(π ⟨j.1, by have := J.2; omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                ((majoranaOrderedList J.1)[j.1]'(by rw [mol_length]; exact j.2))‖) *
              (∏ j : Fin (I.1.card - J.1.card), ‖InsRec.evMat sys s
                ((majoranaOrderedList I.1)[(π ⟨J.1.card + j.1, by have := J.2; omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                (b j)‖) := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun π _ => ?_)
          rw [norm_mul, norm_mul, norm_prod, norm_prod,
            show ‖((π.sign : ℤ) : ℂ)‖ = 1 by rcases Int.units_eq_one_or π.sign with h | h <;> simp [h], one_mul]
        calc ‖(((I.1.card - J.1.card).factorial : ℂ))⁻¹‖ *
              ‖((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial I.1)ᴴ * sys.V_site x).trace‖ *
              ‖∑ π : Equiv.Perm (Fin I.1.card), ((π.sign : ℤ) : ℂ) *
                (∏ j : Fin J.1.card, (InsRec.evMat sys s * B)
                  ((majoranaOrderedList I.1)[(π ⟨j.1, by have := J.2; omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                  ((majoranaOrderedList J.1)[j.1]'(by rw [mol_length]; exact j.2))) *
                (∏ j : Fin (I.1.card - J.1.card), InsRec.evMat sys s
                  ((majoranaOrderedList I.1)[(π ⟨J.1.card + j.1, by have := J.2; omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                  (b j))‖ * (_ * _)
            ≤ 1 * lam * (∑ π : Equiv.Perm (Fin I.1.card), _) * (_ * _) := by
              have hE0 : 0 ≤ (∏ j : Fin J.1.card, Real.exp (κ₀ * (l1Dist x.1 ((majoranaOrderedList J.1)[j.1]'(by rw [mol_length]; exact j.2)).1.1.1 : ℝ))) *
                  (∏ j : Fin (I.1.card - J.1.card), Real.exp (κ₀ * (l1Dist x.1 (b j).1.1.1 : ℝ))) :=
                mul_nonneg (Finset.prod_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
                  (Finset.prod_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
              have hlam0 : 0 ≤ lam := sys.hlam
              gcongr
          _ = lam * ∑ π : Equiv.Perm (Fin I.1.card), _ := by
              rw [one_mul, mul_assoc, Finset.sum_mul]
              congr 1; apply Finset.sum_congr rfl; intro π _
              rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      -- Now embed `(J, b)` (with `J.1.card = p`) injectively into `(Fin p → MajoranaIdx K k₀) × (Fin q → MajoranaIdx T k₀)`!
      let JpSet := Finset.univ.filter fun J : {J : Finset (MajoranaIdx K k₀) // J.card ≤ I.1.card} => J.1.card = p
      let toTuple : (J : {J : Finset (MajoranaIdx K k₀) // J.card ≤ I.1.card}) → J.1.card = p →
          (Fin p → MajoranaIdx K k₀) := fun J hJp j =>
        (majoranaOrderedList J.1)[j.1]'(by rw [mol_length, hJp]; exact j.2)
      have htoTuple_inj : ∀ J₁ h₁ J₂ h₂, toTuple J₁ h₁ = toTuple J₂ h₂ → J₁ = J₂ := fun J₁ h₁ J₂ h₂ heq => by
        apply Subtype.ext; ext u
        rw [← mol_mem, ← mol_mem]
        have hlist_eq : majoranaOrderedList J₁.1 = majoranaOrderedList J₂.1 := by
          apply List.ext_getElem
          · rw [mol_length, mol_length, h₁, h₂]
          · intro k hk1 hk2
            have hk : k < p := by rw [mol_length, h₁] at hk1; exact hk1
            exact congrFun heq ⟨k, hk⟩
        rw [hlist_eq]
      calc ∑ J ∈ JpSet, ∑ b : Fin (I.1.card - J.1.card) → MajoranaIdx T k₀,
            ‖InsRec.coeff sys B x s ⟨I, ⟨J, b⟩⟩‖ * _
          ≤ ∑ J ∈ JpSet, ∑ b : Fin (I.1.card - J.1.card) → MajoranaIdx T k₀,
              lam * ∑ π : Equiv.Perm (Fin I.1.card), _ :=
            Finset.sum_le_sum fun J hJ => Finset.sum_le_sum fun b _ => hterm_le J (Finset.mem_filter.mp hJ).2 b
        _ ≤ lam * ∑ π : Equiv.Perm (Fin I.1.card),
              (∑ u : Fin p → MajoranaIdx K k₀,
                ∏ j : Fin p, ‖(InsRec.evMat sys s * B)
                  ((majoranaOrderedList I.1)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                  (u j)‖ * Real.exp (κ₀ * (l1Dist x.1 (u j).1.1.1 : ℝ))) *
              (∑ b : Fin q → MajoranaIdx T k₀,
                ∏ j : Fin q, ‖InsRec.evMat sys s
                  ((majoranaOrderedList I.1)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                  (b j)‖ * Real.exp (κ₀ * (l1Dist x.1 (b j).1.1.1 : ℝ))) := by
            simp_rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ sys.hlam
            -- Swap `∑ π` outside, then reindex `J ∈ JpSet` via `toTuple`!
            have hswap_J : ∀ (J : {J : Finset (MajoranaIdx K k₀) // J.card ≤ I.1.card}) (hJp : J.1.card = p),
                (∑ b : Fin (I.1.card - J.1.card) → MajoranaIdx T k₀,
                  ∑ π : Equiv.Perm (Fin I.1.card),
                    (∏ j : Fin J.1.card, ‖(InsRec.evMat sys s * B)
                      ((majoranaOrderedList I.1)[(π ⟨j.1, by have := J.2; omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                      ((majoranaOrderedList J.1)[j.1]'(by rw [mol_length]; exact j.2))‖ *
                      Real.exp (κ₀ * (l1Dist x.1 ((majoranaOrderedList J.1)[j.1]'(by rw [mol_length]; exact j.2)).1.1.1 : ℝ))) *
                    (∏ j : Fin (I.1.card - J.1.card), ‖InsRec.evMat sys s
                      ((majoranaOrderedList I.1)[(π ⟨J.1.card + j.1, by have := J.2; omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                      (b j)‖ * Real.exp (κ₀ * (l1Dist x.1 (b j).1.1.1 : ℝ)))) =
                ∑ π : Equiv.Perm (Fin I.1.card),
                  (∏ j : Fin p, ‖(InsRec.evMat sys s * B)
                    ((majoranaOrderedList I.1)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                    (toTuple J hJp j)‖ * Real.exp (κ₀ * (l1Dist x.1 (toTuple J hJp j).1.1.1 : ℝ))) *
                  (∑ b : Fin q → MajoranaIdx T k₀,
                    ∏ j : Fin q, ‖InsRec.evMat sys s
                      ((majoranaOrderedList I.1)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                      (b j)‖ * Real.exp (κ₀ * (l1Dist x.1 (b j).1.1.1 : ℝ))) := by
              intro J hJp
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro π _
              rw [← Finset.mul_sum]
              -- Cast `J.1.card` to `p`
              rcases J with ⟨J₀, hJle⟩; dsimp only at hJp ⊢; subst hJp; rfl
            calc ∑ J ∈ JpSet, ∑ b : Fin (I.1.card - J.1.card) → MajoranaIdx T k₀, ∑ π : Equiv.Perm (Fin I.1.card), _
                = ∑ J ∈ JpSet.attach, ∑ π : Equiv.Perm (Fin I.1.card),
                    (∏ j : Fin p, ‖(InsRec.evMat sys s * B)
                      ((majoranaOrderedList I.1)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                      (toTuple J.1 (Finset.mem_filter.mp J.2).2 j)‖ *
                      Real.exp (κ₀ * (l1Dist x.1 (toTuple J.1 (Finset.mem_filter.mp J.2).2 j).1.1.1 : ℝ))) *
                    (∑ b : Fin q → MajoranaIdx T k₀,
                      ∏ j : Fin q, ‖InsRec.evMat sys s
                        ((majoranaOrderedList I.1)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                        (b j)‖ * Real.exp (κ₀ * (l1Dist x.1 (b j).1.1.1 : ℝ))) := by
                  rw [← Finset.sum_attach JpSet]
                  apply Finset.sum_congr rfl; intro J _
                  exact hswap_J J.1 (Finset.mem_filter.mp J.2).2
              _ = ∑ π : Equiv.Perm (Fin I.1.card),
                    (∑ J ∈ JpSet.attach, ∏ j : Fin p, ‖(InsRec.evMat sys s * B)
                      ((majoranaOrderedList I.1)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                      (toTuple J.1 (Finset.mem_filter.mp J.2).2 j)‖ *
                      Real.exp (κ₀ * (l1Dist x.1 (toTuple J.1 (Finset.mem_filter.mp J.2).2 j).1.1.1 : ℝ))) *
                    (∑ b : Fin q → MajoranaIdx T k₀, _) := by
                  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro π _; rw [Finset.sum_mul]
              _ ≤ ∑ π : Equiv.Perm (Fin I.1.card), _ := by
                  refine Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
                  let fT : {J // J ∈ JpSet} → (Fin p → MajoranaIdx K k₀) :=
                    fun J => toTuple J.1 (Finset.mem_filter.mp J.2).2
                  have hfT_inj : Function.Injective fT := fun a b h =>
                    Subtype.ext (htoTuple_inj a.1 (Finset.mem_filter.mp a.2).2 b.1 (Finset.mem_filter.mp b.2).2 h)
                  have himg_eq :
                      (∑ J ∈ JpSet.attach, ∏ j : Fin p, ‖(InsRec.evMat sys s * B)
                        ((majoranaOrderedList I.1)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                        (fT J j)‖ * Real.exp (κ₀ * (l1Dist x.1 (fT J j).1.1.1 : ℝ))) =
                      ∑ u ∈ JpSet.attach.image fT,
                        ∏ j : Fin p, ‖(InsRec.evMat sys s * B)
                          ((majoranaOrderedList I.1)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                          (u j)‖ * Real.exp (κ₀ * (l1Dist x.1 (u j).1.1.1 : ℝ)) :=
                    (Finset.sum_image (f := fun u : Fin p → MajoranaIdx K k₀ =>
                        ∏ j : Fin p, ‖(InsRec.evMat sys s * B)
                          ((majoranaOrderedList I.1)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                          (u j)‖ * Real.exp (κ₀ * (l1Dist x.1 (u j).1.1.1 : ℝ)))
                      (g := fT) (fun a _ b _ h => hfT_inj h)).symm
                  rw [show (∑ J ∈ JpSet.attach, ∏ j : Fin p, ‖(InsRec.evMat sys s * B)
                        ((majoranaOrderedList I.1)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                        (toTuple J.1 (Finset.mem_filter.mp J.2).2 j)‖ *
                        Real.exp (κ₀ * (l1Dist x.1 (toTuple J.1 (Finset.mem_filter.mp J.2).2 j).1.1.1 : ℝ))) =
                      ∑ u ∈ JpSet.attach.image fT,
                        ∏ j : Fin p, ‖(InsRec.evMat sys s * B)
                          ((majoranaOrderedList I.1)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                          (u j)‖ * Real.exp (κ₀ * (l1Dist x.1 (u j).1.1.1 : ℝ)) from himg_eq]
                  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
        _ ≤ lam * ∑ _π : Equiv.Perm (Fin I.1.card), M₁ ^ p * M₁ ^ q := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => ?_) sys.hlam
            have hps1 : (∑ u : Fin p → MajoranaIdx K k₀,
                ∏ j : Fin p, ‖(InsRec.evMat sys s * B)
                  ((majoranaOrderedList I.1)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                  (u j)‖ * Real.exp (κ₀ * (l1Dist x.1 (u j).1.1.1 : ℝ))) =
                ∏ j : Fin p, ∑ u : MajoranaIdx K k₀,
                  ‖(InsRec.evMat sys s * B)
                    ((majoranaOrderedList I.1)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                    u‖ * Real.exp (κ₀ * (l1Dist x.1 u.1.1.1 : ℝ)) :=
              (Fintype.prod_sum (fun (j : Fin p) (u : MajoranaIdx K k₀) =>
                ‖(InsRec.evMat sys s * B)
                  ((majoranaOrderedList I.1)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                  u‖ * Real.exp (κ₀ * (l1Dist x.1 u.1.1.1 : ℝ)))).symm
            have hps2 : (∑ b : Fin q → MajoranaIdx T k₀,
                ∏ j : Fin q, ‖InsRec.evMat sys s
                  ((majoranaOrderedList I.1)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                  (b j)‖ * Real.exp (κ₀ * (l1Dist x.1 (b j).1.1.1 : ℝ))) =
                ∏ j : Fin q, ∑ b : MajoranaIdx T k₀,
                  ‖InsRec.evMat sys s
                    ((majoranaOrderedList I.1)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                    b‖ * Real.exp (κ₀ * (l1Dist x.1 b.1.1.1 : ℝ)) :=
              (Fintype.prod_sum (fun (j : Fin q) (b : MajoranaIdx T k₀) =>
                ‖InsRec.evMat sys s
                  ((majoranaOrderedList I.1)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                  b‖ * Real.exp (κ₀ * (l1Dist x.1 b.1.1.1 : ℝ)))).symm
            rw [hps1, hps2]
            refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
            · trans (∏ _j : Fin p, M₁)
              · gcongr with j _
                exact hsum_EB _ (I.2.1 (mol_mem.mp (List.getElem_mem _)))
              · simp
            · trans (∏ _j : Fin q, M₁)
              · gcongr with j _
                exact hsum_E _ (I.2.1 (mol_mem.mp (List.getElem_mem _)))
              · simp
        _ = (I.1.card.factorial : ℝ) * M₁ ^ I.1.card * lam := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
              ← pow_add, Nat.add_sub_of_le hp_le]; ring
    calc _ ≤ ∑ _p ∈ Finset.range (I.1.card + 1), (I.1.card.factorial : ℝ) * M₁ ^ I.1.card * lam := hsplit_p
      _ = ((I.1.card + 1 : ℕ) : ℝ) * (I.1.card.factorial : ℝ) * M₁ ^ I.1.card * lam := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (N_max + 1 : ℝ) * (N_max.factorial : ℝ) * M₁ ^ N_max * lam := by
          have h1 : ((I.1.card + 1 : ℕ) : ℝ) ≤ (N_max + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hIcard_le 1
          have h2 : (I.1.card.factorial : ℝ) ≤ (N_max.factorial : ℝ) := Nat.cast_le.mpr (Nat.factorial_le hIcard_le)
          have h3 : M₁ ^ I.1.card ≤ M₁ ^ N_max := pow_le_pow_right₀ hM₁_ge1 hIcard_le
          have hlam0 := sys.hlam
          gcongr
  -- Sum over all `I` (`≤ 2^{N_max}` choices!)
  have hcard_I : (Fintype.card {I : Finset (MajoranaIdx T k₀) // I ⊆ modesOf T k₀ (l1Ball T r x.1) ∧ Even I.card} : ℝ) ≤
      (2 : ℝ) ^ N_max := by
    let S := (modesOf T k₀ (l1Ball T r x.1)).powerset
    have hcard_sub : Fintype.card {I : Finset (MajoranaIdx T k₀) // I ⊆ modesOf T k₀ (l1Ball T r x.1) ∧ Even I.card} ≤ S.card := by
      rw [← Finset.card_univ]
      refine Finset.card_le_card_of_injOn Subtype.val (fun I _ => Finset.mem_powerset.mpr I.2.1)
        (fun _ _ _ _ h => Subtype.ext h)
    have hS : S.card ≤ 2 ^ N_max := by
      rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by norm_num) hmodes_card
    exact_mod_cast le_trans hcard_sub hS
  calc ∑ I : {I : Finset (MajoranaIdx T k₀) // I ⊆ modesOf T k₀ (l1Ball T r x.1) ∧ Even I.card}, _
      ≤ ∑ _I : {I : Finset (MajoranaIdx T k₀) // I ⊆ modesOf T k₀ (l1Ball T r x.1) ∧ Even I.card},
          ((N_max + 1 : ℝ) * (N_max.factorial : ℝ) * M₁ ^ N_max * lam) := Finset.sum_le_sum fun I _ => hI_bound I
    _ = (Fintype.card {I : Finset (MajoranaIdx T k₀) // I ⊆ modesOf T k₀ (l1Ball T r x.1) ∧ Even I.card} : ℝ) *
          ((N_max + 1 : ℝ) * (N_max.factorial : ℝ) * M₁ ^ N_max * lam) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ N_max * ((N_max + 1 : ℝ) * (N_max.factorial : ℝ) * M₁ ^ N_max * lam) :=
        mul_le_mul_of_nonneg_right hcard_I (by have := sys.hlam; positivity)
    _ = C₀' * lam := by simp only [C₀']; ring

/-! ### 4. Antisymmetrized Dilation-to-`InsRec` Bridge for Full-Volume Identification -/

/-- Permuting distinct Majorana generators incurs `π.sign`. -/
lemma majorana_foldr_perm {Λ : Finset Site} {k₀ : ℕ}
    (L : List (MajoranaIdx Λ k₀)) (hnd : L.Nodup) (π : Equiv.Perm (Fin L.length)) :
    ((List.finRange L.length).foldr (fun j acc => majorana (L[(π j).1]'(π j).2) * acc) 1) =
      ((π.sign : ℤ) : ℂ) • L.foldr (fun a acc => majorana a * acc) 1 := by
  have hswap_adj : ∀ (M : List (MajoranaIdx Λ k₀)), M.Nodup →
      ∀ (i : ℕ) (hi : i + 1 < M.length),
      ((List.finRange M.length).foldr
        (fun j acc => majorana (M[(Equiv.swap (⟨i, by omega⟩ : Fin M.length) ⟨i + 1, hi⟩ j).1]'(Equiv.swap _ _ j).2) * acc) 1) =
      -(M.foldr (fun a acc => majorana a * acc) 1) := by
    intro M
    induction M with
    | nil => intro _ i hi; simp at hi
    | cons a t ih =>
      intro hndM i hi
      rcases List.nodup_cons.mp hndM with ⟨hat, hndt⟩
      cases i with
      | zero =>
        cases t with
        | nil => simp at hi
        | cons b ts =>
          have hab : a ≠ b := fun h => hat (h ▸ List.mem_cons_self)
          have hanti : majorana b * majorana a = -(majorana a * majorana b) :=
            eq_neg_of_add_eq_zero_left (by simpa [hab.symm] using majorana_anticomm b a)
          have htail : (List.finRange ts.length).foldr
              (fun j acc => majorana ((a :: b :: ts)[(Equiv.swap (⟨0, by omega⟩ : Fin (ts.length + 2)) ⟨0 + 1, hi⟩ j.succ.succ).1]'(Fin.isLt _)) * acc) 1 =
              ts.foldr (fun c acc => majorana c * acc) 1 := by
            have hget : ∀ j : Fin ts.length,
                (a :: b :: ts)[(Equiv.swap (⟨0, by omega⟩ : Fin (ts.length + 2)) ⟨0 + 1, hi⟩ j.succ.succ).1]'(Fin.isLt _) =
                ts[j.1]'j.2 := fun j => by
              have hne0 : j.succ.succ ≠ (⟨0, by omega⟩ : Fin (ts.length + 2)) := fun h => by
                have := congrArg Fin.val h; simp at this
              have hne1 : j.succ.succ ≠ (⟨0 + 1, hi⟩ : Fin (ts.length + 2)) := fun h => by
                have := congrArg Fin.val h; simp at this
              have hsw : (Equiv.swap (⟨0, by omega⟩ : Fin (ts.length + 2)) ⟨0 + 1, hi⟩ j.succ.succ).1 = j.1 + 2 := by
                rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]; simp
              simp only [hsw, List.getElem_cons_succ]
            simp_rw [hget]
            have hmap : ((List.finRange ts.length).map fun j => ts[j.1]'j.2) = ts := by
              apply List.ext_getElem (by simp); intro k hk1 hk2; simp
            conv_rhs => rw [← hmap, List.foldr_map]
          change ((List.finRange (ts.length + 2)).foldr _ 1) = _
          rw [List.finRange_succ, List.foldr_cons, List.foldr_map,
            List.finRange_succ, List.foldr_cons, List.foldr_map]
          have h0_eq : (0 : Fin (ts.length + 2)) = ⟨0, by omega⟩ := rfl
          have h1_eq : (0 : Fin (ts.length + 1)).succ = ⟨0 + 1, hi⟩ := rfl
          simp only [List.foldr_cons, h0_eq, h1_eq, Equiv.swap_apply_left, Equiv.swap_apply_right,
            List.getElem_cons_zero, List.getElem_cons_succ]
          change majorana b * (majorana a * (List.finRange ts.length).foldr
            (fun j acc => majorana ((a :: b :: ts)[(Equiv.swap (⟨0, by omega⟩ : Fin (ts.length + 2)) ⟨0 + 1, hi⟩ j.succ.succ).1]'(Fin.isLt _)) * acc) 1) = _
          rw [htail, ← Matrix.mul_assoc, hanti, Matrix.neg_mul, Matrix.mul_assoc]
      | succ k =>
        have hk : k + 1 < t.length := by simp at hi; omega
        change ((List.finRange (t.length + 1)).foldr _ 1) = _
        rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
        have hne0a : (0 : Fin (t.length + 1)) ≠ ⟨k + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp at this
        have hne0b : (0 : Fin (t.length + 1)) ≠ ⟨k + 2, hi⟩ := fun h => by
          have := congrArg Fin.val h; simp at this
        rw [Equiv.swap_apply_of_ne_of_ne hne0a hne0b]
        simp only [Fin.val_zero, List.getElem_cons_zero, List.foldr_cons]
        have hstep : ∀ j : Fin t.length,
            (a :: t)[(Equiv.swap (⟨k + 1, by omega⟩ : Fin (t.length + 1)) ⟨k + 2, hi⟩ j.succ).1]'(Fin.isLt _) =
            t[(Equiv.swap (⟨k, by omega⟩ : Fin t.length) ⟨k + 1, hk⟩ j).1]'(Fin.isLt _) := fun j => by
          have hval : (Equiv.swap (⟨k + 1, by omega⟩ : Fin (t.length + 1)) ⟨k + 2, hi⟩ j.succ).1 =
              (Equiv.swap (⟨k, by omega⟩ : Fin t.length) ⟨k + 1, hk⟩ j).1 + 1 := by
            by_cases h1 : j = ⟨k, by omega⟩
            · subst h1
              have hjs : (⟨k, by omega⟩ : Fin t.length).succ = ⟨k + 1, by omega⟩ := rfl
              rw [hjs, Equiv.swap_apply_left, Equiv.swap_apply_left]
            · by_cases h2 : j = ⟨k + 1, hk⟩
              · subst h2
                have hjs : (⟨k + 1, hk⟩ : Fin t.length).succ = ⟨k + 2, hi⟩ := rfl
                rw [hjs, Equiv.swap_apply_right, Equiv.swap_apply_right]
              · have h1' : j.succ ≠ ⟨k + 1, by omega⟩ := fun h => h1 (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
                have h2' : j.succ ≠ ⟨k + 2, hi⟩ := fun h => h2 (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
                rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]; rfl
          simp only [hval, List.getElem_cons_succ]
        simp_rw [hstep, ih hndt k hk, Matrix.mul_neg]
  have hswap_any : ∀ (M : List (MajoranaIdx Λ k₀)), M.Nodup →
      ∀ (a b : Fin M.length), a ≠ b →
      ((List.finRange M.length).foldr (fun j acc => majorana (M[(Equiv.swap a b j).1]'(Equiv.swap a b j).2) * acc) 1) =
      -(M.foldr (fun c acc => majorana c * acc) 1) := by
    intro M hndM a b hab
    -- Strong induction on `|a - b|` (assume `a < b` WLOG via `Equiv.swap_comm`):
    have hlt_case : ∀ (d : ℕ) (M : List (MajoranaIdx Λ k₀)), M.Nodup →
        ∀ (a b : Fin M.length), a.1 < b.1 → b.1 - a.1 = d →
        ((List.finRange M.length).foldr (fun j acc => majorana (M[(Equiv.swap a b j).1]'(Equiv.swap a b j).2) * acc) 1) =
        -(M.foldr (fun c acc => majorana c * acc) 1) := by
      intro d
      induction d with
      | zero => intro M _ a b hlt h0; omega
      | succ d ih =>
        intro M hndM a b hlt hdiff
        have ha_lt := a.2
        have hb_lt := b.2
        cases d with
        | zero =>
          have hb_eq : b = ⟨a.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hb_eq]; exact hswap_adj M hndM a.1 (by omega)
        | succ d' =>
          -- `swap a b = swap (b-1) b * swap a (b-1) * swap (b-1) b`!
          let c : Fin M.length := ⟨b.1 - 1, by omega⟩
          have hcb : c.1 + 1 = b.1 := by simp [c]; omega
          have hlt_ac : a.1 < c.1 := by simp [c]; omega
          let M₁ := (List.finRange M.length).map fun j => M[(Equiv.swap c b j).1]'(Equiv.swap c b j).2
          have hM₁_len : M₁.length = M.length := by simp [M₁]
          have hM₁_nd : M₁.Nodup := by
            rw [List.nodup_map_iff_inj_on (List.nodup_finRange _)]
            intro x _ y _ heq
            exact (Equiv.swap c b).injective (Fin.ext ((List.Nodup.getElem_inj_iff hndM).mp heq))
          let M₂ := (List.finRange M₁.length).map fun j => M₁[(Equiv.swap (⟨a.1, by rw [hM₁_len]; exact a.2⟩ : Fin M₁.length) ⟨c.1, by rw [hM₁_len]; exact c.2⟩ j).1]'(Fin.isLt _)
          have hM₂_len : M₂.length = M.length := by simp [M₂, hM₁_len]
          have hM₂_nd : M₂.Nodup := by
            rw [List.nodup_map_iff_inj_on (List.nodup_finRange _)]
            intro x _ y _ heq
            exact (Equiv.swap _ _).injective (Fin.ext ((List.Nodup.getElem_inj_iff hM₁_nd).mp heq))
          have h1 : M₁.foldr (fun x acc => majorana x * acc) 1 = -(M.foldr (fun x acc => majorana x * acc) 1) := by
            simp only [M₁, List.foldr_map]
            have hb' : b = ⟨c.1 + 1, by have := b.2; omega⟩ := Fin.ext hcb.symm
            rw [hb']; exact hswap_adj M hndM c.1 (by have := b.2; omega)
          have h2 : M₂.foldr (fun x acc => majorana x * acc) 1 = -(M₁.foldr (fun x acc => majorana x * acc) 1) := by
            simp only [M₂, List.foldr_map]
            exact ih M₁ hM₁_nd ⟨a.1, by rw [hM₁_len]; exact a.2⟩ ⟨c.1, by rw [hM₁_len]; exact c.2⟩ hlt_ac (by simp [c]; omega)
          have h3 : ((List.finRange M₂.length).foldr
              (fun j acc => majorana (M₂[(Equiv.swap (⟨c.1, by rw [hM₂_len]; exact c.2⟩ : Fin M₂.length) ⟨b.1, by rw [hM₂_len]; exact b.2⟩ j).1]'(Fin.isLt _)) * acc) 1) =
              -(M₂.foldr (fun x acc => majorana x * acc) 1) := by
            have hb' : (⟨b.1, by rw [hM₂_len]; exact b.2⟩ : Fin M₂.length) = ⟨c.1 + 1, by rw [hM₂_len]; omega⟩ := Fin.ext hcb.symm
            rw [hb']; exact hswap_adj M₂ hM₂_nd c.1 (by rw [hM₂_len]; omega)
          -- Check that the permutation in `h3` IS `Equiv.swap a b`!
          have hperm_eq : ∀ j : Fin M.length,
              M₂[(Equiv.swap (⟨c.1, by rw [hM₂_len]; exact c.2⟩ : Fin M₂.length) ⟨b.1, by rw [hM₂_len]; exact b.2⟩ ⟨j.1, by rw [hM₂_len]; exact j.2⟩).1]'(Fin.isLt _) =
              M[(Equiv.swap a b j).1]'(Equiv.swap a b j).2 := fun j => by
            simp only [M₂, M₁, List.getElem_map, List.getElem_finRange]
            have hconj : Equiv.swap c b (Equiv.swap a c (Equiv.swap c b j)) = Equiv.swap a b j := by
              have hne_ac : a ≠ c := fun h => by have := congrArg Fin.val h; omega
              have hne_ab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
              have hne_cb : c ≠ b := fun h => by have := congrArg Fin.val h; omega
              by_cases hja : j = a
              · subst hja; rw [Equiv.swap_apply_of_ne_of_ne hne_ac hne_ab, Equiv.swap_apply_left,
                  Equiv.swap_apply_left, Equiv.swap_apply_left]
              · by_cases hjb : j = b
                · subst hjb; rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
                    Equiv.swap_apply_of_ne_of_ne hne_ac hne_ab, Equiv.swap_apply_right]
                · by_cases hjc : j = c
                  · subst hjc; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne_ab.symm hne_cb.symm,
                      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne_ac.symm hne_cb]
                  · rw [Equiv.swap_apply_of_ne_of_ne hjc hjb, Equiv.swap_apply_of_ne_of_ne hja hjc,
                      Equiv.swap_apply_of_ne_of_ne hjc hjb, Equiv.swap_apply_of_ne_of_ne hja hjb]
            have hcast : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (u v x : Fin n₁),
                (Equiv.swap (⟨u.1, by omega⟩ : Fin n₂) ⟨v.1, by omega⟩ ⟨x.1, by omega⟩).1 = (Equiv.swap u v x).1 := by
              intro n₁ n₂ hn u v x; subst hn; rfl
            have hidx1 : (Equiv.swap (⟨c.1, by rw [hM₂_len]; exact c.2⟩ : Fin M₂.length) ⟨b.1, by rw [hM₂_len]; exact b.2⟩ ⟨j.1, by rw [hM₂_len]; exact j.2⟩).1 =
                (Equiv.swap c b j).1 := hcast M.length M₂.length hM₂_len.symm c b j
            have hidx2 : (Equiv.swap (⟨a.1, by rw [hM₁_len]; exact a.2⟩ : Fin M₁.length) ⟨c.1, by rw [hM₁_len]; exact c.2⟩
                ⟨(Equiv.swap c b j).1, by rw [hM₁_len]; exact (Equiv.swap c b j).2⟩).1 =
                (Equiv.swap a c (Equiv.swap c b j)).1 := hcast M.length M₁.length hM₁_len.symm a c (Equiv.swap c b j)
            have hfin_eq : (⟨(Equiv.swap (⟨a.1, by rw [hM₁_len]; exact a.2⟩ : Fin M₁.length) ⟨c.1, by rw [hM₁_len]; exact c.2⟩
                ⟨(Equiv.swap (⟨c.1, by rw [hM₂_len]; exact c.2⟩ : Fin M₂.length) ⟨b.1, by rw [hM₂_len]; exact b.2⟩ ⟨j.1, by rw [hM₂_len]; exact j.2⟩).1,
                  by have hlt := (Equiv.swap (⟨c.1, by rw [hM₂_len]; exact c.2⟩ : Fin M₂.length) ⟨b.1, by rw [hM₂_len]; exact b.2⟩ ⟨j.1, by rw [hM₂_len]; exact j.2⟩).2; omega⟩).1,
                by have hlt := (Equiv.swap (⟨a.1, by rw [hM₁_len]; exact a.2⟩ : Fin M₁.length) ⟨c.1, by rw [hM₁_len]; exact c.2⟩
                  ⟨(Equiv.swap (⟨c.1, by rw [hM₂_len]; exact c.2⟩ : Fin M₂.length) ⟨b.1, by rw [hM₂_len]; exact b.2⟩ ⟨j.1, by rw [hM₂_len]; exact j.2⟩).1,
                    by have hlt' := (Equiv.swap (⟨c.1, by rw [hM₂_len]; exact c.2⟩ : Fin M₂.length) ⟨b.1, by rw [hM₂_len]; exact b.2⟩ ⟨j.1, by rw [hM₂_len]; exact j.2⟩).2; omega⟩).2; omega⟩ : Fin M.length) =
                Equiv.swap a c (Equiv.swap c b j) := by
              ext; simp only [hidx1, hidx2]
            congr 1; exact congrArg Fin.val ((congrArg (Equiv.swap c b) hfin_eq).trans hconj)
          have hlhs : ((List.finRange M.length).foldr (fun j acc => majorana (M[(Equiv.swap a b j).1]'(Equiv.swap a b j).2) * acc) 1) =
              ((List.finRange M₂.length).foldr
                (fun j acc => majorana (M₂[(Equiv.swap (⟨c.1, by rw [hM₂_len]; exact c.2⟩ : Fin M₂.length) ⟨b.1, by rw [hM₂_len]; exact b.2⟩ j).1]'(Fin.isLt _)) * acc) 1) := by
            have hlist_eq : ((List.finRange M.length).map fun j => M[(Equiv.swap a b j).1]'(Equiv.swap a b j).2) =
                ((List.finRange M₂.length).map fun j => M₂[(Equiv.swap (⟨c.1, by rw [hM₂_len]; exact c.2⟩ : Fin M₂.length) ⟨b.1, by rw [hM₂_len]; exact b.2⟩ j).1]'(Fin.isLt _)) := by
              apply List.ext_getElem (by simp [hM₂_len])
              intro k hk1 hk2
              simp only [List.getElem_map, List.getElem_finRange]
              exact (hperm_eq ⟨k, by simp at hk1; exact hk1⟩).symm
            have hfm : ∀ {n : ℕ} (l : List (Fin n)) (g : Fin n → MajoranaIdx Λ k₀),
                l.foldr (fun j acc => majorana (g j) * acc) 1 = (l.map g).foldr (fun x acc => majorana x * acc) 1 :=
              fun l g => by rw [List.foldr_map]
            rw [hfm, hfm, hlist_eq]
          rw [hlhs, h3, h2, h1, neg_neg]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hlt_case (b.1 - a.1) M hndM a b hlt rfl
    · rw [Equiv.swap_comm]; exact hlt_case (a.1 - b.1) M hndM b a hgt rfl
  -- Now prove for general `π` by `Equiv.Perm.swap_induction_on π`!
  induction π using Equiv.Perm.swap_induction_on with
  | one =>
    simp only [Equiv.Perm.coe_one, id_eq, map_one, Units.val_one, Int.cast_one, one_smul]
    have h1 : ∀ (k : ℕ) (hk : k ≤ L.length),
        ((List.finRange L.length).drop k).foldr (fun j acc => majorana (L[j.1]'j.2) * acc) 1 =
        (L.drop k).foldr (fun x acc => majorana x * acc) 1 := by
      intro k hk
      induction hd : L.length - k generalizing k with
      | zero =>
        have hk_eq : k = L.length := by omega
        rw [hk_eq, List.drop_eq_nil_of_le (by simp), List.drop_eq_nil_of_le (le_refl _)]; rfl
      | succ r ihr =>
        have hlt' : k < L.length := by omega
        rw [List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons hlt']
        simp only [List.getElem_finRange, List.foldr_cons]
        rw [ihr (k + 1) (by omega) (by omega)]
        rfl
    simpa using h1 0 (Nat.zero_le _)
  | swap_mul f x y hxy ih =>
    -- `(Equiv.swap x y * f) j` acts on the list `L' := (finRange n).map (L[f ·])` by `Equiv.swap (f⁻¹ x) (f⁻¹ y)`!
    let L' := (List.finRange L.length).map fun j => L[(f j).1]'(f j).2
    have hL'_len : L'.length = L.length := by simp [L']
    have hL'_nd : L'.Nodup := by
      rw [List.nodup_map_iff_inj_on (List.nodup_finRange _)]
      intro a _ b _ heq
      exact f.injective (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq))
    have hlist_eq : ((List.finRange L.length).map fun j => L[((Equiv.swap x y * f) j).1]'((Equiv.swap x y * f) j).2) =
        ((List.finRange L'.length).map fun j => L'[(Equiv.swap (⟨(f⁻¹ x).1, by have := (f⁻¹ x).2; omega⟩ : Fin L'.length) ⟨(f⁻¹ y).1, by have := (f⁻¹ y).2; omega⟩ j).1]'(Fin.isLt _)) := by
      apply List.ext_getElem (by simp [hL'_len])
      intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_finRange, L']
      have hcast : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (u v z : Fin n₁),
          (Equiv.swap (⟨u.1, by omega⟩ : Fin n₂) ⟨v.1, by omega⟩ ⟨z.1, by omega⟩).1 = (Equiv.swap u v z).1 := by
        intro n₁ n₂ hn u v z; subst hn; rfl
      have h1 : (Equiv.swap (⟨(f⁻¹ x).1, by have := (f⁻¹ x).2; omega⟩ : Fin L'.length) ⟨(f⁻¹ y).1, by have := (f⁻¹ y).2; omega⟩ ⟨k, by simp at hk1; omega⟩).1 =
          (Equiv.swap (f⁻¹ x) (f⁻¹ y) ⟨k, by simp at hk1; exact hk1⟩).1 :=
        hcast L.length L'.length hL'_len.symm (f⁻¹ x) (f⁻¹ y) ⟨k, by simp at hk1; exact hk1⟩
      have h2 : f (Equiv.swap (f⁻¹ x) (f⁻¹ y) ⟨k, by simp at hk1; exact hk1⟩) =
          (Equiv.swap x y * f) ⟨k, by simp at hk1; exact hk1⟩ := by
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        by_cases hkx : ⟨k, by simp at hk1; exact hk1⟩ = f⁻¹ x
        · rw [hkx, Equiv.swap_apply_left, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left]
        · by_cases hky : ⟨k, by simp at hk1; exact hk1⟩ = f⁻¹ y
          · rw [hky, Equiv.swap_apply_right, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne hkx hky,
              Equiv.swap_apply_of_ne_of_ne (fun h => hkx (f.injective (by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]; exact h)))
                (fun h => hky (f.injective (by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]; exact h)))]
      have hfin_k : (⟨(Equiv.swap (⟨(f⁻¹ x).1, by have := (f⁻¹ x).2; omega⟩ : Fin L'.length) ⟨(f⁻¹ y).1, by have := (f⁻¹ y).2; omega⟩ ⟨k, by simp at hk1; omega⟩).1,
          by have hlt := (Equiv.swap (⟨(f⁻¹ x).1, by have := (f⁻¹ x).2; omega⟩ : Fin L'.length) ⟨(f⁻¹ y).1, by have := (f⁻¹ y).2; omega⟩ ⟨k, by simp at hk1; omega⟩).2; omega⟩ : Fin L.length) =
          Equiv.swap (f⁻¹ x) (f⁻¹ y) ⟨k, by simp at hk1; exact hk1⟩ := Fin.ext h1
      congr 1; exact (congrArg Fin.val ((congrArg f hfin_k).trans h2)).symm
    have hfold_L' : L'.foldr (fun c acc => majorana c * acc) 1 =
        ((f.sign : ℤ) : ℂ) • L.foldr (fun c acc => majorana c * acc) 1 := by
      simp only [L', List.foldr_map]; exact ih
    have hne' : (⟨(f⁻¹ x).1, by have := (f⁻¹ x).2; omega⟩ : Fin L'.length) ≠ ⟨(f⁻¹ y).1, by have := (f⁻¹ y).2; omega⟩ := fun h =>
      hxy (f⁻¹.injective (Fin.ext (by simpa using congrArg Fin.val h)))
    have hfold_lhs : ((List.finRange L.length).foldr (fun j acc => majorana (L[((Equiv.swap x y * f) j).1]'((Equiv.swap x y * f) j).2) * acc) 1) =
        (((List.finRange L.length).map fun j => L[((Equiv.swap x y * f) j).1]'((Equiv.swap x y * f) j).2).foldr
          (fun c acc => majorana c * acc) 1) := by rw [List.foldr_map]
    rw [hfold_lhs, hlist_eq, List.foldr_map, hswap_any L' hL'_nd _ _ hne', hfold_L',
      map_mul, Equiv.Perm.sign_swap hxy, Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul,
      Int.cast_neg, Int.cast_one, neg_one_mul, neg_smul]

/-- Antisymmetrized representation of `majoranaMonomial I`. -/
lemma antisym_majoranaMonomial {Λ : Finset Site} {k₀ : ℕ} (I : Finset (MajoranaIdx Λ k₀)) :
    majoranaMonomial I =
      ((I.card.factorial : ℂ))⁻¹ •
        ∑ π : Equiv.Perm (Fin I.card), ((π.sign : ℤ) : ℂ) •
          ((List.finRange I.card).foldr
            (fun j acc => majorana ((majoranaOrderedList I)[(π j).1]'(by rw [mol_length]; exact (π j).2)) * acc) 1) := by
  have hlen : (majoranaOrderedList I).length = I.card := mol_length I
  have heach : ∀ π : Equiv.Perm (Fin I.card),
      ((π.sign : ℤ) : ℂ) • ((List.finRange I.card).foldr
        (fun j acc => majorana ((majoranaOrderedList I)[(π j).1]'(by rw [hlen]; exact (π j).2)) * acc) 1) =
      majoranaMonomial I := fun π => by
    let e : Fin (majoranaOrderedList I).length ≃ Fin I.card := finCongr hlen
    let π' : Equiv.Perm (Fin (majoranaOrderedList I).length) := Equiv.permCongr e.symm π
    have hsign : π'.sign = π.sign := Equiv.Perm.sign_permCongr e.symm π
    have hfold : ((List.finRange I.card).foldr
        (fun j acc => majorana ((majoranaOrderedList I)[(π j).1]'(by rw [hlen]; exact (π j).2)) * acc) 1) =
        ((List.finRange (majoranaOrderedList I).length).foldr
          (fun j acc => majorana ((majoranaOrderedList I)[(π' j).1]'(π' j).2) * acc) 1) := by
      have hlist : ((List.finRange I.card).map fun j => (majoranaOrderedList I)[(π j).1]'(by rw [hlen]; exact (π j).2)) =
          ((List.finRange (majoranaOrderedList I).length).map fun j => (majoranaOrderedList I)[(π' j).1]'(π' j).2) := by
        apply List.ext_getElem (by simp [hlen])
        intro k hk1 hk2
        simp only [List.getElem_map, List.getElem_finRange, π', e, Equiv.permCongr_apply, finCongr_apply,
          finCongr_symm, Fin.cast_mk]
        rfl
      have h1 : ((List.finRange I.card).foldr
          (fun j acc => majorana ((majoranaOrderedList I)[(π j).1]'(by rw [hlen]; exact (π j).2)) * acc) 1) =
          ((List.finRange I.card).map fun j => (majoranaOrderedList I)[(π j).1]'(by rw [hlen]; exact (π j).2)).foldr
            (fun x acc => majorana x * acc) 1 := by rw [List.foldr_map]
      rw [h1, hlist, List.foldr_map]
    rw [hfold, majorana_foldr_perm (majoranaOrderedList I) (mol_nodup I) π', hsign, smul_smul]
    have hsq : (((π.sign : ℤ) : ℂ) * ((π.sign : ℤ) : ℂ)) = 1 := by
      rcases Int.units_eq_one_or π.sign with h | h <;> simp [h]
    rw [hsq, one_smul]; rfl
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]

/-- Block-splitting of `dilationOp B C` across a concatenation `L₁ ++ L₂`. -/
lemma dilationOp_append_split {T K : Finset Site} {k₀ : ℕ}
    (B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ)
    (C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
    (L₁ L₂ : List (MajoranaIdx T k₀)) :
    dilationOp B C (L₁ ++ L₂) =
      ∑ A₁ : Finset (Fin L₁.length), ∑ A₂ : Finset (Fin L₂.length),
        (((-1 : ℂ) ^ (A₁ᶜ.card * A₂.card)) * gradedSign A₁ * gradedSign A₂ *
          pfaffianList C ((sublistFinset L₁ A₁ᶜ ++ sublistFinset L₂ A₂ᶜ).map fun a => Pi.single a (1 : ℂ))) •
        ((sublistFinset L₁ A₁).foldr (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1 *
         (sublistFinset L₂ A₂).foldr (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1) := by
  unfold dilationOp
  let combine : Finset (Fin L₁.length) × Finset (Fin L₂.length) → Finset (Fin (L₁ ++ L₂).length) :=
    fun p => Finset.univ.filter fun j =>
      if h : j.1 < L₁.length then (⟨j.1, h⟩ : Fin L₁.length) ∈ p.1
      else (⟨j.1 - L₁.length, by have hj := j.2; have hlen : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append; omega⟩ : Fin L₂.length) ∈ p.2
  rw [← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij (fun p _ => combine p) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro ⟨A₁, A₂⟩ _ ⟨B₁, B₂⟩ _ heq
    apply Prod.ext
    · ext i; have h := Finset.ext_iff.mp heq ⟨i.1, by rw [List.length_append]; omega⟩
      simpa [combine, i.2] using h
    · ext j; have h := Finset.ext_iff.mp heq ⟨L₁.length + j.1, by rw [List.length_append]; omega⟩
      simpa [combine, show ¬ L₁.length + j.1 < L₁.length by omega] using h
  · intro A _
    let A₁ : Finset (Fin L₁.length) := Finset.univ.filter fun i => (⟨i.1, by rw [List.length_append]; omega⟩ : Fin (L₁ ++ L₂).length) ∈ A
    let A₂ : Finset (Fin L₂.length) := Finset.univ.filter fun j => (⟨L₁.length + j.1, by rw [List.length_append]; omega⟩ : Fin (L₁ ++ L₂).length) ∈ A
    refine ⟨(A₁, A₂), Finset.mem_univ _, ?_⟩
    ext k; simp only [combine, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hk : k.1 < L₁.length
    · simp [hk, A₁]
    · simp only [hk, ↓reduceDIte, A₂, Finset.mem_filter, Finset.mem_univ, true_and]
      have hk_eq : (⟨L₁.length + (k.1 - L₁.length), by have := k.2; omega⟩ : Fin (L₁ ++ L₂).length) = k :=
        Fin.ext (by simp; omega)
      rw [hk_eq]
  · intro ⟨A₁, A₂⟩ _
    have hsub_app : ∀ (S₁ : Finset (Fin L₁.length)) (S₂ : Finset (Fin L₂.length)),
        sublistFinset (L₁ ++ L₂) (combine (S₁, S₂)) = sublistFinset L₁ S₁ ++ sublistFinset L₂ S₂ := by
      intro S₁ S₂
      have hlen : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append
      have htake : ((List.finRange (L₁ ++ L₂).length).take L₁.length).filterMap
          (fun i => if i ∈ combine (S₁, S₂) then some ((L₁ ++ L₂)[i.1]'i.2) else none) = sublistFinset L₁ S₁ := by
        have htake_eq : (List.finRange (L₁ ++ L₂).length).take L₁.length =
            (List.finRange L₁.length).map fun j => ⟨j.1, by rw [hlen]; omega⟩ := by
          apply List.ext_getElem (by simp [hlen])
          intro k hk1 hk2; ext; simp [List.getElem_take, List.getElem_finRange]
        rw [htake_eq, List.filterMap_map]
        unfold sublistFinset
        congr 1; funext j
        have hmem : (⟨j.1, by rw [hlen]; omega⟩ : Fin (L₁ ++ L₂).length) ∈ combine (S₁, S₂) ↔ j ∈ S₁ := by
          simp [combine, j.2]
        by_cases h : j ∈ S₁
        · simp only [Function.comp_apply, h, hmem.mpr h, ↓reduceIte]
          congr 1; exact List.getElem_append_left (bs := L₂) j.2
        · simp only [Function.comp_apply, h, mt hmem.mp h, ↓reduceIte]
      have hdrop : ((List.finRange (L₁ ++ L₂).length).drop L₁.length).filterMap
          (fun i => if i ∈ combine (S₁, S₂) then some ((L₁ ++ L₂)[i.1]'i.2) else none) = sublistFinset L₂ S₂ := by
        have hdrop_eq : (List.finRange (L₁ ++ L₂).length).drop L₁.length =
            (List.finRange L₂.length).map fun j => ⟨L₁.length + j.1, by rw [hlen]; omega⟩ := by
          apply List.ext_getElem (by simp [hlen])
          intro k hk1 hk2; ext; simp [List.getElem_drop, List.getElem_finRange]
        rw [hdrop_eq, List.filterMap_map]
        unfold sublistFinset
        congr 1; funext j
        have hmem : (⟨L₁.length + j.1, by rw [hlen]; omega⟩ : Fin (L₁ ++ L₂).length) ∈ combine (S₁, S₂) ↔ j ∈ S₂ := by
          simp [combine, show ¬ L₁.length + j.1 < L₁.length by omega]
        by_cases h : j ∈ S₂
        · simp only [Function.comp_apply, h, hmem.mpr h, ↓reduceIte]
          congr 1
          exact (List.getElem_append_right (Nat.le_add_right L₁.length j.1)).trans (by simp)
        · simp only [Function.comp_apply, h, mt hmem.mp h, ↓reduceIte]
      unfold sublistFinset
      have hsplit_fr : List.finRange (L₁ ++ L₂).length =
          (List.finRange (L₁ ++ L₂).length).take L₁.length ++ (List.finRange (L₁ ++ L₂).length).drop L₁.length :=
        (List.take_append_drop L₁.length _).symm
      conv_lhs => rw [hsplit_fr, List.filterMap_append]
      exact congrArg₂ (· ++ ·) htake hdrop
    have hcompl : (combine (A₁, A₂))ᶜ = combine (A₁ᶜ, A₂ᶜ) := by
      ext j; simp only [Finset.mem_compl, combine, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> simp
    have hfold_app : ∀ (l₁ l₂ : List (MajoranaIdx T k₀)),
        (l₁ ++ l₂).foldr (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1 =
        l₁.foldr (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1 *
        l₂.foldr (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1 := fun l₁ l₂ => by
      induction l₁ with
      | nil => simp
      | cons a t iht => simp only [List.cons_append, List.foldr_cons, iht, Matrix.mul_assoc]
    have hgs : gradedSign (combine (A₁, A₂)) = ((-1 : ℂ) ^ (A₁ᶜ.card * A₂.card)) * gradedSign A₁ * gradedSign A₂ := by
      unfold gradedSign
      let S := Finset.univ.filter fun p : Fin (L₁ ++ L₂).length × Fin (L₁ ++ L₂).length =>
        p.1 ∈ combine (A₁, A₂) ∧ p.2 ∉ combine (A₁, A₂) ∧ p.2 < p.1
      let S11 := S.filter fun p => p.1.1 < L₁.length
      let S22 := S.filter fun p => L₁.length ≤ p.2.1
      let S21 := S.filter fun p => L₁.length ≤ p.1.1 ∧ p.2.1 < L₁.length
      have hcard_S : S.card = S21.card + S11.card + S22.card := by
        have hdisj1 : Disjoint S21 S11 := Finset.disjoint_left.mpr fun p h1 h2 => by
          have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; omega
        have hdisj2 : Disjoint (S21 ∪ S11) S22 := Finset.disjoint_left.mpr fun p h1 h2 => by
          have h2' := (Finset.mem_filter.mp h2).2
          have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2.2
          rcases Finset.mem_union.mp h1 with h1a | h1b
          · have := (Finset.mem_filter.mp h1a).2.2; omega
          · have := (Finset.mem_filter.mp h1b).2; omega
        rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2]
        congr 1; ext p; simp only [Finset.mem_union, S21, S11, S22, Finset.mem_filter]
        constructor
        · intro hp
          by_cases h1 : p.1.1 < L₁.length
          · exact Or.inl (Or.inr ⟨hp, h1⟩)
          · by_cases h2 : p.2.1 < L₁.length
            · exact Or.inl (Or.inl ⟨hp, by omega, h2⟩)
            · exact Or.inr ⟨hp, by omega⟩
        · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
      have hlen : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append
      have hS11 : S11.card = (Finset.univ.filter fun p : Fin L₁.length × Fin L₁.length =>
          p.1 ∈ A₁ ∧ p.2 ∉ A₁ ∧ p.2 < p.1).card := by
        refine Finset.card_bij (fun p hp =>
          have h1 : p.1.1 < L₁.length := (Finset.mem_filter.mp hp).2
          have h2 : p.2.1 < L₁.length := lt_trans (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.2 h1
          (⟨p.1.1, h1⟩, ⟨p.2.1, h2⟩)) ?_ ?_ ?_
        · intro p hp
          have hS := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have h1 : p.1.1 < L₁.length := (Finset.mem_filter.mp hp).2
          have h2 : p.2.1 < L₁.length := lt_trans hS.2.2 h1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
          exact ⟨by simpa [combine, h1] using hS.1, by simpa [combine, h2] using hS.2.1, hS.2.2⟩
        · intro p₁ _ p₂ _ h; rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val h1)) (Fin.ext (by simpa using congrArg Fin.val h2))
        · intro q hq
          have hq' := (Finset.mem_filter.mp hq).2
          refine ⟨(⟨q.1.1, by rw [hlen]; omega⟩, ⟨q.2.1, by rw [hlen]; omega⟩), ?_, by ext <;> rfl⟩
          simp only [S11, S, Finset.mem_filter, Finset.mem_univ, true_and, combine, q.1.2, q.2.2, ↓reduceDIte, Fin.lt_def]
          exact ⟨⟨hq'.1, hq'.2.1, hq'.2.2⟩, trivial⟩
      have hS22 : S22.card = (Finset.univ.filter fun p : Fin L₂.length × Fin L₂.length =>
          p.1 ∈ A₂ ∧ p.2 ∉ A₂ ∧ p.2 < p.1).card := by
        refine Finset.card_bij (fun p hp =>
          have h2 : L₁.length ≤ p.2.1 := (Finset.mem_filter.mp hp).2
          have h1 : L₁.length ≤ p.1.1 := le_of_lt (lt_of_le_of_lt h2 (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.2)
          (⟨p.1.1 - L₁.length, by have := p.1.2; omega⟩, ⟨p.2.1 - L₁.length, by have := p.2.2; omega⟩)) ?_ ?_ ?_
        · intro p hp
          have hS := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have h2 : L₁.length ≤ p.2.1 := (Finset.mem_filter.mp hp).2
          have h1 : L₁.length ≤ p.1.1 := le_of_lt (lt_of_le_of_lt h2 hS.2.2)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
          exact ⟨by simpa [combine, show ¬ p.1.1 < L₁.length by omega] using hS.1,
            by simpa [combine, show ¬ p.2.1 < L₁.length by omega] using hS.2.1, by have := hS.2.2; omega⟩
        · intro p₁ hp₁ p₂ hp₂ h
          have h2₁ : L₁.length ≤ p₁.2.1 := (Finset.mem_filter.mp hp₁).2
          have h1₁ : L₁.length ≤ p₁.1.1 := le_of_lt (lt_of_le_of_lt h2₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.2.2)
          have h2₂ : L₁.length ≤ p₂.2.1 := (Finset.mem_filter.mp hp₂).2
          have h1₂ : L₁.length ≤ p₂.1.1 := le_of_lt (lt_of_le_of_lt h2₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.2.2)
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          have h1' : p₁.1.1 - L₁.length = p₂.1.1 - L₁.length := by simpa using congrArg Fin.val h1
          have h2' : p₁.2.1 - L₁.length = p₂.2.1 - L₁.length := by simpa using congrArg Fin.val h2
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · intro q hq
          have hq' := (Finset.mem_filter.mp hq).2
          refine ⟨(⟨L₁.length + q.1.1, by rw [hlen]; omega⟩, ⟨L₁.length + q.2.1, by rw [hlen]; omega⟩), ?_, by ext <;> simp⟩
          simp only [S22, S, Finset.mem_filter, Finset.mem_univ, true_and, combine,
            show ¬ L₁.length + q.1.1 < L₁.length by omega, show ¬ L₁.length + q.2.1 < L₁.length by omega,
            ↓reduceDIte, Fin.lt_def]
          refine ⟨⟨by simpa using hq'.1, by simpa using hq'.2.1, by have := hq'.2.2; omega⟩, by omega⟩
      have hS21 : S21.card = A₁ᶜ.card * A₂.card := by
        rw [← Finset.card_product]
        refine Finset.card_bij (fun p hp =>
          have h1 : L₁.length ≤ p.1.1 := (Finset.mem_filter.mp hp).2.1
          have h2 : p.2.1 < L₁.length := (Finset.mem_filter.mp hp).2.2
          (⟨p.2.1, h2⟩, ⟨p.1.1 - L₁.length, by have := p.1.2; omega⟩)) ?_ ?_ ?_
        · intro p hp
          have hS := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have h1 : L₁.length ≤ p.1.1 := (Finset.mem_filter.mp hp).2.1
          have h2 : p.2.1 < L₁.length := (Finset.mem_filter.mp hp).2.2
          rw [Finset.mem_product, Finset.mem_compl]
          exact ⟨by simpa [combine, h2] using hS.2.1, by simpa [combine, show ¬ p.1.1 < L₁.length by omega] using hS.1⟩
        · intro p₁ hp₁ p₂ hp₂ h
          have h1₁ := (Finset.mem_filter.mp hp₁).2.1; have h1₂ := (Finset.mem_filter.mp hp₂).2.1
          rcases Prod.mk.inj h with ⟨h2, h1⟩
          have h1' : p₁.1.1 - L₁.length = p₂.1.1 - L₁.length := by simpa using congrArg Fin.val h1
          have h2' : p₁.2.1 = p₂.2.1 := by simpa using congrArg Fin.val h2
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext h2')
        · intro ⟨j, i⟩ hji
          rw [Finset.mem_product, Finset.mem_compl] at hji
          have hi2 := i.2; have hj2 := j.2
          refine ⟨(⟨L₁.length + i.1, by rw [hlen]; omega⟩, ⟨j.1, by rw [hlen]; omega⟩), ?_, by ext <;> simp⟩
          simp only [S21, S, Finset.mem_filter, Finset.mem_univ, true_and, combine,
            show ¬ L₁.length + i.1 < L₁.length by omega, j.2, ↓reduceDIte, Fin.lt_def]
          exact ⟨⟨by simpa using hji.2, hji.1, Nat.lt_of_lt_of_le hj2 (Nat.le_add_right _ _)⟩, ⟨Nat.le_add_right _ _, trivial⟩⟩
      change (-1 : ℂ) ^ S.card = _
      rw [hcard_S, hS21, hS11, hS22, pow_add, pow_add]
    rw [hsub_app A₁ A₂, hcompl, hsub_app A₁ᶜ A₂ᶜ, hfold_app, hgs]

/-- Direct sublist of a function `b : Fin n → α` restricted to a finset `A : Finset (Fin n)`. -/
def finSublist {α : Type*} {n : ℕ} (b : Fin n → α) (A : Finset (Fin n)) : List α :=
  (List.finRange n).filterMap fun i => if i ∈ A then some (b i) else none

lemma finSublist_length {α : Type*} {n : ℕ} (b : Fin n → α) (A : Finset (Fin n)) :
    (finSublist b A).length = A.card := by
  have h1 : ∀ (l : List (Fin n)), l.Nodup →
      (l.filterMap fun i => if i ∈ A then some (b i) else none).length = (l.toFinset ∩ A).card := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hnd; rcases List.nodup_cons.mp hnd with ⟨hat, hndt⟩
      by_cases ha : a ∈ A
      · simp only [List.filterMap_cons, ha, ↓reduceIte, List.length_cons, ih hndt, List.toFinset_cons]
        have hnot : a ∉ t.toFinset ∩ A := fun h => hat (List.mem_toFinset.mp (Finset.mem_inter.mp h).1)
        rw [Finset.insert_inter_of_mem ha, Finset.card_insert_of_notMem hnot]
      · simp only [List.filterMap_cons, ha, ↓reduceIte, ih hndt, List.toFinset_cons]
        rw [Finset.insert_inter_of_notMem ha]
  unfold finSublist
  rw [h1 _ (List.nodup_finRange n)]
  congr 1; ext x; simp

lemma sublistFinset_map_finRange {α : Type*} {n : ℕ} (b : Fin n → α) (A : Finset (Fin n)) :
    sublistFinset ((List.finRange n).map b) (A.map (finCongr (by simp : n = ((List.finRange n).map b).length)).toEmbedding) =
      finSublist b A := by
  have hlen : ((List.finRange n).map b).length = n := by simp
  let e : Fin n ≃ Fin ((List.finRange n).map b).length := finCongr hlen.symm
  have hfr : List.finRange ((List.finRange n).map b).length = (List.finRange n).map e := by
    apply List.ext_getElem (by simp [hlen])
    intro k hk1 hk2; ext
    simp [List.getElem_finRange, List.getElem_map, e]
  unfold sublistFinset finSublist
  rw [hfr, List.filterMap_map]
  congr 1; funext j
  have hmem : e j ∈ A.map (finCongr (by simp : n = ((List.finRange n).map b).length)).toEmbedding ↔ j ∈ A := by
    simp [e]
  by_cases hj : j ∈ A
  · simp only [Function.comp_apply]
    rw [if_pos (hmem.mpr hj), if_pos hj]
    simp only [Fin.getElem_fin, List.getElem_map, List.getElem_finRange]
    congr 2
  · simp only [Function.comp_apply]
    rw [if_neg (mt hmem.mp hj), if_neg hj]

/-- Single-block collapse: antisymmetrizing over `A ⊆ Fin |I|` (`|A| = p`), `π ∈ S_{|I|}`,
and `b : Fin |I| → T_mode` with an arbitrary auxiliary-mode linear functional `F_aux` collapses
to a sum over `J ⊆ MajoranaIdx K k₀` (`|J| = p`) and `b_aux : Fin (|I|-p) → T_mode` with `InsRec.coeff`! -/
lemma single_block_collapse {T K : Finset Site} {k₀ : ℕ}
    (I : Finset (MajoranaIdx T k₀))
    (E : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
    (B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ)
    (p : ℕ) (hp : p ≤ I.card)
    (F_aux : (Fin (I.card - p) → MajoranaIdx T k₀) → ℂ) :
    ((I.card.factorial : ℂ))⁻¹ •
      ∑ A ∈ ((Finset.univ : Finset (Fin I.card)).powersetCard p).attach,
        ∑ π : Equiv.Perm (Fin I.card),
          ∑ b : Fin I.card → MajoranaIdx T k₀,
            (gradedSign A.1 * ((π.sign : ℤ) : ℂ) *
              (∏ r : Fin I.card, E ((majoranaOrderedList I)[(π r).1]'(by rw [mol_length]; exact (π r).2)) (b r)) *
              F_aux (fun j => (finSublist b A.1ᶜ)[j.1]'(by
                rw [finSublist_length, Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp A.2).2]; exact j.2))) •
            (finSublist b A.1).foldr
              (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1 =
    ∑ J ∈ ((Finset.univ : Finset (MajoranaIdx K k₀)).powersetCard p).attach,
      ∑ b_aux : Fin (I.card - p) → MajoranaIdx T k₀,
        ((((I.card - p).factorial : ℂ))⁻¹ *
          (∑ π : Equiv.Perm (Fin I.card), ((π.sign : ℤ) : ℂ) *
            (∏ j : Fin p, (E * B) ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                                  ((majoranaOrderedList J.1)[j.1]'(by rw [mol_length, (Finset.mem_powersetCard.mp J.2).2]; exact j.2))) *
            (∏ j : Fin (I.card - p), E ((majoranaOrderedList I)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_aux j))) *
          F_aux b_aux) •
        majoranaMonomial J.1 := by
  let q := I.card - p
  -- Step 1: For each `A ∈ powersetCard p`, construct the order-preserving block-split permutation `τ_A : Equiv.Perm (Fin I.card)`
  -- mapping `0..p-1` to `A` in order and `p..I.card-1` to `Aᶜ` in order, with `τ_A.sign = gradedSign A`!
  have hEachA : ∀ A ∈ ((Finset.univ : Finset (Fin I.card)).powersetCard p).attach,
      (∑ π : Equiv.Perm (Fin I.card),
        ∑ b : Fin I.card → MajoranaIdx T k₀,
          (gradedSign A.1 * ((π.sign : ℤ) : ℂ) *
            (∏ r : Fin I.card, E ((majoranaOrderedList I)[(π r).1]'(by rw [mol_length]; exact (π r).2)) (b r)) *
            F_aux (fun j => (finSublist b A.1ᶜ)[j.1]'(by
              rw [finSublist_length, Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp A.2).2]; exact j.2))) •
          (finSublist b A.1).foldr
            (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1) =
      ∑ b_aux : Fin q → MajoranaIdx T k₀, ∑ u : Fin p → MajoranaIdx K k₀,
        ((∑ π : Equiv.Perm (Fin I.card), ((π.sign : ℤ) : ℂ) *
          (∏ j : Fin p, (E * B) ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (u j)) *
          (∏ j : Fin q, E ((majoranaOrderedList I)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_aux j))) *
          F_aux b_aux) •
        ((List.finRange p).foldr (fun j acc => majorana (u j) * acc) 1) := by
    intro ⟨A, hA⟩ _
    dsimp only
    have hAcard : A.card = p := (Finset.mem_powersetCard.mp hA).2
    have hAccard : Aᶜ.card = q := by rw [Finset.card_compl, Fintype.card_fin, hAcard]
    let eA : Fin p ≃o ↥A := A.orderIsoOfFin hAcard
    let eAc : Fin q ≃o ↥(Aᶜ) := Aᶜ.orderIsoOfFin hAccard
    let τ_fun : Fin I.card → Fin I.card := fun i =>
      if h : i.1 < p then (eA ⟨i.1, h⟩).1 else (eAc ⟨i.1 - p, by omega⟩).1
    have hτ_inj : Function.Injective τ_fun := fun i j hij => by
      simp only [τ_fun] at hij
      split_ifs at hij with hi hj hj
      · have := eA.injective (Subtype.ext hij); exact Fin.ext (by simpa using congrArg Fin.val this)
      · exact absurd (eA ⟨i.1, hi⟩).2 (Finset.mem_compl.mp (hij ▸ (eAc ⟨j.1 - p, by omega⟩).2))
      · exact absurd (eA ⟨j.1, hj⟩).2 (Finset.mem_compl.mp (hij.symm ▸ (eAc ⟨i.1 - p, by omega⟩).2))
      · have := eAc.injective (Subtype.ext hij); have := congrArg Fin.val this; dsimp only at this; exact Fin.ext (by omega)
    let τ : Equiv.Perm (Fin I.card) := Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj)
    -- Compute `τ.sign = gradedSign A` by counting inversions of `τ`!
    have hτ_sign : ((τ.sign : ℤ) : ℂ) = gradedSign A := by
      -- For any `σ : Equiv.Perm (Fin n)`, `σ.sign = (-1) ^ |{(x, y) | x < y ∧ σ y < σ x}|`!
      have hsign_inv : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)),
          ((σ.sign : ℤ) : ℂ) =
          (-1 : ℂ) ^ ((Finset.univ.filter fun pq : Fin n × Fin n => pq.1 < pq.2 ∧ σ pq.2 < σ pq.1).card) := by
        intro n σ
        let P : Finset (Fin n × Fin n) := Finset.univ.filter fun pq => pq.1 < pq.2
        let Δ : (Fin n → Fin n) → ℚ := fun f => ∏ pq ∈ P, ((f pq.2 : ℚ) - (f pq.1 : ℚ))
        have hΔ_inv : ∀ f : Equiv.Perm (Fin n),
            Δ f = ((-1 : ℚ) ^ (P.filter fun pq => f pq.2 < f pq.1).card) * Δ id := by
          intro f
          let g : Fin n × Fin n → Fin n × Fin n := fun pq =>
            if f pq.1 < f pq.2 then (f pq.1, f pq.2) else (f pq.2, f pq.1)
          have hΔ_id : Δ id = ∏ pq ∈ P, ((g pq).2.1 - (g pq).1.1 : ℚ) := by
            symm
            refine Finset.prod_bij (fun pq _ => g pq) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro pq hpq
              have hne : f pq.1 ≠ f pq.2 := fun h => ne_of_lt (Finset.mem_filter.mp hpq).2 (f.injective h)
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, g]
              split_ifs with h
              · exact h
              · exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne)
            · intro p₁ hp₁ p₂ hp₂ heq
              have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
              have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
              simp only [g] at heq
              split_ifs at heq with c1 c2 c2
              · rcases Prod.mk.inj heq with ⟨ha, hb⟩; exact Prod.ext (f.injective ha) (f.injective hb)
              · rcases Prod.mk.inj heq with ⟨ha, hb⟩
                have ha' := f.injective ha; have hb' := f.injective hb
                exact absurd (lt_trans (ha' ▸ h1) (hb' ▸ h2)) (lt_irrefl _)
              · rcases Prod.mk.inj heq with ⟨ha, hb⟩
                have ha' := f.injective ha; have hb' := f.injective hb
                exact absurd (lt_trans (ha' ▸ h2) (hb' ▸ h1)) (lt_irrefl _)
              · rcases Prod.mk.inj heq with ⟨ha, hb⟩; exact Prod.ext (f.injective hb) (f.injective ha)
            · intro q hq
              have hq' : q.1 < q.2 := (Finset.mem_filter.mp hq).2
              have hne : f⁻¹ q.1 ≠ f⁻¹ q.2 := fun h => ne_of_lt hq' (f⁻¹.injective h)
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · refine ⟨(f⁻¹ q.1, f⁻¹ q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
                simp [g, hq']
              · refine ⟨(f⁻¹ q.2, f⁻¹ q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
                simp [g, not_lt_of_gt hq']
          rw [hΔ_id]
          have hsign_prod : ((-1 : ℚ) ^ (P.filter fun pq => f pq.2 < f pq.1).card) =
              ∏ pq ∈ P, if f pq.2 < f pq.1 then (-1 : ℚ) else 1 := by
            rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          rw [hsign_prod, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl; intro pq hpq
          have hne : f pq.1 ≠ f pq.2 := fun h => ne_of_lt (Finset.mem_filter.mp hpq).2 (f.injective h)
          simp only [g]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp [hlt, not_lt_of_gt hlt]
          · simp [hgt, not_lt_of_gt hgt]
        have hΔ_swap : ∀ (a b : Fin n), a ≠ b → ∀ f : Equiv.Perm (Fin n),
            Δ ⇑(Equiv.swap a b * f) = -Δ ⇑f := by
          intro a b hab f
          have hswap_id : Δ (Equiv.swap a b) = -Δ id := by
            rw [hΔ_inv (Equiv.swap a b)]
            have hodd : ∀ (u v : Fin n), u < v → Odd (P.filter fun pq => Equiv.swap u v pq.2 < Equiv.swap u v pq.1).card := by
              intro u v huv
              let S := P.filter fun pq => Equiv.swap u v pq.2 < Equiv.swap u v pq.1
              let S0 : Finset (Fin n × Fin n) := {(u, v)}
              let S1 := (Finset.univ.filter fun x : Fin n => u < x ∧ x < v).image fun x => (u, x)
              let S2 := (Finset.univ.filter fun x : Fin n => u < x ∧ x < v).image fun x => (x, v)
              have hS_eq : S = S0 ∪ (S1 ∪ S2) := by
                ext ⟨x, y⟩
                simp only [S, S0, S1, S2, P, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Prod.mk.injEq]
                constructor
                · rintro ⟨hxy, hsw⟩
                  by_cases hxu : x = u
                  · rw [hxu] at hxy hsw ⊢
                    by_cases hyv : y = v
                    · rw [hyv]; exact Or.inl ⟨rfl, rfl⟩
                    · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hxy) hyv] at hsw
                      exact Or.inr (Or.inl ⟨y, ⟨hxy, hsw⟩, rfl, rfl⟩)
                  · by_cases hyv : y = v
                    · rw [hyv] at hxy hsw ⊢
                      by_cases hxv : x = v
                      · exact absurd (hxv ▸ hxy) (lt_irrefl _)
                      · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxu hxv] at hsw
                        exact Or.inr (Or.inr ⟨x, ⟨hsw, hxy⟩, rfl, rfl⟩)
                    · by_cases hxv : x = v
                      · rw [hxv] at hxy hsw
                        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans huv hxy)) hyv] at hsw
                        exact absurd (lt_trans huv hxy) (not_lt_of_gt hsw)
                      · by_cases hyu : y = u
                        · rw [hyu] at hxy hsw
                          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxu hxv] at hsw
                          exact absurd (lt_trans hxy huv) (not_lt_of_gt hsw)
                        · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_of_ne_of_ne hyu hyv] at hsw
                          exact absurd hxy (not_lt_of_gt hsw)
                · rintro (⟨rfl, rfl⟩ | ⟨z, ⟨huz, hzv⟩, rfl, rfl⟩ | ⟨z, ⟨huz, hzv⟩, rfl, rfl⟩)
                  · exact ⟨huv, by simp [huv]⟩
                  · exact ⟨huz, by rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt huz) (ne_of_lt hzv)]; exact hzv⟩
                  · exact ⟨hzv, by rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (ne_of_gt huz) (ne_of_lt hzv)]; exact huz⟩
              have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun p h1 h2 => by
                rcases Finset.mem_image.mp h1 with ⟨x, hx, rfl⟩
                rcases Finset.mem_image.mp h2 with ⟨y, hy, heq⟩
                rcases Prod.mk.inj heq with ⟨rfl, _⟩
                exact lt_irrefl _ (Finset.mem_filter.mp hy).2.1
              have hd0 : Disjoint S0 (S1 ∪ S2) := Finset.disjoint_left.mpr fun p h0 h12 => by
                rw [Finset.mem_singleton.mp h0] at h12
                rcases Finset.mem_union.mp h12 with h1 | h2
                · rcases Finset.mem_image.mp h1 with ⟨x, hx, heq⟩
                  rcases Prod.mk.inj heq with ⟨_, rfl⟩; exact lt_irrefl _ (Finset.mem_filter.mp hx).2.2
                · rcases Finset.mem_image.mp h2 with ⟨x, hx, heq⟩
                  rcases Prod.mk.inj heq with ⟨rfl, _⟩; exact lt_irrefl _ (Finset.mem_filter.mp hx).2.1
              change Odd S.card
              rw [hS_eq, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd12,
                Finset.card_singleton, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
                Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
              exact ⟨_, by ring⟩
            rcases lt_or_gt_of_ne hab with hlt | hgt
            · rw [(hodd a b hlt).neg_one_pow, neg_one_mul]
            · rw [Equiv.swap_comm, (hodd b a hgt).neg_one_pow, neg_one_mul]
          have hcomp_Δ : ∀ g₁ g₂ : Equiv.Perm (Fin n),
              Δ ⇑(g₁ * g₂) = ((-1 : ℚ) ^ (P.filter fun pq => g₂ pq.2 < g₂ pq.1).card) * Δ g₁ := by
            intro g₁ g₂
            let hmap : Fin n × Fin n → Fin n × Fin n := fun pq =>
              if g₂ pq.1 < g₂ pq.2 then (g₂ pq.1, g₂ pq.2) else (g₂ pq.2, g₂ pq.1)
            have hΔ1 : Δ g₁ = ∏ pq ∈ P, ((g₁ (hmap pq).2 : ℚ) - (g₁ (hmap pq).1 : ℚ)) := by
              symm
              refine Finset.prod_bij (fun pq _ => hmap pq) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro pq hpq
                have hne : g₂ pq.1 ≠ g₂ pq.2 := fun h => ne_of_lt (Finset.mem_filter.mp hpq).2 (g₂.injective h)
                simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, hmap]
                split_ifs with h
                · exact h
                · exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne)
              · intro p₁ hp₁ p₂ hp₂ heq
                have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
                have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
                simp only [hmap] at heq
                split_ifs at heq with c1 c2 c2
                · rcases Prod.mk.inj heq with ⟨ha, hb⟩; exact Prod.ext (g₂.injective ha) (g₂.injective hb)
                · rcases Prod.mk.inj heq with ⟨ha, hb⟩
                  have ha' := g₂.injective ha; have hb' := g₂.injective hb
                  exact absurd (lt_trans (ha' ▸ h1) (hb' ▸ h2)) (lt_irrefl _)
                · rcases Prod.mk.inj heq with ⟨ha, hb⟩
                  have ha' := g₂.injective ha; have hb' := g₂.injective hb
                  exact absurd (lt_trans (ha' ▸ h2) (hb' ▸ h1)) (lt_irrefl _)
                · rcases Prod.mk.inj heq with ⟨ha, hb⟩; exact Prod.ext (g₂.injective hb) (g₂.injective ha)
              · intro q hq
                have hq' : q.1 < q.2 := (Finset.mem_filter.mp hq).2
                have hne : g₂⁻¹ q.1 ≠ g₂⁻¹ q.2 := fun h => ne_of_lt hq' (g₂⁻¹.injective h)
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · exact ⟨(g₂⁻¹ q.1, g₂⁻¹ q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, by simp [hmap, hq']⟩
                · exact ⟨(g₂⁻¹ q.2, g₂⁻¹ q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, by simp [hmap, not_lt_of_gt hq']⟩
            rw [hΔ1]
            have hsign_prod : ((-1 : ℚ) ^ (P.filter fun pq => g₂ pq.2 < g₂ pq.1).card) =
                ∏ pq ∈ P, if g₂ pq.2 < g₂ pq.1 then (-1 : ℚ) else 1 := by
              rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
            rw [hsign_prod, ← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl; intro pq hpq
            have hne : g₂ pq.1 ≠ g₂ pq.2 := fun h => ne_of_lt (Finset.mem_filter.mp hpq).2 (g₂.injective h)
            simp only [hmap, Equiv.Perm.coe_mul, Function.comp_apply]
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · simp [hlt, not_lt_of_gt hlt]
            · simp [hgt, not_lt_of_gt hgt]
          rw [hcomp_Δ (Equiv.swap a b) f, hswap_id, mul_neg, ← hΔ_inv f]
        have hΔ_sign : Δ σ = ((σ.sign : ℤ) : ℚ) * Δ id := by
          induction σ using Equiv.Perm.swap_induction_on with
          | one => simp [Δ]
          | swap_mul f a b hab ih =>
            rw [hΔ_swap a b hab f, ih, map_mul, Equiv.Perm.sign_swap hab]
            simp
        have hΔ_ne : Δ id ≠ 0 := Finset.prod_ne_zero_iff.mpr fun pq hpq => by
          have : (pq.1.1 : ℚ) < (pq.2.1 : ℚ) := Nat.cast_lt.mpr (Finset.mem_filter.mp hpq).2
          exact sub_ne_zero.mpr (ne_of_gt this)
        have hQ : ((σ.sign : ℤ) : ℚ) = (-1 : ℚ) ^ (P.filter fun pq => σ pq.2 < σ pq.1).card :=
          mul_right_cancel₀ hΔ_ne (hΔ_sign.symm.trans (hΔ_inv σ))
        have hcard_eq : (P.filter fun pq => σ pq.2 < σ pq.1).card =
            (Finset.univ.filter fun pq : Fin n × Fin n => pq.1 < pq.2 ∧ σ pq.2 < σ pq.1).card := by
          congr 1; ext pq; simp [P, and_comm]
        rw [← hcard_eq]
        have hC : (((σ.sign : ℤ) : ℚ) : ℂ) = (((-1 : ℚ) ^ (P.filter fun pq => σ pq.2 < σ pq.1).card : ℚ) : ℂ) :=
          congrArg (Rat.cast : ℚ → ℂ) hQ
        simpa using hC
      rw [hsign_inv τ]
      unfold gradedSign
      congr 1
      refine Finset.card_bij (fun pq _ => (τ pq.1, τ pq.2)) ?_ ?_ ?_
      · intro pq hpq
        rcases (Finset.mem_filter.mp hpq).2 with ⟨h12, hτ21⟩
        have h1 : pq.1.1 < p := by
          by_contra hge
          have h2 : ¬ pq.2.1 < p := by omega
          simp only [τ, Equiv.ofBijective_apply, τ_fun, hge, h2, ↓reduceDIte] at hτ21
          have hlt' : (⟨pq.1.1 - p, by omega⟩ : Fin q) < ⟨pq.2.1 - p, by omega⟩ := by
            change pq.1.1 - p < pq.2.1 - p; have : pq.1.1 < pq.2.1 := h12; omega
          exact not_lt_of_gt hτ21 (eAc.strictMono hlt')
        have h2 : ¬ pq.2.1 < p := by
          intro h2
          simp only [τ, Equiv.ofBijective_apply, τ_fun, h1, h2, ↓reduceDIte] at hτ21
          exact not_lt_of_gt hτ21 (eA.strictMono (show (⟨pq.1.1, h1⟩ : Fin p) < ⟨pq.2.1, h2⟩ from h12))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, τ, Equiv.ofBijective_apply, τ_fun, h1, h2, ↓reduceDIte] at hτ21 ⊢
        exact ⟨(eA ⟨pq.1.1, h1⟩).2, Finset.mem_compl.mp (eAc ⟨pq.2.1 - p, by omega⟩).2, hτ21⟩
      · intro p₁ _ p₂ _ h; rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (τ.injective h1) (τ.injective h2)
      · intro ab hab
        rcases (Finset.mem_filter.mp hab).2 with ⟨ha, hb, hba⟩
        let i := eA.symm ⟨ab.1, ha⟩
        let j := eAc.symm ⟨ab.2, Finset.mem_compl.mpr hb⟩
        refine ⟨(⟨i.1, by omega⟩, ⟨p + j.1, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, τ, Equiv.ofBijective_apply, τ_fun,
            i.2, show ¬ p + j.1 < p by omega, ↓reduceDIte, Fin.lt_def]
          refine ⟨by omega, ?_⟩
          have he1 : (eA ⟨i.1, i.2⟩).1 = ab.1 := congrArg Subtype.val (eA.apply_symm_apply ⟨ab.1, ha⟩)
          have he2 : (eAc ⟨p + j.1 - p, by omega⟩).1 = ab.2 := by
            have : (⟨p + j.1 - p, by omega⟩ : Fin q) = j := by ext; simp
            rw [this]; exact congrArg Subtype.val (eAc.apply_symm_apply ⟨ab.2, Finset.mem_compl.mpr hb⟩)
          rw [he1, he2]; exact hba
        · apply Prod.ext
          · simp only [τ, Equiv.ofBijective_apply, τ_fun, i.2, ↓reduceDIte]
            exact congrArg Subtype.val (eA.apply_symm_apply ⟨ab.1, ha⟩)
          · simp only [τ, Equiv.ofBijective_apply, τ_fun, show ¬ p + j.1 < p by omega, ↓reduceDIte]
            have : (⟨p + j.1 - p, by omega⟩ : Fin q) = j := by ext; simp
            rw [this]; exact congrArg Subtype.val (eAc.apply_symm_apply ⟨ab.2, Finset.mem_compl.mpr hb⟩)
    -- Sublists `finSublist b A` and `finSublist b Aᶜ` are literally `eA` and `eAc`!
    have hpw_filter : ∀ (S : Finset (Fin I.card)) (l : List (Fin I.card)),
        l.Pairwise (· < ·) → (l.filterMap fun i => if i ∈ S then some i else none).Pairwise (· < ·) := by
      intro S l
      induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hpw; rcases List.pairwise_cons.mp hpw with ⟨hx, hxs⟩
        by_cases hxS : x ∈ S
        · simp only [List.filterMap_cons, hxS, ↓reduceIte, List.pairwise_cons]
          refine ⟨fun y hy => ?_, ih hxs⟩
          rcases List.mem_filterMap.mp hy with ⟨z, hz, hzeq⟩
          split_ifs at hzeq with hzS
          · simp only [Option.some.injEq] at hzeq; subst hzeq; exact hx z hz
        · simp only [List.filterMap_cons, hxS, ↓reduceIte]; exact ih hxs
    have hsub_A : ∀ b : Fin I.card → MajoranaIdx T k₀,
        finSublist b A = (List.finRange p).map fun j => b (eA j).1 := fun b => by
      have h1 : finSublist id A = (List.finRange p).map fun j => (eA j).1 := by
        have hnd1 : (finSublist id A).Nodup := by
          unfold finSublist
          refine List.Nodup.filterMap ?_ (List.nodup_finRange _)
          intro a b c ha hb; split_ifs at ha hb <;> simp at ha hb; subst ha; exact hb.symm
        have hnd2 : ((List.finRange p).map fun j => (eA j).1).Nodup :=
          (List.nodup_finRange p).map (fun a b h => eA.injective (Subtype.ext h))
        have hpw1 : (finSublist id A).Pairwise (· < ·) := by
          unfold finSublist
          have hpw_fr : (List.finRange I.card).Pairwise (· < ·) := by
            rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp [hij]
          exact hpw_filter A (List.finRange I.card) hpw_fr
        have hpw2 : ((List.finRange p).map fun j => (eA j).1).Pairwise (· < ·) := by
          rw [List.pairwise_map]; exact (List.pairwise_iff_getElem.mpr fun i j _ _ hij => by simp [hij]).imp
            fun {a b} hab => eA.strictMono hab
        have hperm : (finSublist id A).Perm ((List.finRange p).map fun j => (eA j).1) := by
          rw [List.perm_ext_iff_of_nodup hnd1 hnd2]; intro x
          simp only [finSublist, id_eq, List.mem_filterMap, List.mem_finRange, true_and, List.mem_map]
          constructor
          · rintro ⟨y, hy⟩; split_ifs at hy with hyA
            · simp at hy; subst hy; exact ⟨eA.symm ⟨y, hyA⟩, congrArg Subtype.val (eA.apply_symm_apply _)⟩
          · rintro ⟨j, rfl⟩; exact ⟨(eA j).1, by simp [(eA j).2]⟩
        exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd h1 (not_lt_of_gt h2)) hpw1 hpw2
      have hmap : finSublist b A = (finSublist id A).map b := by
        unfold finSublist; rw [List.map_filterMap]
        congr 1; funext i; split_ifs <;> rfl
      rw [hmap, h1, List.map_map]; rfl
    have hsub_Ac : ∀ b : Fin I.card → MajoranaIdx T k₀,
        finSublist b Aᶜ = (List.finRange q).map fun j => b (eAc j).1 := fun b => by
      have h1 : finSublist id Aᶜ = (List.finRange q).map fun j => (eAc j).1 := by
        have hnd1 : (finSublist id Aᶜ).Nodup := by
          unfold finSublist
          refine List.Nodup.filterMap ?_ (List.nodup_finRange _)
          intro a b c ha hb; split_ifs at ha hb <;> simp at ha hb; subst ha; exact hb.symm
        have hnd2 : ((List.finRange q).map fun j => (eAc j).1).Nodup :=
          (List.nodup_finRange q).map (fun a b h => eAc.injective (Subtype.ext h))
        have hpw1 : (finSublist id Aᶜ).Pairwise (· < ·) := by
          unfold finSublist
          have hpw_fr : (List.finRange I.card).Pairwise (· < ·) := by
            rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp [hij]
          exact hpw_filter Aᶜ (List.finRange I.card) hpw_fr
        have hpw2 : ((List.finRange q).map fun j => (eAc j).1).Pairwise (· < ·) := by
          rw [List.pairwise_map]; exact (List.pairwise_iff_getElem.mpr fun i j _ _ hij => by simp [hij]).imp
            fun {a b} hab => eAc.strictMono hab
        have hperm : (finSublist id Aᶜ).Perm ((List.finRange q).map fun j => (eAc j).1) := by
          rw [List.perm_ext_iff_of_nodup hnd1 hnd2]; intro x
          simp only [finSublist, id_eq, List.mem_filterMap, List.mem_finRange, true_and, List.mem_map]
          constructor
          · rintro ⟨y, hy⟩; split_ifs at hy with hyA
            · simp at hy; subst hy; exact ⟨eAc.symm ⟨y, hyA⟩, congrArg Subtype.val (eAc.apply_symm_apply _)⟩
          · rintro ⟨j, rfl⟩; exact ⟨(eAc j).1, by simp [(eAc j).2]⟩
        exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd h1 (not_lt_of_gt h2)) hpw1 hpw2
      have hmap : finSublist b Aᶜ = (finSublist id Aᶜ).map b := by
        unfold finSublist; rw [List.map_filterMap]
        congr 1; funext i; split_ifs <;> rfl
      rw [hmap, h1, List.map_map]; rfl
    -- Reindex `π ↦ π * τ` and `b ↦ b ∘ τ⁻¹` (so `b (τ i)` splits into `(b_phys : Fin p → _, b_aux : Fin q → _)`!)
    have hreidx :
        (∑ π : Equiv.Perm (Fin I.card), ∑ b : Fin I.card → MajoranaIdx T k₀,
          (gradedSign A * ((π.sign : ℤ) : ℂ) *
            (∏ r : Fin I.card, E ((majoranaOrderedList I)[(π r).1]'(by rw [mol_length]; exact (π r).2)) (b r)) *
            F_aux (fun j => (finSublist b Aᶜ)[j.1]'(by
              rw [finSublist_length, Finset.card_compl, Fintype.card_fin, hAcard]; exact j.2))) •
          (finSublist b A).foldr
            (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1) =
        ∑ π : Equiv.Perm (Fin I.card), ∑ b_phys : Fin p → MajoranaIdx T k₀, ∑ b_aux : Fin q → MajoranaIdx T k₀,
          (((π.sign : ℤ) : ℂ) *
            (∏ j : Fin p, E ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_phys j)) *
            (∏ j : Fin q, E ((majoranaOrderedList I)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_aux j)) *
            F_aux b_aux) •
          ((List.finRange p).foldr (fun j acc => (∑ u : MajoranaIdx K k₀, B (b_phys j) u • majorana u) * acc) 1) := by
      refine Finset.sum_bij (fun π _ => π * τ) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => mul_right_cancel h) (fun π _ => ⟨π * τ⁻¹, Finset.mem_univ _, by simp⟩)
        fun π _ => ?_
      rw [← Fintype.sum_prod_type']
      let splitB : (Fin I.card → MajoranaIdx T k₀) → (Fin p → MajoranaIdx T k₀) × (Fin q → MajoranaIdx T k₀) :=
        fun b => (fun j => b (eA j).1, fun j => b (eAc j).1)
      refine Finset.sum_bij (fun b _ => splitB b) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro b₁ _ b₂ _ heq
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        funext r
        by_cases hr : r ∈ A
        · have := congrFun h1 (eA.symm ⟨r, hr⟩)
          simpa [splitB] using this
        · have := congrFun h2 (eAc.symm ⟨r, Finset.mem_compl.mpr hr⟩)
          simpa [splitB] using this
      · intro ⟨bp, ba⟩ _
        refine ⟨fun r => if h : (τ⁻¹ r).1 < p then bp ⟨(τ⁻¹ r).1, h⟩ else ba ⟨(τ⁻¹ r).1 - p, by omega⟩, Finset.mem_univ _, ?_⟩
        apply Prod.ext <;> funext j
        · have h1 : τ⁻¹ (eA j).1 = ⟨j.1, by omega⟩ := by
            apply τ.injective; simp [Equiv.Perm.inv_def, τ, τ_fun, j.2]
          simp [splitB, h1, j.2]
        · have h2 : τ⁻¹ (eAc j).1 = ⟨p + j.1, by omega⟩ := by
            apply τ.injective; simp [Equiv.Perm.inv_def, τ, τ_fun, show ¬ p + j.1 < p by omega]
          simp [splitB, h2]
      · intro b _
        have hF : (fun j : Fin q => (finSublist b Aᶜ)[j.1]'(by
            rw [finSublist_length, Finset.card_compl, Fintype.card_fin, hAcard]; exact j.2)) =
            fun j => b (eAc j).1 := by
          funext j; simp [hsub_Ac b]
        rw [hsub_A b, hF, List.foldr_map, ← hτ_sign, map_mul, Units.val_mul, Int.cast_mul, mul_comm ((τ.sign : ℤ) : ℂ)]
        have hprod_split :
            (∏ r : Fin I.card, E ((majoranaOrderedList I)[(π r).1]'(by rw [mol_length]; exact (π r).2)) (b r)) =
            (∏ j : Fin p, E ((majoranaOrderedList I)[((π * τ) ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact ((π * τ) _).2)) (b (eA j).1)) *
            (∏ j : Fin q, E ((majoranaOrderedList I)[((π * τ) ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact ((π * τ) _).2)) (b (eAc j).1)) := by
          rw [← Equiv.prod_comp τ]
          have hfin_split : ∀ (f : Fin I.card → ℂ),
              (∏ i : Fin I.card, f i) = (∏ j : Fin p, f ⟨j.1, by omega⟩) * (∏ j : Fin q, f ⟨p + j.1, by omega⟩) := by
            intro f
            have hpart : (Finset.univ : Finset (Fin I.card)) =
                (Finset.univ.image fun j : Fin p => (⟨j.1, by omega⟩ : Fin I.card)) ∪
                (Finset.univ.image fun j : Fin q => (⟨p + j.1, by omega⟩ : Fin I.card)) := by
              ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_iff, true_and]
              by_cases hi : i.1 < p
              · exact Or.inl ⟨⟨i.1, hi⟩, rfl⟩
              · exact Or.inr ⟨⟨i.1 - p, by have := i.2; dsimp only [q]; omega⟩, Fin.ext (by simp; omega)⟩
            have hdisj : Disjoint
                (Finset.univ.image fun j : Fin p => (⟨j.1, by omega⟩ : Fin I.card))
                (Finset.univ.image fun j : Fin q => (⟨p + j.1, by omega⟩ : Fin I.card)) := by
              rw [Finset.disjoint_left]; intro i h1 h2
              rcases Finset.mem_image.mp h1 with ⟨j1, _, rfl⟩
              rcases Finset.mem_image.mp h2 with ⟨j2, _, heq⟩
              have := congrArg Fin.val heq; simp at this; omega
            conv_lhs => rw [hpart]
            rw [Finset.prod_union hdisj,
              Finset.prod_image (f := f) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h)),
              Finset.prod_image (f := f) (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))]
          rw [hfin_split]
          congr 1
          · apply Finset.prod_congr rfl; intro j _
            simp [τ, τ_fun, j.2]
          · apply Finset.prod_congr rfl; intro j _
            simp [τ, τ_fun, show ¬ p + j.1 < p by omega]
        rw [hprod_split]; congr 1; ring
    rw [hreidx]
    -- Expand `(List.finRange p).foldr (∑ u, B (b_phys j) u • majorana u)` into `∑ u : Fin p → K_mode` and contract `b_phys`!
    have hexp_B : ∀ (bp : Fin p → MajoranaIdx T k₀),
        ((List.finRange p).foldr (fun j acc => (∑ u : MajoranaIdx K k₀, B (bp j) u • majorana u) * acc) 1) =
        ∑ u : Fin p → MajoranaIdx K k₀, (∏ j : Fin p, B (bp j) (u j)) •
          ((List.finRange p).foldr (fun j acc => majorana (u j) * acc) 1) := by
      have hgen : ∀ (k : ℕ) (bp : Fin k → MajoranaIdx T k₀),
          ((List.finRange k).foldr (fun j acc => (∑ u : MajoranaIdx K k₀, B (bp j) u • majorana u) * acc) 1) =
          ∑ u : Fin k → MajoranaIdx K k₀, (∏ j : Fin k, B (bp j) (u j)) •
            ((List.finRange k).foldr (fun j acc => majorana (u j) * acc) 1) := by
        intro k; induction k with
        | zero => intro bp; simp
        | succ k ihk =>
          intro bp
          rw [List.finRange_succ, List.foldr_cons, List.foldr_map, ihk (fun j => bp j.succ)]
          simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
          let eFin : (MajoranaIdx K k₀ × (Fin k → MajoranaIdx K k₀)) ≃ (Fin (k + 1) → MajoranaIdx K k₀) :=
            { toFun := fun p => Fin.cons p.1 p.2
              invFun := fun u => (u 0, fun j => u j.succ)
              left_inv := fun ⟨_, _⟩ => by ext <;> simp
              right_inv := fun u => by funext i; refine Fin.cases (by simp) (fun j => by simp) i }
          rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Equiv.sum_comp eFin.symm]
          apply Finset.sum_congr rfl; intro u _
          have h0 : (eFin.symm u).1 = u 0 := rfl
          have ht : (eFin.symm u).2 = fun j => u j.succ := rfl
          rw [h0, ht, List.foldr_cons, List.foldr_map, Fin.prod_univ_succ]
          congr 1; ring
      exact hgen p
    simp_rw [hexp_B, Finset.smul_sum, smul_smul]
    -- Rearrange sums: `∑ b_aux, ∑ u, (∑ π, ∑ b_phys, ...) • γ_u`, then contract `∑ b_phys` to `∏ (E * B)`!
    conv_lhs => enter [2, π]; rw [Finset.sum_comm]; enter [2, b_aux]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; conv_lhs => enter [2, b_aux]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b_aux _
    apply Finset.sum_congr rfl; intro u _
    simp_rw [← Finset.sum_smul]; congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro π _
    -- Wait: sum over `b_phys` is scalar in `ℂ`, use `Finset.sum_mul` / `Finset.mul_sum`!
    have hcontract :
        (∑ bp : Fin p → MajoranaIdx T k₀,
          ((π.sign : ℤ) : ℂ) *
            (∏ j : Fin p, E ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (bp j)) *
            (∏ j : Fin q, E ((majoranaOrderedList I)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_aux j)) *
            F_aux b_aux * (∏ j : Fin p, B (bp j) (u j))) =
        ((π.sign : ℤ) : ℂ) *
          (∏ j : Fin p, (E * B) ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (u j)) *
          (∏ j : Fin q, E ((majoranaOrderedList I)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_aux j)) *
          F_aux b_aux := by
      have hre : ∀ bp : Fin p → MajoranaIdx T k₀,
          ((π.sign : ℤ) : ℂ) *
            (∏ j : Fin p, E ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (bp j)) *
            (∏ j : Fin q, E ((majoranaOrderedList I)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_aux j)) *
            F_aux b_aux * (∏ j : Fin p, B (bp j) (u j)) =
          (((π.sign : ℤ) : ℂ) *
            (∏ j : Fin q, E ((majoranaOrderedList I)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_aux j)) *
            F_aux b_aux) *
            (∏ j : Fin p, E ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (bp j) * B (bp j) (u j)) := fun bp => by
        rw [Finset.prod_mul_distrib]; ring
      have hps : (∑ bp : Fin p → MajoranaIdx T k₀,
          ∏ j : Fin p, E ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (bp j) * B (bp j) (u j)) =
          ∏ j : Fin p, ∑ c : MajoranaIdx T k₀,
            E ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) c * B c (u j) :=
        (Fintype.prod_sum (fun (j : Fin p) (c : MajoranaIdx T k₀) =>
          E ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) c * B c (u j))).symm
      rw [Finset.sum_congr rfl fun bp _ => hre bp, ← Finset.mul_sum, hps]
      have hEB : ∀ j : Fin p,
          (∑ c : MajoranaIdx T k₀, E ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) c * B c (u j)) =
          (E * B) ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (u j) := fun j => rfl
      have hprod_EB :
          (∏ j : Fin p, ∑ c : MajoranaIdx T k₀, E ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) c * B c (u j)) =
          ∏ j : Fin p, (E * B) ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (u j) :=
        Finset.prod_congr rfl fun j _ => hEB j
      rw [hprod_EB]; ring
    exact hcontract
  -- Step 2: Sum over `A ∈ powersetCard p` (gives `Nat.choose I.card p` identical copies!)
  rw [Finset.sum_congr rfl hEachA, Finset.sum_const, Finset.card_attach, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hchoose_fac : ((I.card.factorial : ℂ))⁻¹ * (I.card.choose p : ℂ) =
      ((p.factorial : ℂ))⁻¹ * ((q.factorial : ℂ))⁻¹ := by
    have h := Nat.choose_mul_factorial_mul_factorial hp
    have hC : (I.card.choose p : ℂ) * (p.factorial : ℂ) * (q.factorial : ℂ) = (I.card.factorial : ℂ) := by
      exact_mod_cast h
    have hp0 : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hq0 : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    have hI0 : (I.card.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero I.card)
    field_simp [hp0, hq0, hI0]; linear_combination hC
  rw [hchoose_fac, Finset.smul_sum]
  -- Step 3: For each `b_aux`, kill non-injective `u` and group injective `u` by `J = Finset.univ.image u`!
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b_aux _
  rw [Finset.smul_sum]
  -- Kill non-injective `u`
  have hnoninj_zero : ∀ u : Fin p → MajoranaIdx K k₀, ¬ Function.Injective u →
      (∑ π : Equiv.Perm (Fin I.card), ((π.sign : ℤ) : ℂ) *
        (∏ j : Fin p, (E * B) ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (u j)) *
        (∏ j : Fin q, E ((majoranaOrderedList I)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_aux j))) = 0 := by
    intro u hni
    simp only [Function.Injective, not_forall] at hni
    rcases hni with ⟨j₁, j₂, heq, hne⟩
    let sw : Equiv.Perm (Fin I.card) := Equiv.swap ⟨j₁.1, by omega⟩ ⟨j₂.1, by omega⟩
    have hsw_ne : (⟨j₁.1, by omega⟩ : Fin I.card) ≠ ⟨j₂.1, by omega⟩ := fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
    have hneg : (∑ π : Equiv.Perm (Fin I.card), ((π.sign : ℤ) : ℂ) *
        (∏ j : Fin p, (E * B) ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (u j)) *
        (∏ j : Fin q, E ((majoranaOrderedList I)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_aux j))) =
        -(∑ π : Equiv.Perm (Fin I.card), ((π.sign : ℤ) : ℂ) *
        (∏ j : Fin p, (E * B) ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (u j)) *
        (∏ j : Fin q, E ((majoranaOrderedList I)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_aux j))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun π _ => π * sw) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => mul_right_cancel h) (fun π _ => ⟨π * sw⁻¹, Finset.mem_univ _, by simp⟩)
        fun π _ => ?_
      rw [map_mul, Equiv.Perm.sign_swap hsw_ne, Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul,
        Int.cast_neg, Int.cast_one]
      have hprod1 :
          (∏ j : Fin p, (E * B) ((majoranaOrderedList I)[((π * sw) ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact ((π * sw) _).2)) (u j)) =
          (∏ j : Fin p, (E * B) ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (u j)) := by
        refine Finset.prod_bij (fun j _ => Equiv.swap j₁ j₂ j) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => (Equiv.swap j₁ j₂).injective h)
          (fun j _ => ⟨Equiv.swap j₁ j₂ j, Finset.mem_univ _, by simp⟩)
          fun j _ => ?_
        have hsw_eq : (sw ⟨j.1, by omega⟩) = ⟨(Equiv.swap j₁ j₂ j).1, by omega⟩ := by
          apply Fin.ext; simp only [sw]
          by_cases h1 : j = j₁
          · subst h1; simp
          · by_cases h2 : j = j₂
            · subst h2; simp
            · have h1' : (⟨j.1, by omega⟩ : Fin I.card) ≠ ⟨j₁.1, by omega⟩ := fun h => h1 (Fin.ext (by simpa using congrArg Fin.val h))
              have h2' : (⟨j.1, by omega⟩ : Fin I.card) ≠ ⟨j₂.1, by omega⟩ := fun h => h2 (Fin.ext (by simpa using congrArg Fin.val h))
              rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hu_eq : u (Equiv.swap j₁ j₂ j) = u j := by
          by_cases h1 : j = j₁
          · subst h1; simp [heq]
          · by_cases h2 : j = j₂
            · subst h2; simp [heq]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, hsw_eq, hu_eq]
      have hprod2 : ∀ j : Fin q, (π * sw) ⟨p + j.1, by omega⟩ = π ⟨p + j.1, by omega⟩ := fun j => by
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, sw]
        rw [Equiv.swap_apply_of_ne_of_ne
          (fun h => by have := j₁.2; have := congrArg Fin.val h; simp at this; omega)
          (fun h => by have := j₂.2; have := congrArg Fin.val h; simp at this; omega)]
      rw [hprod1]; simp_rw [hprod2]; ring
    have h2 : (2 : ℂ) * (∑ π : Equiv.Perm (Fin I.card), ((π.sign : ℤ) : ℂ) *
        (∏ j : Fin p, (E * B) ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (u j)) *
        (∏ j : Fin q, E ((majoranaOrderedList I)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_aux j))) = 0 := by
      linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Restrict sum over `u` to injective `u`, then fiber over `J = Finset.univ.image u ∈ powersetCard p`!
  let InjU := (Finset.univ : Finset (Fin p → MajoranaIdx K k₀)).filter Function.Injective
  have hrestrict :
      (∑ u : Fin p → MajoranaIdx K k₀,
        (((p.factorial : ℂ))⁻¹ * ((q.factorial : ℂ))⁻¹) •
          (((∑ π : Equiv.Perm (Fin I.card), ((π.sign : ℤ) : ℂ) *
            (∏ j : Fin p, (E * B) ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (u j)) *
            (∏ j : Fin q, E ((majoranaOrderedList I)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_aux j))) *
            F_aux b_aux) •
          ((List.finRange p).foldr (fun j acc => majorana (u j) * acc) 1))) =
      ∑ u ∈ InjU,
        (((p.factorial : ℂ))⁻¹ * ((q.factorial : ℂ))⁻¹) •
          (((∑ π : Equiv.Perm (Fin I.card), ((π.sign : ℤ) : ℂ) *
            (∏ j : Fin p, (E * B) ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (u j)) *
            (∏ j : Fin q, E ((majoranaOrderedList I)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_aux j))) *
            F_aux b_aux) •
          ((List.finRange p).foldr (fun j acc => majorana (u j) * acc) 1)) := by
    symm; apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ hnot
    have hni : ¬ Function.Injective u := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [hnoninj_zero u hni, zero_mul, zero_smul, smul_zero]
  rw [hrestrict]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : Fin p → MajoranaIdx K k₀ => Finset.univ.image u)
    (t := (Finset.univ : Finset (MajoranaIdx K k₀)).powersetCard p)
    (fun u hu => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hu).2, Finset.card_fin]⟩)]
  rw [← Finset.sum_attach ((Finset.univ : Finset (MajoranaIdx K k₀)).powersetCard p)]
  apply Finset.sum_congr rfl; intro J _
  have hJcard : J.1.card = p := (Finset.mem_powersetCard.mp J.2).2
  -- Biject `{u ∈ InjU | image u = J}` with `σ : Equiv.Perm (Fin p)` via `u j = (majoranaOrderedList J)[σ j]`!
  let fromPerm : Equiv.Perm (Fin p) → (Fin p → MajoranaIdx K k₀) := fun σ j =>
    (majoranaOrderedList J.1)[(σ j).1]'(by rw [mol_length, hJcard]; exact (σ j).2)
  have hfiber_eq :
      (∑ u ∈ InjU.filter (fun u => Finset.univ.image u = J.1),
        (((p.factorial : ℂ))⁻¹ * ((q.factorial : ℂ))⁻¹) •
          (((∑ π : Equiv.Perm (Fin I.card), ((π.sign : ℤ) : ℂ) *
            (∏ j : Fin p, (E * B) ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (u j)) *
            (∏ j : Fin q, E ((majoranaOrderedList I)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_aux j))) *
            F_aux b_aux) •
          ((List.finRange p).foldr (fun j acc => majorana (u j) * acc) 1))) =
      ∑ σ : Equiv.Perm (Fin p),
        (((p.factorial : ℂ))⁻¹ * ((q.factorial : ℂ))⁻¹) •
          (((∑ π : Equiv.Perm (Fin I.card), ((π.sign : ℤ) : ℂ) *
            (∏ j : Fin p, (E * B) ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                                  ((majoranaOrderedList J.1)[j.1]'(by rw [mol_length, hJcard]; exact j.2))) *
            (∏ j : Fin q, E ((majoranaOrderedList I)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_aux j))) *
            F_aux b_aux) •
          majoranaMonomial J.1) := by
    symm
    refine Finset.sum_bij (fun σ _ => fromPerm σ) ?_ ?_ ?_ ?_
    · intro σ _
      have hinj : Function.Injective (fromPerm σ) := fun a b h =>
        σ.injective (Fin.ext ((List.Nodup.getElem_inj_iff (mol_nodup J.1)).mp h))
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩, ?_⟩
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, fromPerm]
      constructor
      · rintro ⟨j, rfl⟩; exact mol_mem.mp (List.getElem_mem _)
      · intro hz; rcases List.getElem_of_mem (mol_mem.mpr hz) with ⟨k, hk, rfl⟩
        exact ⟨σ⁻¹ ⟨k, by rw [mol_length, hJcard] at hk; exact hk⟩, by simp [Equiv.Perm.inv_def]⟩
    · intro σ₁ _ σ₂ _ heq
      ext j; exact congrArg Fin.val (Fin.ext ((List.Nodup.getElem_inj_iff (mol_nodup J.1)).mp (congrFun heq j)))
    · intro u hu
      have hinj : Function.Injective u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have himg : Finset.univ.image u = J.1 := (Finset.mem_filter.mp hu).2
      have hex : ∀ j : Fin p, ∃ k : Fin p, (majoranaOrderedList J.1)[k.1]'(by rw [mol_length, hJcard]; exact k.2) = u j := fun j => by
        have hmem : u j ∈ J.1 := himg ▸ Finset.mem_image_of_mem u (Finset.mem_univ j)
        rcases List.getElem_of_mem (mol_mem.mpr hmem) with ⟨k, hk, hku⟩
        exact ⟨⟨k, by rw [mol_length, hJcard] at hk; exact hk⟩, hku⟩
      let σf : Fin p → Fin p := fun j => Classical.choose (hex j)
      have hσf_eq : ∀ j, (majoranaOrderedList J.1)[(σf j).1]'(by rw [mol_length, hJcard]; exact (σf j).2) = u j :=
        fun j => Classical.choose_spec (hex j)
      have hσf_inj : Function.Injective σf := fun a b h => hinj (by rw [← hσf_eq a, ← hσf_eq b, h])
      refine ⟨Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσf_inj), Finset.mem_univ _, ?_⟩
      funext j; exact hσf_eq j
    · intro σ _
      -- `γ_{fromPerm σ} = σ.sign • majoranaMonomial J`, and reindexing `π ↦ π * (σ ⊕ 1_q)` absorbs `σ.sign`!
      have hgam : ((List.finRange p).foldr (fun j acc => majorana (fromPerm σ j) * acc) 1) =
          ((σ.sign : ℤ) : ℂ) • majoranaMonomial J.1 := by
        let e : Fin (majoranaOrderedList J.1).length ≃ Fin p := finCongr (by rw [mol_length, hJcard])
        let σ' : Equiv.Perm (Fin (majoranaOrderedList J.1).length) := Equiv.permCongr e.symm σ
        have hsign : σ'.sign = σ.sign := Equiv.Perm.sign_permCongr e.symm σ
        have hlist : ((List.finRange p).map (fromPerm σ)) =
            ((List.finRange (majoranaOrderedList J.1).length).map fun j => (majoranaOrderedList J.1)[(σ' j).1]'(σ' j).2) := by
          apply List.ext_getElem (by simp [mol_length, hJcard])
          intro k hk1 hk2
          simp only [List.getElem_map, List.getElem_finRange, fromPerm, σ', e, Equiv.permCongr_apply,
            finCongr_apply, finCongr_symm, Fin.cast_mk]
          rfl
        have hfold_fp : ((List.finRange p).foldr (fun j acc => majorana (fromPerm σ j) * acc) 1) =
            ((List.finRange p).map (fromPerm σ)).foldr (fun x acc => majorana x * acc) 1 := by rw [List.foldr_map]
        rw [hfold_fp, hlist, List.foldr_map,
          majorana_foldr_perm (majoranaOrderedList J.1) (mol_nodup J.1) σ', hsign]; rfl
      rw [hgam, smul_smul, smul_smul, smul_smul]
      congr 1
      let mkLift : Equiv.Perm (Fin p) → Equiv.Perm (Fin I.card) := fun τ =>
        { toFun := fun i => if h : i.1 < p then ⟨(τ ⟨i.1, h⟩).1, by omega⟩ else i
          invFun := fun i => if h : i.1 < p then ⟨(τ⁻¹ ⟨i.1, h⟩).1, by omega⟩ else i
          left_inv := fun i => by ext; by_cases h : i.1 < p <;> simp [h, Equiv.Perm.inv_def]
          right_inv := fun i => by ext; by_cases h : i.1 < p <;> simp [h, Equiv.Perm.inv_def] }
      let liftσ : Equiv.Perm (Fin I.card) := mkLift σ
      have hliftσ_sign : liftσ.sign = σ.sign := by
        have hgen_lift : ∀ τ : Equiv.Perm (Fin p), (mkLift τ).sign = τ.sign := by
          intro τ
          induction τ using Equiv.Perm.swap_induction_on with
          | one =>
            have h1 : mkLift 1 = 1 := by ext i; simp [mkLift]
            rw [h1, map_one, map_one]
          | swap_mul f a b hab ih =>
            have hmul_eq : mkLift (Equiv.swap a b * f) =
                Equiv.swap (⟨a.1, by omega⟩ : Fin I.card) ⟨b.1, by omega⟩ * mkLift f := by
              ext i; simp only [mkLift, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk]
              by_cases hi : i.1 < p
              · simp only [hi, ↓reduceDIte]
                by_cases hfa : f ⟨i.1, hi⟩ = a
                · have hval : (⟨(f ⟨i.1, hi⟩).1, by omega⟩ : Fin I.card) = ⟨a.1, by omega⟩ :=
                    Fin.ext (by dsimp only; exact congrArg Fin.val hfa)
                  rw [hval, Equiv.swap_apply_left]; rw [hfa, Equiv.swap_apply_left]
                · by_cases hfb : f ⟨i.1, hi⟩ = b
                  · have hval : (⟨(f ⟨i.1, hi⟩).1, by omega⟩ : Fin I.card) = ⟨b.1, by omega⟩ :=
                      Fin.ext (by dsimp only; exact congrArg Fin.val hfb)
                    rw [hval, Equiv.swap_apply_right]; rw [hfb, Equiv.swap_apply_right]
                  · rw [Equiv.swap_apply_of_ne_of_ne hfa hfb,
                      Equiv.swap_apply_of_ne_of_ne
                        (fun h => hfa (Fin.ext (by simpa using congrArg Fin.val h)))
                        (fun h => hfb (Fin.ext (by simpa using congrArg Fin.val h)))]
              · simp only [hi, ↓reduceDIte]
                rw [Equiv.swap_apply_of_ne_of_ne
                  (fun h => by have := a.2; have := congrArg Fin.val h; simp at this; omega)
                  (fun h => by have := b.2; have := congrArg Fin.val h; simp at this; omega)]
            have hab' : (⟨a.1, by omega⟩ : Fin I.card) ≠ ⟨b.1, by omega⟩ := fun h =>
              hab (Fin.ext (by simpa using congrArg Fin.val h))
            rw [hmul_eq, map_mul, map_mul, Equiv.Perm.sign_swap hab', Equiv.Perm.sign_swap hab, ih]
        exact hgen_lift σ
      have hD_reidx :
          (∑ π : Equiv.Perm (Fin I.card), ((π.sign : ℤ) : ℂ) *
            (∏ j : Fin p, (E * B) ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (fromPerm σ j)) *
            (∏ j : Fin q, E ((majoranaOrderedList I)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_aux j))) *
          ((σ.sign : ℤ) : ℂ) =
          ∑ π : Equiv.Perm (Fin I.card), ((π.sign : ℤ) : ℂ) *
            (∏ j : Fin p, (E * B) ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                                  ((majoranaOrderedList J.1)[j.1]'(by rw [mol_length, hJcard]; exact j.2))) *
            (∏ j : Fin q, E ((majoranaOrderedList I)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_aux j)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_bij (fun π _ => π * liftσ⁻¹) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => mul_right_cancel h) (fun π _ => ⟨π * liftσ, Finset.mem_univ _, by simp⟩)
          fun π _ => ?_
        have hinv_s : ((σ.sign⁻¹ : ℤˣ) : ℤ) = (σ.sign : ℤ) := by rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
        rw [map_mul, map_inv, hliftσ_sign, Units.val_mul, hinv_s, Int.cast_mul]
        have hprod1 :
            (∏ j : Fin p, (E * B) ((majoranaOrderedList I)[((π * liftσ⁻¹) ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact ((π * liftσ⁻¹) _).2))
                                  ((majoranaOrderedList J.1)[j.1]'(by rw [mol_length, hJcard]; exact j.2))) =
            ∏ j : Fin p, (E * B) ((majoranaOrderedList I)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (fromPerm σ j) := by
          refine Finset.prod_bij (fun j _ => σ⁻¹ j) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => σ⁻¹.injective h) (fun j _ => ⟨σ j, Finset.mem_univ _, by simp [Equiv.Perm.inv_def]⟩)
            fun j _ => ?_
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def, liftσ, mkLift,
            Equiv.coe_fn_symm_mk, j.2, ↓reduceDIte, fromPerm, Equiv.apply_symm_apply]
        have hprod2 :
            (∏ j : Fin q, E ((majoranaOrderedList I)[((π * liftσ⁻¹) ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact ((π * liftσ⁻¹) _).2)) (b_aux j)) =
            ∏ j : Fin q, E ((majoranaOrderedList I)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_aux j) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          have hidx : (π * liftσ⁻¹) ⟨p + j.1, by omega⟩ = π ⟨p + j.1, by omega⟩ := by
            simp [Equiv.Perm.inv_def, liftσ, mkLift, show ¬ p + j.1 < p by omega]
          rw [hidx]
        rw [hprod1, hprod2]; ring
      rw [← hD_reidx]; ring
  rw [hfiber_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
  congr 1
  have hp0 : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  dsimp only [q]; field_simp [hp0]

private def piFinSuccAbove0 {n : ℕ} (β : Fin (n + 1) → Type*) :
    (∀ i, β i) ≃ β 0 × (∀ j : Fin n, β j.succ) where
  toFun f := (f 0, fun j => f j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := funext fun i => Fin.cases (by simp) (fun j => by simp) i
  right_inv p := Prod.ext (by simp) (funext fun j => by simp)

set_option maxHeartbeats 1600000 in
/-- Exact full-volume identification of each `m`-th order time-ordered Dyson integrand with the
`InsRec` sum over `Fin m → Σ x : T, InsRec T K k₀ r x`. -/
theorem dilationOp_dyson_term_eq_insRec
    {T K : Finset Site} {k₀ r : ℕ} {β J_ham lam : ℝ}
    (hKT : K ⊆ T) (hβ : 0 < β)
    (sys : QuadraticMajoranaHam T k₀ r J_ham lam)
    (m : ℕ) (s : Fin m → ℝ) :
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
    let S_K : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ := CFC.sqrt (1 - G_KK * G_KK)
    let S_TK : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ := fun a u => S_TT a (liftMode hKT u)
    let B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ := S_TK * S_K⁻¹
    let C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ := W_TT - B * W_KK * Bᵀ
    let ρK₀ : ClOp K k₀ := fermPartialTrace hKT (gibbsState β sys.H0)
    let Ω₀ : ClOp T k₀ := matExp (((-(β / 2) : ℝ) : ℂ) • sys.H0)
    let V_ev : ℝ → ClOp T k₀ := fun t => matExp ((t : ℂ) • sys.H0) * sys.V * matExp ((-t : ℂ) • sys.H0)
    fermPartialTrace hKT (Ω₀ * ((List.finRange m).foldr (fun j acc => V_ev (s j) * acc) 1) * Ω₀) =
      (gibbsUnnorm β sys.H0).trace •
        (CFC.sqrt ρK₀ *
          (∑ recs : Fin m → Σ x : T, InsRec T K k₀ r x,
            (interSign recs *
              (∏ j : Fin m, (recs j).2.coeff sys B (recs j).1 (s j)) *
              pfaffianList C (((List.finRange m).flatMap fun j => (recs j).2.auxModes).map fun a => Pi.single a (1 : ℂ))) •
            ((List.finRange m).foldr (fun j acc => (recs j).2.physOp * acc) 1)) *
          CFC.sqrt ρK₀) := by
  intro A0C X_T E_T W_TT G_TT S_TT G_KK W_KK S_K S_TK B C ρK₀ Ω₀ V_ev
  have hA0C_skew : A0Cᵀ = -A0C := by
    ext u v; have h := congrFun (congrFun sys.hSkew u) v
    simp only [A0C, Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply] at h ⊢; exact_mod_cast h
  have hIA0_skew : (Complex.I • A0C)ᵀ = -(Complex.I • A0C) := by
    simp only [Matrix.transpose_smul, hA0C_skew, smul_neg]
  have hH0_quad : sys.H0 = quadOp (Complex.I • A0C) := by
    unfold QuadraticMajoranaHam.H0 quadOp
    simp only [A0C, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
    rw [smul_smul, smul_smul]; congr 1; ring
  have hVev_exp : ∀ t : ℝ,
      V_ev t =
        ∑ x : T, ∑ I : {I : Finset (MajoranaIdx T k₀) // I ⊆ modesOf T k₀ (l1Ball T r x.1) ∧ Even I.card},
          ((((I.1.card.factorial : ℂ))⁻¹ * (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial I.1)ᴴ * sys.V_site x).trace)) •
            ∑ π : Equiv.Perm (Fin I.1.card), ∑ b : Fin I.1.card → MajoranaIdx T k₀,
              (((π.sign : ℤ) : ℂ) *
                ∏ j : Fin I.1.card, InsRec.evMat sys t ((majoranaOrderedList I.1)[(π j).1]'(by rw [mol_length]; exact (π j).2)) (b j)) •
              ((List.finRange I.1.card).map b).foldr (fun a acc => majorana a * acc) 1) := by
    intro t
    unfold V_ev QuadraticMajoranaHam.V
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl; intro x _
    change matExp ((t : ℂ) • sys.H0) * sys.V_site x * matExp ((-t : ℂ) • sys.H0) = _
    conv_lhs =>
      rw [clOp_monomial_expansion (sys.V_site x)]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, smul_smul,
        Finset.powerset_univ]
    let validI := (Finset.univ : Finset (Finset (MajoranaIdx T k₀))).filter
      fun I => I ⊆ modesOf T k₀ (l1Ball T r x.1) ∧ Even I.card
    have hrestrict :
        (∑ I : Finset (MajoranaIdx T k₀),
          (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial I)ᴴ * sys.V_site x).trace) •
            (matExp ((t : ℂ) • sys.H0) * majoranaMonomial I * matExp ((-t : ℂ) • sys.H0))) =
        ∑ I : {I : Finset (MajoranaIdx T k₀) // I ⊆ modesOf T k₀ (l1Ball T r x.1) ∧ Even I.card},
          (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial I.1)ᴴ * sys.V_site x).trace) •
            (matExp ((t : ℂ) • sys.H0) * majoranaMonomial I.1 * matExp ((-t : ℂ) • sys.H0)) := by
      rw [← Finset.sum_subset (Finset.subset_univ validI)]
      · symm
        refine Finset.sum_bij (fun I _ => I.1) (fun I _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun I hI => ⟨⟨I, (Finset.mem_filter.mp hI).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      · intro I _ hnot
        have hprop := sysV_monomial_coeff_props sys x I
        have h0 : ((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial I)ᴴ * sys.V_site x).trace = 0 := by
          by_cases hsub : I ⊆ modesOf T k₀ (l1Ball T r x.1)
          · exact hprop.2.1 (fun hev => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub, hev⟩))
          · exact hprop.1 hsub
        rw [h0, zero_smul]
    rw [hrestrict]
    apply Finset.sum_congr rfl; intro I _
    conv_lhs => enter [2]; rw [antisym_majoranaMonomial I.1]
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hmul_c : (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial I.1)ᴴ * sys.V_site x).trace) *
        ((I.1.card.factorial : ℂ))⁻¹ =
        ((I.1.card.factorial : ℂ))⁻¹ * (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial I.1)ᴴ * sys.V_site x).trace) :=
      mul_comm _ _
    rw [hmul_c]
    congr 1
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    apply Finset.sum_congr rfl; intro π _
    have hconj :
        matExp ((t : ℂ) • sys.H0) *
          ((List.finRange I.1.card).foldr (fun j acc => majorana ((majoranaOrderedList I.1)[(π j).1]'(by rw [mol_length]; exact (π j).2)) * acc) 1) *
          matExp ((-t : ℂ) • sys.H0) =
        ∑ b : Fin I.1.card → MajoranaIdx T k₀,
          (∏ j : Fin I.1.card, InsRec.evMat sys t ((majoranaOrderedList I.1)[(π j).1]'(by rw [mol_length]; exact (π j).2)) (b j)) •
          ((List.finRange I.1.card).map b).foldr (fun a acc => majorana a * acc) 1 := by
      have hlin_fold : ∀ (l : List (MajoranaIdx T k₀)),
          l.foldr (fun a acc => majorana a * acc) 1 =
          (l.map fun a => (Pi.single a (1 : ℂ) : MajoranaIdx T k₀ → ℂ)).foldr (fun c acc => linMajorana c * acc) 1 := fun l => by
        induction l with
        | nil => simp
        | cons a tl iht => simp only [List.foldr_cons, List.map_cons, iht, show linMajorana (Pi.single a (1 : ℂ)) = majorana a by simp [linMajorana, Pi.single_apply]]
      have hfm : ((List.finRange I.1.card).foldr (fun j acc => majorana ((majoranaOrderedList I.1)[(π j).1]'(by rw [mol_length]; exact (π j).2)) * acc) 1) =
          ((List.finRange I.1.card).map fun j => (majoranaOrderedList I.1)[(π j).1]'(by rw [mol_length]; exact (π j).2)).foldr
            (fun a acc => majorana a * acc) 1 := by rw [List.foldr_map]
      rw [hfm, hlin_fold, hH0_quad, quadOp_conj_foldr_linMajorana hIA0_skew (t : ℂ), List.map_map]
      have hvec : ∀ a : MajoranaIdx T k₀,
          linMajorana ((Pi.single a (1 : ℂ) : MajoranaIdx T k₀ → ℂ) ᵥ* matExp ((-t : ℂ) • (Complex.I • A0C))) =
          ∑ b : MajoranaIdx T k₀, InsRec.evMat sys t a b • majorana b := fun a => by
        unfold linMajorana InsRec.evMat
        apply Finset.sum_congr rfl; intro b _
        congr 1
        simp only [Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_smul]; rfl
      have hexp_E : ∀ (k : ℕ) (a : Fin k → MajoranaIdx T k₀),
          ((List.finRange k).map fun j => (Pi.single (a j) (1 : ℂ) : MajoranaIdx T k₀ → ℂ) ᵥ* matExp ((-t : ℂ) • (Complex.I • A0C))).foldr
            (fun c acc => linMajorana c * acc) 1 =
          ∑ b : Fin k → MajoranaIdx T k₀, (∏ j : Fin k, InsRec.evMat sys t (a j) (b j)) •
            ((List.finRange k).map b).foldr (fun c acc => majorana c * acc) 1 := by
        intro k; induction k with
        | zero => intro a; simp
        | succ k ihk =>
          intro a
          rw [List.finRange_succ, List.map_cons, List.foldr_cons, List.map_map,
            show ((List.finRange k).map ((fun j => (Pi.single (a j) (1 : ℂ) : MajoranaIdx T k₀ → ℂ) ᵥ*
              matExp ((-t : ℂ) • (Complex.I • A0C))) ∘ Fin.succ)) =
              (List.finRange k).map (fun j => (Pi.single (a j.succ) (1 : ℂ) : MajoranaIdx T k₀ → ℂ) ᵥ*
              matExp ((-t : ℂ) • (Complex.I • A0C))) from rfl,
            ihk (fun j => a j.succ), hvec (a 0)]
          simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
          let eFin : (MajoranaIdx T k₀ × (Fin k → MajoranaIdx T k₀)) ≃ (Fin (k + 1) → MajoranaIdx T k₀) :=
            (piFinSuccAbove0 (fun _ => MajoranaIdx T k₀)).symm
          rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Equiv.sum_comp eFin.symm]
          apply Finset.sum_congr rfl; intro b _
          have h0 : (eFin.symm b).1 = b 0 := rfl
          have ht : (eFin.symm b).2 = fun j => b j.succ := rfl
          rw [h0, ht, List.map_cons, List.map_map, List.foldr_cons, Fin.prod_univ_succ]
          congr 1; ring
      have hmap_eq : ((List.finRange I.1.card).map fun j => (majoranaOrderedList I.1)[(π j).1]'(by rw [mol_length]; exact (π j).2)).map
          ((fun c => c ᵥ* matExp ((-t : ℂ) • (Complex.I • A0C))) ∘ fun a => Pi.single a (1 : ℂ)) =
          (List.finRange I.1.card).map fun j =>
            (Pi.single ((majoranaOrderedList I.1)[(π j).1]'(by rw [mol_length]; exact (π j).2)) (1 : ℂ)) ᵥ*
              matExp ((-t : ℂ) • (Complex.I • A0C)) := by
        rw [List.map_map]; rfl
      rw [hmap_eq]
      exact hexp_E I.1.card (fun j => (majoranaOrderedList I.1)[(π j).1]'(by rw [mol_length]; exact (π j).2))
    rw [hconj, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro b _; rw [smul_smul]
  let dilGen : (List (MajoranaIdx T k₀) → ℂ) → List (MajoranaIdx T k₀) → ClOp K k₀ := fun F_aux L =>
    ∑ A : Finset (Fin L.length), (gradedSign A * F_aux (sublistFinset L Aᶜ)) •
      (sublistFinset L A).foldr (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1
  have hStepB : ∀ (k : ℕ) (t : Fin k → ℝ) (F_aux : List (MajoranaIdx T k₀) → ℂ),
      (∑ xI : (j : Fin k) → Σ x : T, {I : Finset (MajoranaIdx T k₀) // I ⊆ modesOf T k₀ (l1Ball T r x.1) ∧ Even I.card},
        ∑ πs : (j : Fin k) → Equiv.Perm (Fin (xI j).2.1.card),
        ∑ bs : (j : Fin k) → (Fin (xI j).2.1.card → MajoranaIdx T k₀),
          (∏ j : Fin k, (((xI j).2.1.card.factorial : ℂ))⁻¹ *
            (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial (xI j).2.1)ᴴ * sys.V_site (xI j).1).trace) *
            (((πs j).sign : ℤ) : ℂ) *
            ∏ r : Fin (xI j).2.1.card, InsRec.evMat sys (t j)
              ((majoranaOrderedList (xI j).2.1)[((πs j) r).1]'(by rw [mol_length]; exact ((πs j) r).2)) (bs j r)) •
          dilGen F_aux ((List.finRange k).flatMap fun j => (List.finRange (xI j).2.1.card).map (bs j))) =
      ∑ recs : Fin k → Σ x : T, InsRec T K k₀ r x,
        (interSign recs *
          (∏ j : Fin k, (recs j).2.coeff sys B (recs j).1 (t j)) *
          F_aux ((List.finRange k).flatMap fun j => (recs j).2.auxModes)) •
        ((List.finRange k).foldr (fun j acc => (recs j).2.physOp * acc) 1) := by
    have hdilGen_app : ∀ (F_aux : List (MajoranaIdx T k₀) → ℂ) (L₁ L₂ : List (MajoranaIdx T k₀)),
        dilGen F_aux (L₁ ++ L₂) =
        ∑ A₁ : Finset (Fin L₁.length),
          ((gradedSign A₁) •
            ((sublistFinset L₁ A₁).foldr (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1 *
             dilGen (fun l₂ => ((-1 : ℂ) ^ (A₁ᶜ.card * (L₂.length - l₂.length))) * F_aux (sublistFinset L₁ A₁ᶜ ++ l₂)) L₂)) := by
      intro F_aux L₁ L₂
      unfold dilGen
      let combine : Finset (Fin L₁.length) × Finset (Fin L₂.length) → Finset (Fin (L₁ ++ L₂).length) :=
        fun p => Finset.univ.filter fun j =>
          if h : j.1 < L₁.length then (⟨j.1, h⟩ : Fin L₁.length) ∈ p.1
          else (⟨j.1 - L₁.length, by have hlen : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append; have := j.2; omega⟩ : Fin L₂.length) ∈ p.2
      simp only [Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, smul_smul]
      rw [← Fintype.sum_prod_type']
      symm
      refine Finset.sum_bij (fun p _ => combine p) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro ⟨A₁, A₂⟩ _ ⟨B₁, B₂⟩ _ heq
        apply Prod.ext
        · ext i; have h := Finset.ext_iff.mp heq ⟨i.1, by rw [List.length_append]; omega⟩
          simpa [combine, i.2] using h
        · ext j; have h := Finset.ext_iff.mp heq ⟨L₁.length + j.1, by rw [List.length_append]; omega⟩
          simpa [combine, show ¬ L₁.length + j.1 < L₁.length by omega] using h
      · intro A _
        let A₁ : Finset (Fin L₁.length) := Finset.univ.filter fun i => (⟨i.1, by rw [List.length_append]; omega⟩ : Fin (L₁ ++ L₂).length) ∈ A
        let A₂ : Finset (Fin L₂.length) := Finset.univ.filter fun j => (⟨L₁.length + j.1, by rw [List.length_append]; omega⟩ : Fin (L₁ ++ L₂).length) ∈ A
        refine ⟨(A₁, A₂), Finset.mem_univ _, ?_⟩
        ext k; simp only [combine, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hk : k.1 < L₁.length
        · simp [hk, A₁]
        · simp only [hk, ↓reduceDIte, A₂, Finset.mem_filter, Finset.mem_univ, true_and]
          have hk_eq : (⟨L₁.length + (k.1 - L₁.length), by have := k.2; omega⟩ : Fin (L₁ ++ L₂).length) = k :=
            Fin.ext (by simp; omega)
          rw [hk_eq]
      · intro ⟨A₁, A₂⟩ _
        have hsub_app : ∀ (S₁ : Finset (Fin L₁.length)) (S₂ : Finset (Fin L₂.length)),
            sublistFinset (L₁ ++ L₂) (combine (S₁, S₂)) = sublistFinset L₁ S₁ ++ sublistFinset L₂ S₂ := by
          intro S₁ S₂
          have hlen : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append
          have htake : ((List.finRange (L₁ ++ L₂).length).take L₁.length).filterMap
              (fun i => if i ∈ combine (S₁, S₂) then some ((L₁ ++ L₂)[i.1]'i.2) else none) = sublistFinset L₁ S₁ := by
            have htake_eq : (List.finRange (L₁ ++ L₂).length).take L₁.length =
                (List.finRange L₁.length).map fun j => ⟨j.1, by rw [hlen]; omega⟩ := by
              apply List.ext_getElem (by simp [hlen]); intro k hk1 hk2; ext; simp [List.getElem_take, List.getElem_finRange]
            rw [htake_eq, List.filterMap_map]; unfold sublistFinset; congr 1; funext j
            have hmem : (⟨j.1, by rw [hlen]; omega⟩ : Fin (L₁ ++ L₂).length) ∈ combine (S₁, S₂) ↔ j ∈ S₁ := by
              simp [combine, j.2]
            by_cases h : j ∈ S₁
            · simp only [Function.comp_apply, h, hmem.mpr h, ↓reduceIte]
              congr 1; exact List.getElem_append_left (bs := L₂) j.2
            · simp only [Function.comp_apply, h, mt hmem.mp h, ↓reduceIte]
          have hdrop : ((List.finRange (L₁ ++ L₂).length).drop L₁.length).filterMap
              (fun i => if i ∈ combine (S₁, S₂) then some ((L₁ ++ L₂)[i.1]'i.2) else none) = sublistFinset L₂ S₂ := by
            have hdrop_eq : (List.finRange (L₁ ++ L₂).length).drop L₁.length =
                (List.finRange L₂.length).map fun j => ⟨L₁.length + j.1, by rw [hlen]; omega⟩ := by
              apply List.ext_getElem (by simp [hlen]); intro k hk1 hk2; ext; simp [List.getElem_drop, List.getElem_finRange]
            rw [hdrop_eq, List.filterMap_map]; unfold sublistFinset; congr 1; funext j
            have hmem : (⟨L₁.length + j.1, by rw [hlen]; omega⟩ : Fin (L₁ ++ L₂).length) ∈ combine (S₁, S₂) ↔ j ∈ S₂ := by
              simp [combine, show ¬ L₁.length + j.1 < L₁.length by omega]
            by_cases h : j ∈ S₂
            · simp only [Function.comp_apply, h, hmem.mpr h, ↓reduceIte]
              congr 1; exact (List.getElem_append_right (Nat.le_add_right L₁.length j.1)).trans (by simp)
            · simp only [Function.comp_apply, h, mt hmem.mp h, ↓reduceIte]
          unfold sublistFinset
          conv_lhs => rw [← List.take_append_drop L₁.length (List.finRange (L₁ ++ L₂).length), List.filterMap_append]
          exact congrArg₂ (· ++ ·) htake hdrop
        have hcompl : (combine (A₁, A₂))ᶜ = combine (A₁ᶜ, A₂ᶜ) := by
          ext j; simp only [Finset.mem_compl, combine, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> simp
        have hfold_app : ∀ (l₁ l₂ : List (MajoranaIdx T k₀)),
            (l₁ ++ l₂).foldr (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1 =
            l₁.foldr (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1 *
            l₂.foldr (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1 := fun l₁ l₂ => by
          induction l₁ with
          | nil => simp
          | cons a tl iht => simp only [List.cons_append, List.foldr_cons, iht, Matrix.mul_assoc]
        have hgs : gradedSign (combine (A₁, A₂)) = ((-1 : ℂ) ^ (A₁ᶜ.card * A₂.card)) * gradedSign A₁ * gradedSign A₂ := by
          unfold gradedSign
          let S := Finset.univ.filter fun p : Fin (L₁ ++ L₂).length × Fin (L₁ ++ L₂).length =>
            p.1 ∈ combine (A₁, A₂) ∧ p.2 ∉ combine (A₁, A₂) ∧ p.2 < p.1
          let S11 := S.filter fun p => p.1.1 < L₁.length
          let S22 := S.filter fun p => L₁.length ≤ p.2.1
          let S21 := S.filter fun p => L₁.length ≤ p.1.1 ∧ p.2.1 < L₁.length
          have hcard_S : S.card = S21.card + S11.card + S22.card := by
            have hdisj1 : Disjoint S21 S11 := Finset.disjoint_left.mpr fun p h1 h2 => by
              have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; omega
            have hdisj2 : Disjoint (S21 ∪ S11) S22 := Finset.disjoint_left.mpr fun p h1 h2 => by
              have h2' := (Finset.mem_filter.mp h2).2
              rcases Finset.mem_union.mp h1 with h1a | h1b
              · have := (Finset.mem_filter.mp h1a).2.2; omega
              · have := (Finset.mem_filter.mp h1b).2; have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2.2; omega
            rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2]
            congr 1; ext p; simp only [Finset.mem_union, S21, S11, S22, Finset.mem_filter]
            constructor
            · intro hp
              by_cases h1 : p.1.1 < L₁.length
              · exact Or.inl (Or.inr ⟨hp, h1⟩)
              · by_cases h2 : p.2.1 < L₁.length
                · exact Or.inl (Or.inl ⟨hp, by omega, h2⟩)
                · exact Or.inr ⟨hp, by omega⟩
            · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
          have hlen : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append
          have hS11 : S11.card = (Finset.univ.filter fun p : Fin L₁.length × Fin L₁.length =>
              p.1 ∈ A₁ ∧ p.2 ∉ A₁ ∧ p.2 < p.1).card := by
            refine Finset.card_bij (fun p hp =>
              have h1 : p.1.1 < L₁.length := (Finset.mem_filter.mp hp).2
              have h2 : p.2.1 < L₁.length := lt_trans (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.2 h1
              (⟨p.1.1, h1⟩, ⟨p.2.1, h2⟩)) ?_ ?_ ?_
            · intro p hp
              have hS := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
              have h1 : p.1.1 < L₁.length := (Finset.mem_filter.mp hp).2
              have h2 : p.2.1 < L₁.length := lt_trans hS.2.2 h1
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
              exact ⟨by simpa [combine, h1] using hS.1, by simpa [combine, h2] using hS.2.1, hS.2.2⟩
            · intro p₁ _ p₂ _ h; rcases Prod.mk.inj h with ⟨h1, h2⟩
              exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val h1)) (Fin.ext (by simpa using congrArg Fin.val h2))
            · intro q hq
              have hq' := (Finset.mem_filter.mp hq).2
              refine ⟨(⟨q.1.1, by rw [hlen]; omega⟩, ⟨q.2.1, by rw [hlen]; omega⟩), ?_, by ext <;> rfl⟩
              simp only [S11, S, Finset.mem_filter, Finset.mem_univ, true_and, combine, q.1.2, q.2.2, ↓reduceDIte, Fin.lt_def]
              exact ⟨⟨hq'.1, hq'.2.1, hq'.2.2⟩, trivial⟩
          have hS22 : S22.card = (Finset.univ.filter fun p : Fin L₂.length × Fin L₂.length =>
              p.1 ∈ A₂ ∧ p.2 ∉ A₂ ∧ p.2 < p.1).card := by
            refine Finset.card_bij (fun p hp =>
              have h2 : L₁.length ≤ p.2.1 := (Finset.mem_filter.mp hp).2
              have h1 : L₁.length ≤ p.1.1 := le_of_lt (lt_of_le_of_lt h2 (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.2)
              (⟨p.1.1 - L₁.length, by have := p.1.2; omega⟩, ⟨p.2.1 - L₁.length, by have := p.2.2; omega⟩)) ?_ ?_ ?_
            · intro p hp
              have hS := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
              have h2 : L₁.length ≤ p.2.1 := (Finset.mem_filter.mp hp).2
              have h1 : L₁.length ≤ p.1.1 := le_of_lt (lt_of_le_of_lt h2 hS.2.2)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
              exact ⟨by simpa [combine, show ¬ p.1.1 < L₁.length by omega] using hS.1,
                by simpa [combine, show ¬ p.2.1 < L₁.length by omega] using hS.2.1, by have := hS.2.2; omega⟩
            · intro p₁ hp₁ p₂ hp₂ h
              have h2₁ : L₁.length ≤ p₁.2.1 := (Finset.mem_filter.mp hp₁).2
              have h1₁ : L₁.length ≤ p₁.1.1 := le_of_lt (lt_of_le_of_lt h2₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.2.2)
              have h2₂ : L₁.length ≤ p₂.2.1 := (Finset.mem_filter.mp hp₂).2
              have h1₂ : L₁.length ≤ p₂.1.1 := le_of_lt (lt_of_le_of_lt h2₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.2.2)
              rcases Prod.mk.inj h with ⟨h1, h2⟩
              have h1' : p₁.1.1 - L₁.length = p₂.1.1 - L₁.length := by simpa using congrArg Fin.val h1
              have h2' : p₁.2.1 - L₁.length = p₂.2.1 - L₁.length := by simpa using congrArg Fin.val h2
              exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
            · intro q hq
              have hq' := (Finset.mem_filter.mp hq).2
              refine ⟨(⟨L₁.length + q.1.1, by rw [hlen]; omega⟩, ⟨L₁.length + q.2.1, by rw [hlen]; omega⟩), ?_, by ext <;> simp⟩
              simp only [S22, S, Finset.mem_filter, Finset.mem_univ, true_and, combine,
                show ¬ L₁.length + q.1.1 < L₁.length by omega, show ¬ L₁.length + q.2.1 < L₁.length by omega,
                ↓reduceDIte, Fin.lt_def]
              refine ⟨⟨by simpa using hq'.1, by simpa using hq'.2.1, by have := hq'.2.2; omega⟩, by omega⟩
          have hS21 : S21.card = A₁ᶜ.card * A₂.card := by
            rw [← Finset.card_product]
            refine Finset.card_bij (fun p hp =>
              have h1 : L₁.length ≤ p.1.1 := (Finset.mem_filter.mp hp).2.1
              have h2 : p.2.1 < L₁.length := (Finset.mem_filter.mp hp).2.2
              (⟨p.2.1, h2⟩, ⟨p.1.1 - L₁.length, by have := p.1.2; omega⟩)) ?_ ?_ ?_
            · intro p hp
              have hS := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
              have h1 : L₁.length ≤ p.1.1 := (Finset.mem_filter.mp hp).2.1
              have h2 : p.2.1 < L₁.length := (Finset.mem_filter.mp hp).2.2
              rw [Finset.mem_product, Finset.mem_compl]
              exact ⟨by simpa [combine, h2] using hS.2.1, by simpa [combine, show ¬ p.1.1 < L₁.length by omega] using hS.1⟩
            · intro p₁ hp₁ p₂ hp₂ h
              have h1₁ : L₁.length ≤ p₁.1.1 := (Finset.mem_filter.mp hp₁).2.1
              have h1₂ : L₁.length ≤ p₂.1.1 := (Finset.mem_filter.mp hp₂).2.1
              rcases Prod.mk.inj h with ⟨h2, h1⟩
              have h1' : p₁.1.1 - L₁.length = p₂.1.1 - L₁.length := by simpa using congrArg Fin.val h1
              have h2' : p₁.2.1 = p₂.2.1 := by simpa using congrArg Fin.val h2
              exact Prod.ext (Fin.ext (by omega)) (Fin.ext h2')
            · intro ⟨j, i⟩ hji
              rw [Finset.mem_product, Finset.mem_compl] at hji
              have hi2 := i.2; have hj2 := j.2
              refine ⟨(⟨L₁.length + i.1, by rw [hlen]; omega⟩, ⟨j.1, by rw [hlen]; omega⟩), ?_, by ext <;> simp⟩
              simp only [S21, S, Finset.mem_filter, Finset.mem_univ, true_and, combine,
                show ¬ L₁.length + i.1 < L₁.length by omega, j.2, ↓reduceDIte, Fin.lt_def]
              exact ⟨⟨by simpa using hji.2, hji.1, Nat.lt_of_lt_of_le hj2 (Nat.le_add_right _ _)⟩, ⟨Nat.le_add_right _ _, trivial⟩⟩
          change (-1 : ℂ) ^ S.card = _
          rw [hcard_S, hS21, hS11, hS22, pow_add, pow_add]
        have hlen_sub : L₂.length - (sublistFinset L₂ A₂ᶜ).length = A₂.card := by
          rw [sublistFinset_length, Finset.card_compl, Fintype.card_fin]
          have hle : A₂.card ≤ L₂.length := by simpa using Finset.card_le_univ A₂
          omega
        rw [hsub_app A₁ A₂, hcompl, hsub_app A₁ᶜ A₂ᶜ, hfold_app, hgs, hlen_sub]; ring
    intro k
    induction k with
    | zero =>
      intro t F_aux
      simp [dilGen, gradedSign, interSign, sublistFinset]
    | succ k ih =>
      intro t F_aux
      let T_xI := Σ x : T, {I : Finset (MajoranaIdx T k₀) // I ⊆ modesOf T k₀ (l1Ball T r x.1) ∧ Even I.card}
      let eXI : (Fin (k + 1) → T_xI) ≃ T_xI × (Fin k → T_xI) := piFinSuccAbove0 (fun _ => T_xI)
      rw [← Equiv.sum_comp eXI.symm, Fintype.sum_prod_type]
      have hstep_head : ∀ (xI₀ : T_xI) (xI' : Fin k → T_xI),
          (∑ πs : (j : Fin (k + 1)) → Equiv.Perm (Fin (eXI.symm (xI₀, xI') j).2.1.card),
           ∑ bs : (j : Fin (k + 1)) → (Fin (eXI.symm (xI₀, xI') j).2.1.card → MajoranaIdx T k₀),
            (∏ j : Fin (k + 1), (((eXI.symm (xI₀, xI') j).2.1.card.factorial : ℂ))⁻¹ *
              (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial (eXI.symm (xI₀, xI') j).2.1)ᴴ * sys.V_site (eXI.symm (xI₀, xI') j).1).trace) *
              (((πs j).sign : ℤ) : ℂ) *
              ∏ r : Fin (eXI.symm (xI₀, xI') j).2.1.card, InsRec.evMat sys (t j)
                ((majoranaOrderedList (eXI.symm (xI₀, xI') j).2.1)[((πs j) r).1]'(by rw [mol_length]; exact ((πs j) r).2)) (bs j r)) •
            dilGen F_aux ((List.finRange (k + 1)).flatMap fun j => (List.finRange (eXI.symm (xI₀, xI') j).2.1.card).map (bs j))) =
          ∑ π₀ : Equiv.Perm (Fin xI₀.2.1.card), ∑ b₀ : Fin xI₀.2.1.card → MajoranaIdx T k₀,
            ∑ A₀ : Finset (Fin xI₀.2.1.card),
              ((((xI₀.2.1.card.factorial : ℂ))⁻¹ *
                (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial xI₀.2.1)ᴴ * sys.V_site xI₀.1).trace) *
                ((π₀.sign : ℤ) : ℂ) *
                (∏ r : Fin xI₀.2.1.card, InsRec.evMat sys (t 0)
                  ((majoranaOrderedList xI₀.2.1)[(π₀ r).1]'(by rw [mol_length]; exact (π₀ r).2)) (b₀ r)) *
                gradedSign A₀) •
              ((finSublist b₀ A₀).foldr
                (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1 *
                (∑ πs' : (j : Fin k) → Equiv.Perm (Fin (xI' j).2.1.card),
                 ∑ bs' : (j : Fin k) → (Fin (xI' j).2.1.card → MajoranaIdx T k₀),
                  (∏ j : Fin k, (((xI' j).2.1.card.factorial : ℂ))⁻¹ *
                    (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial (xI' j).2.1)ᴴ * sys.V_site (xI' j).1).trace) *
                    (((πs' j).sign : ℤ) : ℂ) *
                    ∏ r : Fin (xI' j).2.1.card, InsRec.evMat sys (t j.succ)
                      ((majoranaOrderedList (xI' j).2.1)[((πs' j) r).1]'(by rw [mol_length]; exact ((πs' j) r).2)) (bs' j r)) •
                  dilGen (fun l₂ => ((-1 : ℂ) ^ (A₀ᶜ.card * (((List.finRange k).flatMap fun j => (List.finRange (xI' j).2.1.card).map (bs' j)).length - l₂.length))) *
                    F_aux (finSublist b₀ A₀ᶜ ++ l₂))
                    ((List.finRange k).flatMap fun j => (List.finRange (xI' j).2.1.card).map (bs' j))))) := by
        intro xI₀ xI'
        let eπ := piFinSuccAbove0 (fun j : Fin (k + 1) => Equiv.Perm (Fin (eXI.symm (xI₀, xI') j).2.1.card))
        let eb := piFinSuccAbove0 (fun j : Fin (k + 1) => Fin (eXI.symm (xI₀, xI') j).2.1.card → MajoranaIdx T k₀)
        rw [← Equiv.sum_comp eπ.symm, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro π₀ _
        conv_lhs => enter [2, πs']; rw [← Equiv.sum_comp eb.symm, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b₀ _
        have hsplit_flat : ∀ (bs' : (j : Fin k) → Fin (xI' j).2.1.card → MajoranaIdx T k₀),
            ((List.finRange (k + 1)).flatMap fun j => (List.finRange (eXI.symm (xI₀, xI') j).2.1.card).map (eb.symm (b₀, bs') j)) =
            ((List.finRange xI₀.2.1.card).map b₀) ++ ((List.finRange k).flatMap fun j => (List.finRange (xI' j).2.1.card).map (bs' j)) := by
          intro bs'
          rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]; rfl
        have hlen_b0 : xI₀.2.1.card = ((List.finRange xI₀.2.1.card).map b₀).length :=
          (List.length_finRange.symm.trans (List.length_map _).symm)
        let eLen : Fin xI₀.2.1.card ≃ Fin ((List.finRange xI₀.2.1.card).map b₀).length := finCongr hlen_b0
        have hgs_map : ∀ A₀ : Finset (Fin xI₀.2.1.card),
            gradedSign (A₀.map eLen.toEmbedding) = gradedSign A₀ := fun A₀ => by
          unfold gradedSign; congr 1
          refine Finset.card_bij (fun pq _ => (eLen.symm pq.1, eLen.symm pq.2)) ?_ ?_ ?_
          · intro pq hpq
            rcases (Finset.mem_filter.mp hpq).2 with ⟨h1, h2, hlt⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_, ?_⟩
            · rcases Finset.mem_map.mp h1 with ⟨x, hx, hx'⟩
              have hx_eq : x = eLen.symm pq.1 := by apply eLen.injective; simpa using hx'
              exact hx_eq ▸ hx
            · intro h; exact h2 (Finset.mem_map.mpr ⟨eLen.symm pq.2, h, by simp⟩)
            · exact hlt
          · intro p₁ _ p₂ _ h; rcases Prod.mk.inj h with ⟨h1, h2⟩
            exact Prod.ext (eLen.symm.injective h1) (eLen.symm.injective h2)
          · intro pq hpq
            rcases (Finset.mem_filter.mp hpq).2 with ⟨h1, h2, hlt⟩
            refine ⟨(eLen pq.1, eLen pq.2), ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
            exact ⟨⟨pq.1, h1, rfl⟩, fun ⟨x, hx, hx'⟩ => h2 (eLen.injective hx' ▸ hx), hlt⟩
        have hcompl_map : ∀ A₀ : Finset (Fin xI₀.2.1.card),
            (A₀.map eLen.toEmbedding)ᶜ = A₀ᶜ.map eLen.toEmbedding := fun A₀ => by
          ext j; simp only [Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨fun h => ⟨eLen.symm j, fun hm => h ⟨eLen.symm j, hm, by simp⟩, by simp⟩,
            fun ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ => hx (eLen.injective (hx'.trans hy'.symm) ▸ hy)⟩
        have hinner : ∀ (πs' : (j : Fin k) → Equiv.Perm (Fin (xI' j).2.1.card))
            (bs' : (j : Fin k) → Fin (xI' j).2.1.card → MajoranaIdx T k₀),
            (∏ j : Fin (k + 1), (((eXI.symm (xI₀, xI') j).2.1.card.factorial : ℂ))⁻¹ *
              (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial (eXI.symm (xI₀, xI') j).2.1)ᴴ * sys.V_site (eXI.symm (xI₀, xI') j).1).trace) *
              (((eπ.symm (π₀, πs') j).sign : ℤ) : ℂ) *
              ∏ r : Fin (eXI.symm (xI₀, xI') j).2.1.card, InsRec.evMat sys (t j)
                ((majoranaOrderedList (eXI.symm (xI₀, xI') j).2.1)[((eπ.symm (π₀, πs') j) r).1]'(by rw [mol_length]; exact ((eπ.symm (π₀, πs') j) r).2)) (eb.symm (b₀, bs') j r)) •
            dilGen F_aux ((List.finRange (k + 1)).flatMap fun j => (List.finRange (eXI.symm (xI₀, xI') j).2.1.card).map (eb.symm (b₀, bs') j)) =
            ∑ A₀ : Finset (Fin xI₀.2.1.card),
              ((((xI₀.2.1.card.factorial : ℂ))⁻¹ *
                (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial xI₀.2.1)ᴴ * sys.V_site xI₀.1).trace) *
                ((π₀.sign : ℤ) : ℂ) *
                (∏ r : Fin xI₀.2.1.card, InsRec.evMat sys (t 0)
                  ((majoranaOrderedList xI₀.2.1)[(π₀ r).1]'(by rw [mol_length]; exact (π₀ r).2)) (b₀ r)) *
                gradedSign A₀) •
              ((finSublist b₀ A₀).foldr
                (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1 *
                ((∏ j : Fin k, (((xI' j).2.1.card.factorial : ℂ))⁻¹ *
                    (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial (xI' j).2.1)ᴴ * sys.V_site (xI' j).1).trace) *
                    (((πs' j).sign : ℤ) : ℂ) *
                    ∏ r : Fin (xI' j).2.1.card, InsRec.evMat sys (t j.succ)
                      ((majoranaOrderedList (xI' j).2.1)[((πs' j) r).1]'(by rw [mol_length]; exact ((πs' j) r).2)) (bs' j r)) •
                  dilGen (fun l₂ => ((-1 : ℂ) ^ (A₀ᶜ.card * (((List.finRange k).flatMap fun j => (List.finRange (xI' j).2.1.card).map (bs' j)).length - l₂.length))) *
                    F_aux (finSublist b₀ A₀ᶜ ++ l₂))
                    ((List.finRange k).flatMap fun j => (List.finRange (xI' j).2.1.card).map (bs' j))))) := by
          intro πs' bs'
          rw [hsplit_flat bs', hdilGen_app, Fin.prod_univ_succ, Finset.smul_sum]
          symm
          refine Finset.sum_bij (fun A₀ _ => A₀.map eLen.toEmbedding) (fun _ _ => Finset.mem_univ _)
            (fun A₁ _ A₂ _ h => by
              ext i; have := Finset.ext_iff.mp h (eLen i); simpa using this)
            (fun A' _ => ⟨A'.map eLen.symm.toEmbedding, Finset.mem_univ _, by
              ext j; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
              exact ⟨fun ⟨x, ⟨y, hy, hy'⟩, hx'⟩ => by
                have hyx : y = j := by rw [← hx', ← hy']; simp
                exact hyx ▸ hy,
                fun hj => ⟨eLen.symm j, ⟨j, hj, rfl⟩, by simp⟩⟩⟩)
            fun A₀ _ => ?_
          rw [hgs_map A₀, hcompl_map A₀, Finset.card_map,
            show sublistFinset ((List.finRange xI₀.2.1.card).map b₀) (A₀.map eLen.toEmbedding) = finSublist b₀ A₀ from
              sublistFinset_map_finRange b₀ A₀,
            show sublistFinset ((List.finRange xI₀.2.1.card).map b₀) (A₀ᶜ.map eLen.toEmbedding) = finSublist b₀ A₀ᶜ from
              sublistFinset_map_finRange b₀ A₀ᶜ,
            Matrix.mul_smul, smul_smul, smul_smul]
          congr 1
          have hps_eq :
              (∏ j : Fin k, (((eXI.symm (xI₀, xI') j.succ).2.1.card.factorial : ℂ))⁻¹ *
                (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial (eXI.symm (xI₀, xI') j.succ).2.1)ᴴ * sys.V_site (eXI.symm (xI₀, xI') j.succ).1).trace) *
                (((eπ.symm (π₀, πs') j.succ).sign : ℤ) : ℂ) *
                ∏ r : Fin (eXI.symm (xI₀, xI') j.succ).2.1.card, InsRec.evMat sys (t j.succ)
                  ((majoranaOrderedList (eXI.symm (xI₀, xI') j.succ).2.1)[((eπ.symm (π₀, πs') j.succ) r).1]'(by rw [mol_length]; exact ((eπ.symm (π₀, πs') j.succ) r).2)) (eb.symm (b₀, bs') j.succ r)) =
              ∏ j : Fin k, (((xI' j).2.1.card.factorial : ℂ))⁻¹ *
                (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial (xI' j).2.1)ᴴ * sys.V_site (xI' j).1).trace) *
                (((πs' j).sign : ℤ) : ℂ) *
                ∏ r : Fin (xI' j).2.1.card, InsRec.evMat sys (t j.succ)
                  ((majoranaOrderedList (xI' j).2.1)[((πs' j) r).1]'(by rw [mol_length]; exact ((πs' j) r).2)) (bs' j r) := rfl
          have hp0_eq :
              ((((eXI.symm (xI₀, xI') 0).2.1.card.factorial : ℂ))⁻¹ *
                (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial (eXI.symm (xI₀, xI') 0).2.1)ᴴ * sys.V_site (eXI.symm (xI₀, xI') 0).1).trace) *
                (((eπ.symm (π₀, πs') 0).sign : ℤ) : ℂ) *
                ∏ r : Fin (eXI.symm (xI₀, xI') 0).2.1.card, InsRec.evMat sys (t 0)
                  ((majoranaOrderedList (eXI.symm (xI₀, xI') 0).2.1)[((eπ.symm (π₀, πs') 0) r).1]'(by rw [mol_length]; exact ((eπ.symm (π₀, πs') 0) r).2)) (eb.symm (b₀, bs') 0 r)) =
              (((xI₀.2.1.card.factorial : ℂ))⁻¹ *
                (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial xI₀.2.1)ᴴ * sys.V_site xI₀.1).trace) *
                ((π₀.sign : ℤ) : ℂ) *
                ∏ r : Fin xI₀.2.1.card, InsRec.evMat sys (t 0)
                  ((majoranaOrderedList xI₀.2.1)[(π₀ r).1]'(by rw [mol_length]; exact (π₀ r).2)) (b₀ r)) := rfl
          rw [hp0_eq, hps_eq]; ring
        refine (Finset.sum_congr rfl fun πs' _ => Finset.sum_congr rfl fun bs' _ => hinner πs' bs').trans ?_
        have hswap1 :
            (∑ πs' : (j : Fin k) → Equiv.Perm (Fin (xI' j).2.1.card),
             ∑ bs' : (j : Fin k) → Fin (xI' j).2.1.card → MajoranaIdx T k₀,
             ∑ A₀ : Finset (Fin xI₀.2.1.card),
              ((((xI₀.2.1.card.factorial : ℂ))⁻¹ *
                (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial xI₀.2.1)ᴴ * sys.V_site xI₀.1).trace) *
                ((π₀.sign : ℤ) : ℂ) *
                (∏ r : Fin xI₀.2.1.card, InsRec.evMat sys (t 0)
                  ((majoranaOrderedList xI₀.2.1)[(π₀ r).1]'(by rw [mol_length]; exact (π₀ r).2)) (b₀ r)) *
                gradedSign A₀) •
              ((finSublist b₀ A₀).foldr
                (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1 *
                ((∏ j : Fin k, (((xI' j).2.1.card.factorial : ℂ))⁻¹ *
                    (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial (xI' j).2.1)ᴴ * sys.V_site (xI' j).1).trace) *
                    (((πs' j).sign : ℤ) : ℂ) *
                    ∏ r : Fin (xI' j).2.1.card, InsRec.evMat sys (t j.succ)
                      ((majoranaOrderedList (xI' j).2.1)[((πs' j) r).1]'(by rw [mol_length]; exact ((πs' j) r).2)) (bs' j r)) •
                  dilGen (fun l₂ => ((-1 : ℂ) ^ (A₀ᶜ.card * (((List.finRange k).flatMap fun j => (List.finRange (xI' j).2.1.card).map (bs' j)).length - l₂.length))) *
                    F_aux (finSublist b₀ A₀ᶜ ++ l₂))
                    ((List.finRange k).flatMap fun j => (List.finRange (xI' j).2.1.card).map (bs' j)))))) =
            ∑ πs' : (j : Fin k) → Equiv.Perm (Fin (xI' j).2.1.card),
            ∑ A₀ : Finset (Fin xI₀.2.1.card),
            ∑ bs' : (j : Fin k) → Fin (xI' j).2.1.card → MajoranaIdx T k₀,
              ((((xI₀.2.1.card.factorial : ℂ))⁻¹ *
                (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial xI₀.2.1)ᴴ * sys.V_site xI₀.1).trace) *
                ((π₀.sign : ℤ) : ℂ) *
                (∏ r : Fin xI₀.2.1.card, InsRec.evMat sys (t 0)
                  ((majoranaOrderedList xI₀.2.1)[(π₀ r).1]'(by rw [mol_length]; exact (π₀ r).2)) (b₀ r)) *
                gradedSign A₀) •
              ((finSublist b₀ A₀).foldr
                (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1 *
                ((∏ j : Fin k, (((xI' j).2.1.card.factorial : ℂ))⁻¹ *
                    (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial (xI' j).2.1)ᴴ * sys.V_site (xI' j).1).trace) *
                    (((πs' j).sign : ℤ) : ℂ) *
                    ∏ r : Fin (xI' j).2.1.card, InsRec.evMat sys (t j.succ)
                      ((majoranaOrderedList (xI' j).2.1)[((πs' j) r).1]'(by rw [mol_length]; exact ((πs' j) r).2)) (bs' j r)) •
                  dilGen (fun l₂ => ((-1 : ℂ) ^ (A₀ᶜ.card * (((List.finRange k).flatMap fun j => (List.finRange (xI' j).2.1.card).map (bs' j)).length - l₂.length))) *
                    F_aux (finSublist b₀ A₀ᶜ ++ l₂))
                    ((List.finRange k).flatMap fun j => (List.finRange (xI' j).2.1.card).map (bs' j))))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        refine hswap1.trans ?_
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro A₀ _
        simp only [← Finset.smul_sum, ← Matrix.mul_sum]; rfl
      simp_rw [hstep_head]
      have hrearr : ∀ xI₀ : T_xI,
          (∑ xI' : Fin k → T_xI, ∑ π₀ : Equiv.Perm (Fin xI₀.2.1.card), ∑ b₀ : Fin xI₀.2.1.card → MajoranaIdx T k₀,
            ∑ A₀ : Finset (Fin xI₀.2.1.card),
              ((((xI₀.2.1.card.factorial : ℂ))⁻¹ *
                (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial xI₀.2.1)ᴴ * sys.V_site xI₀.1).trace) *
                ((π₀.sign : ℤ) : ℂ) *
                (∏ r : Fin xI₀.2.1.card, InsRec.evMat sys (t 0)
                  ((majoranaOrderedList xI₀.2.1)[(π₀ r).1]'(by rw [mol_length]; exact (π₀ r).2)) (b₀ r)) *
                gradedSign A₀) •
              ((finSublist b₀ A₀).foldr
                (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1 *
                (∑ πs' : (j : Fin k) → Equiv.Perm (Fin (xI' j).2.1.card),
                 ∑ bs' : (j : Fin k) → (Fin (xI' j).2.1.card → MajoranaIdx T k₀),
                  (∏ j : Fin k, (((xI' j).2.1.card.factorial : ℂ))⁻¹ *
                    (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial (xI' j).2.1)ᴴ * sys.V_site (xI' j).1).trace) *
                    (((πs' j).sign : ℤ) : ℂ) *
                    ∏ r : Fin (xI' j).2.1.card, InsRec.evMat sys (t j.succ)
                      ((majoranaOrderedList (xI' j).2.1)[((πs' j) r).1]'(by rw [mol_length]; exact ((πs' j) r).2)) (bs' j r)) •
                  dilGen (fun l₂ => ((-1 : ℂ) ^ (A₀ᶜ.card * (((List.finRange k).flatMap fun j => (List.finRange (xI' j).2.1.card).map (bs' j)).length - l₂.length))) *
                    F_aux (finSublist b₀ A₀ᶜ ++ l₂))
                    ((List.finRange k).flatMap fun j => (List.finRange (xI' j).2.1.card).map (bs' j)))))) =
          ∑ recs' : Fin k → Σ x : T, InsRec T K k₀ r x,
            (interSign recs' * (∏ j : Fin k, (recs' j).2.coeff sys B (recs' j).1 (t j.succ))) •
            ((∑ p ∈ Finset.range (xI₀.2.1.card + 1),
              (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial xI₀.2.1)ᴴ * sys.V_site xI₀.1).trace) •
              (((xI₀.2.1.card.factorial : ℂ))⁻¹ •
                ∑ A₀ ∈ (Finset.univ : Finset (Fin xI₀.2.1.card)).powersetCard p,
                  ∑ π₀ : Equiv.Perm (Fin xI₀.2.1.card),
                  ∑ b₀ : Fin xI₀.2.1.card → MajoranaIdx T k₀,
                    (gradedSign A₀ * ((π₀.sign : ℤ) : ℂ) *
                      (∏ r : Fin xI₀.2.1.card, InsRec.evMat sys (t 0)
                        ((majoranaOrderedList xI₀.2.1)[(π₀ r).1]'(by rw [mol_length]; exact (π₀ r).2)) (b₀ r)) *
                      (((-1 : ℂ) ^ ((xI₀.2.1.card - p) * (∑ j : Fin k, (recs' j).2.p))) *
                        F_aux (finSublist b₀ A₀ᶜ ++
                          ((List.finRange k).flatMap fun j => (recs' j).2.auxModes)))) •
                    (finSublist b₀ A₀).foldr
                      (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1)) *
             ((List.finRange k).foldr (fun j acc => (recs' j).2.physOp * acc) 1)) := by
        intro xI₀
        have hpar_L2 : ∀ (xI' : Fin k → T_xI) (bs' : (j : Fin k) → Fin (xI' j).2.1.card → MajoranaIdx T k₀)
            (q₀ : ℕ) (l₂ : List (MajoranaIdx T k₀)),
            l₂.length ≤ ((List.finRange k).flatMap fun j => (List.finRange (xI' j).2.1.card).map (bs' j)).length →
            ((-1 : ℂ) ^ (q₀ * (((List.finRange k).flatMap fun j => (List.finRange (xI' j).2.1.card).map (bs' j)).length - l₂.length))) =
            ((-1 : ℂ) ^ (q₀ * l₂.length)) := by
          intro xI' bs' q₀ l₂ hle
          have hEven_L2 : Even ((List.finRange k).flatMap fun j => (List.finRange (xI' j).2.1.card).map (bs' j)).length := by
            rw [List.length_flatMap]
            have h1 : ∀ (l : List (Fin k)), Even (l.map fun j => ((List.finRange (xI' j).2.1.card).map (bs' j)).length).sum := fun l => by
              induction l with
              | nil => exact Even.zero
              | cons j js ihj =>
                rw [List.map_cons, List.sum_cons, List.length_map, List.length_finRange]
                exact (xI' j).2.2.2.add ihj
            simpa only [Function.comp_def] using h1 (List.finRange k)
          rcases hEven_L2 with ⟨c, hc⟩
          have hpow_mod : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := fun a b h => by
            rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add, pow_mul, pow_mul]; norm_num
          apply hpow_mod
          have hsub_mod : ((c + c) - l₂.length) % 2 = l₂.length % 2 := by omega
          rw [hc, Nat.mul_mod q₀, Nat.mul_mod q₀, hsub_mod]
        have hpar_recs' : ∀ (recs' : Fin k → Σ x : T, InsRec T K k₀ r x) (q₀ : ℕ),
            ((-1 : ℂ) ^ (q₀ * ((List.finRange k).flatMap fun j => (recs' j).2.auxModes).length)) =
            ((-1 : ℂ) ^ (q₀ * (∑ j : Fin k, (recs' j).2.p))) := by
          intro recs' q₀
          have hlen_aux : ((List.finRange k).flatMap fun j => (recs' j).2.auxModes).length =
              ∑ j : Fin k, (recs' j).2.q := by
            rw [List.length_flatMap]
            have h1 : ∀ (l : List (Fin k)), l.Nodup →
                (l.map fun j => (recs' j).2.auxModes.length).sum = ∑ j ∈ l.toFinset, (recs' j).2.q := fun l => by
              induction l with
              | nil => intro _; simp
              | cons a tl iht =>
                intro hnd; rcases List.nodup_cons.mp hnd with ⟨hat, hndt⟩
                have hlen_a : (recs' a).2.auxModes.length = (recs' a).2.q :=
                  (List.length_map _).trans List.length_finRange
                rw [List.map_cons, List.sum_cons, List.toFinset_cons, iht hndt, hlen_a,
                  Finset.sum_insert (show a ∉ tl.toFinset from fun h => hat (List.mem_toFinset.mp h))]
            have h2 := h1 (List.finRange k) (List.nodup_finRange k)
            simpa only [Function.comp_def, List.toFinset_finRange] using h2
          rw [hlen_aux]
          have hsum_mod : (∑ j : Fin k, (recs' j).2.q) % 2 = (∑ j : Fin k, (recs' j).2.p) % 2 := by
            have hgen : ∀ (S : Finset (Fin k)), (∑ j ∈ S, (recs' j).2.q) % 2 = (∑ j ∈ S, (recs' j).2.p) % 2 := by
              intro S; induction S using Finset.induction_on with
              | empty => simp
              | insert a s ha ihs =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, Nat.add_mod ((recs' a).2.p), ihs]
                have hae : (recs' a).2.q % 2 = (recs' a).2.p % 2 := by
                  rcases (recs' a).2.p_add_q_even with ⟨c, hc⟩; omega
                rw [hae]
            exact hgen Finset.univ
          have hpow_mod : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := fun a b h => by
            rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add, pow_mul, pow_mul]; norm_num
          apply hpow_mod; rw [Nat.mul_mod q₀, Nat.mul_mod q₀, hsum_mod]
        have hdil_clean : ∀ (xI' : Fin k → T_xI) (bs' : (j : Fin k) → Fin (xI' j).2.1.card → MajoranaIdx T k₀)
            (b₀ : Fin xI₀.2.1.card → MajoranaIdx T k₀) (A₀ : Finset (Fin xI₀.2.1.card)),
            dilGen (fun l₂ => ((-1 : ℂ) ^ (A₀ᶜ.card * (((List.finRange k).flatMap fun j => (List.finRange (xI' j).2.1.card).map (bs' j)).length - l₂.length))) *
                F_aux (finSublist b₀ A₀ᶜ ++ l₂))
              ((List.finRange k).flatMap fun j => (List.finRange (xI' j).2.1.card).map (bs' j)) =
            dilGen (fun l₂ => ((-1 : ℂ) ^ (A₀ᶜ.card * l₂.length)) *
                F_aux (finSublist b₀ A₀ᶜ ++ l₂))
              ((List.finRange k).flatMap fun j => (List.finRange (xI' j).2.1.card).map (bs' j)) := by
          intro xI' bs' b₀ A₀
          unfold dilGen; apply Finset.sum_congr rfl; intro A₂ _
          have hle : (sublistFinset _ A₂ᶜ).length ≤ ((List.finRange k).flatMap fun j => (List.finRange (xI' j).2.1.card).map (bs' j)).length := by
            rw [sublistFinset_length]; simpa using Finset.card_le_univ A₂ᶜ
          dsimp only
          rw [hpar_L2 xI' bs' A₀ᶜ.card _ hle]
        simp_rw [hdil_clean]
        have hswap_xI :
            (∑ xI' : Fin k → T_xI, ∑ π₀ : Equiv.Perm (Fin xI₀.2.1.card), ∑ b₀ : Fin xI₀.2.1.card → MajoranaIdx T k₀,
              ∑ A₀ : Finset (Fin xI₀.2.1.card),
                ((((xI₀.2.1.card.factorial : ℂ))⁻¹ *
                  (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial xI₀.2.1)ᴴ * sys.V_site xI₀.1).trace) *
                  ((π₀.sign : ℤ) : ℂ) *
                  (∏ r : Fin xI₀.2.1.card, InsRec.evMat sys (t 0)
                    ((majoranaOrderedList xI₀.2.1)[(π₀ r).1]'(by rw [mol_length]; exact (π₀ r).2)) (b₀ r)) *
                  gradedSign A₀) •
                ((finSublist b₀ A₀).foldr
                  (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1 *
                  (∑ πs' : (j : Fin k) → Equiv.Perm (Fin (xI' j).2.1.card),
                   ∑ bs' : (j : Fin k) → (Fin (xI' j).2.1.card → MajoranaIdx T k₀),
                    (∏ j : Fin k, (((xI' j).2.1.card.factorial : ℂ))⁻¹ *
                      (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial (xI' j).2.1)ᴴ * sys.V_site (xI' j).1).trace) *
                      (((πs' j).sign : ℤ) : ℂ) *
                      ∏ r : Fin (xI' j).2.1.card, InsRec.evMat sys (t j.succ)
                        ((majoranaOrderedList (xI' j).2.1)[((πs' j) r).1]'(by rw [mol_length]; exact ((πs' j) r).2)) (bs' j r)) •
                    dilGen (fun l₂ => ((-1 : ℂ) ^ (A₀ᶜ.card * l₂.length)) *
                      F_aux (finSublist b₀ A₀ᶜ ++ l₂))
                      ((List.finRange k).flatMap fun j => (List.finRange (xI' j).2.1.card).map (bs' j)))))) =
            ∑ A₀ : Finset (Fin xI₀.2.1.card), ∑ π₀ : Equiv.Perm (Fin xI₀.2.1.card), ∑ b₀ : Fin xI₀.2.1.card → MajoranaIdx T k₀,
              ((((xI₀.2.1.card.factorial : ℂ))⁻¹ *
                (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial xI₀.2.1)ᴴ * sys.V_site xI₀.1).trace) *
                ((π₀.sign : ℤ) : ℂ) *
                (∏ r : Fin xI₀.2.1.card, InsRec.evMat sys (t 0)
                  ((majoranaOrderedList xI₀.2.1)[(π₀ r).1]'(by rw [mol_length]; exact (π₀ r).2)) (b₀ r)) *
                gradedSign A₀) •
              ((finSublist b₀ A₀).foldr
                (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1 *
                (∑ recs' : Fin k → Σ x : T, InsRec T K k₀ r x,
                  (interSign recs' * (∏ j : Fin k, (recs' j).2.coeff sys B (recs' j).1 (t j.succ)) *
                    (((-1 : ℂ) ^ (A₀ᶜ.card * (∑ j : Fin k, (recs' j).2.p))) *
                      F_aux (finSublist b₀ A₀ᶜ ++
                        ((List.finRange k).flatMap fun j => (recs' j).2.auxModes)))) •
                  ((List.finRange k).foldr (fun j acc => (recs' j).2.physOp * acc) 1)))) := by
          rw [Finset.sum_comm]
          conv_lhs => enter [2, π₀]; rw [Finset.sum_comm]; enter [2, b₀]; rw [Finset.sum_comm]
          conv_lhs => enter [2, π₀]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro A₀ _
          apply Finset.sum_congr rfl; intro π₀ _
          apply Finset.sum_congr rfl; intro b₀ _
          rw [← Finset.smul_sum, ← Matrix.mul_sum, ih (fun j => t j.succ)
            (fun l₂ => ((-1 : ℂ) ^ (A₀ᶜ.card * l₂.length)) * F_aux (finSublist b₀ A₀ᶜ ++ l₂))]
          congr 2; apply Finset.sum_congr rfl; intro recs' _; rw [hpar_recs' recs' A₀ᶜ.card]
        rw [hswap_xI]
        simp only [Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, smul_smul]
        conv_lhs => enter [2, A₀, 2, π₀]; rw [Finset.sum_comm]
        conv_lhs => enter [2, A₀]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro recs' _
        rw [Matrix.sum_mul, Finset.smul_sum]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun A₀ : Finset (Fin xI₀.2.1.card) => A₀.card)
          (t := Finset.range (xI₀.2.1.card + 1)) (fun A₀ _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ A₀)))]
        apply Finset.sum_congr rfl; intro p hp
        have hpow_eq : (Finset.univ.filter fun A₀ : Finset (Fin xI₀.2.1.card) => A₀.card = p) =
            (Finset.univ : Finset (Fin xI₀.2.1.card)).powersetCard p := by
          ext A₀; simp [Finset.mem_powersetCard]
        rw [hpow_eq]
        conv_rhs => simp only [Matrix.smul_mul, Matrix.sum_mul, Finset.smul_sum]
        apply Finset.sum_congr rfl; intro A₀ hA₀
        have hAc : A₀ᶜ.card = xI₀.2.1.card - p := by
          rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hA₀).2]
        simp only [Finset.smul_sum, Finset.sum_mul, Matrix.smul_mul, smul_smul, hAc]
        apply Finset.sum_congr rfl; intro π₀ _
        apply Finset.sum_congr rfl; intro b₀ _
        congr 1; ring
      simp_rw [hrearr]
      have hcoll : ∀ (xI₀ : T_xI) (recs' : Fin k → Σ x : T, InsRec T K k₀ r x),
          (∑ p ∈ Finset.range (xI₀.2.1.card + 1),
            (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial xI₀.2.1)ᴴ * sys.V_site xI₀.1).trace) •
            (((xI₀.2.1.card.factorial : ℂ))⁻¹ •
              ∑ A₀ ∈ (Finset.univ : Finset (Fin xI₀.2.1.card)).powersetCard p,
                ∑ π₀ : Equiv.Perm (Fin xI₀.2.1.card),
                ∑ b₀ : Fin xI₀.2.1.card → MajoranaIdx T k₀,
                  (gradedSign A₀ * ((π₀.sign : ℤ) : ℂ) *
                    (∏ r : Fin xI₀.2.1.card, InsRec.evMat sys (t 0)
                      ((majoranaOrderedList xI₀.2.1)[(π₀ r).1]'(by rw [mol_length]; exact (π₀ r).2)) (b₀ r)) *
                    (((-1 : ℂ) ^ ((xI₀.2.1.card - p) * (∑ j : Fin k, (recs' j).2.p))) *
                      F_aux (finSublist b₀ A₀ᶜ ++
                        ((List.finRange k).flatMap fun j => (recs' j).2.auxModes)))) •
                  (finSublist b₀ A₀).foldr
                    (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1)) =
          ∑ J : {J : Finset (MajoranaIdx K k₀) // J.card ≤ xI₀.2.1.card},
            ∑ b_aux : Fin (xI₀.2.1.card - J.1.card) → MajoranaIdx T k₀,
              (InsRec.coeff sys B xI₀.1 (t 0) ⟨xI₀.2, ⟨J, b_aux⟩⟩ *
                ((-1 : ℂ) ^ ((xI₀.2.1.card - J.1.card) * (∑ j : Fin k, (recs' j).2.p))) *
                F_aux (((List.finRange (xI₀.2.1.card - J.1.card)).map b_aux) ++
                  ((List.finRange k).flatMap fun j => (recs' j).2.auxModes))) •
              majoranaMonomial J.1 := by
        intro xI₀ recs'
        have hstep_p : ∀ p (hp : p ∈ Finset.range (xI₀.2.1.card + 1)),
            (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial xI₀.2.1)ᴴ * sys.V_site xI₀.1).trace) •
            (((xI₀.2.1.card.factorial : ℂ))⁻¹ •
              ∑ A₀ ∈ (Finset.univ : Finset (Fin xI₀.2.1.card)).powersetCard p,
                ∑ π₀ : Equiv.Perm (Fin xI₀.2.1.card),
                ∑ b₀ : Fin xI₀.2.1.card → MajoranaIdx T k₀,
                  (gradedSign A₀ * ((π₀.sign : ℤ) : ℂ) *
                    (∏ r : Fin xI₀.2.1.card, InsRec.evMat sys (t 0)
                      ((majoranaOrderedList xI₀.2.1)[(π₀ r).1]'(by rw [mol_length]; exact (π₀ r).2)) (b₀ r)) *
                    (((-1 : ℂ) ^ ((xI₀.2.1.card - p) * (∑ j : Fin k, (recs' j).2.p))) *
                      F_aux (finSublist b₀ A₀ᶜ ++
                        ((List.finRange k).flatMap fun j => (recs' j).2.auxModes)))) •
                  (finSublist b₀ A₀).foldr
                    (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1) =
            ∑ J ∈ ((Finset.univ : Finset (MajoranaIdx K k₀)).powersetCard p).attach,
              ∑ b_aux : Fin (xI₀.2.1.card - p) → MajoranaIdx T k₀,
                ((((xI₀.2.1.card - p).factorial : ℂ))⁻¹ *
                  (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial xI₀.2.1)ᴴ * sys.V_site xI₀.1).trace) *
                  (∑ π : Equiv.Perm (Fin xI₀.2.1.card), ((π.sign : ℤ) : ℂ) *
                    (∏ j : Fin p, (InsRec.evMat sys (t 0) * B)
                      ((majoranaOrderedList xI₀.2.1)[(π ⟨j.1, by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp); have := j.2; omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                      ((majoranaOrderedList J.1)[j.1]'(by rw [mol_length, (Finset.mem_powersetCard.mp J.2).2]; exact j.2))) *
                    (∏ j : Fin (xI₀.2.1.card - p), InsRec.evMat sys (t 0)
                      ((majoranaOrderedList xI₀.2.1)[(π ⟨p + j.1, by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp); have := j.2; omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_aux j))) *
                  (((-1 : ℂ) ^ ((xI₀.2.1.card - p) * (∑ j : Fin k, (recs' j).2.p))) *
                    F_aux (((List.finRange (xI₀.2.1.card - p)).map b_aux) ++
                      ((List.finRange k).flatMap fun j => (recs' j).2.auxModes)))) •
                majoranaMonomial J.1 := by
          intro p hp
          have hp_le : p ≤ xI₀.2.1.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          let Fp : (Fin (xI₀.2.1.card - p) → MajoranaIdx T k₀) → ℂ := fun b_aux =>
            ((-1 : ℂ) ^ ((xI₀.2.1.card - p) * (∑ j : Fin k, (recs' j).2.p))) *
              F_aux (((List.finRange (xI₀.2.1.card - p)).map b_aux) ++
                ((List.finRange k).flatMap fun j => (recs' j).2.auxModes))
          have hsub_list : ∀ (A₀ : Finset (Fin xI₀.2.1.card)) (hA₀ : A₀.card = p)
              (b₀ : Fin xI₀.2.1.card → MajoranaIdx T k₀),
              ((List.finRange (xI₀.2.1.card - p)).map fun j =>
                (finSublist b₀ A₀ᶜ)[j.1]'(by
                  rw [finSublist_length, Finset.card_compl, Fintype.card_fin, hA₀]; exact j.2)) =
              finSublist b₀ A₀ᶜ := by
            intro A₀ hA₀ b₀
            apply List.ext_getElem
            · simp [finSublist_length, Finset.card_compl, hA₀]
            · intro i hi1 hi2; simp
          have hcoll_p := single_block_collapse xI₀.2.1 (InsRec.evMat sys (t 0)) B p hp_le Fp
          have hlhs_eq :
              (((xI₀.2.1.card.factorial : ℂ))⁻¹ •
                ∑ A₀ ∈ (Finset.univ : Finset (Fin xI₀.2.1.card)).powersetCard p,
                  ∑ π₀ : Equiv.Perm (Fin xI₀.2.1.card),
                  ∑ b₀ : Fin xI₀.2.1.card → MajoranaIdx T k₀,
                    (gradedSign A₀ * ((π₀.sign : ℤ) : ℂ) *
                      (∏ r : Fin xI₀.2.1.card, InsRec.evMat sys (t 0)
                        ((majoranaOrderedList xI₀.2.1)[(π₀ r).1]'(by rw [mol_length]; exact (π₀ r).2)) (b₀ r)) *
                      (((-1 : ℂ) ^ ((xI₀.2.1.card - p) * (∑ j : Fin k, (recs' j).2.p))) *
                        F_aux (finSublist b₀ A₀ᶜ ++
                          ((List.finRange k).flatMap fun j => (recs' j).2.auxModes)))) •
                    (finSublist b₀ A₀).foldr
                      (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1) =
              ∑ J ∈ ((Finset.univ : Finset (MajoranaIdx K k₀)).powersetCard p).attach,
                ∑ b_aux : Fin (xI₀.2.1.card - p) → MajoranaIdx T k₀,
                  ((((xI₀.2.1.card - p).factorial : ℂ))⁻¹ *
                    (∑ π : Equiv.Perm (Fin xI₀.2.1.card), ((π.sign : ℤ) : ℂ) *
                      (∏ j : Fin p, (InsRec.evMat sys (t 0) * B)
                        ((majoranaOrderedList xI₀.2.1)[(π ⟨j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                        ((majoranaOrderedList J.1)[j.1]'(by rw [mol_length, (Finset.mem_powersetCard.mp J.2).2]; exact j.2))) *
                      (∏ j : Fin (xI₀.2.1.card - p), InsRec.evMat sys (t 0)
                        ((majoranaOrderedList xI₀.2.1)[(π ⟨p + j.1, by omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_aux j))) *
                    Fp b_aux) •
                  majoranaMonomial J.1 := by
            rw [← hcoll_p]; congr 1
            rw [← Finset.sum_attach ((Finset.univ : Finset (Fin xI₀.2.1.card)).powersetCard p)]
            apply Finset.sum_congr rfl; intro A₀ _
            apply Finset.sum_congr rfl; intro π₀ _
            apply Finset.sum_congr rfl; intro b₀ _
            simp only [Fp, hsub_list A₀.1 (Finset.mem_powersetCard.mp A₀.2).2 b₀]
          rw [hlhs_eq, Finset.smul_sum]
          apply Finset.sum_congr rfl; intro J _
          rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro b_aux _
          rw [smul_smul]; congr 1; simp only [Fp]; ring
        have hsum_p :
            (∑ p ∈ Finset.range (xI₀.2.1.card + 1),
              (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial xI₀.2.1)ᴴ * sys.V_site xI₀.1).trace) •
              (((xI₀.2.1.card.factorial : ℂ))⁻¹ •
                ∑ A₀ ∈ (Finset.univ : Finset (Fin xI₀.2.1.card)).powersetCard p,
                  ∑ π₀ : Equiv.Perm (Fin xI₀.2.1.card),
                  ∑ b₀ : Fin xI₀.2.1.card → MajoranaIdx T k₀,
                    (gradedSign A₀ * ((π₀.sign : ℤ) : ℂ) *
                      (∏ r : Fin xI₀.2.1.card, InsRec.evMat sys (t 0)
                        ((majoranaOrderedList xI₀.2.1)[(π₀ r).1]'(by rw [mol_length]; exact (π₀ r).2)) (b₀ r)) *
                      (((-1 : ℂ) ^ ((xI₀.2.1.card - p) * (∑ j : Fin k, (recs' j).2.p))) *
                        F_aux (finSublist b₀ A₀ᶜ ++
                          ((List.finRange k).flatMap fun j => (recs' j).2.auxModes)))) •
                    (finSublist b₀ A₀).foldr
                      (fun a acc => (∑ u : MajoranaIdx K k₀, B a u • majorana u) * acc) 1)) =
            ∑ p ∈ (Finset.range (xI₀.2.1.card + 1)).attach,
              ∑ J ∈ ((Finset.univ : Finset (MajoranaIdx K k₀)).powersetCard p.1).attach,
                ∑ b_aux : Fin (xI₀.2.1.card - p.1) → MajoranaIdx T k₀,
                  ((((xI₀.2.1.card - p.1).factorial : ℂ))⁻¹ *
                    (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial xI₀.2.1)ᴴ * sys.V_site xI₀.1).trace) *
                    (∑ π : Equiv.Perm (Fin xI₀.2.1.card), ((π.sign : ℤ) : ℂ) *
                      (∏ j : Fin p.1, (InsRec.evMat sys (t 0) * B)
                        ((majoranaOrderedList xI₀.2.1)[(π ⟨j.1, by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp p.2); have := j.2; omega⟩).1]'(by rw [mol_length]; exact (π _).2))
                        ((majoranaOrderedList J.1)[j.1]'(by rw [mol_length, (Finset.mem_powersetCard.mp J.2).2]; exact j.2))) *
                      (∏ j : Fin (xI₀.2.1.card - p.1), InsRec.evMat sys (t 0)
                        ((majoranaOrderedList xI₀.2.1)[(π ⟨p.1 + j.1, by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp p.2); have := j.2; omega⟩).1]'(by rw [mol_length]; exact (π _).2)) (b_aux j))) *
                    (((-1 : ℂ) ^ ((xI₀.2.1.card - p.1) * (∑ j : Fin k, (recs' j).2.p))) *
                      F_aux (((List.finRange (xI₀.2.1.card - p.1)).map b_aux) ++
                        ((List.finRange k).flatMap fun j => (recs' j).2.auxModes)))) •
                  majoranaMonomial J.1 := by
          rw [← Finset.sum_attach (Finset.range (xI₀.2.1.card + 1))]
          exact Finset.sum_congr rfl fun p _ => hstep_p p.1 p.2
        rw [hsum_p]
        symm
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun J : {J : Finset (MajoranaIdx K k₀) // J.card ≤ xI₀.2.1.card} => J.1.card)
          (t := Finset.range (xI₀.2.1.card + 1)) (fun J _ => Finset.mem_range.mpr (Nat.lt_succ_of_le J.2))]
        rw [← Finset.sum_attach (Finset.range (xI₀.2.1.card + 1))]
        apply Finset.sum_congr rfl; intro p _
        have hp_le : p.1 ≤ xI₀.2.1.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp p.2)
        refine Finset.sum_bij (fun J hJ => ⟨J.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hJ).2⟩⟩)
          (fun _ _ => Finset.mem_attach _ _)
          (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
          (fun J _ => ⟨⟨J.1, (Finset.mem_powersetCard.mp J.2).2.le.trans hp_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp J.2).2⟩, Subtype.ext rfl⟩)
          ?_
        intro J hJ
        have hJp : J.1.card = p.1 := (Finset.mem_filter.mp hJ).2
        rcases J with ⟨J₀, hJle⟩; dsimp only at hJp ⊢
        rcases p with ⟨p₀, hp₀⟩; dsimp only at hJp ⊢; subst hJp
        apply Finset.sum_congr rfl; intro b_aux _
        unfold InsRec.coeff; congr 1; ring
      simp_rw [hcoll]
      symm
      let eRec := piFinSuccAbove0 (fun _ : Fin (k + 1) => Σ x : T, InsRec T K k₀ r x)
      rw [← Equiv.sum_comp eRec.symm, Fintype.sum_prod_type]
      let splitRec0 : (Σ x : T, InsRec T K k₀ r x) ≃
          (Σ xI : T_xI, Σ J : {J : Finset (MajoranaIdx K k₀) // J.card ≤ xI.2.1.card},
            (Fin (xI.2.1.card - J.1.card) → MajoranaIdx T k₀)) :=
        { toFun := fun ⟨x, ⟨I, ⟨J, b⟩⟩⟩ => ⟨⟨x, I⟩, ⟨J, b⟩⟩
          invFun := fun ⟨⟨x, I⟩, ⟨J, b⟩⟩ => ⟨x, ⟨I, ⟨J, b⟩⟩⟩
          left_inv := fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      rw [← Equiv.sum_comp splitRec0.symm, Fintype.sum_sigma]
      apply Finset.sum_congr rfl; intro xI₀ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro recs' _
      rw [Fintype.sum_sigma, Finset.sum_mul, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro J _
      rw [Finset.sum_mul, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro b_aux _
      rw [Matrix.smul_mul, smul_smul]
      let r₀ : Σ x : T, InsRec T K k₀ r x := ⟨xI₀.1, ⟨xI₀.2, ⟨J, b_aux⟩⟩⟩
      have hIS : interSign (eRec.symm (r₀, recs')) =
          ((-1 : ℂ) ^ ((xI₀.2.1.card - J.1.card) * ∑ j : Fin k, (recs' j).2.p)) * interSign recs' := by
        unfold interSign
        rw [← pow_add]; congr 1
        rw [Fin.sum_univ_succ]
        have hhead : (∑ b : Fin (k + 1), if (0 : Fin (k + 1)) < b then (eRec.symm (r₀, recs') 0).2.q * (eRec.symm (r₀, recs') b).2.p else 0) =
            (xI₀.2.1.card - J.1.card) * ∑ j : Fin k, (recs' j).2.p := by
          rw [Fin.sum_univ_succ, Finset.mul_sum]
          simp only [lt_self_iff_false, ↓reduceIte, zero_add]
          apply Finset.sum_congr rfl; intro j _
          rw [if_pos (Fin.succ_pos j)]
          rfl
        have htail : (∑ a : Fin k, ∑ b : Fin (k + 1), if a.succ < b then (eRec.symm (r₀, recs') a.succ).2.q * (eRec.symm (r₀, recs') b).2.p else 0) =
            ∑ a : Fin k, ∑ b : Fin k, if a < b then (recs' a).2.q * (recs' b).2.p else 0 := by
          apply Finset.sum_congr rfl; intro a _
          rw [Fin.sum_univ_succ]
          simp only [Fin.not_lt_zero, ↓reduceIte, zero_add, Fin.succ_lt_succ_iff]
          apply Finset.sum_congr rfl; intro b _; rfl
        rw [hhead, htail]
      have hprod : (∏ j : Fin (k + 1), (eRec.symm (r₀, recs') j).2.coeff sys B (eRec.symm (r₀, recs') j).1 (t j)) =
          r₀.2.coeff sys B r₀.1 (t 0) * ∏ j : Fin k, (recs' j).2.coeff sys B (recs' j).1 (t j.succ) := by
        rw [Fin.prod_univ_succ]; rfl
      have hflat : ((List.finRange (k + 1)).flatMap fun j => (eRec.symm (r₀, recs') j).2.auxModes) =
          ((List.finRange (xI₀.2.1.card - J.1.card)).map b_aux) ++
            ((List.finRange k).flatMap fun j => (recs' j).2.auxModes) := by
        rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]; rfl
      have hfold : ((List.finRange (k + 1)).foldr (fun j acc => (eRec.symm (r₀, recs') j).2.physOp * acc) 1) =
          majoranaMonomial J.1 * ((List.finRange k).foldr (fun j acc => (recs' j).2.physOp * acc) 1) := by
        rw [List.finRange_succ, List.foldr_cons, List.foldr_map]; rfl
      change (interSign (eRec.symm (r₀, recs')) *
          (∏ j : Fin (k + 1), (eRec.symm (r₀, recs') j).2.coeff sys B (eRec.symm (r₀, recs') j).1 (t j)) *
          F_aux ((List.finRange (k + 1)).flatMap fun j => (eRec.symm (r₀, recs') j).2.auxModes)) •
          ((List.finRange (k + 1)).foldr (fun j acc => (eRec.symm (r₀, recs') j).2.physOp * acc) 1) = _
      rw [hIS, hprod, hflat, hfold]
      congr 1; ring
  have hProd_exp :
      ((List.finRange m).foldr (fun j acc => V_ev (s j) * acc) 1) =
      ∑ xI : (j : Fin m) → Σ x : T, {I : Finset (MajoranaIdx T k₀) // I ⊆ modesOf T k₀ (l1Ball T r x.1) ∧ Even I.card},
        ∑ πs : (j : Fin m) → Equiv.Perm (Fin (xI j).2.1.card),
        ∑ bs : (j : Fin m) → (Fin (xI j).2.1.card → MajoranaIdx T k₀),
          (∏ j : Fin m, (((xI j).2.1.card.factorial : ℂ))⁻¹ *
            (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial (xI j).2.1)ᴴ * sys.V_site (xI j).1).trace) *
            (((πs j).sign : ℤ) : ℂ) *
            ∏ r : Fin (xI j).2.1.card, InsRec.evMat sys (s j)
              ((majoranaOrderedList (xI j).2.1)[((πs j) r).1]'(by rw [mol_length]; exact ((πs j) r).2)) (bs j r)) •
          (((List.finRange m).flatMap fun j => (List.finRange (xI j).2.1.card).map (bs j)).foldr
            (fun a acc => majorana a * acc) 1) := by
    have hfold_app : ∀ (l₁ l₂ : List (MajoranaIdx T k₀)),
        (l₁ ++ l₂).foldr (fun a acc => majorana a * acc) 1 =
        l₁.foldr (fun a acc => majorana a * acc) 1 * l₂.foldr (fun a acc => majorana a * acc) 1 := fun l₁ l₂ => by
      induction l₁ with | nil => simp | cons a tl iht => simp [iht, Matrix.mul_assoc]
    have hgen : ∀ (k : ℕ) (t : Fin k → ℝ),
        ((List.finRange k).foldr (fun j acc => V_ev (t j) * acc) 1) =
        ∑ xI : (j : Fin k) → Σ x : T, {I : Finset (MajoranaIdx T k₀) // I ⊆ modesOf T k₀ (l1Ball T r x.1) ∧ Even I.card},
          ∑ πs : (j : Fin k) → Equiv.Perm (Fin (xI j).2.1.card),
          ∑ bs : (j : Fin k) → (Fin (xI j).2.1.card → MajoranaIdx T k₀),
            (∏ j : Fin k, (((xI j).2.1.card.factorial : ℂ))⁻¹ *
              (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial (xI j).2.1)ᴴ * sys.V_site (xI j).1).trace) *
              (((πs j).sign : ℤ) : ℂ) *
              ∏ r : Fin (xI j).2.1.card, InsRec.evMat sys (t j)
                ((majoranaOrderedList (xI j).2.1)[((πs j) r).1]'(by rw [mol_length]; exact ((πs j) r).2)) (bs j r)) •
            (((List.finRange k).flatMap fun j => (List.finRange (xI j).2.1.card).map (bs j)).foldr
              (fun a acc => majorana a * acc) 1) := by
      intro k; induction k with
      | zero => intro t; simp [Fintype.sum_unique]
      | succ k ihk =>
        intro t
        rw [List.finRange_succ, List.foldr_cons, List.foldr_map, ihk (fun j => t j.succ), hVev_exp (t 0)]
        let T_xI := Σ x : T, {I : Finset (MajoranaIdx T k₀) // I ⊆ modesOf T k₀ (l1Ball T r x.1) ∧ Even I.card}
        let eXI := piFinSuccAbove0 (fun _ : Fin (k + 1) => T_xI)
        symm
        rw [← Equiv.sum_comp eXI.symm, Fintype.sum_prod_type]
        rw [Fintype.sum_sigma]
        conv_rhs => simp only [Matrix.sum_mul, Matrix.smul_mul]
        apply Finset.sum_congr rfl; intro x₀ _
        apply Finset.sum_congr rfl; intro I₀ _
        let xI₀ : T_xI := ⟨x₀, I₀⟩
        conv_rhs =>
          simp only [Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, smul_smul]
          enter [2, π₀]; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro xI' _
        let eπ := piFinSuccAbove0 (fun j : Fin (k + 1) => Equiv.Perm (Fin (eXI.symm (xI₀, xI') j).2.1.card))
        let eb := piFinSuccAbove0 (fun j : Fin (k + 1) => Fin (eXI.symm (xI₀, xI') j).2.1.card → MajoranaIdx T k₀)
        rw [← Equiv.sum_comp eπ.symm, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro π₀ _
        conv_lhs => enter [2, πs']; rw [← Equiv.sum_comp eb.symm, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b₀ _
        apply Finset.sum_congr rfl; intro πs' _
        apply Finset.sum_congr rfl; intro bs' _
        rw [List.flatMap_cons, List.flatMap_map, hfold_app, Fin.prod_univ_succ]
        congr 1
        change ((((I₀.1.card.factorial : ℂ))⁻¹ *
            (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial I₀.1)ᴴ * sys.V_site x₀).trace) *
            ((π₀.sign : ℤ) : ℂ) *
            (∏ r : Fin I₀.1.card, InsRec.evMat sys (t 0)
              ((majoranaOrderedList I₀.1)[(π₀ r).1]'(by rw [mol_length]; exact (π₀ r).2)) (b₀ r))) *
            (∏ j : Fin k, (((xI' j).2.1.card.factorial : ℂ))⁻¹ *
              (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial (xI' j).2.1)ᴴ * sys.V_site (xI' j).1).trace) *
              (((πs' j).sign : ℤ) : ℂ) *
              ∏ r : Fin (xI' j).2.1.card, InsRec.evMat sys (t j.succ)
                ((majoranaOrderedList (xI' j).2.1)[((πs' j) r).1]'(by rw [mol_length]; exact ((πs' j) r).2)) (bs' j r))) = _
        ring_nf; rfl
    exact hgen m s
  rw [hProd_exp]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hFPT_sum : ∀ {α : Type} (S : Finset α) (f : α → ClOp T k₀),
      fermPartialTrace hKT (∑ a ∈ S, f a) = ∑ a ∈ S, fermPartialTrace hKT (f a) := by
    intro α S f
    unfold fermPartialTrace
    rw [← Finset.smul_sum]; congr 1
    simp only [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
  have hFPT_smul : ∀ (c : ℂ) (X : ClOp T k₀), fermPartialTrace hKT (c • X) = c • fermPartialTrace hKT X := by
    intro c X; unfold fermPartialTrace
    rw [smul_comm]; congr 1
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_smul, Finset.smul_sum]
  simp_rw [hFPT_sum, hFPT_smul]
  have hDil := fun L : List (MajoranaIdx T k₀) => stinespring_dilation_list hKT hβ sys L
  have hsum_dil :
      (∑ xI : (j : Fin m) → Σ x : T, {I : Finset (MajoranaIdx T k₀) // I ⊆ modesOf T k₀ (l1Ball T r x.1) ∧ Even I.card},
        ∑ πs : (j : Fin m) → Equiv.Perm (Fin (xI j).2.1.card),
        ∑ bs : (j : Fin m) → (Fin (xI j).2.1.card → MajoranaIdx T k₀),
          (∏ j : Fin m, (((xI j).2.1.card.factorial : ℂ))⁻¹ *
            (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial (xI j).2.1)ᴴ * sys.V_site (xI j).1).trace) *
            (((πs j).sign : ℤ) : ℂ) *
            ∏ r : Fin (xI j).2.1.card, InsRec.evMat sys (s j)
              ((majoranaOrderedList (xI j).2.1)[((πs j) r).1]'(by rw [mol_length]; exact ((πs j) r).2)) (bs j r)) •
          fermPartialTrace hKT (Ω₀ *
            (((List.finRange m).flatMap fun j => (List.finRange (xI j).2.1.card).map (bs j)).foldr
              (fun a acc => majorana a * acc) 1) * Ω₀)) =
      ∑ xI : (j : Fin m) → Σ x : T, {I : Finset (MajoranaIdx T k₀) // I ⊆ modesOf T k₀ (l1Ball T r x.1) ∧ Even I.card},
        ∑ πs : (j : Fin m) → Equiv.Perm (Fin (xI j).2.1.card),
        ∑ bs : (j : Fin m) → (Fin (xI j).2.1.card → MajoranaIdx T k₀),
          (∏ j : Fin m, (((xI j).2.1.card.factorial : ℂ))⁻¹ *
            (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial (xI j).2.1)ᴴ * sys.V_site (xI j).1).trace) *
            (((πs j).sign : ℤ) : ℂ) *
            ∏ r : Fin (xI j).2.1.card, InsRec.evMat sys (s j)
              ((majoranaOrderedList (xI j).2.1)[((πs j) r).1]'(by rw [mol_length]; exact ((πs j) r).2)) (bs j r)) •
          ((gibbsUnnorm β sys.H0).trace • (CFC.sqrt ρK₀ *
            dilationOp B C ((List.finRange m).flatMap fun j => (List.finRange (xI j).2.1.card).map (bs j)) *
            CFC.sqrt ρK₀)) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      congrArg (_ • ·) (hDil _)
  rw [hsum_dil]
  have hRHS_pull :
      (gibbsUnnorm β sys.H0).trace • (CFC.sqrt ρK₀ *
        (∑ recs : Fin m → Σ x : T, InsRec T K k₀ r x,
          (interSign recs * (∏ j : Fin m, (recs j).2.coeff sys B (recs j).1 (s j)) *
            pfaffianList C (((List.finRange m).flatMap fun j => (recs j).2.auxModes).map fun a => Pi.single a (1 : ℂ))) •
          ((List.finRange m).foldr (fun j acc => (recs j).2.physOp * acc) 1)) *
        CFC.sqrt ρK₀) =
      (gibbsUnnorm β sys.H0).trace • (CFC.sqrt ρK₀ *
        (∑ xI : (j : Fin m) → Σ x : T, {I : Finset (MajoranaIdx T k₀) // I ⊆ modesOf T k₀ (l1Ball T r x.1) ∧ Even I.card},
          ∑ πs : (j : Fin m) → Equiv.Perm (Fin (xI j).2.1.card),
          ∑ bs : (j : Fin m) → (Fin (xI j).2.1.card → MajoranaIdx T k₀),
            (∏ j : Fin m, (((xI j).2.1.card.factorial : ℂ))⁻¹ *
              (((2 : ℂ) ^ (k₀ * T.card))⁻¹ * ((majoranaMonomial (xI j).2.1)ᴴ * sys.V_site (xI j).1).trace) *
              (((πs j).sign : ℤ) : ℂ) *
              ∏ r : Fin (xI j).2.1.card, InsRec.evMat sys (s j)
                ((majoranaOrderedList (xI j).2.1)[((πs j) r).1]'(by rw [mol_length]; exact ((πs j) r).2)) (bs j r)) •
            dilationOp B C ((List.finRange m).flatMap fun j => (List.finRange (xI j).2.1.card).map (bs j))) *
        CFC.sqrt ρK₀) := by
    congr 2; congr 1
    exact (hStepB m s (fun l => pfaffianList C (l.map fun a => Pi.single a (1 : ℂ)))).symm
  have hRHS_exp :
      (gibbsUnnorm β sys.H0).trace •
        (∑ recs : Fin m → Σ x : T, InsRec T K k₀ r x,
          (interSign recs * (∏ j : Fin m, (recs j).2.coeff sys B (recs j).1 (s j)) *
            pfaffianList C (((List.finRange m).flatMap fun j => (recs j).2.auxModes).map fun a => Pi.single a (1 : ℂ))) •
          (CFC.sqrt ρK₀ * ((List.finRange m).foldr (fun j acc => (recs j).2.physOp * acc) 1) * CFC.sqrt ρK₀)) =
      (gibbsUnnorm β sys.H0).trace • (CFC.sqrt ρK₀ *
        (∑ recs : Fin m → Σ x : T, InsRec T K k₀ r x,
          (interSign recs * (∏ j : Fin m, (recs j).2.coeff sys B (recs j).1 (s j)) *
            pfaffianList C (((List.finRange m).flatMap fun j => (recs j).2.auxModes).map fun a => Pi.single a (1 : ℂ))) •
          ((List.finRange m).foldr (fun j acc => (recs j).2.physOp * acc) 1)) *
        CFC.sqrt ρK₀) := by
    congr 1
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hRHS_exp, hRHS_pull]
  conv_rhs => simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro xI _
  apply Finset.sum_congr rfl; intro πs _
  apply Finset.sum_congr rfl; intro bs _
  rw [smul_comm]

end PerturbedThermalTriviality
