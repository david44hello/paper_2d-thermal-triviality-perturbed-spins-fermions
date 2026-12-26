-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PerturbedThermalTriviality.Proofs.C5_BlockingAssembly

/-!
# Gaussian gauge for the thermal cut in Lemma C.3

The variance-two Gaussian gives the unitary generator at z = 0. Multiplication
by a phase and a constant gives the shifted kernel at z = 1/2. We evaluate the
generator also at zero energy gap, so degenerate eigenspaces are allowed.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

noncomputable def qbpKernel (z t : ℝ) : ℂ :=
  (Real.exp (z ^ 2 / 4) : ℂ) * (gaussianDensity (Real.sqrt 2) t : ℂ) *
    Complex.exp (Complex.I * ((z / 2 : ℝ) : ℂ) * (t : ℂ))

lemma continuous_qbpKernel (z : ℝ) : Continuous (qbpKernel z) := by
  have hp := continuous_gaussianDensity (Real.sqrt 2)
  unfold qbpKernel
  exact (continuous_const.mul (Complex.continuous_ofReal.comp hp)).mul (by fun_prop)

private lemma norm_phase (x t : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (Complex.I * (x : ℂ) * (t : ℂ)).re = 0 by simp, Real.exp_zero]

lemma norm_qbpKernel (z t : ℝ) :
    ‖qbpKernel z t‖ = Real.exp (z ^ 2 / 4) * gaussianDensity (Real.sqrt 2) t := by
  rw [qbpKernel, norm_mul, norm_phase, mul_one, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (gaussianDensity_nonneg (by positivity) _)]

lemma integrable_qbpKernel (z : ℝ) : Integrable (qbpKernel z) := by
  rw [← integrable_norm_iff (continuous_qbpKernel z).aestronglyMeasurable]
  simp_rw [norm_qbpKernel]
  exact (integrable_gaussianDensity (by positivity)).const_mul _

lemma integrable_qbpKernel_moment (z : ℝ) :
    Integrable (fun t : ℝ => ‖qbpKernel z t‖ * |t|) := by
  simp_rw [norm_qbpKernel, mul_assoc]
  exact (integrable_gaussianDensity_mul_abs (by positivity)).const_mul _

/-- The Fourier transform of the shifted kernel is exp(-E² - z E). -/
theorem integral_qbpKernel_phase (z E : ℝ) :
    ∫ t : ℝ, qbpKernel z t * Complex.exp (Complex.I * (E : ℂ) * (t : ℂ)) =
      (Real.exp (-E ^ 2 - z * E) : ℂ) := by
  have h : ∀ t : ℝ, qbpKernel z t * Complex.exp (Complex.I * (E : ℂ) * (t : ℂ)) =
      (Real.exp (z ^ 2 / 4) : ℂ) * ((gaussianDensity (Real.sqrt 2) t : ℂ) *
        Complex.exp (Complex.I * ((z / 2 + E : ℝ) : ℂ) * (t : ℂ))) := by
    intro t
    rw [qbpKernel, mul_assoc, ← Complex.exp_add, mul_assoc, Complex.ofReal_add,
      mul_add, add_mul]
  simp_rw [h]
  rw [integral_const_mul, integral_gaussianDensity_cexp (by positivity),
    ← Complex.ofReal_mul, ← Real.exp_add, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2
  ring

lemma integral_qbpKernel (z : ℝ) : ∫ t : ℝ, qbpKernel z t = 1 := by
  simpa using integral_qbpKernel_phase z 0

private lemma integrable_qbpKernel_phase (z E : ℝ) :
    Integrable (fun t : ℝ => qbpKernel z t * Complex.exp (Complex.I * (E : ℂ) * (t : ℂ))) := by
  refine (integrable_qbpKernel z).norm.mono'
    ((continuous_qbpKernel z).mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_mul, norm_phase, mul_one]

/-- The diagonal multiplier is the derivative of the Fourier transform at zero. -/
lemma integral_qbpKernel_first_moment (z : ℝ) :
    Complex.I * (∫ t : ℝ, qbpKernel z t * (t : ℂ)) = -(z : ℂ) := by
  let F := fun x t : ℝ => qbpKernel z t * Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))
  let dF := fun x t : ℝ => F x t * (Complex.I * (t : ℂ))
  have hd : ∀ t x, HasDerivAt (fun y => F y t) (dF x t) x := by
    intro t x
    have hc : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
    have he := (((hc.const_mul Complex.I).mul_const (t : ℂ)).cexp).const_mul (qbpKernel z t)
    simpa only [F, dF, mul_one, mul_assoc] using he
  have hb : ∀ t x, ‖dF x t‖ ≤ ‖qbpKernel z t‖ * |t| := by
    intro t x
    simp only [dF, F, norm_mul, norm_phase, Complex.norm_I, mul_one, one_mul,
      Complex.norm_real, Real.norm_eq_abs, le_refl]
  have hm : Continuous (dF 0) := by
    exact (((continuous_qbpKernel z).mul (by fun_prop)).mul (by fun_prop))
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := dF) (x₀ := (0 : ℝ)) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun x => (integrable_qbpKernel_phase z x).aestronglyMeasurable)
    (integrable_qbpKernel_phase z 0) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t x _ => hb t x) (integrable_qbpKernel_moment z)
    (Filter.Eventually.of_forall fun t x _ => hd t x)).2
  have hval : (fun x => ∫ t : ℝ, F x t) = fun x => (Real.exp (-x ^ 2 - z * x) : ℂ) :=
    funext (integral_qbpKernel_phase z)
  have hval' : HasDerivAt (fun x : ℝ => (Real.exp (-x ^ 2 - z * x) : ℂ)) (-(z : ℂ)) 0 := by
    have hid := hasDerivAt_id' (0 : ℝ)
    have hexp := (((hid.pow 2).neg.sub (hid.const_mul z)).exp)
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hexp
  rw [hval] at hder
  have hzero : dF 0 = fun t : ℝ => Complex.I * (qbpKernel z t * (t : ℂ)) := by
    funext t
    simp [dF, F]
    ring
  rw [← integral_const_mul, ← hzero]
  exact hder.unique hval'

/-- Real-time primitive of a phase. This form avoids division by the energy gap. -/
private lemma qbp_phase_primitive (E t : ℝ) :
    (E : ℂ) * (Complex.I * ∫ u in (0 : ℝ)..t,
      Complex.exp (Complex.I * (E : ℂ) * (u : ℂ))) =
      Complex.exp (Complex.I * (E : ℂ) * (t : ℂ)) - 1 := by
  let f := fun u : ℝ => Complex.exp (Complex.I * (E : ℂ) * (u : ℂ))
  have hd : ∀ u, HasDerivAt f ((E : ℂ) * (Complex.I * f u)) u := by
    intro u
    have hu : HasDerivAt (fun v : ℝ => (v : ℂ)) (1 : ℂ) u := Complex.ofRealCLM.hasDerivAt
    convert (hu.const_mul (Complex.I * (E : ℂ))).cexp using 1
    unfold f
    ring
  have hc : Continuous (fun u => (E : ℂ) * (Complex.I * f u)) := by unfold f; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hc.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  simpa only [f, Complex.ofReal_zero, mul_zero, Complex.exp_zero] using hftc

/-- Gaussian-gauge multiplier, including the whole zero-gap eigenspace. -/
theorem integral_qbpKernel_primitive (z E : ℝ) :
    Complex.I * (∫ t : ℝ, qbpKernel z t *
      (∫ u in (0 : ℝ)..t, Complex.exp (Complex.I * (E : ℂ) * (u : ℂ)))) =
      if E = 0 then -(z : ℂ) else ((Real.exp (-E ^ 2 - z * E) : ℂ) - 1) / E := by
  by_cases hE : E = 0
  · subst E
    simpa only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one, ↓reduceIte]
      using integral_qbpKernel_first_moment z
  rw [ite_eq_right hE, eq_div_iff (Complex.ofReal_ne_zero.mpr hE), mul_comm _ (E : ℂ),
    ← integral_const_mul, ← integral_const_mul]
  have h : ∀ t : ℝ, (E : ℂ) * (Complex.I * (qbpKernel z t *
      (∫ u in (0 : ℝ)..t, Complex.exp (Complex.I * (E : ℂ) * (u : ℂ))))) =
      qbpKernel z t * Complex.exp (Complex.I * (E : ℂ) * (t : ℂ)) - qbpKernel z t := by
    intro t
    rw [mul_left_comm Complex.I (qbpKernel z t), mul_left_comm (E : ℂ) (qbpKernel z t),
      qbp_phase_primitive, mul_sub, mul_one]
  simp_rw [h]
  rw [integral_sub (integrable_qbpKernel_phase z E) (integrable_qbpKernel z),
    integral_qbpKernel_phase, integral_qbpKernel]

section Operators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def qbpOrbit (H V : Matrix ι ι ℂ) (u : ℝ) : Matrix ι ι ℂ :=
  matExp ((Complex.I * (u : ℂ)) • H) * V * (matExp ((Complex.I * (u : ℂ)) • H))ᴴ

noncomputable def qbpAverage (z : ℝ) (H V : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∫ t : ℝ, qbpKernel z t • (∫ u in (0 : ℝ)..t, qbpOrbit H V u)

noncomputable def qbpGenerator (z : ℝ) (H V : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Complex.I • qbpAverage z H V

lemma continuous_qbpOrbit (H V : Matrix ι ι ℂ) : Continuous (qbpOrbit H V) :=
  ((continuous_matExp_i_smul H).mul continuous_const).mul
    (continuous_star.comp (continuous_matExp_i_smul H))

lemma qbpIntegrand_bound (z : ℝ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (V : Matrix ι ι ℂ) (t : ℝ) :
    ‖qbpKernel z t • (∫ u in (0 : ℝ)..t, qbpOrbit H V u)‖ ≤
      ‖qbpKernel z t‖ * |t| * opNorm V := by
  rw [norm_smul, mul_assoc, mul_comm |t|]
  exact mul_le_mul_of_nonneg_left (opNorm_hw_inner_le hH V t) (norm_nonneg _)

lemma integrable_qbpIntegrand (z : ℝ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (V : Matrix ι ι ℂ) :
    Integrable (fun t : ℝ => qbpKernel z t • (∫ u in (0 : ℝ)..t, qbpOrbit H V u)) := by
  have hp := intervalIntegral.continuous_primitive
    (fun a b => (continuous_qbpOrbit H V).intervalIntegrable (μ := volume) a b) 0
  exact ((integrable_qbpKernel_moment z).mul_const (opNorm V)).mono'
    ((continuous_qbpKernel z).smul hp).aestronglyMeasurable
    (Filter.Eventually.of_forall (qbpIntegrand_bound z hH V))

private lemma qbp_continuous_exp : Continuous (matExp (ι := ι)) := by
  unfold matExp
  rw [← continuousOn_univ, ← Metric.eball_top_eq_univ (0 : Matrix ι ι ℂ),
    ← NormedSpace.expSeries_radius_eq_top ℂ (Matrix ι ι ℂ)]
  exact NormedSpace.continuousOn_exp

lemma continuous_qbpAverage (z : ℝ) {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H)
    (hHerm : ∀ s, (H s).IsHermitian) (V : Matrix ι ι ℂ) :
    Continuous (fun s => qbpAverage z (H s) V) := by
  have hc : Continuous (Function.uncurry (fun s u => qbpOrbit (H s) V u)) := by
    have he : Continuous (fun p : ℝ × ℝ => matExp ((Complex.I * (p.2 : ℂ)) • H p.1)) :=
      qbp_continuous_exp.comp (by fun_prop :
        Continuous (fun p : ℝ × ℝ => (Complex.I * (p.2 : ℂ)) • H p.1))
    exact (he.mul continuous_const).mul (continuous_star.comp he)
  refine continuous_of_dominated
    (F := fun s t => qbpKernel z t • (∫ u in (0 : ℝ)..t, qbpOrbit (H s) V u))
    (fun s => (integrable_qbpIntegrand z (hHerm s) V).aestronglyMeasurable)
    (fun s => Filter.Eventually.of_forall (qbpIntegrand_bound z (hHerm s) V))
    ((integrable_qbpKernel_moment z).mul_const (opNorm V)) ?_
  filter_upwards with t
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc 0 t).const_smul (qbpKernel z t)

lemma qbpAverage_zero_isHermitian {H V : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hV : V.IsHermitian) : (qbpAverage 0 H V).IsHermitian := by
  let adj : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A => by
        simp only [RingHom.id_apply, ← Complex.coe_smul, Matrix.conjTranspose_smul,
          Complex.star_def, Complex.conj_ofReal]
      cont := continuous_star }
  change adj (qbpAverage 0 H V) = qbpAverage 0 H V
  unfold qbpAverage
  rw [← adj.integral_comp_comm (integrable_qbpIntegrand 0 hH V)]
  apply integral_congr_ae
  filter_upwards with t
  change (qbpKernel 0 t • _)ᴴ = _
  have hk : star (qbpKernel 0 t) = qbpKernel 0 t := by simp [qbpKernel]
  rw [Matrix.conjTranspose_smul, hk]
  congr 1
  change adj (∫ u in (0 : ℝ)..t, qbpOrbit H V u) = _
  rw [← adj.intervalIntegral_comp_comm ((continuous_qbpOrbit H V).intervalIntegrable 0 t)]
  apply intervalIntegral.integral_congr; intro u _
  change (qbpOrbit H V u)ᴴ = _
  simp only [qbpOrbit, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hV.eq, Matrix.mul_assoc]

lemma qbpGenerator_isParityEven {Λ : Finset Site} {k₀ : ℕ}
    (z : ℝ) {H V : ClOp Λ k₀} (hHerm : H.IsHermitian)
    (hH : IsParityEven H) (hV : IsParityEven V) : IsParityEven (qbpGenerator z H V) := by
  apply isParityEven_smul
  let L : ClOp Λ k₀ →L[ℝ] ClOp Λ k₀ :=
    { toFun := fun X => parityOp * X
      map_add' := fun A B => Matrix.mul_add _ A B
      map_smul' := fun r A => by simp
      cont := continuous_const.mul continuous_id }
  let R : ClOp Λ k₀ →L[ℝ] ClOp Λ k₀ :=
    { toFun := fun X => X * parityOp
      map_add' := fun A B => Matrix.add_mul A B _
      map_smul' := fun r A => by simp
      cont := continuous_id.mul continuous_const }
  change L (qbpAverage z H V) = R (qbpAverage z H V)
  unfold qbpAverage
  have hi := integrable_qbpIntegrand z hHerm V
  rw [← L.integral_comp_comm hi, ← R.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with t
  change parityOp * (qbpKernel z t • _) = (qbpKernel z t • _) * parityOp
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  change L (∫ u in (0 : ℝ)..t, qbpOrbit H V u) = R (∫ u in (0 : ℝ)..t, qbpOrbit H V u)
  have hc := (continuous_qbpOrbit H V).intervalIntegrable (μ := volume) 0 t
  rw [← L.intervalIntegral_comp_comm hc, ← R.intervalIntegral_comp_comm hc]
  apply intervalIntegral.integral_congr; intro u _
  have he : IsParityEven (matExp ((Complex.I * (u : ℂ)) • H)) :=
    commute_matExp_of_commute (isParityEven_smul _ hH)
  exact isParityEven_mul (isParityEven_mul he hV) (isParityEven_conjTranspose he)

end Operators

section Duhamel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def expStep (A : Matrix ι ι ℂ) (u : ℝ) :=
  matExp ((u : ℂ) • A)

private noncomputable def expVariation (A B : Matrix ι ι ℂ) :=
  ∫ u in (0 : ℝ)..1, expStep A (1 - u) * B * expStep A u

/-- Differentiate a matrix exponential along an arbitrary affine line. -/
private lemma hasDerivAt_exp_affine (A B : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (fun x : ℝ => matExp (A + (x : ℂ) • B))
      (expVariation (A + (s : ℂ) • B) B) s := by
  let M := fun x : ℝ => A + (x : ℂ) • B
  let F := fun h u : ℝ => expStep (M (s + h)) (1 - u) * B * expStep (M s) u
  have hc : Continuous (Function.uncurry F) := by
    have hleft : Continuous (fun p : ℝ × ℝ => expStep (M (s + p.1)) (1 - p.2)) :=
      qbp_continuous_exp.comp (show Continuous (fun p : ℝ × ℝ =>
        ((1 - p.2 : ℝ) : ℂ) • M (s + p.1)) by unfold M; fun_prop)
    have hright : Continuous (fun p : ℝ × ℝ => expStep (M s) p.2) :=
      qbp_continuous_exp.comp (show Continuous (fun p : ℝ × ℝ => (p.2 : ℂ) • M s) by fun_prop)
    exact (hleft.mul continuous_const).mul hright
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc 0 1
  have hstep (h : ℝ) : matExp (M (s + h)) - matExp (M s) =
      h • (∫ u in (0 : ℝ)..1, F h u) := by
    have hd := timeOrderedExp_sub_duhamel (D₁ := fun _ => M (s + h)) (D₂ := fun _ => M s)
      continuous_const continuous_const 0 1
    have hdiff : M (s + h) - M s = h • B := by
      simp only [M, Complex.ofReal_add, add_smul, ← Complex.coe_smul]
      abel
    simp only [timeOrderedExp_const, sub_zero, Complex.ofReal_one, one_smul,
      hdiff, mul_smul_comm, smul_mul_assoc, intervalIntegral.integral_smul] at hd
    exact hd
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have ht := (hint.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have hzero : (∫ u in (0 : ℝ)..1, F 0 u) = expVariation (M s) B := by
    simp only [F, add_zero, expVariation]
  rw [hzero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  change (∫ u in (0 : ℝ)..1, F h u) = h⁻¹ • (matExp (M (s + h)) - matExp (M s))
  rw [hstep, inv_smul_smul₀ (show h ≠ 0 from hh)]

end Duhamel

section Eigenbasis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def qbpEntry (U : Matrix ι ι ℂ) (i j : ι) : Matrix ι ι ℂ →L[ℂ] ℂ :=
  { toFun := fun X => (Uᴴ * X * U) i j
    map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    map_smul' := fun c X => by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_apply]
    cont := by
      have hentry : Continuous (fun X : Matrix ι ι ℂ => X i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact hentry.comp (show Continuous (fun X : Matrix ι ι ℂ => Uᴴ * X * U) by fun_prop) }

private lemma qbpEntry_ext {U A B : Matrix ι ι ℂ} (hU : IsUnitaryMat U)
    (h : ∀ i j, qbpEntry U i j A = qbpEntry U i j B) : A = B := by
  have he : Uᴴ * A * U = Uᴴ * B * U := Matrix.ext h
  have hc := congrArg (fun X => U * X * Uᴴ) he
  simp only [Matrix.mul_assoc, unitary_mul_conjTranspose hU, Matrix.mul_one] at hc
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, unitary_mul_conjTranspose hU,
    Matrix.one_mul, Matrix.one_mul] at hc

variable {H U : Matrix ι ι ℂ} {e : ι → ℝ}

private lemma qbp_exp_diag (hU : IsUnitaryMat U)
    (h : H = U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ) (a : ℂ) :
    matExp (a • H) = U * Matrix.diagonal (fun i => Complex.exp (a * (e i : ℂ))) * Uᴴ := by
  have hu : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr
    (isUnit_of_mul_isUnit_right (x := Uᴴ.det) (by rw [← Matrix.det_mul, hU, Matrix.det_one]; exact isUnit_one))
  have hinv : U⁻¹ = Uᴴ := by
    calc U⁻¹ = Uᴴ * (U * U⁻¹) := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
      _ = Uᴴ := by rw [Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp hu), Matrix.mul_one]
  have he : a • H = U * Matrix.diagonal (fun i => a * (e i : ℂ)) * U⁻¹ := by
    rw [hinv, h, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 1; congr 1
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [matExp, he, Matrix.exp_conj _ _ hu, hinv, Matrix.exp_diagonal]
  congr 1; congr 1
  ext i j; by_cases hij : i = j <;> simp [hij, Complex.exp_eq_exp_ℂ]

private lemma qbpEntry_exp_left (hU : IsUnitaryMat U)
    (h : H = U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ)
    (a : ℂ) (X : Matrix ι ι ℂ) (i j : ι) :
    qbpEntry U i j (matExp (a • H) * X) =
      Complex.exp (a * (e i : ℂ)) * qbpEntry U i j X := by
  change (Uᴴ * (matExp (a • H) * X) * U) i j = _ * (Uᴴ * X * U) i j
  rw [qbp_exp_diag hU h]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, Matrix.diagonal_mul]

private lemma qbpEntry_exp_right (hU : IsUnitaryMat U)
    (h : H = U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ)
    (a : ℂ) (X : Matrix ι ι ℂ) (i j : ι) :
    qbpEntry U i j (X * matExp (a • H)) =
      qbpEntry U i j X * Complex.exp (a * (e j : ℂ)) := by
  change (Uᴴ * (X * matExp (a • H)) * U) i j = (Uᴴ * X * U) i j * _
  rw [qbp_exp_diag hU h]
  simp only [Matrix.mul_assoc]
  rw [hU, Matrix.mul_one, ← Matrix.mul_assoc X U, ← Matrix.mul_assoc Uᴴ, Matrix.mul_diagonal]

private lemma qbpEntry_orbit (hU : IsUnitaryMat U)
    (h : H = U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ)
    (hH : H.IsHermitian) (V : Matrix ι ι ℂ) (i j : ι) (u : ℝ) :
    qbpEntry U i j (qbpOrbit H V u) =
      Complex.exp (Complex.I * ((e i - e j : ℝ) : ℂ) * (u : ℂ)) * qbpEntry U i j V := by
  have he : (matExp ((Complex.I * (u : ℂ)) • H))ᴴ = matExp ((-Complex.I * (u : ℂ)) • H) := by
    unfold matExp
    change star (NormedSpace.exp _) = _
    rw [NormedSpace.star_exp, star_smul, show star H = H from hH.eq, star_mul',
      Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  rw [qbpOrbit, he, qbpEntry_exp_right hU h, qbpEntry_exp_left hU h,
    mul_right_comm, ← Complex.exp_add, Complex.ofReal_sub]
  congr 2
  ring

private noncomputable def qbpMultiplier (z E : ℝ) : ℂ :=
  if E = 0 then -(z : ℂ) else ((Real.exp (-E ^ 2 - z * E) : ℂ) - 1) / E

private lemma qbpEntry_generator (hU : IsUnitaryMat U)
    (h : H = U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ)
    (hH : H.IsHermitian) (V : Matrix ι ι ℂ) (i j : ι) (z : ℝ) :
    qbpEntry U i j (qbpGenerator z H V) =
      qbpMultiplier z (e i - e j) * qbpEntry U i j V := by
  let L := qbpEntry U i j
  have hprim (t : ℝ) : L (∫ u in (0 : ℝ)..t, qbpOrbit H V u) =
      (∫ u in (0 : ℝ)..t, Complex.exp (Complex.I * ((e i - e j : ℝ) : ℂ) * (u : ℂ))) * L V := by
    rw [← L.intervalIntegral_comp_comm ((continuous_qbpOrbit H V).intervalIntegrable 0 t),
      ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr; intro u _
    exact qbpEntry_orbit hU h hH V i j u
  change L (qbpGenerator z H V) = _ * L V
  rw [qbpGenerator, map_smul, smul_eq_mul, qbpAverage,
    ← L.integral_comp_comm (integrable_qbpIntegrand z hH V)]
  simp_rw [map_smul, smul_eq_mul, hprim, ← mul_assoc]
  rw [integral_mul_const, ← mul_assoc, integral_qbpKernel_primitive]
  rfl

end Eigenbasis

private noncomputable def qbpWeight (z x y u : ℝ) : ℂ :=
  Complex.exp ((1 - (u : ℂ)) * (-z) * x + (u : ℂ) * (-z) * y)

private lemma qbpWeight_integral (z x y : ℝ) :
    (∫ u in (0 : ℝ)..1, -(z : ℂ) * qbpWeight z x y u) =
      qbpMultiplier z (x - y) * Complex.exp (-(z : ℂ) * y) -
        Complex.exp (-(z : ℂ) * x) * qbpMultiplier 0 (x - y) := by
  by_cases hxy : x = y
  · subst y
    have hconst (u : ℝ) : qbpWeight z x x u = Complex.exp (-(z : ℂ) * x) := by
      unfold qbpWeight
      congr 1; ring
    simp_rw [hconst]
    simp [qbpMultiplier, intervalIntegral.integral_const]
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hc : Continuous (fun u => ((x - y : ℝ) : ℂ) * (-(z : ℂ) * qbpWeight z x y u)) := by
    unfold qbpWeight; fun_prop
  have hd (u : ℝ) : HasDerivAt (fun v => -qbpWeight z x y v)
      (((x - y : ℝ) : ℂ) * (-(z : ℂ) * qbpWeight z x y u)) u := by
    have hu : HasDerivAt (fun v : ℝ => (v : ℂ)) (1 : ℂ) u := Complex.ofRealCLM.hasDerivAt
    have ha := ((hu.const_sub (1 : ℂ)).mul_const (-(z : ℂ))).mul_const (x : ℂ)
    have hb := (hu.mul_const (-(z : ℂ))).mul_const (y : ℂ)
    convert (ha.add hb).cexp.neg using 1 <;> try rfl
    unfold qbpWeight
    simp only [Pi.add_apply, Complex.ofReal_sub]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hd u) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul _ (fun u => -(z : ℂ) * qbpWeight z x y u),
    show qbpWeight z x y 1 = Complex.exp (-(z : ℂ) * y) by simp [qbpWeight],
    show qbpWeight z x y 0 = Complex.exp (-(z : ℂ) * x) by simp [qbpWeight]] at hftc
  have hexp : (Real.exp (-(x - y) ^ 2 - z * (x - y)) : ℂ) * Complex.exp (-(z : ℂ) * y) =
      Complex.exp (-(z : ℂ) * x) * (Real.exp (-(x - y) ^ 2 - 0 * (x - y)) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hne)
  rw [hftc]
  simp only [qbpMultiplier, hne, ↓reduceIte]
  rw [div_mul_eq_mul_div, ← mul_div_assoc, ← sub_div, mul_div_cancel₀ _
    (Complex.ofReal_ne_zero.mpr hne)]
  linear_combination -hexp

section Gauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma qbp_variation (z : ℝ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (V : Matrix ι ι ℂ) :
    expVariation (-(z : ℂ) • H) (-(z : ℂ) • V) =
      qbpGenerator z H V * matExp (-(z : ℂ) • H) -
        matExp (-(z : ℂ) • H) * qbpGenerator 0 H V := by
  let U := hH.eigenvectorUnitary.val
  let e := hH.eigenvalues
  have hU : IsUnitaryMat U := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  have h : H = U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  apply qbpEntry_ext hU
  intro i j
  let L := qbpEntry U i j
  let F := fun u : ℝ => expStep (-(z : ℂ) • H) (1 - u) *
    (-(z : ℂ) • V) * expStep (-(z : ℂ) • H) u
  have hc : Continuous F := by
    have he : Continuous (expStep (-(z : ℂ) • H)) :=
      qbp_continuous_exp.comp (show Continuous (fun u : ℝ => (u : ℂ) • (-(z : ℂ) • H)) by fun_prop)
    exact ((he.comp (continuous_const.sub continuous_id)).mul continuous_const).mul he
  have hF (u : ℝ) : L (F u) = (-(z : ℂ) * qbpWeight z (e i) (e j) u) * L V := by
    unfold L F expStep qbpWeight
    rw [smul_smul, smul_smul, qbpEntry_exp_right hU h, qbpEntry_exp_left hU h,
      map_smul, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.exp_add]
    ring
  rw [map_sub, qbpEntry_exp_right hU h, qbpEntry_exp_left hU h,
    qbpEntry_generator hU h hH, qbpEntry_generator hU h hH]
  change L (∫ u in (0 : ℝ)..1, F u) = _
  rw [← L.intervalIntegral_comp_comm (hc.intervalIntegrable 0 1)]
  simp_rw [hF]
  rw [intervalIntegral.integral_mul_const, qbpWeight_integral]
  unfold L
  ring

end Gauge

section Cut

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def qbpPath (H V : Matrix ι ι ℂ) (s : ℝ) :=
  H + (s : ℂ) • V

noncomputable def qbpEvolution (z : ℝ) (H V : Matrix ι ι ℂ) :=
  timeOrderedExp (fun s => qbpGenerator z (qbpPath H V s) V) 0

omit [Fintype ι] [DecidableEq ι] in
lemma qbpPath_hermitian {H V : Matrix ι ι ℂ} (hH : H.IsHermitian) (hV : V.IsHermitian)
    (s : ℝ) : (qbpPath H V s).IsHermitian := by
  simp only [qbpPath, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, hH.eq, hV.eq]

omit [Fintype ι] [DecidableEq ι] in
lemma qbpPath_continuous (H V : Matrix ι ι ℂ) : Continuous (qbpPath H V) := by
  unfold qbpPath; fun_prop

lemma qbpGenerator_path_continuous (z : ℝ) {H V : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hV : V.IsHermitian) :
    Continuous (fun s => qbpGenerator z (qbpPath H V s) V) :=
  (continuous_qbpAverage z (qbpPath_continuous H V) (qbpPath_hermitian hH hV) V).const_smul Complex.I

lemma qbpEvolution_unitary {H V : Matrix ι ι ℂ} (hH : H.IsHermitian) (hV : V.IsHermitian)
    (s : ℝ) : IsUnitaryMat (qbpEvolution 0 H V s) :=
  timeOrderedExp_isUnitary
    (continuous_qbpAverage 0 (qbpPath_continuous H V) (qbpPath_hermitian hH hV) V)
    (fun u => qbpAverage_zero_isHermitian (qbpPath_hermitian hH hV u) hV) 0 s

lemma qbpEvolution_even {Λ : Finset Site} {k₀ : ℕ} {H V : ClOp Λ k₀}
    (hH : H.IsHermitian) (hV : V.IsHermitian) (hHe : IsParityEven H) (hVe : IsParityEven V)
    (z s : ℝ) : IsParityEven (qbpEvolution z H V s) :=
  timeOrderedExp_isParityEven (qbpGenerator_path_continuous z hH hV)
    (fun u => qbpGenerator_isParityEven z (qbpPath_hermitian hH hV u)
      (isParityEven_add hHe (isParityEven_smul _ hVe)) hVe) 0 s

/-- Differential identity at any real shift. No commutativity of H and V is assumed. -/
theorem qbp_thermal_deriv (z : ℝ) {H V : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hV : V.IsHermitian) (s : ℝ) :
    HasDerivAt (fun x => matExp (-(z : ℂ) • qbpPath H V x))
      (qbpGenerator z (qbpPath H V s) V * matExp (-(z : ℂ) • qbpPath H V s) -
        matExp (-(z : ℂ) • qbpPath H V s) * qbpGenerator 0 (qbpPath H V s) V) s := by
  have he (x : ℝ) : -(z : ℂ) • H + (x : ℂ) • (-(z : ℂ) • V) =
      -(z : ℂ) • qbpPath H V x := by
    rw [qbpPath, smul_add, smul_comm (x : ℂ)]
  have hd := hasDerivAt_exp_affine (-(z : ℂ) • H) (-(z : ℂ) • V) s
  simp_rw [he] at hd
  rw [qbp_variation z (qbpPath_hermitian hH hV s) V] at hd
  exact hd

/-- Along the full interpolation the two propagators intertwine the thermal roots. -/
theorem qbp_intertwine (z : ℝ) {H V : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hV : V.IsHermitian) (s : ℝ) :
    matExp (-(z : ℂ) • qbpPath H V s) * qbpEvolution 0 H V s =
      qbpEvolution z H V s * matExp (-(z : ℂ) • H) := by
  let Y := fun x => matExp (-(z : ℂ) • qbpPath H V x) * qbpEvolution 0 H V x
  have hd (x : ℝ) : HasDerivAt Y (qbpGenerator z (qbpPath H V x) V * Y x) x := by
    have hu : HasDerivAt (qbpEvolution 0 H V)
        (qbpGenerator 0 (qbpPath H V x) V * qbpEvolution 0 H V x) x :=
      hasDerivAt_timeOrderedExp (qbpGenerator_path_continuous 0 hH hV) 0 x
    have hp := hasDerivAt_mul_mat (qbp_thermal_deriv z hH hV x) hu
    simp only [Matrix.sub_mul, Matrix.mul_assoc, sub_add_cancel] at hp
    exact hp
  have hinit : Y 0 = matExp (-(z : ℂ) • H) := by
    simp [Y, qbpPath, qbpEvolution, timeOrderedExp_self]
  have h := matrixODE_unique (qbpGenerator_path_continuous z hH hV) 0 hd s
  rw [hinit] at h
  exact h

/-- Exact Gaussian thermal cut. The two factors are the shifted and unshifted
time-ordered exponentials, and the latter is unitary. -/
theorem gaussian_thermal_cut {H V : Matrix ι ι ℂ} (hH : H.IsHermitian) (hV : V.IsHermitian) :
    let U := qbpEvolution 0 H V 1
    let F := qbpEvolution (1 / 2) H V 1
    let Ω := fun A : Matrix ι ι ℂ => matExp ((-(1 / 2 : ℝ) : ℂ) • A)
    IsUnitaryMat U ∧ IsUnit F.det ∧
      Ω (H + V) = F * Ω H * Uᴴ ∧ Ω (H + V) = U * Ω H * Fᴴ := by
  intro U F Ω
  have hu : IsUnitaryMat U := qbpEvolution_unitary hH hV 1
  have hf : IsUnit F.det := timeOrderedExp_isUnit_det
    (qbpGenerator_path_continuous (1 / 2) hH hV) 0 1
  have he : Ω (H + V) * U = F * Ω H := by
    have h := qbp_intertwine (1 / 2) hH hV 1
    rw [show qbpPath H V 1 = H + V by simp [qbpPath]] at h
    exact h
  have hleft : Ω (H + V) = F * Ω H * Uᴴ := by
    rw [← he, Matrix.mul_assoc, unitary_mul_conjTranspose hu, Matrix.mul_one]
  have hΩ {A : Matrix ι ι ℂ} (ha : A.IsHermitian) : (Ω A)ᴴ = Ω A := by
    unfold Ω matExp
    change star (NormedSpace.exp _) = _
    rw [NormedSpace.star_exp, star_smul, show star A = A from ha.eq,
      Complex.star_def, map_neg, Complex.conj_ofReal]
  refine ⟨hu, hf, hleft, ?_⟩
  have hright := congrArg Matrix.conjTranspose hleft
  rwa [hΩ (hH.add hV), Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hΩ hH, ← Matrix.mul_assoc] at hright

end Cut

section Localization

/-- Every exponential moment needed for a fixed interaction strength is finite. -/
lemma integrable_qbpKernel_exp_moment (z v : ℝ) :
    Integrable (fun t : ℝ => ‖qbpKernel z t‖ * |t| * Real.exp (v * |t|)) := by
  let A := Real.exp (z ^ 2 / 4) * (Real.sqrt (2 * Real.pi) * Real.sqrt 2)⁻¹
  let C := A * Real.exp (2 * v ^ 2) * (Real.sqrt (2 * Real.pi) * 2)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ((integrable_gaussianDensity_mul_abs (show (0 : ℝ) < 2 by norm_num)).const_mul C).mono'
    (((continuous_qbpKernel z).norm.mul continuous_abs).mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (by positivity), norm_qbpKernel]
  have h1 : -t ^ 2 / (2 * Real.sqrt 2 ^ 2) + v * |t| ≤ 2 * v ^ 2 + -t ^ 2 / (2 * 2 ^ 2) := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [sq_nonneg (|t| - 4 * v), sq_abs t]
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (mul_nonneg hA (abs_nonneg t))
  rw [Real.exp_add, Real.exp_add] at h2
  have hn : Real.sqrt (2 * Real.pi) * 2 ≠ 0 := by positivity
  calc Real.exp (z ^ 2 / 4) * gaussianDensity (Real.sqrt 2) t * |t| * Real.exp (v * |t|)
      = A * |t| * (Real.exp (-t ^ 2 / (2 * Real.sqrt 2 ^ 2)) * Real.exp (v * |t|)) := by
        unfold A gaussianDensity; ring
    _ ≤ _ := h2
    _ = C * (gaussianDensity 2 t * |t|) := by
        unfold C gaussianDensity
        rw [mul_assoc (Real.sqrt (2 * Real.pi) * 2)⁻¹,
          ← mul_assoc _ (Real.sqrt (2 * Real.pi) * 2)⁻¹, mul_assoc _ _ (_⁻¹),
          mul_inv_cancel₀ hn, mul_one]
        ring

noncomputable def qbpMoment (z v : ℝ) :=
  ∫ t : ℝ, ‖qbpKernel z t‖ * |t| * Real.exp (v * |t|)

lemma qbpMoment_nonneg (z v : ℝ) : 0 ≤ qbpMoment z v :=
  integral_nonneg fun _ => by positivity

variable {Λ : Finset Site} {k₀ : ℕ}

/-- Error of the CAR projection, as a complex linear map. -/
private noncomputable def qbpExterior (S : Finset Site) : ClOp Λ k₀ →L[ℂ] ClOp Λ k₀ :=
  { toFun := fun X => X - carCondExp S X
    map_add' := fun X Y => by
      change X + Y - carCondExpCLM Λ k₀ S (X + Y) =
        (X - carCondExpCLM Λ k₀ S X) + (Y - carCondExpCLM Λ k₀ S Y)
      rw [map_add]; abel
    map_smul' := fun c X => by
      simp only [RingHom.id_apply, carCondExp, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum,
        smul_sub]
      rw [smul_comm c]
    cont := continuous_id.sub (carCondExpCLM Λ k₀ S).continuous }

private lemma qbp_integrate_localization {H : ClOp Λ k₀} (hH : H.IsHermitian)
    (V : ClOp Λ k₀) (S : Finset Site) (z : ℝ) {v b : ℝ} (hv : 0 ≤ v) (hb : 0 ≤ b)
    (h : ∀ u, opNorm (qbpOrbit H V u - carCondExp S (qbpOrbit H V u)) ≤
      b * Real.exp (v * |u|)) :
    opNorm (qbpGenerator z H V - carCondExp S (qbpGenerator z H V)) ≤
      b * qbpMoment z v := by
  let L : ClOp Λ k₀ →L[ℂ] ClOp Λ k₀ := qbpExterior S
  have hprim (t : ℝ) : ‖L (∫ u in (0 : ℝ)..t, qbpOrbit H V u)‖ ≤
      b * Real.exp (v * |t|) * |t| := by
    rw [← L.intervalIntegral_comp_comm ((continuous_qbpOrbit H V).intervalIntegrable 0 t)]
    have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) t, ‖L (qbpOrbit H V u)‖ ≤ b * Real.exp (v * |t|) := by
      intro u hu
      have ht : |u| ≤ |t| := by
        have hu' := Set.uIoc_subset_uIcc hu
        rcases Set.mem_uIcc.mp hu' with h' | h'
        · rw [abs_of_nonneg h'.1, abs_of_nonneg (h'.1.trans h'.2)]; exact h'.2
        · rw [abs_of_nonpos h'.2, abs_of_nonpos (h'.1.trans h'.2)]; exact neg_le_neg h'.1
      exact (h u).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hv)) hb)
    simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  change ‖L (qbpGenerator z H V)‖ ≤ _
  rw [qbpGenerator, map_smul, norm_smul, Complex.norm_I, one_mul, qbpAverage,
    ← L.integral_comp_comm (integrable_qbpIntegrand z hH V), qbpMoment, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((integrable_qbpKernel_exp_moment z v).const_mul b)
  filter_upwards with t
  rw [map_smul, norm_smul]
  exact (mul_le_mul_of_nonneg_left (hprim t) (norm_nonneg (qbpKernel z t))).trans_eq (by ring)

private lemma qbpOrbit_reverse {H : ClOp Λ k₀} (hH : H.IsHermitian) (V : ClOp Λ k₀)
    (u : ℝ) :
    let U := matExp ((Complex.I * ((-u : ℝ) : ℂ)) • H)
    qbpOrbit H V u = Uᴴ * V * U := by
  have hstar : (matExp ((Complex.I * (u : ℂ)) • H))ᴴ =
      matExp ((Complex.I * ((-u : ℝ) : ℂ)) • H) := by
    unfold matExp
    change star (NormedSpace.exp _) = _
    rw [NormedSpace.star_exp, star_smul, show star H = H from hH.eq, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg]
  intro U
  unfold U qbpOrbit
  rw [← hstar, Matrix.conjTranspose_conjTranspose]

/-- CAR localization for a single seed at any rate. The constant is independent of the
volume, seed and interaction distance. Both Gaussian gauges use the same estimate. -/
theorem qbpGenerator_localization {r : ℕ} {J χ : ℝ} {S₀ S : Finset Site} {l : ℕ}
    (K : LocalEvenFermHam Λ k₀ r J) (O : ClOp Λ k₀)
    (hχ : 0 ≤ χ) (hOs : IsFermSupportedOn S₀ O) (hOe : IsParityEven O)
    (hOvl0 : ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X S₀), opNorm (K.h X) ≤ χ)
    (hOvl : ∀ Y ∈ Λ.powerset, K.h Y ≠ 0 →
      ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y), opNorm (K.h X) ≤ χ)
    (hDist : ∀ k < l, ∀ x ∈ Λ \ S, ¬ K.InteractReachable S₀ k x)
    (z lam : ℝ) :
    opNorm (qbpGenerator z K.H O - carCondExp S (qbpGenerator z K.H O)) ≤
      2 * opNorm O * Real.exp (-lam * (l : ℝ)) * qbpMoment z (2 * Real.exp lam * χ) := by
  have hK : K.H.IsHermitian := by
    simp only [LocalEvenFermHam.H, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun X _ => (K.h_herm X).eq
  refine qbp_integrate_localization hK O S z (by positivity)
    (mul_nonneg (mul_nonneg zero_le_two (opNorm_nonneg O)) (Real.exp_pos _).le) ?_
  intro u
  have h := lemma_C_2_allrate_even_lr_ce (u := -u) K O hχ hOs hOe hOvl0 hOvl hDist lam
  dsimp only at h
  rw [abs_neg] at h
  rw [qbpOrbit_reverse hK, mul_assoc (2 * opNorm O), ← Real.exp_add, neg_mul,
    add_comm (-(lam * (l : ℝ))), ← sub_eq_add_neg]
  exact h

end Localization

section Shells

variable {Λ : Finset Site} {k₀ r : ℕ} {J : ℝ}

/-- Project onto nested Manhattan balls. The extra unit of growth also covers range zero. -/
def qbpBall (Λ : Finset Site) (x : Site) (r n : ℕ) :=
  l1Ball Λ (r + n * (r + 1)) x

noncomputable def qbpShell (x : Site) (r : ℕ) (D : ClOp Λ k₀) : ℕ → ClOp Λ k₀
  | 0 => carCondExp (qbpBall Λ x r 0) D
  | n + 1 => carCondExp (qbpBall Λ x r (n + 1)) D - carCondExp (qbpBall Λ x r n) D

lemma qbpShell_sum (x : Site) (r : ℕ) (D : ClOp Λ k₀) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), qbpShell x r D j = carCondExp (qbpBall Λ x r n) D := by
  induction n with
  | zero => simp [qbpShell]
  | succ n ih => rw [Finset.sum_range_succ, ih, qbpShell, add_sub_cancel]

lemma qbpShell_sum_full (x : Site) (r : ℕ) (D : ClOp Λ k₀) :
    ∑ j ∈ Finset.range (Λ.sup (l1Dist x) + 1), qbpShell x r D j = D := by
  have hb : qbpBall Λ x r (Λ.sup (l1Dist x)) = Λ := by
    refine Finset.Subset.antisymm (Finset.filter_subset _ _) ?_
    intro y hy
    refine Finset.mem_filter.mpr ⟨hy, (Finset.le_sup (f := l1Dist x) hy).trans ?_⟩
    rw [Nat.mul_succ]; omega
  rw [qbpShell_sum, hb]
  simp [carCondExp, modesOf, majoranaMonomial, majoranaOrderedList]

lemma qbpShell_properties (x : Site) (r : ℕ) {D : ClOp Λ k₀} (hD : IsParityEven D) (n : ℕ) :
    IsParityEven (qbpShell x r D n) ∧ IsFermSupportedOn (qbpBall Λ x r n) (qbpShell x r D n) := by
  have he (j : ℕ) := lemma_C_2_part2_carCondExp (qbpBall Λ x r j) Λ Λ D hD
  cases n with
  | zero => exact ⟨(he 0).2.1, (he 0).2.2.1⟩
  | succ n =>
    have hs : qbpBall Λ x r n ⊆ qbpBall Λ x r (n + 1) := by
      intro y hy
      obtain ⟨hyΛ, hd⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hyΛ, hd.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)⟩
    exact ⟨isParityEven_sub (he _).2.1 (he n).2.1,
      isFermSupportedOn_sub (he _).2.2.1 (isFermSupportedOn_mono_cg hs (he n).2.2.1)⟩

lemma continuous_qbpShell {D : ℝ → ClOp Λ k₀} (hD : Continuous D) (x : Site) (r n : ℕ) :
    Continuous (fun s => qbpShell x r (D s) n) := by
  have hc (j : ℕ) := (carCondExpCLM Λ k₀ (qbpBall Λ x r j)).continuous.comp hD
  cases n with
  | zero => exact hc 0
  | succ n => exact (hc (n + 1)).sub (hc n)

private lemma qbpBall_exterior (K : LocalEvenFermHam Λ k₀ r J)
    {S₀ : Finset Site} {x : Site} (hx : S₀ ⊆ l1Ball Λ r x) (n : ℕ) :
    ∀ k < n + 1, ∀ y ∈ Λ \ qbpBall Λ x r n, ¬ K.InteractReachable S₀ k y := by
  have hr : ∀ k y, K.InteractReachable S₀ k y → l1Dist x y ≤ r + k * (r + 1) := by
    intro k y hy
    induction hy with
    | base h => simpa using (Finset.mem_filter.mp (hx h)).2
    | @step k a b X _ hX ha hb ih =>
      have hdist := (l1Dist_le_l1Diam ha hb).trans (K.h_diam X hX)
      apply (l1Dist_triangle x a b).trans
      rw [Nat.succ_mul]; omega
  intro k hk y hy hreach
  obtain ⟨hyΛ, hnot⟩ := Finset.mem_sdiff.mp hy
  exact hnot (Finset.mem_filter.mpr ⟨hyΛ, (hr k y hreach).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hk)) _)⟩)

lemma qbpGenerator_norm {H : ClOp Λ k₀} (hH : H.IsHermitian) (V : ClOp Λ k₀) (z : ℝ) :
    opNorm (qbpGenerator z H V) ≤ qbpMoment z 0 * opNorm V := by
  unfold opNorm qbpGenerator qbpAverage qbpMoment
  simp only [norm_smul, Complex.norm_I, one_mul, zero_mul, Real.exp_zero, mul_one]
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le ((integrable_qbpKernel_moment z).mul_const (opNorm V))
    (Filter.Eventually.of_forall (qbpIntegrand_bound z hH V))

def qbpOverlap (r : ℕ) (J : ℝ) := (((2 * r + 1) ^ 2 : ℕ) : ℝ) * J

noncomputable def qbpShellCost (r : ℕ) (J z lam : ℝ) :=
  qbpMoment z 0 + 4 * qbpMoment z (2 * Real.exp lam * qbpOverlap r J)

/-- Finite expansion about a single center with exponential decay at any chosen rate.
The bound depends only on the interaction range and strength, shift, and rate. -/
theorem qbpShell_bound (K : LocalEvenFermHam Λ k₀ r J)
    {S₀ : Finset Site} {x : Site} (hx : S₀ ⊆ l1Ball Λ r x) (hd : l1Diam S₀ ≤ r)
    {O : ClOp Λ k₀} (hOs : IsFermSupportedOn S₀ O) (hOe : IsParityEven O)
    (z : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    opNorm (qbpShell x r (qbpGenerator z K.H O) n) ≤
      qbpShellCost r J z lam * opNorm O * Real.exp (-lam * (n : ℝ)) := by
  let χ := qbpOverlap r J
  let v := 2 * Real.exp lam * χ
  let D := qbpGenerator z K.H O
  have hK : K.H.IsHermitian := by
    simp only [LocalEvenFermHam.H, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun X _ => (K.h_herm X).eq
  have hD : IsParityEven D := qbpGenerator_isParityEven z hK
    (isParityEven_sum _ _ fun X _ => K.h_even X) hOe
  have hχ : 0 ≤ χ := mul_nonneg (Nat.cast_nonneg _) K.hJ
  have hov (Y : Finset Site) (hy : l1Diam Y ≤ r) :
      ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y), opNorm (K.h X) ≤ χ :=
    overlap_bound_of_site_weight _ (fun X => opNorm_nonneg (K.h X)) K.hJ hy K.h_bound
  have herr (j : ℕ) :
      opNorm (D - carCondExp (qbpBall Λ x r j) D) ≤
        2 * opNorm O * Real.exp (-lam * ((j + 1 : ℕ) : ℝ)) * qbpMoment z v :=
    qbpGenerator_localization K O hχ hOs hOe (hov _ hd)
      (fun Y _ hY => hov _ (K.h_diam Y hY)) (qbpBall_exterior K hx j) z lam
  have hm := qbpMoment_nonneg z v
  have hm0 := qbpMoment_nonneg z 0
  have hO := opNorm_nonneg O
  cases n with
  | zero =>
    rw [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    have hce := (lemma_C_2_part2_carCondExp (qbpBall Λ x r 0) Λ Λ D hD).2.2.2.2.1
    exact (hce.trans (qbpGenerator_norm hK O z)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (by norm_num) hm)) hO)
  | succ n =>
    let P := fun j => carCondExp (qbpBall Λ x r j) D
    have hsub : qbpShell x r D (n + 1) = (D - P n) - (D - P (n + 1)) := by
      unfold P; rw [qbpShell]; abel
    have hmono : Real.exp (-lam * ((n + 1 + 1 : ℕ) : ℝ)) ≤ Real.exp (-lam * ((n + 1 : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by exact_mod_cast Nat.le_succ (n + 1)) (by linarith))
    have hb := (herr (n + 1)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmono (mul_nonneg zero_le_two hO)) hm)
    change opNorm (qbpShell x r D (n + 1)) ≤ _
    rw [hsub]
    refine (norm_sub_le _ _).trans ((add_le_add (herr n) hb).trans ?_)
    change _ ≤ (qbpMoment z 0 + 4 * qbpMoment z v) * opNorm O * _
    have ht := mul_nonneg (mul_nonneg hm0 hO) (Real.exp_pos (-lam * ((n + 1 : ℕ) : ℝ))).le
    linarith only [ht]

end Shells

section SeedExpansion

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

lemma qbpGenerator_sum (z : ℝ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (s : Finset α) (V : α → Matrix ι ι ℂ) :
    qbpGenerator z H (∑ a ∈ s, V a) = ∑ a ∈ s, qbpGenerator z H (V a) := by
  have he (u : ℝ) : qbpOrbit H (∑ a ∈ s, V a) u = ∑ a ∈ s, qbpOrbit H (V a) u := by
    simp only [qbpOrbit, Finset.mul_sum, Finset.sum_mul]
  have hi (t : ℝ) :
      qbpKernel z t • (∫ u in (0 : ℝ)..t, qbpOrbit H (∑ a ∈ s, V a) u) =
        ∑ a ∈ s, qbpKernel z t • (∫ u in (0 : ℝ)..t, qbpOrbit H (V a) u) := by
    simp_rw [he]
    rw [intervalIntegral.integral_finsetSum (fun a _ =>
      (continuous_qbpOrbit H (V a)).intervalIntegrable 0 t), Finset.smul_sum]
  unfold qbpGenerator qbpAverage
  simp_rw [hi]
  rw [integral_finsetSum _ (fun a _ => integrable_qbpIntegrand z hH (V a)), Finset.smul_sum]

/-- The full generator for a finite cut is the sum of the localized shells of each
restored term. Centers can repeat, so no restriction on the multiplicity is hidden. -/
theorem qbpGenerator_shell_expansion {Λ : Finset Site} {k₀ : ℕ}
    (z : ℝ) {H : ClOp Λ k₀} (hH : H.IsHermitian) (s : Finset α)
    (V : α → ClOp Λ k₀) (x : α → Site) (r : ℕ) :
    qbpGenerator z H (∑ a ∈ s, V a) =
      ∑ a ∈ s, ∑ j ∈ Finset.range (Λ.sup (l1Dist (x a)) + 1),
        qbpShell (x a) r (qbpGenerator z H (V a)) j := by
  rw [qbpGenerator_sum z hH]
  exact Finset.sum_congr rfl fun a _ => (qbpShell_sum_full _ _ _).symm

end SeedExpansion

/-- The exact cut applies to noncommuting Hermitian data. -/
theorem qbp_noncommuting_example :
    ∃ H V : Matrix (Fin 2) (Fin 2) ℂ, H.IsHermitian ∧ V.IsHermitian ∧ H * V ≠ V * H ∧
      let U := qbpEvolution 0 H V 1
      let F := qbpEvolution (1 / 2) H V 1
      let Ω := fun A : Matrix (Fin 2) (Fin 2) ℂ => matExp ((-(1 / 2 : ℝ) : ℂ) • A)
      IsUnitaryMat U ∧ IsUnit F.det ∧ Ω (H + V) = F * Ω H * Uᴴ ∧ Ω (H + V) = U * Ω H * Fᴴ := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  let V : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  have hH : H.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.conjTranspose_apply]
  have hV : V.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.conjTranspose_apply]
  refine ⟨H, V, hH, hV, ?_, gaussian_thermal_cut hH hV⟩
  intro he
  have h := congrFun (congrFun he 0) 1
  norm_num [H, V, Matrix.mul_apply, Fin.sum_univ_two] at h

end PerturbedThermalTriviality
