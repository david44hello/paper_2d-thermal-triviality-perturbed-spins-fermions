-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.MatrixBasics
public import PerturbedThermalTriviality.Proofs.MajoranaCAR
public import PerturbedThermalTriviality.Proofs.C_FilterAndPurify
public import PerturbedThermalTriviality.Proofs.C_GradedEngine
public import PerturbedThermalTriviality.Proofs.C_MatrixODE
public import PerturbedThermalTriviality.Proofs.C2_TimeDepLR

/-!
# Appendix C, Lemma C.5(2) (Part A): Hastings--Wen Gaussian Spectral Flow (`C5_SpectralFlow.lean`)

Proves:
1. Exact Gaussian Fourier and tail integrals for `f_σ(t) = (√(2π) σ)⁻¹ exp(-t² / (2σ²))`.
2. Abstract Hastings--Wen exact spectral-flow generator `K_s`, time-truncated generator `K_s^{(T)}`,
   Hermiticity, parity-evenness, continuity, exact ground-state residual `≤ B e^{-L} / γ₀`,
   time-truncation error `≤ B σ √(2/π) e^{-2L}`, and pure-state trace-norm bound `‖|u⟩⟨u| - |v⟩⟨v|‖₁ ≤ 2‖u - v‖₂`.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-! ## 1. Gaussian density, Fourier transform, and tail integrals -/

/-- Centered Gaussian density `f_σ(t) = (√(2π) σ)⁻¹ exp(-t² / (2σ²))`. -/
noncomputable def gaussianDensity (σ t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-t ^ 2 / (2 * σ ^ 2))

lemma gaussianDensity_nonneg {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    0 ≤ gaussianDensity σ t := by
  unfold gaussianDensity
  positivity

lemma gaussianDensity_even (σ t : ℝ) :
    gaussianDensity σ (-t) = gaussianDensity σ t := by
  simp [gaussianDensity]

lemma continuous_gaussianDensity (σ : ℝ) : Continuous (gaussianDensity σ) := by
  unfold gaussianDensity; fun_prop

lemma integrable_gaussianDensity {σ : ℝ} (hσ : 0 < σ) :
    MeasureTheory.Integrable (gaussianDensity σ) := by
  unfold gaussianDensity
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have h1 := integrable_exp_neg_mul_sq hb
  have heq : ∀ t : ℝ, Real.exp (-t ^ 2 / (2 * σ ^ 2)) = Real.exp (-((2 * σ ^ 2)⁻¹) * t ^ 2) := by
    intro t; congr 1; ring
  simp_rw [heq]
  exact h1.const_mul _

/-- Normalization: `∫ t, gaussianDensity σ t = 1` for `σ > 0`. -/
lemma integral_gaussianDensity {σ : ℝ} (hσ : 0 < σ) :
    ∫ t : ℝ, gaussianDensity σ t = 1 := by
  unfold gaussianDensity
  rw [MeasureTheory.integral_const_mul]
  have heq : (fun t : ℝ => Real.exp (-t ^ 2 / (2 * σ ^ 2))) =
      (fun t : ℝ => Real.exp (-((2 * σ ^ 2)⁻¹) * t ^ 2)) := by
    ext t; congr 1; ring
  rw [heq, integral_gaussian ((2 * σ ^ 2)⁻¹)]
  have hsq : Real.sqrt (Real.pi / (2 * σ ^ 2)⁻¹) = Real.sqrt (2 * Real.pi) * σ := by
    rw [div_inv_eq_mul, show Real.pi * (2 * σ ^ 2) = (2 * Real.pi) * σ ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hσ)]
  rw [hsq]
  have hne : Real.sqrt (2 * Real.pi) * σ ≠ 0 := by positivity
  exact inv_mul_cancel₀ hne

/-- Integrability of `t ↦ gaussianDensity σ t * |t|`. -/
lemma integrable_gaussianDensity_mul_abs {σ : ℝ} (hσ : 0 < σ) :
    MeasureTheory.Integrable (fun t : ℝ => gaussianDensity σ t * |t|) := by
  -- Bound |t| ≤ 1 + t^2, or compare against exp(-t^2/(4σ^2))
  have hb : 0 < (4 * σ ^ 2)⁻¹ := by positivity
  have hdom : MeasureTheory.Integrable (fun t : ℝ =>
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * (2 * σ) * Real.exp (-((4 * σ ^ 2)⁻¹) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  refine hdom.mono' ((continuous_gaussianDensity σ).mul continuous_abs).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (mul_nonneg (gaussianDensity_nonneg hσ t) (abs_nonneg t))]
  unfold gaussianDensity
  have h1 : |t| / (2 * σ) ≤ Real.exp (t ^ 2 / (4 * σ ^ 2)) := by
    have hsq : |t| / (2 * σ) ≤ 1 + (|t| / (2 * σ)) ^ 2 := by
      nlinarith [sq_nonneg (|t| / (2 * σ) - 1)]
    have hexp := Real.add_one_le_exp ((|t| / (2 * σ)) ^ 2)
    have hpow : (|t| / (2 * σ)) ^ 2 = t ^ 2 / (4 * σ ^ 2) := by
      rw [div_pow, sq_abs, mul_pow]; ring
    rw [hpow] at hsq hexp
    linarith
  have h2 : |t| ≤ (2 * σ) * Real.exp (t ^ 2 / (4 * σ ^ 2)) := by
    have hpos : 0 < 2 * σ := by positivity
    exact (div_le_iff₀ hpos).mp h1 |> le_trans le_rfl |> fun h => by linarith
  have hmul : Real.exp (-t ^ 2 / (2 * σ ^ 2)) * |t| ≤
      (2 * σ) * Real.exp (-((4 * σ ^ 2)⁻¹) * t ^ 2) := by
    calc Real.exp (-t ^ 2 / (2 * σ ^ 2)) * |t|
        ≤ Real.exp (-t ^ 2 / (2 * σ ^ 2)) * ((2 * σ) * Real.exp (t ^ 2 / (4 * σ ^ 2))) :=
          mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos _))
      _ = (2 * σ) * (Real.exp (-t ^ 2 / (2 * σ ^ 2)) * Real.exp (t ^ 2 / (4 * σ ^ 2))) := by ring
      _ = (2 * σ) * Real.exp (-t ^ 2 / (2 * σ ^ 2) + t ^ 2 / (4 * σ ^ 2)) := by rw [← Real.exp_add]
      _ = (2 * σ) * Real.exp (-((4 * σ ^ 2)⁻¹) * t ^ 2) := by congr 2; ring
  have hc : 0 ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by positivity
  calc (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-t ^ 2 / (2 * σ ^ 2)) * |t|
      = (Real.sqrt (2 * Real.pi) * σ)⁻¹ * (Real.exp (-t ^ 2 / (2 * σ ^ 2)) * |t|) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ * ((2 * σ) * Real.exp (-((4 * σ ^ 2)⁻¹) * t ^ 2)) :=
        mul_le_mul_of_nonneg_left hmul hc
    _ = (Real.sqrt (2 * Real.pi) * σ)⁻¹ * (2 * σ) * Real.exp (-((4 * σ ^ 2)⁻¹) * t ^ 2) := by ring

/-- Odd moment vanishes: `∫ t, gaussianDensity σ t * t = 0`. -/
lemma integral_gaussianDensity_mul_id {σ : ℝ} (hσ : 0 < σ) :
    ∫ t : ℝ, gaussianDensity σ t * t = 0 := by
  have hint : MeasureTheory.Integrable (fun t : ℝ => gaussianDensity σ t * t) := by
    refine (integrable_gaussianDensity_mul_abs hσ).mono'
      ((continuous_gaussianDensity σ).mul continuous_id).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianDensity_nonneg hσ t)]
  have htend := MeasureTheory.intervalIntegral_tendsto_integral hint
    Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  have hzero : ∀ R : ℝ, ∫ t in (-R)..R, gaussianDensity σ t * t = 0 := by
    intro R
    have h1 := intervalIntegral.integral_comp_neg (f := fun t => gaussianDensity σ t * t) (a := -R) (b := R)
    simp only [neg_neg] at h1
    have h2 : ∫ t in (-R)..R, gaussianDensity σ (-t) * (-t) =
        -(∫ t in (-R)..R, gaussianDensity σ t * t) := by
      have : ∀ t : ℝ, gaussianDensity σ (-t) * (-t) = -(gaussianDensity σ t * t) := fun t => by
        rw [gaussianDensity_even]; ring
      simp_rw [this, intervalIntegral.integral_neg]
    linarith
  have htend' : Filter.Tendsto (fun _ : ℝ => (0 : ℝ)) Filter.atTop
      (nhds (∫ t : ℝ, gaussianDensity σ t * t)) :=
    htend.congr fun R => hzero R
  exact tendsto_nhds_unique htend' tendsto_const_nhds

/-- Characteristic function of `gaussianDensity σ`:
`∫ t, (gaussianDensity σ t : ℂ) * cexp (I * E * t) = (Real.exp (-(σ^2 * E^2 / 2)) : ℂ)`. -/
lemma integral_gaussianDensity_cexp {σ : ℝ} (hσ : 0 < σ) (E : ℝ) :
    ∫ t : ℝ, (gaussianDensity σ t : ℂ) * Complex.exp (Complex.I * (E : ℂ) * (t : ℂ)) =
      (Real.exp (-(σ ^ 2 * E ^ 2 / 2)) : ℂ) := by
  let b : ℂ := ((2 * σ ^ 2)⁻¹ : ℝ)
  have hb : 0 < b.re := by
    show 0 < (((2 * σ ^ 2)⁻¹ : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    positivity
  let c : ℝ := -(E * σ ^ 2)
  have hshift := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb c
  have hrew : ∀ t : ℝ,
      (gaussianDensity σ t : ℂ) * Complex.exp (Complex.I * (E : ℂ) * (t : ℂ)) =
      (((Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(σ ^ 2 * E ^ 2 / 2)) : ℝ) : ℂ) *
        Complex.exp (-b * ((t : ℂ) + (c : ℂ) * Complex.I) ^ 2) := by
    intro t
    simp only [gaussianDensity, Complex.ofReal_mul, Complex.ofReal_exp]
    rw [mul_assoc, mul_assoc, mul_assoc]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hσ)
    simp only [b, c, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_div]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hσ0]
    linear_combination ((σ : ℂ) ^ 4 * (E : ℂ) ^ 2) * hI2
  simp_rw [hrew]
  rw [MeasureTheory.integral_const_mul, hshift]
  have hpi_b : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi) * σ : ℝ) : ℂ) := by
    have hpos : 0 ≤ Real.pi / (2 * σ ^ 2)⁻¹ := by positivity
    have h1 : (Real.pi : ℂ) / b = ((Real.pi / (2 * σ ^ 2)⁻¹ : ℝ) : ℂ) := by
      simp [b]
    rw [h1, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hpos]
    congr 1
    rw [← Real.sqrt_eq_rpow, div_inv_eq_mul,
      show Real.pi * (2 * σ ^ 2) = (2 * Real.pi) * σ ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hσ)]
  rw [hpi_b]
  push_cast
  have hne : (Real.sqrt (2 * Real.pi) * (σ : ℂ)) ≠ 0 := by
    exact_mod_cast (show Real.sqrt (2 * Real.pi) * σ ≠ 0 by positivity)
  have hne' : (Real.sqrt (2 * Real.pi) : ℂ) * (σ : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt (2 * Real.pi) * σ ≠ 0 by positivity)
  field_simp [hne']

/-- Exact scalar Hastings--Wen kernel identity:
`I * ∫ t, f_σ(t) * (∫ u in 0..t, cexp (I * E * u)) = if E = 0 then 0 else -((1 - exp(-σ²E²/2))/E)`. -/
lemma integral_gaussianDensity_hw_kernel {σ : ℝ} (hσ : 0 < σ) (E : ℝ) :
    Complex.I * ∫ t : ℝ, (gaussianDensity σ t : ℂ) *
        (∫ u in (0 : ℝ)..t, Complex.exp (Complex.I * (E : ℂ) * (u : ℂ))) =
      if E = 0 then 0 else -(((1 - Real.exp (-(σ ^ 2 * E ^ 2 / 2))) / E : ℝ) : ℂ) := by
  by_cases hE : E = 0
  · subst hE
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one, ↓reduceIte]
    have h1 : (fun t : ℝ => (gaussianDensity σ t : ℂ) * (t : ℂ)) =
        fun t => Complex.ofRealCLM (gaussianDensity σ t * t) := by ext t; simp
    have hint_id : MeasureTheory.Integrable (fun t : ℝ => gaussianDensity σ t * t) := by
      refine (integrable_gaussianDensity_mul_abs hσ).mono'
        ((continuous_gaussianDensity σ).mul continuous_id).aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianDensity_nonneg hσ t)]
    rw [h1, Complex.ofRealCLM.integral_comp_comm hint_id, integral_gaussianDensity_mul_id hσ,
      map_zero, mul_zero]
  · simp only [hE, ↓reduceIte]
    have hE_c : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE
    have hIE : Complex.I * (E : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hE_c
    have hinner : ∀ t : ℝ,
        ∫ u in (0 : ℝ)..t, Complex.exp (Complex.I * (E : ℂ) * (u : ℂ)) =
          (Complex.exp (Complex.I * (E : ℂ) * (t : ℂ)) - 1) / (Complex.I * (E : ℂ)) := by
      intro t
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (E : ℂ) * (u : ℂ)) / (Complex.I * (E : ℂ)))
            (Complex.exp (Complex.I * (E : ℂ) * (x : ℂ))) x := by
        intro x _
        have hlin : HasDerivAt (fun u : ℝ => Complex.I * (E : ℂ) * (u : ℂ)) (Complex.I * (E : ℂ)) x := by
          have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
          simpa using h1.const_mul (Complex.I * (E : ℂ))
        have hexp := hlin.cexp
        have hdiv := hexp.div_const (Complex.I * (E : ℂ))
        convert hdiv using 1
        field_simp [hIE]
      have hcont : Continuous (fun u : ℝ => Complex.exp (Complex.I * (E : ℂ) * (u : ℂ))) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      ring
    simp_rw [hinner]
    have hrew : ∀ t : ℝ,
        (gaussianDensity σ t : ℂ) * ((Complex.exp (Complex.I * (E : ℂ) * (t : ℂ)) - 1) / (Complex.I * (E : ℂ))) =
        (Complex.I * (E : ℂ))⁻¹ *
          ((gaussianDensity σ t : ℂ) * Complex.exp (Complex.I * (E : ℂ) * (t : ℂ)) -
            (gaussianDensity σ t : ℂ)) := by
      intro t; ring
    simp_rw [hrew]
    rw [MeasureTheory.integral_const_mul]
    have hint1 : MeasureTheory.Integrable
        (fun t : ℝ => (gaussianDensity σ t : ℂ) * Complex.exp (Complex.I * (E : ℂ) * (t : ℂ))) := by
      have hcont_gd : Continuous (fun t : ℝ => (gaussianDensity σ t : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_gaussianDensity σ)
      refine (integrable_gaussianDensity hσ).mono' (hcont_gd.mul (by fun_prop)).aestronglyMeasurable ?_
      filter_upwards with t
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussianDensity_nonneg hσ t)]
      have hcexp : ‖Complex.exp (Complex.I * (E : ℂ) * (t : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        have : (Complex.I * (E : ℂ) * (t : ℂ)).re = 0 := by simp
        rw [this, Real.exp_zero]
      rw [hcexp, mul_one]
    have hint2 : MeasureTheory.Integrable (fun t : ℝ => (gaussianDensity σ t : ℂ)) :=
      (integrable_gaussianDensity hσ).ofReal
    have hgd_ofReal : ∫ t : ℝ, (gaussianDensity σ t : ℂ) = ((∫ t : ℝ, gaussianDensity σ t : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (integrable_gaussianDensity hσ)
    rw [MeasureTheory.integral_sub hint1 hint2, integral_gaussianDensity_cexp hσ E,
      hgd_ofReal, integral_gaussianDensity hσ, Complex.ofReal_one]
    push_cast
    field_simp [hE_c, Complex.I_ne_zero]
    ring

/-- Gaussian tail first moment:
`∫ t in {t : ℝ | T < |t|}, gaussianDensity σ t * |t| = σ * √(2 / π) * exp(-T² / (2σ²))` for `T ≥ 0`. -/
lemma integral_gaussianDensity_tail {σ T : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T) :
    ∫ t in {t : ℝ | T < |t|}, gaussianDensity σ t * |t| =
      σ * Real.sqrt (2 / Real.pi) * Real.exp (-T ^ 2 / (2 * σ ^ 2)) := by
  -- Split {T < |t|} = Ioi T ∪ Iio (-T)
  have hset : {t : ℝ | T < |t|} = Set.Ioi T ∪ Set.Iio (-T) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor
    · intro h; rcases h with h | h
      · left; exact h
      · right; linarith
    · intro h; rcases h with h | h
      · left; exact h
      · right; linarith
  have hdisj : Disjoint (Set.Ioi T) (Set.Iio (-T)) := by
    rw [Set.disjoint_left]; intro t h1 h2
    simp only [Set.mem_Ioi, Set.mem_Iio] at h1 h2; linarith
  have hint := integrable_gaussianDensity_mul_abs hσ
  rw [hset, MeasureTheory.setIntegral_union hdisj measurableSet_Iio hint.integrableOn hint.integrableOn]
  -- Symmetry: integral over Iio (-T) equals integral over Ioi T via interval limits
  have hsymm : ∫ t in Set.Iio (-T), gaussianDensity σ t * |t| =
      ∫ t in Set.Ioi T, gaussianDensity σ t * |t| := by
    have hIic : ∫ t in Set.Iio (-T), gaussianDensity σ t * |t| =
        ∫ t in Set.Iic (-T), gaussianDensity σ t * |t| :=
      (MeasureTheory.integral_Iic_eq_integral_Iio).symm
    rw [hIic]
    have ht1 : Filter.Tendsto (fun R : ℝ => ∫ t in (-R)..(-T), gaussianDensity σ t * |t|)
        Filter.atTop (nhds (∫ t in Set.Iic (-T), gaussianDensity σ t * |t|)) :=
      MeasureTheory.intervalIntegral_tendsto_integral_Iic (-T) hint.integrableOn Filter.tendsto_neg_atTop_atBot
    have ht2 : Filter.Tendsto (fun R : ℝ => ∫ t in T..R, gaussianDensity σ t * |t|)
        Filter.atTop (nhds (∫ t in Set.Ioi T, gaussianDensity σ t * |t|)) :=
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi T hint.integrableOn Filter.tendsto_id
    have heq_int : ∀ R : ℝ, ∫ t in (-R)..(-T), gaussianDensity σ t * |t| =
        ∫ t in T..R, gaussianDensity σ t * |t| := by
      intro R
      have h1 := intervalIntegral.integral_comp_neg (f := fun t => gaussianDensity σ t * |t|) (a := T) (b := R)
      have h2 : ∀ t : ℝ, gaussianDensity σ (-t) * |-t| = gaussianDensity σ t * |t| := fun t => by
        rw [gaussianDensity_even, abs_neg]
      simp_rw [h2] at h1
      exact h1.symm
    simp_rw [heq_int] at ht1
    exact tendsto_nhds_unique ht1 ht2
  rw [hsymm, ← two_mul]
  -- Evaluate ∫_{T}^{∞} gaussianDensity σ t * t dt via FTC on [T, R] and R → ∞
  have heq_Ioi : ∫ t in Set.Ioi T, gaussianDensity σ t * |t| =
      ∫ t in Set.Ioi T, gaussianDensity σ t * t := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [abs_of_nonneg (by linarith [Set.mem_Ioi.mp ht])]
  rw [heq_Ioi]
  have hint_pos : MeasureTheory.IntegrableOn (fun t => gaussianDensity σ t * t) (Set.Ioi T) := by
    refine hint.integrableOn.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only
    rw [abs_of_nonneg (by linarith [Set.mem_Ioi.mp ht])]
  let F : ℝ → ℝ := fun t => -((Real.sqrt (2 * Real.pi))⁻¹ * σ * Real.exp (-t ^ 2 / (2 * σ ^ 2)))
  have hderiv : ∀ x : ℝ, HasDerivAt F (gaussianDensity σ x * x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / (2 * σ ^ 2)) (-x / σ ^ 2) x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have h2 := (hp.neg).div_const (2 * σ ^ 2)
      convert h2 using 1
      have hσ0 : σ ≠ 0 := ne_of_gt hσ
      field_simp [hσ0]
    have h2 := (h1.exp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ * σ)).neg
    convert h2 using 1
    unfold gaussianDensity
    have hσ0 : σ ≠ 0 := ne_of_gt hσ
    have hpi0 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hσ0, hpi0]
  have htend_int : Filter.Tendsto (fun R : ℝ => ∫ t in T..R, gaussianDensity σ t * t)
      Filter.atTop (nhds (∫ t in Set.Ioi T, gaussianDensity σ t * t)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi T hint_pos Filter.tendsto_id
  have htend_F : Filter.Tendsto (fun R : ℝ => F R - F T) Filter.atTop (nhds (0 - F T)) := by
    have hF0 : Filter.Tendsto F Filter.atTop (nhds 0) := by
      have hquad : Filter.Tendsto (fun R : ℝ => -R ^ 2 / (2 * σ ^ 2)) Filter.atTop Filter.atBot := by
        have h1 : Filter.Tendsto (fun R : ℝ => R ^ 2) Filter.atTop Filter.atTop :=
          Filter.tendsto_pow_atTop (by norm_num)
        have h2 : Filter.Tendsto (fun R : ℝ => R ^ 2 / (2 * σ ^ 2)) Filter.atTop Filter.atTop :=
          h1.atTop_div_const (by positivity)
        have h3 := Filter.tendsto_neg_atTop_atBot.comp h2
        refine h3.congr fun R => ?_; simp [neg_div]
      have hexp := Real.tendsto_exp_atBot.comp hquad
      simpa [F] using ((hexp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ * σ)).neg)
    exact hF0.sub tendsto_const_nhds
  have hftc_eq : (fun R : ℝ => ∫ t in T..R, gaussianDensity σ t * t) = fun R => F R - F T := by
    ext R
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      ((continuous_gaussianDensity σ |>.mul continuous_id).intervalIntegrable T R)
  rw [hftc_eq] at htend_int
  have hval : ∫ t in Set.Ioi T, gaussianDensity σ t * t = -F T := by
    simpa using tendsto_nhds_unique htend_int htend_F
  rw [hval]
  simp only [F, neg_neg]
  have hsq2 : 2 * (Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt (2 / Real.pi) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp [h2, hpi]
    linarith
  calc 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * σ * Real.exp (-T ^ 2 / (2 * σ ^ 2)))
      = (2 * (Real.sqrt (2 * Real.pi))⁻¹) * σ * Real.exp (-T ^ 2 / (2 * σ ^ 2)) := by ring
    _ = Real.sqrt (2 / Real.pi) * σ * Real.exp (-T ^ 2 / (2 * σ ^ 2)) := by rw [hsq2]
    _ = σ * Real.sqrt (2 / Real.pi) * Real.exp (-T ^ 2 / (2 * σ ^ 2)) := by ring

/-! ## 2. Pure-state trace norm bound and abstract Hastings--Wen spectral flow -/

section AbstractSpectralFlow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Outer-product matrix `|u⟩⟨v|` (`(ketBra u v) i j = u i * star (v j)`). -/
def ketBra (u v : ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => u i * star (v j)

/-- Euclidean `L²` norm of a vector `u : ι → ℂ`. -/
noncomputable def vecNorm (u : ι → ℂ) : ℝ :=
  Real.sqrt (∑ i : ι, ‖u i‖ ^ 2)

omit [DecidableEq ι] in
lemma vecNorm_nonneg (u : ι → ℂ) : 0 ≤ vecNorm u := Real.sqrt_nonneg _

omit [DecidableEq ι] in
lemma vecNorm_sq (u : ι → ℂ) : vecNorm u ^ 2 = ∑ i : ι, ‖u i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq ι] in
lemma vecNorm_eq_euclidean (u : ι → ℂ) :
    vecNorm u = ‖(WithLp.toLp 2 u : EuclideanSpace ℂ ι)‖ := by
  have h1 : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ ι)‖ ^ 2 = ∑ i : ι, ‖u i‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  nlinarith [vecNorm_nonneg u, norm_nonneg (WithLp.toLp 2 u : EuclideanSpace ℂ ι), vecNorm_sq u]

lemma vecNorm_mulVec_le (A : Matrix ι ι ℂ) (u : ι → ℂ) :
    vecNorm (A *ᵥ u) ≤ opNorm A * vecNorm u := by
  rw [vecNorm_eq_euclidean, vecNorm_eq_euclidean]
  change ‖(Matrix.toEuclideanLin A).toContinuousLinearMap (WithLp.toLp 2 u)‖ ≤
    ‖A‖ * ‖(WithLp.toLp 2 u : EuclideanSpace ℂ ι)‖
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin A).toContinuousLinearMap (WithLp.toLp 2 u)

lemma vecNorm_unitary_mulVec {U : Matrix ι ι ℂ} (hU : IsUnitaryMat U) (u : ι → ℂ) :
    vecNorm (U *ᵥ u) = vecNorm u := by
  have hsq : vecNorm (U *ᵥ u) ^ 2 = vecNorm u ^ 2 := by
    rw [vecNorm_sq, vecNorm_sq]
    have hdot : star (U *ᵥ u) ⬝ᵥ (U *ᵥ u) = star u ⬝ᵥ u := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
    have hre := congrArg Complex.re hdot
    rwa [re_star_dotProduct_self, re_star_dotProduct_self] at hre
  nlinarith [vecNorm_nonneg (U *ᵥ u), vecNorm_nonneg u]

/-- Trace norm of a rank-one outer product `|u⟩⟨v|` equals `vecNorm u * vecNorm v`. -/
lemma traceNorm_ketBra (u v : ι → ℂ) :
    traceNorm (ketBra u v) = vecNorm u * vecNorm v := by
  -- (|u⟩⟨v|)ᴴ * (|u⟩⟨v|) = ‖u‖² * |v⟩⟨v|
  have hprod : (ketBra u v)ᴴ * ketBra u v = ((vecNorm u ^ 2 : ℝ) : ℂ) • ketBra v v := by
    ext i j
    simp only [ketBra, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : ∑ k : ι, star (u k * star (v i)) * (u k * star (v j)) =
        (∑ k : ι, star (u k) * u k) * (v i * star (v j)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _
      simp only [star_mul', star_star]; ring
    rw [h1]
    congr 1
    rw [vecNorm_sq]
    push_cast
    apply Finset.sum_congr rfl; intro k _
    rw [RCLike.star_def, Complex.conj_mul']
  -- Check CFC.sqrt of ‖u‖² |v⟩⟨v| equals (‖u‖ / ‖v‖) |v⟩⟨v| (or 0 if v = 0)
  by_cases hv : vecNorm v = 0
  · have hv0 : v = 0 := by
      ext i
      have hsq : ∑ j : ι, ‖v j‖ ^ 2 = 0 := by rw [← vecNorm_sq, hv]; norm_num
      have hi : ‖v i‖ ^ 2 ≤ 0 := by
        have := Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        linarith
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (v i)])
    have hkb0 : ketBra u v = 0 := by ext i j; simp [ketBra, hv0]
    rw [hkb0, hv, mul_zero]
    simp [traceNorm]
  · have hv_pos : 0 < vecNorm v := lt_of_le_of_ne (vecNorm_nonneg v) (Ne.symm hv)
    let S : Matrix ι ι ℂ := (((vecNorm u / vecNorm v : ℝ) : ℂ)) • ketBra v v
    have hS_psd : S.PosSemidef := by
      have hvv_psd : (ketBra v v).PosSemidef := by
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
        · ext i j; simp [ketBra, star_mul', mul_comm]
        · intro x
          have h1 : star x ⬝ᵥ (ketBra v v *ᵥ x) = star (star v ⬝ᵥ x) * (star v ⬝ᵥ x) := by
            simp only [dotProduct, Matrix.mulVec, ketBra, Finset.mul_sum, Finset.sum_mul,
              star_sum, star_mul', star_star, Pi.star_apply]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            ring
          rw [h1, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
          exact Complex.zero_le_real.mpr (sq_nonneg _)
      have hc : 0 ≤ vecNorm u / vecNorm v := div_nonneg (vecNorm_nonneg u) (le_of_lt hv_pos)
      have hdiag : S = ((Real.sqrt (vecNorm u / vecNorm v) : ℂ) • (1 : Matrix ι ι ℂ))ᴴ *
          ketBra v v * ((Real.sqrt (vecNorm u / vecNorm v) : ℂ) • (1 : Matrix ι ι ℂ)) := by
        simp only [S, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
          Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
          smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hc]
      rw [hdiag]
      exact hvv_psd.conjTranspose_mul_mul_same _
    have hS_sq : S * S = (ketBra u v)ᴴ * ketBra u v := by
      rw [hprod]
      have hvv_sq : ketBra v v * ketBra v v = ((vecNorm v ^ 2 : ℝ) : ℂ) • ketBra v v := by
        ext i j
        simp only [ketBra, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
        have h1 : ∑ k : ι, v i * star (v k) * (v k * star (v j)) =
            (∑ k : ι, star (v k) * v k) * (v i * star (v j)) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
        rw [h1]; congr 1; rw [vecNorm_sq]; push_cast
        apply Finset.sum_congr rfl; intro k _; rw [RCLike.star_def, Complex.conj_mul']
      simp only [S, Matrix.smul_mul, Matrix.mul_smul, hvv_sq, smul_smul]
      congr 1
      have hv_c : (vecNorm v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hv_pos)
      push_cast
      field_simp [hv_c]
    have hsqrt : CFC.sqrt ((ketBra u v)ᴴ * ketBra u v) = S := by
      have h1 : CFC.sqrt (S * S) = S :=
        (CFC.sqrt_eq_iff (S * S) S
          (Matrix.nonneg_iff_posSemidef.mpr (by rw [hS_sq]; exact Matrix.posSemidef_conjTranspose_mul_self _))
          (Matrix.nonneg_iff_posSemidef.mpr hS_psd)).mpr rfl
      rwa [hS_sq] at h1
    unfold traceNorm
    rw [hsqrt]
    simp only [S, Matrix.trace_smul, smul_eq_mul]
    have htr_vv : (ketBra v v).trace = ((vecNorm v ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, ketBra, vecNorm_sq]
      push_cast
      apply Finset.sum_congr rfl; intro i _
      rw [mul_comm, RCLike.star_def, Complex.conj_mul']
    rw [htr_vv, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp [ne_of_gt hv_pos]

/-- Pure-state trace-norm bound: for unit vectors `u, v`, `traceNorm (|u⟩⟨u| - |v⟩⟨v|) ≤ 2 ‖u - v‖₂`. -/
lemma traceNorm_ketBra_sub_le {u v : ι → ℂ} (hu : vecNorm u = 1) (hv : vecNorm v = 1) :
    traceNorm (ketBra u u - ketBra v v) ≤ 2 * vecNorm (u - v) := by
  have hsplit : ketBra u u - ketBra v v = ketBra (u - v) u + ketBra v (u - v) := by
    ext i j
    simp only [ketBra, Matrix.sub_apply, Matrix.add_apply, Pi.sub_apply, star_sub]
    ring
  rw [hsplit]
  calc traceNorm (ketBra (u - v) u + ketBra v (u - v))
      ≤ traceNorm (ketBra (u - v) u) + traceNorm (ketBra v (u - v)) := traceNorm_add_le _ _
    _ = vecNorm (u - v) * vecNorm u + vecNorm v * vecNorm (u - v) := by
        rw [traceNorm_ketBra, traceNorm_ketBra]
    _ = 2 * vecNorm (u - v) := by rw [hu, hv]; ring

/-- Exact Hastings--Wen spectral-flow generator `K_s = ∫_ℝ f_σ(t) ∫_0^t e^{iuH} H' e^{-iuH} du dt`. -/
noncomputable def hwSpectralFlowExact (σ : ℝ) (H H' : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∫ t : ℝ, (gaussianDensity σ t : ℂ) •
    (∫ u in (0 : ℝ)..t, matExp ((Complex.I * (u : ℂ)) • H) * H' *
      (matExp ((Complex.I * (u : ℂ)) • H))ᴴ)

/-- Time-truncated Hastings--Wen spectral-flow generator `K_s^{(T)}` (`|t| ≤ T`). -/
noncomputable def hwSpectralFlowTrunc (σ T : ℝ) (H H' : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∫ t in (-T)..T, (gaussianDensity σ t : ℂ) •
    (∫ u in (0 : ℝ)..t, matExp ((Complex.I * (u : ℂ)) • H) * H' *
      (matExp ((Complex.I * (u : ℂ)) • H))ᴴ)

/-- Norm bound on the inner time-evolved integral:
`opNorm (∫ u in 0..t, e^{iuH} H' e^{-iuH}) ≤ opNorm H' * |t|`. -/
lemma opNorm_hw_inner_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (H' : Matrix ι ι ℂ) (t : ℝ) :
    opNorm (∫ u in (0 : ℝ)..t, matExp ((Complex.I * (u : ℂ)) • H) * H' *
      (matExp ((Complex.I * (u : ℂ)) • H))ᴴ) ≤ opNorm H' * |t| := by
  have hnorm_pt : ∀ u : ℝ,
      opNorm (matExp ((Complex.I * (u : ℂ)) • H) * H' * (matExp ((Complex.I * (u : ℂ)) • H))ᴴ) =
        opNorm H' := by
    intro u
    have hU := matExp_i_smul_hermitian_isUnitary hH u
    rw [opNorm_mul_unitary _ (isUnitaryMat_conjTranspose hU), opNorm_unitary_mul hU]
  have hstep1 : opNorm (∫ u in (0 : ℝ)..t, matExp ((Complex.I * (u : ℂ)) • H) * H' *
      (matExp ((Complex.I * (u : ℂ)) • H))ᴴ) ≤
      |∫ u in (0 : ℝ)..t, opNorm (matExp ((Complex.I * (u : ℂ)) • H) * H' *
        (matExp ((Complex.I * (u : ℂ)) • H))ᴴ)| :=
    intervalIntegral.norm_integral_le_abs_integral_norm
  simp_rw [hnorm_pt] at hstep1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, abs_mul,
    abs_of_nonneg (opNorm_nonneg H'), mul_comm] at hstep1
  exact hstep1

/-- Time-truncation error bound:
`opNorm (hwSpectralFlowExact σ H H' - hwSpectralFlowTrunc σ T H H') ≤ σ * √(2/π) * exp(-T²/(2σ²)) * opNorm H'`. -/
lemma opNorm_hwSpectralFlow_sub_trunc_le {σ T : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (H' : Matrix ι ι ℂ) :
    opNorm (hwSpectralFlowExact σ H H' - hwSpectralFlowTrunc σ T H H') ≤
      σ * Real.sqrt (2 / Real.pi) * Real.exp (-T ^ 2 / (2 * σ ^ 2)) * opNorm H' := by
  let g : ℝ → Matrix ι ι ℂ := fun t =>
    (gaussianDensity σ t : ℂ) •
      (∫ u in (0 : ℝ)..t, matExp ((Complex.I * (u : ℂ)) • H) * H' *
        (matExp ((Complex.I * (u : ℂ)) • H))ᴴ)
  have hg_cont : Continuous g := by
    have hUcont : Continuous (fun u : ℝ => matExp ((Complex.I * (u : ℂ)) • H)) :=
      continuous_matExp_i_smul H
    have hinner_cont : Continuous (fun u : ℝ =>
        matExp ((Complex.I * (u : ℂ)) • H) * H' * (matExp ((Complex.I * (u : ℂ)) • H))ᴴ) :=
      (hUcont.mul continuous_const).mul (continuous_star.comp hUcont)
    have hprim : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t,
        matExp ((Complex.I * (u : ℂ)) • H) * H' * (matExp ((Complex.I * (u : ℂ)) • H))ᴴ) :=
      intervalIntegral.continuous_primitive (fun a b => hinner_cont.intervalIntegrable a b) 0
    exact (Complex.continuous_ofReal.comp (continuous_gaussianDensity σ)).smul hprim
  have hg_norm : ∀ t : ℝ, ‖g t‖ ≤ gaussianDensity σ t * |t| * opNorm H' := by
    intro t
    simp only [g, norm_smul, Complex.norm_real, Real.norm_of_nonneg (gaussianDensity_nonneg hσ t)]
    calc gaussianDensity σ t * opNorm (∫ u in (0 : ℝ)..t,
            matExp ((Complex.I * (u : ℂ)) • H) * H' * (matExp ((Complex.I * (u : ℂ)) • H))ᴴ)
        ≤ gaussianDensity σ t * (opNorm H' * |t|) :=
          mul_le_mul_of_nonneg_left (opNorm_hw_inner_le hH H' t) (gaussianDensity_nonneg hσ t)
      _ = gaussianDensity σ t * |t| * opNorm H' := by ring
  have hg_int : MeasureTheory.Integrable g :=
    ((integrable_gaussianDensity_mul_abs hσ).mul_const (opNorm H')).mono'
      hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall hg_norm)
  -- Express difference as integral over {t | T < |t|} (using Ioc (-T) T complement)
  have hdiff : hwSpectralFlowExact σ H H' - hwSpectralFlowTrunc σ T H H' =
      ∫ t in {t : ℝ | T < |t|}, g t := by
    unfold hwSpectralFlowExact hwSpectralFlowTrunc
    change (∫ t : ℝ, g t) - (∫ t in (-T)..T, g t) = ∫ t in {t : ℝ | T < |t|}, g t
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    have hunion : Set.Ioc (-T) T ∪ (Set.Ioc (-T) T)ᶜ = Set.univ := Set.union_compl_self _
    have hsplit : ∫ t : ℝ, g t = (∫ t in Set.Ioc (-T) T, g t) + ∫ t in (Set.Ioc (-T) T)ᶜ, g t := by
      rw [← MeasureTheory.setIntegral_univ, ← hunion,
        MeasureTheory.setIntegral_union disjoint_compl_right measurableSet_Ioc.compl
          hg_int.integrableOn hg_int.integrableOn]
    rw [hsplit, add_sub_cancel_left]
    -- {T < |t|} and (Ioc (-T) T)ᶜ differ only at {-T, T} which has measure zero
    have hae : (Set.Ioc (-T) T)ᶜ =ᵐ[MeasureTheory.volume] {t : ℝ | T < |t|} := by
      rw [MeasureTheory.ae_eq_set]
      have hzero : MeasureTheory.volume ({-T} : Set ℝ) = 0 := MeasureTheory.measure_singleton _
      constructor
      · refine MeasureTheory.measure_mono_null (fun t ⟨h1, h2⟩ => ?_) hzero
        simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le,
          Set.mem_ofPred_eq, abs_le] at h1 h2
        simp only [Set.mem_singleton_iff]
        rcases h1 with h1 | h1 <;> linarith [h2.1, h2.2]
      · refine MeasureTheory.measure_mono_null (fun t ⟨h1, h2⟩ => ?_) MeasureTheory.measure_empty
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_not, Set.mem_Ioc, lt_abs] at h1 h2
        rcases h1 with h1 | h1 <;> linarith [h2.1, h2.2]
    exact MeasureTheory.setIntegral_congr_set hae
  change ‖hwSpectralFlowExact σ H H' - hwSpectralFlowTrunc σ T H H'‖ ≤ _
  rw [hdiff]
  calc ‖∫ t in {t : ℝ | T < |t|}, g t‖
      ≤ ∫ t in {t : ℝ | T < |t|}, ‖g t‖ := MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t in {t : ℝ | T < |t|}, gaussianDensity σ t * |t| * opNorm H' :=
        MeasureTheory.integral_mono hg_int.integrableOn.norm
          ((integrable_gaussianDensity_mul_abs hσ).mul_const (opNorm H')).integrableOn hg_norm
    _ = (∫ t in {t : ℝ | T < |t|}, gaussianDensity σ t * |t|) * opNorm H' :=
        MeasureTheory.integral_mul_const _ _
    _ = σ * Real.sqrt (2 / Real.pi) * Real.exp (-T ^ 2 / (2 * σ ^ 2)) * opNorm H' := by
        rw [integral_gaussianDensity_tail hσ hT]

/-- Exact Hastings--Wen ground-state residual bound:
if `H` is positive semidefinite with spectral gap `γ₀ > 0` (`γ₀ • H ≤ₗ H * H`),
`H *ᵥ ψ = 0`, `H *ᵥ ψ' = -(H' *ᵥ ψ)`, and `star ψ ⬝ᵥ ψ' = 0`, then
`vecNorm (ψ' - (I • hwSpectralFlowExact σ H H') *ᵥ ψ) ≤ (exp(-σ²γ₀²/2) / γ₀) * opNorm H' * vecNorm ψ`. -/
theorem vecNorm_hwSpectralFlow_residual_le {σ γ₀ : ℝ} (hσ : 0 < σ) (hγ₀ : 0 < γ₀)
    {H H' : Matrix ι ι ℂ} (hH : H.IsHermitian) (hH_psd : H.PosSemidef)
    (hgap : loewnerLe ((γ₀ : ℂ) • H) (H * H))
    {ψ ψ' : ι → ℂ} (hgs : H *ᵥ ψ = 0)
    (hunique : ∀ v : ι → ℂ, H *ᵥ v = 0 → ∃ c : ℂ, v = c • ψ)
    (hdiff_gs : H *ᵥ ψ' = -(H' *ᵥ ψ))
    (hpt : star ψ ⬝ᵥ ψ' = 0) :
    vecNorm (ψ' - (Complex.I • hwSpectralFlowExact σ H H') *ᵥ ψ) ≤
      (Real.exp (-(σ ^ 2 * γ₀ ^ 2 / 2)) / γ₀) * opNorm H' * vecNorm ψ := by
  -- Diagonalize H = U * diag(λ) * Uᴴ
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary.val
  have hU : IsUnitaryMat U := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  have hU' : IsUnitaryMat Uᴴ := isUnitaryMat_conjTranspose hU
  have hUU' : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  let ev : ι → ℝ := hH.eigenvalues
  have hspec : H = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
    have h := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h; exact h
  -- Every eigenvalue satisfies ev k = 0 ∨ γ₀ ≤ ev k
  have hev_nonneg : ∀ k : ι, 0 ≤ ev k := fun k => by
    have := hH_psd.eigenvalues_nonneg k; exact this
  have hev_gap : ∀ k : ι, ev k = 0 ∨ γ₀ ≤ ev k := by
    intro k
    let vk : ι → ℂ := U *ᵥ Pi.single k 1
    have hHvk : H *ᵥ vk = (ev k : ℂ) • vk := by
      conv_lhs => rw [hspec]
      have h1 : (U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ) *ᵥ vk =
          U *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ ev) *ᵥ Pi.single k 1) := by
        simp only [vk]
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (U * _) Uᴴ U, hU, Matrix.mul_one,
          ← Matrix.mulVec_mulVec]
      have h2 : Matrix.diagonal (RCLike.ofReal ∘ ev) *ᵥ Pi.single k (1 : ℂ) =
          (ev k : ℂ) • Pi.single k 1 := by
        ext j; rw [Matrix.mulVec_diagonal]; by_cases hj : j = k <;> simp [hj]
      rw [h1, h2, Matrix.mulVec_smul]
    have hvk_norm : (star vk ⬝ᵥ vk).re = 1 := by
      have hd : star vk ⬝ᵥ vk = 1 := by
        simp only [vk]
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
          Matrix.vecMul_one, dotProduct]
        simp [Pi.single_apply]
      rw [hd]; simp
    have hgap_v : 0 ≤ (star vk ⬝ᵥ ((H * H - (γ₀ : ℂ) • H) *ᵥ vk)).re := hgap.re_dotProduct_nonneg vk
    have hH2vk : (H * H) *ᵥ vk = ((ev k ^ 2 : ℝ) : ℂ) • vk := by
      rw [← Matrix.mulVec_mulVec, hHvk, Matrix.mulVec_smul, hHvk, smul_smul]
      push_cast; ring_nf
    have hre : (star vk ⬝ᵥ ((H * H - (γ₀ : ℂ) • H) *ᵥ vk)).re = ev k ^ 2 - γ₀ * ev k := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hH2vk, hHvk, smul_smul, dotProduct_sub,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.sub_re,
        ← Complex.ofReal_mul, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_re, Complex.ofReal_im, hvk_norm]
      ring
    rw [hre] at hgap_v
    rcases eq_or_lt_of_le (hev_nonneg k) with h0 | hpos
    · left; exact h0.symm
    · right; nlinarith
  -- Transform vectors to eigenbasis: φ = Uᴴ *ᵥ ψ, φ' = Uᴴ *ᵥ ψ', w = Uᴴ *ᵥ (H' *ᵥ ψ)
  let φ : ι → ℂ := Uᴴ *ᵥ ψ
  let φ' : ι → ℂ := Uᴴ *ᵥ ψ'
  let w : ι → ℂ := Uᴴ *ᵥ (H' *ᵥ ψ)
  -- Since H *ᵥ ψ = 0, ev k * φ k = 0 for every k
  have hφ_gs : ∀ k : ι, (ev k : ℂ) * φ k = 0 := by
    intro k
    have h1 : (Uᴴ * H * U) *ᵥ φ = 0 := by
      simp only [φ]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Uᴴ * H) U Uᴴ, hUU', Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hgs, Matrix.mulVec_zero]
    have h2 : Uᴴ * H * U = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
      conv_lhs => rw [hspec]
      calc Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ ev) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (RCLike.ofReal ∘ ev) := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    rw [h2] at h1
    have hk := congrFun h1 k
    simpa [Matrix.mulVec_diagonal] using hk
  -- From H *ᵥ ψ' = -(H' *ᵥ ψ), we get ev k * φ' k = -w k
  have hφ'_eq : ∀ k : ι, (ev k : ℂ) * φ' k = -w k := by
    intro k
    have h1 : (Uᴴ * H * U) *ᵥ φ' = -w := by
      simp only [φ', w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Uᴴ * H) U Uᴴ, hUU', Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hdiff_gs, Matrix.mulVec_neg]
    have h2 : Uᴴ * H * U = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
      conv_lhs => rw [hspec]
      calc Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ ev) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (RCLike.ofReal ∘ ev) := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    rw [h2] at h1
    have hk := congrFun h1 k
    simpa [Matrix.mulVec_diagonal] using hk
  -- Compute matrix exponential in eigenbasis: matExp ((I * u) • H) = U * diag(cexp (I * ev k * u)) * Uᴴ
  have hexp_spec : ∀ u : ℝ,
      matExp ((Complex.I * (u : ℂ)) • H) =
        U * Matrix.diagonal (fun k => Complex.exp (Complex.I * (ev k : ℂ) * (u : ℂ))) * Uᴴ := by
    intro u
    have hU_unit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr
      (isUnit_of_mul_isUnit_right (x := Uᴴ.det) (by rw [← Matrix.det_mul, hU, Matrix.det_one]; exact isUnit_one))
    have hU_inv : U⁻¹ = Uᴴ := by
      have hu := (Matrix.isUnit_iff_isUnit_det U).mp hU_unit
      calc U⁻¹ = Uᴴ * (U * U⁻¹) := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
        _ = Uᴴ := by rw [Matrix.mul_nonsing_inv U hu, Matrix.mul_one]
    unfold matExp
    have hconj : (Complex.I * (u : ℂ)) • H =
        U * Matrix.diagonal (fun k => Complex.I * (ev k : ℂ) * (u : ℂ)) * U⁻¹ := by
      rw [hU_inv, hspec, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 1; congr 1
      ext i j; by_cases hij : i = j <;> simp [hij]; ring
    rw [hconj, Matrix.exp_conj _ _ hU_unit, hU_inv, Matrix.exp_diagonal]
    congr 1; congr 1; ext i j; by_cases hij : i = j <;> simp [hij, Complex.exp_eq_exp_ℂ]
  -- Compute (Uᴴ *ᵥ ((I • hwSpectralFlowExact σ H H') *ᵥ ψ)) k
  have hflow_comp : ∀ k : ι,
      (Uᴴ *ᵥ ((Complex.I • hwSpectralFlowExact σ H H') *ᵥ ψ)) k =
        (if ev k = 0 then 0 else -(((1 - Real.exp (-(σ ^ 2 * ev k ^ 2 / 2))) / ev k : ℝ) : ℂ)) * w k := by
    intro k
    let L : Matrix ι ι ℂ →L[ℝ] ℂ :=
      { toFun := fun M => (Uᴴ *ᵥ (M *ᵥ ψ)) k
        map_add' := fun A B => by
          rw [Matrix.add_mulVec, Matrix.mulVec_add, Pi.add_apply]
        map_smul' := fun r A => by
          simp only [RingHom.id_apply, ← Complex.coe_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
            Pi.smul_apply, smul_eq_mul]
        cont := by
          have hrew : (fun M : Matrix ι ι ℂ => (Uᴴ *ᵥ (M *ᵥ ψ)) k) =
              fun M => ∑ i : ι, Uᴴ k i * ∑ j : ι, M i j * ψ j := by
            ext M; simp [Matrix.mulVec, dotProduct]
          rw [hrew]
          have hcont_entry : ∀ i j : ι, Continuous (fun M : Matrix ι ι ℂ => M i j) := fun i j =>
            (continuous_apply j).comp (continuous_apply i)
          fun_prop }
    have hg_int : MeasureTheory.Integrable (fun t : ℝ => (gaussianDensity σ t : ℂ) •
        (∫ u in (0 : ℝ)..t, matExp ((Complex.I * (u : ℂ)) • H) * H' *
          (matExp ((Complex.I * (u : ℂ)) • H))ᴴ)) := by
      refine ((integrable_gaussianDensity_mul_abs hσ).mul_const (opNorm H')).mono' ?_ ?_
      · have hUcont := continuous_matExp_i_smul H
        have hinner : Continuous (fun u : ℝ => matExp ((Complex.I * (u : ℂ)) • H) * H' *
            (matExp ((Complex.I * (u : ℂ)) • H))ᴴ) :=
          (hUcont.mul continuous_const).mul (continuous_star.comp hUcont)
        have hprim := intervalIntegral.continuous_primitive
          (fun a b => hinner.intervalIntegrable (μ := MeasureTheory.volume) a b) 0
        exact ((Complex.continuous_ofReal.comp (continuous_gaussianDensity σ)).smul hprim).aestronglyMeasurable
      · filter_upwards with t
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (gaussianDensity_nonneg hσ t)]
        calc gaussianDensity σ t * opNorm _ ≤ gaussianDensity σ t * (opNorm H' * |t|) :=
              mul_le_mul_of_nonneg_left (opNorm_hw_inner_le hH H' t) (gaussianDensity_nonneg hσ t)
          _ = gaussianDensity σ t * |t| * opNorm H' := by ring
    have hL_comm : (Uᴴ *ᵥ ((Complex.I • hwSpectralFlowExact σ H H') *ᵥ ψ)) k =
        Complex.I * ∫ t : ℝ, (gaussianDensity σ t : ℂ) *
          (∫ u in (0 : ℝ)..t, L (matExp ((Complex.I * (u : ℂ)) • H) * H' *
            (matExp ((Complex.I * (u : ℂ)) • H))ᴴ)) := by
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
      change L (hwSpectralFlowExact σ H H') = _
      unfold hwSpectralFlowExact
      rw [← L.integral_comp_comm hg_int]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with t
      have hinner_cont : Continuous (fun u : ℝ => matExp ((Complex.I * (u : ℂ)) • H) * H' *
          (matExp ((Complex.I * (u : ℂ)) • H))ᴴ) :=
        ((continuous_matExp_i_smul H).mul continuous_const).mul
          (continuous_star.comp (continuous_matExp_i_smul H))
      have hint_u : IntervalIntegrable
          (fun u : ℝ => matExp ((Complex.I * (u : ℂ)) • H) * H' *
            (matExp ((Complex.I * (u : ℂ)) • H))ᴴ) MeasureTheory.volume 0 t :=
        hinner_cont.intervalIntegrable 0 t
      change (Uᴴ *ᵥ (((gaussianDensity σ t : ℂ) • _) *ᵥ ψ)) k = _
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
      exact (ContinuousLinearMap.intervalIntegral_comp_comm (μ := MeasureTheory.volume) L hint_u).symm
    -- Evaluate L (e^{iuH} H' e^{-iuH}) = cexp (I * ev k * u) * w k
    have hL_pt : ∀ u : ℝ,
        L (matExp ((Complex.I * (u : ℂ)) • H) * H' * (matExp ((Complex.I * (u : ℂ)) • H))ᴴ) =
          Complex.exp (Complex.I * (ev k : ℂ) * (u : ℂ)) * w k := by
      intro u
      change (Uᴴ *ᵥ ((matExp ((Complex.I * (u : ℂ)) • H) * H' *
        (matExp ((Complex.I * (u : ℂ)) • H))ᴴ) *ᵥ ψ)) k = _
      -- First: (matExp ((I*u)•H))ᴴ *ᵥ ψ = ψ since H *ᵥ ψ = 0!
      have hU_psi : (matExp ((Complex.I * (u : ℂ)) • H))ᴴ *ᵥ ψ = ψ := by
        rw [hexp_spec u, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have hdiag_φ : Matrix.diagonal (star (fun j => Complex.exp (Complex.I * (ev j : ℂ) * (u : ℂ)))) *ᵥ
            (Uᴴ *ᵥ ψ) = Uᴴ *ᵥ ψ := by
          ext j
          rw [Matrix.mulVec_diagonal]
          by_cases hj : ev j = 0
          · simp [hj]
          · have hφj : φ j = 0 := by
              have h0 := hφ_gs j
              exact (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hj)
            change _ * φ j = φ j
            rw [hφj, mul_zero]
        rw [hdiag_φ, Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_psi,
        hexp_spec u, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have hsimp : Uᴴ * (U * Matrix.diagonal (fun j => Complex.exp (Complex.I * (ev j : ℂ) * (u : ℂ))) * Uᴴ) =
          Matrix.diagonal (fun j => Complex.exp (Complex.I * (ev j : ℂ) * (u : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
      rw [hsimp, Matrix.mul_assoc (Matrix.diagonal _), ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
      simp [w, Matrix.mulVec_mulVec]
    rw [hL_comm]
    simp_rw [hL_pt, intervalIntegral.integral_mul_const, ← mul_assoc]
    rw [MeasureTheory.integral_mul_const, ← mul_assoc, integral_gaussianDensity_hw_kernel hσ (ev k)]
  -- Bound each coordinate k of residual r = Uᴴ *ᵥ (ψ' - (I • K) *ᵥ ψ)
  have hres_coord : ∀ k : ι,
      ‖(Uᴴ *ᵥ (ψ' - (Complex.I • hwSpectralFlowExact σ H H') *ᵥ ψ)) k‖ ≤
        (Real.exp (-(σ ^ 2 * γ₀ ^ 2 / 2)) / γ₀) * ‖w k‖ := by
    intro k
    rw [Matrix.mulVec_sub, Pi.sub_apply, hflow_comp k]
    rcases hev_gap k with h0 | hge
    · -- Ground-state sector ev k = 0: vk = U *ᵥ e_k is in ker H, so vk = c • ψ, hence φ' k = 0
      simp only [h0, ↓reduceIte, zero_mul, sub_zero]
      let vk : ι → ℂ := U *ᵥ Pi.single k 1
      have hHvk0 : H *ᵥ vk = 0 := by
        conv_lhs => rw [hspec]
        have h1 : (U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ) *ᵥ vk =
            U *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ ev) *ᵥ Pi.single k 1) := by
          simp only [vk]
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (U * _) Uᴴ U, hU, Matrix.mul_one,
            ← Matrix.mulVec_mulVec]
        have h2 : Matrix.diagonal (RCLike.ofReal ∘ ev) *ᵥ Pi.single k (1 : ℂ) = 0 := by
          ext j; rw [Matrix.mulVec_diagonal]; by_cases hj : j = k
          · subst hj; simp [h0]
          · simp [hj]
        rw [h1, h2, Matrix.mulVec_zero]
      obtain ⟨c, hc⟩ := hunique vk hHvk0
      have hφ'0 : (Uᴴ *ᵥ ψ') k = 0 := by
        have h1 : (Uᴴ *ᵥ ψ') k = star vk ⬝ᵥ ψ' := by
          simp only [vk, Matrix.star_mulVec]
          rw [dotProduct]
          simp [Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.mulVec, Matrix.conjTranspose_apply]
        rw [h1, hc]
        have hstar_smul : star (c • ψ) = star c • star ψ := by
          ext i; simp [Pi.star_apply, Pi.smul_apply, star_mul']
        rw [hstar_smul, smul_dotProduct, hpt, smul_zero]
      rw [hφ'0, norm_zero]
      positivity
    · have hne : ev k ≠ 0 := ne_of_gt (lt_of_lt_of_le hγ₀ hge)
      have hne_c : (ev k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
      simp only [hne, ↓reduceIte]
      have hφ'k : (Uᴴ *ᵥ ψ') k = -w k / (ev k : ℂ) := by
        have h1 := hφ'_eq k
        change (ev k : ℂ) * (Uᴴ *ᵥ ψ') k = -w k at h1
        rw [eq_div_iff hne_c, mul_comm]; exact h1
      rw [hφ'k]
      have hdiff_c : -w k / (ev k : ℂ) -
          -(((1 - Real.exp (-(σ ^ 2 * ev k ^ 2 / 2))) / ev k : ℝ) : ℂ) * w k =
          -(((Real.exp (-(σ ^ 2 * ev k ^ 2 / 2)) / ev k : ℝ) : ℂ)) * w k := by
        push_cast; field_simp [hne_c]; ring
      rw [hdiff_c, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (lt_of_lt_of_le hγ₀ hge)))]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hsq : γ₀ ^ 2 ≤ ev k ^ 2 := by nlinarith
      have hexp : Real.exp (-(σ ^ 2 * ev k ^ 2 / 2)) ≤ Real.exp (-(σ ^ 2 * γ₀ ^ 2 / 2)) := by
        apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg σ]
      exact div_le_div₀ (le_of_lt (Real.exp_pos _)) hexp hγ₀ hge
  -- Sum squares via Parseval (unitary invariance of vecNorm)
  have hsq_le : vecNorm (ψ' - (Complex.I • hwSpectralFlowExact σ H H') *ᵥ ψ) ^ 2 ≤
      ((Real.exp (-(σ ^ 2 * γ₀ ^ 2 / 2)) / γ₀) * vecNorm (H' *ᵥ ψ)) ^ 2 := by
    rw [← vecNorm_unitary_mulVec hU' (ψ' - (Complex.I • hwSpectralFlowExact σ H H') *ᵥ ψ),
      ← vecNorm_unitary_mulVec hU' (H' *ᵥ ψ), mul_pow, vecNorm_sq, vecNorm_sq, Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    have hk := hres_coord k
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hk 2
  have h1 : vecNorm (ψ' - (Complex.I • hwSpectralFlowExact σ H H') *ᵥ ψ) ≤
      (Real.exp (-(σ ^ 2 * γ₀ ^ 2 / 2)) / γ₀) * vecNorm (H' *ᵥ ψ) := by
    have hnonneg : 0 ≤ (Real.exp (-(σ ^ 2 * γ₀ ^ 2 / 2)) / γ₀) * vecNorm (H' *ᵥ ψ) :=
      mul_nonneg (by positivity) (vecNorm_nonneg _)
    nlinarith [vecNorm_nonneg (ψ' - (Complex.I • hwSpectralFlowExact σ H H') *ᵥ ψ), hnonneg]
  calc vecNorm (ψ' - (Complex.I • hwSpectralFlowExact σ H H') *ᵥ ψ)
      ≤ (Real.exp (-(σ ^ 2 * γ₀ ^ 2 / 2)) / γ₀) * vecNorm (H' *ᵥ ψ) := h1
    _ ≤ (Real.exp (-(σ ^ 2 * γ₀ ^ 2 / 2)) / γ₀) * (opNorm H' * vecNorm ψ) :=
        mul_le_mul_of_nonneg_left (vecNorm_mulVec_le H' ψ) (by positivity)
    _ = (Real.exp (-(σ ^ 2 * γ₀ ^ 2 / 2)) / γ₀) * opNorm H' * vecNorm ψ := by ring

/-- `hwSpectralFlowTrunc` is Hermitian whenever `H` and `H'` are Hermitian. -/
lemma hwSpectralFlowTrunc_isHermitian (σ T : ℝ) {H H' : Matrix ι ι ℂ}
    (_hH : H.IsHermitian) (hH' : H'.IsHermitian) :
    (hwSpectralFlowTrunc σ T H H').IsHermitian := by
  let hstar : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := fun A B => Matrix.conjTranspose_add A B
      map_smul' := fun r A => by
        simp only [RingHom.id_apply, ← Complex.coe_smul, Matrix.conjTranspose_smul,
          Complex.star_def, Complex.conj_ofReal]
      cont := continuous_star }
  have hUcont := continuous_matExp_i_smul H
  have hinner_cont : Continuous (fun u : ℝ =>
      matExp ((Complex.I * (u : ℂ)) • H) * H' * (matExp ((Complex.I * (u : ℂ)) • H))ᴴ) :=
    (hUcont.mul continuous_const).mul (continuous_star.comp hUcont)
  have hinner_herm : ∀ t : ℝ,
      (∫ u in (0 : ℝ)..t, matExp ((Complex.I * (u : ℂ)) • H) * H' *
        (matExp ((Complex.I * (u : ℂ)) • H))ᴴ)ᴴ =
      ∫ u in (0 : ℝ)..t, matExp ((Complex.I * (u : ℂ)) • H) * H' *
        (matExp ((Complex.I * (u : ℂ)) • H))ᴴ := by
    intro t
    change hstar (∫ u in (0 : ℝ)..t, _) = _
    rw [← hstar.intervalIntegral_comp_comm (hinner_cont.intervalIntegrable 0 t)]
    apply intervalIntegral.integral_congr; intro u _
    change (matExp ((Complex.I * (u : ℂ)) • H) * H' * (matExp ((Complex.I * (u : ℂ)) • H))ᴴ)ᴴ = _
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH'.eq, Matrix.mul_assoc]
  have hprim : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t,
      matExp ((Complex.I * (u : ℂ)) • H) * H' * (matExp ((Complex.I * (u : ℂ)) • H))ᴴ) :=
    intervalIntegral.continuous_primitive (fun a b => hinner_cont.intervalIntegrable a b) 0
  have hout_cont : Continuous (fun t : ℝ => (gaussianDensity σ t : ℂ) •
      ∫ u in (0 : ℝ)..t, matExp ((Complex.I * (u : ℂ)) • H) * H' *
        (matExp ((Complex.I * (u : ℂ)) • H))ᴴ) :=
    (Complex.continuous_ofReal.comp (continuous_gaussianDensity σ)).smul hprim
  unfold Matrix.IsHermitian hwSpectralFlowTrunc
  change hstar (∫ t in (-T)..T, _) = _
  rw [← hstar.intervalIntegral_comp_comm (hout_cont.intervalIntegrable (-T) T)]
  apply intervalIntegral.integral_congr; intro t _
  change ((gaussianDensity σ t : ℂ) • _)ᴴ = _
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hinner_herm t]

/-- Unitary tracking error bound: if `U(t, s)` solves `U'(t) = (I • K(t)) U(t)` for continuous
Hermitian `K`, and `ψ : ℝ → (ι → ℂ)` satisfies `HasDerivAt ψ (ψ' s) s`, then
`vecNorm (ψ 1 - U(1, 0) *ᵥ ψ 0) ≤ ∫ s in 0..1, vecNorm (ψ' s - (I • K s) *ᵥ ψ s)`. -/
theorem vecNorm_unitary_track_le {K : ℝ → Matrix ι ι ℂ} (hK : Continuous K)
    (hKherm : ∀ s, (K s).IsHermitian)
    {ψ ψ' : ℝ → (ι → ℂ)} (hψ_deriv : ∀ s, HasDerivAt ψ (ψ' s) s) (hψ'_cont : Continuous ψ') :
    let U := timeOrderedExp (fun s => Complex.I • K s) 0 1
    vecNorm (ψ 1 - U *ᵥ ψ 0) ≤
      ∫ s in (0 : ℝ)..1, vecNorm (ψ' s - (Complex.I • K s) *ᵥ ψ s) := by
  let D : ℝ → Matrix ι ι ℂ := fun s => Complex.I • K s
  have hD : Continuous D := by fun_prop
  -- Work in EuclideanSpace ℂ ι so norm = vecNorm directly
  let toE : (ι → ℂ) →L[ℝ] EuclideanSpace ℂ ι :=
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (WithLp.linearEquiv 2 ℝ (ι → ℂ)).symm.continuous_of_finiteDimensional }
  let g : ℝ → EuclideanSpace ℂ ι := fun s => WithLp.toLp 2 (timeOrderedExp D s 1 *ᵥ ψ s)
  let g' : ℝ → EuclideanSpace ℂ ι := fun s =>
    WithLp.toLp 2 (timeOrderedExp D s 1 *ᵥ (ψ' s - D s *ᵥ ψ s))
  have hderiv_raw : ∀ s, HasDerivAt (fun r => timeOrderedExp D r 1 *ᵥ ψ r)
      (timeOrderedExp D s 1 *ᵥ (ψ' s - D s *ᵥ ψ s)) s := by
    intro s
    have h1 := hasDerivAt_timeOrderedExp_base hD 1 s
    have h2 := hψ_deriv s
    -- Product rule for Matrix *ᵥ Vec via entrywise HasDerivAt
    rw [hasDerivAt_pi]
    intro i
    have hsum : (fun r => (timeOrderedExp D r 1 *ᵥ ψ r) i) =
        fun r => ∑ j : ι, timeOrderedExp D r 1 i j * ψ r j := by
      ext r; simp [Matrix.mulVec, dotProduct]
    rw [hsum]
    have hterm : ∀ j : ι, HasDerivAt (fun r => timeOrderedExp D r 1 i j * ψ r j)
        ((-(timeOrderedExp D s 1 * D s)) i j * ψ s j + timeOrderedExp D s 1 i j * ψ' s j) s := by
      intro j
      have ha : HasDerivAt (fun r => timeOrderedExp D r 1 i j)
          ((-(timeOrderedExp D s 1 * D s)) i j) s := by
        let eval_ij : Matrix ι ι ℂ →L[ℝ] ℂ :=
          { toFun := fun M => M i j
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            cont := (continuous_apply j).comp (continuous_apply i) }
        exact eval_ij.hasFDerivAt.comp_hasDerivAt s h1
      have hb : HasDerivAt (fun r => ψ r j) (ψ' s j) s := (hasDerivAt_pi.mp h2) j
      exact ha.mul hb
    have htot := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
    convert htot using 1
    simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.mul_apply, Pi.sub_apply,
      Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib,
      neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j k => timeOrderedExp D s 1 i k * D s k j * ψ s j)]
    simp only [mul_assoc]
    abel
  have hderiv_g : ∀ s, HasDerivAt g (g' s) s := fun s =>
    toE.hasFDerivAt.comp_hasDerivAt s (hderiv_raw s)
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun s => (hψ_deriv s).continuousAt
  have hg'_cont : Continuous g' := by
    have hbase := continuous_timeOrderedExp_base hD 1
    have hraw : Continuous (fun s => timeOrderedExp D s 1 *ᵥ (ψ' s - D s *ᵥ ψ s)) := by
      rw [continuous_pi_iff]; intro i
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
      have h1 : ∀ j : ι, Continuous (fun s => timeOrderedExp D s 1 i j) := fun j =>
        (continuous_apply j).comp ((continuous_apply i).comp hbase)
      have h2 : ∀ j : ι, Continuous (fun s => ψ' s j) := fun j =>
        (continuous_apply j).comp hψ'_cont
      have h3 : ∀ j k : ι, Continuous (fun s => D s j k) := fun j k =>
        (continuous_apply k).comp ((continuous_apply j).comp hD)
      have h4 : ∀ k : ι, Continuous (fun s => ψ s k) := fun k =>
        (continuous_apply k).comp hψ_cont
      fun_prop
    exact toE.continuous.comp hraw
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hderiv_g s) (hg'_cont.intervalIntegrable 0 1)
  have hnorm_g' : ∀ s : ℝ, ‖g' s‖ = vecNorm (ψ' s - D s *ᵥ ψ s) := by
    intro s
    have hUs : IsUnitaryMat (timeOrderedExp D s 1) := timeOrderedExp_isUnitary hK hKherm s 1
    rw [← vecNorm_eq_euclidean]
    exact vecNorm_unitary_mulVec hUs _
  change vecNorm (ψ 1 - timeOrderedExp D 0 1 *ᵥ ψ 0) ≤ _
  have hdiff_eq : WithLp.toLp 2 (ψ 1 - timeOrderedExp D 0 1 *ᵥ ψ 0) = g 1 - g 0 := by
    simp only [g, timeOrderedExp_self, Matrix.one_mulVec]; rfl
  rw [vecNorm_eq_euclidean, hdiff_eq, ← hftc]
  calc ‖∫ s in (0 : ℝ)..1, g' s‖
      ≤ ∫ s in (0 : ℝ)..1, ‖g' s‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ = ∫ s in (0 : ℝ)..1, vecNorm (ψ' s - D s *ᵥ ψ s) :=
        intervalIntegral.integral_congr fun s _ => hnorm_g' s

end AbstractSpectralFlow

end PerturbedThermalTriviality
