-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PerturbedThermalTriviality.Defs

/-!
# Choosing the contact separation at a prescribed error threshold

The exponent a is chosen before the square and the error are known.
The lower threshold for a and the upper coefficient of the inverse-cube
error can therefore be supplied by the reduction theorem.
-/

@[expose] public section

namespace PerturbedThermalTriviality

lemma contact_scale_log {n ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    let ℓ := Real.log (100 * n / ε)
    0 < ℓ ∧ 1 < Real.log ℓ := by
  intro ℓ
  have h200 : 200 < 100 * n / ε := by rw [lt_div_iff₀ hε]; linarith
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hbig : Real.exp (Real.exp 1) < 100 * n / ε := by
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have h := pow_lt_pow_left₀ he (Real.exp_pos _).le (by decide : 3 ≠ 0)
    exact lt_trans (Real.exp_lt_exp.mpr he) (lt_trans (by linarith : Real.exp 3 < 200) h200)
  have hℓ : Real.exp 1 < ℓ := by
    simpa only [ℓ, Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hbig
  exact ⟨(Real.exp_pos _).trans hℓ,
    by simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hℓ⟩

/-- Simultaneous separation and contact accuracy, valid for all a above
one threshold. Neither side length nor ε enters the choice. -/
theorem exists_contact_scale (a₀ c₀ C c : ℝ) (g₀ : ℕ)
    (hc₀ : 0 < c₀) (hC : 0 < C) (hc : 0 < c) :
    ∃ a₁ : ℝ, 0 < a₁ ∧ a₀ ≤ a₁ ∧ ∀ a : ℝ, a₁ ≤ a →
      ∀ n ε : ℝ, 1 ≤ n → 0 < ε → ε < 1 / 2 →
        let ℓ := Real.log (100 * n / ε)
        let b := ⌈a * Real.log ℓ⌉₊
        let g := b / 4
        g₀ ≤ g ∧ C * Real.exp (-c * (g : ℝ)) ≤ c₀ * ℓ ^ (-3 : ℤ) := by
  let d := max 0 (Real.log (C / c₀))
  let a₁ := max a₀ (max (4 * ((g₀ : ℝ) + 2)) ((4 / c) * (3 + c + d)))
  have h1 : 4 * ((g₀ : ℝ) + 2) ≤ a₁ := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨a₁, lt_of_lt_of_le (by positivity) h1, le_max_left _ _, ?_⟩
  intro a ha n ε hn hε hε' ℓ b g
  obtain ⟨hℓ, hlog⟩ := contact_scale_log hn hε hε'
  change 0 < ℓ at hℓ
  change 1 < Real.log ℓ at hlog
  have hceil : a * Real.log ℓ ≤ (b : ℝ) := Nat.le_ceil _
  have hb : 4 * g₀ + 8 ≤ b := by
    have h : ((4 * g₀ + 8 : ℕ) : ℝ) ≤ (b : ℝ) := by
      push_cast
      have hpos : 0 ≤ a := le_trans (by positivity) (h1.trans ha)
      linarith [mul_le_mul_of_nonneg_left hlog.le hpos]
    exact_mod_cast h
  refine ⟨by omega, ?_⟩
  have hdiv : (b : ℝ) ≤ 4 * (g : ℝ) + 3 := by
    exact_mod_cast (show b ≤ 4 * g + 3 by omega)
  have h2 : (4 / c) * (3 + c + d) ≤ a :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ha)
  have hca : 3 + c + d ≤ c * a / 4 := by
    have h := mul_le_mul_of_nonneg_left h2 hc.le
    rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at h
    linarith
  have hcg : 3 * Real.log ℓ + Real.log (C / c₀) ≤ c * (g : ℝ) := by
    have hd : 0 ≤ d := le_max_left _ _
    have hl : Real.log (C / c₀) ≤ d := le_max_right _ _
    have h3 := mul_le_mul_of_nonneg_right hca (show 0 ≤ Real.log ℓ by linarith)
    have h4 := mul_le_mul_of_nonneg_left hlog.le (add_nonneg hc.le hd)
    have h5 := mul_le_mul_of_nonneg_left (hceil.trans hdiv) hc.le
    linarith only [hl, h3, h4, h5, hc]
  have hexp : Real.exp (Real.log (C / c₀) - c * (g : ℝ)) ≤ Real.exp (-3 * Real.log ℓ) :=
    Real.exp_le_exp.mpr (by linarith)
  have hr : Real.exp (-3 * Real.log ℓ) = ℓ ^ (-3 : ℤ) := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
      show -3 * Real.log ℓ = -((3 : ℕ) * Real.log ℓ) from by push_cast; ring,
      Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hℓ]
  rw [hr, sub_eq_add_neg, Real.exp_add, Real.exp_log (div_pos hC hc₀), ← neg_mul,
    div_mul_eq_mul_div, div_le_iff₀ hc₀, mul_comm _ c₀] at hexp
  exact hexp

end PerturbedThermalTriviality
