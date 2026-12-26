-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_SegmentProduct

/-!
# Choosing the thin shell cutoff

Take the ceiling of the logarithm of the scale for the new shell
index. A sufficiently large gap coefficient leaves room for it.
The exponential moment can be chosen after the tile power, and the
new comparison cost still pays for a linear number of failures.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace ThinScale

open GaussianLineData VerticalSeam

noncomputable def shells (ℓ : ℝ) := ⌈Real.log ℓ⌉₊
noncomputable def decay (d : ℕ) := ((2*d+5 : ℕ) : ℝ)
noncomputable def minimum (r : ℕ) := 3200 * ((r:ℝ)+1)

variable {ℓ a : ℝ} {r d H D : ℕ}

lemma log_large (hl : 32 ≤ ℓ) : 1 ≤ Real.log ℓ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

lemma fits (hl : 32 ≤ ℓ) (ha : minimum r ≤ a) :
    4 * (r + radius r (shells ℓ)) ≤ ⌈a * Real.log ℓ⌉₊ / 100 := by
  have hlog := log_large hl
  have hj : (shells ℓ : ℝ) ≤ 2*Real.log ℓ :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hlog)).le.trans (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ (r:ℝ)+1)
  have hr := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) r) hlog
  have hbig := mul_le_mul_of_nonneg_right ha (zero_le_one.trans hlog)
  unfold minimum at hbig
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 100)]
  have hh : (4:ℝ) * (r + ((r:ℝ) + shells ℓ * ((r:ℝ)+1))) * 100 ≤
      (⌈a * Real.log ℓ⌉₊:ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    linarith only [hmul,hr,hbig,show 0 ≤ Real.log ℓ by linarith,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (zero_le_one.trans hlog)]
  unfold radius
  exact_mod_cast hh

lemma shells_le (hl : 32 ≤ ℓ) {u : ℝ} (hu : 3 ≤ u) : shells ℓ ≤ ⌈u * ℓ⌉₊ := by
  have h := Real.log_le_sub_one_of_pos (by linarith : 0 < ℓ)
  exact Nat.ceil_mono (by nlinarith : Real.log ℓ ≤ u*ℓ)

lemma decay_nonneg (d : ℕ) : 0 ≤ decay d := Nat.cast_nonneg _

lemma exponential (d : ℕ) (hl : 32 ≤ ℓ) :
    Real.exp (-decay d * shells ℓ) ≤ (ℓ^(2*d+5))⁻¹ := by
  have h := mul_le_mul_of_nonneg_left (Nat.le_ceil (Real.log ℓ)) (decay_nonneg d)
  rw [neg_mul,Real.exp_neg]
  have h₀ : 0 < ℓ := by linarith
  have hh := Real.exp_le_exp.mpr h
  rw [decay,Real.exp_natCast_mul,Real.exp_log h₀] at hh
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) hh

noncomputable def factor (w : ℝ → ℝ) (hw : ∀ ξ, 0 ≤ w ξ) (b : BallCost) (d : ℕ) :=
  let e := b.step w hw
  e.C * w (e.rate + decay d)

noncomputable def start (w : ℝ → ℝ) (hw : ∀ ξ, 0 ≤ w ξ) (b : BallCost) (d : ℕ) :=
  100000 * factor w hw b d

lemma small (w : ℝ → ℝ) (hw : ∀ ξ, 0 ≤ w ξ) (b : BallCost)
    (hl : 32 ≤ ℓ) (hh : H = ⌈ℓ^d⌉₊) (hd : D ≤ 16*H)
    (hbig : start w hw b d ≤ ℓ) :
    thinningCost w hw b (decay d) (shells ℓ) D * (1024*H) ≤ (ℓ^4)⁻¹ := by
  have h₁ : 1 ≤ ℓ := by linarith
  have hpos : 0 < ℓ := by linarith
  have ht : 1 ≤ (H : ℝ) := hh ▸ (one_le_pow₀ h₁).trans (Nat.le_ceil _)
  have hH : (H : ℝ) ≤ 2*ℓ^d := by
    rw [hh]
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ ℓ^d)).le.trans
      (by linarith [one_le_pow₀ h₁ (n := d)])
  have hD : (D:ℝ)+1 ≤ 34*ℓ^d := by
    have hh' : (D:ℝ) ≤ 16*H := by exact_mod_cast hd
    linarith
  have he := exponential d hl
  have hf : 0 ≤ factor w hw b d := mul_nonneg (b.step w hw).hc (hw _)
  have hf' : factor w hw b d * 69632 ≤ ℓ := by unfold start at hbig; linarith
  calc
    _ = factor w hw b d * Real.exp (-decay d * shells ℓ) * ((D:ℝ)+1) * (1024*H) := by
      unfold thinningCost factor
      dsimp only
      ring
    _ ≤ factor w hw b d * (ℓ^(2*d+5))⁻¹ * (34*ℓ^d) * (1024*(2*ℓ^d)) := by gcongr
    _ = factor w hw b d * 69632 * (ℓ^5)⁻¹ := by
      rw [pow_add,mul_comm 2 d,pow_mul]
      field_simp
      ring
    _ ≤ ℓ * (ℓ^5)⁻¹ := mul_le_mul_of_nonneg_right hf' (by positivity)
    _ = _ := by field_simp

lemma z_small (hl : 32 ≤ ℓ) : 0 < (ℓ^4)⁻¹ ∧ (ℓ^4)⁻¹ ≤ 1/4 := by
  have hp : 0 < ℓ := by linarith
  have hh := pow_le_pow_left₀ (by norm_num) hl 4
  rw [← one_div]
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) ((by norm_num : (4:ℝ) ≤ 32^4).trans hh)⟩

lemma exp_small {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1/2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  have ht : Real.exp u ≤ 2 := by nlinarith [Real.exp_pos u]
  nlinarith

lemma single {u z : ℝ} (hu : 0 ≤ u) (hz : z ≤ 1/4) (hH : 1 ≤ H)
    (hs : u*(1024*H) ≤ z) : Real.exp u - 1 ≤ z/4 := by
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  have h : 1024*u ≤ z := by nlinarith
  linarith [exp_small hu (by linarith)]

lemma combined {u v z : ℝ} {count : ℕ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : z ≤ 1/4)
    (hH : 1 ≤ H) (hc : count ≤ 16*H) (hs : u*(1024*H) ≤ z) (ht : v*(1024*H) ≤ z) :
    Real.exp (count * (2 * (Real.exp u - 1)) + v) - 1 ≤ z/4 := by
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  have h : 1024*u ≤ z := by nlinarith
  have h' : 1024*v ≤ z := by nlinarith
  have hp : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hu)
  have hc' : (count:ℝ) ≤ 16*H := by exact_mod_cast hc
  have hcost : count * (2 * (Real.exp u - 1)) ≤ 64 * H * u := by
    rw [show 64*(H:ℝ)*u = 16*H*(2*(2*u)) by ring]
    exact mul_le_mul hc' (mul_le_mul_of_nonneg_left (exp_small hu (by linarith))
      zero_le_two) (by positivity) (by positivity)
  have hmax : count * (2 * (Real.exp u - 1)) + v ≤ z/10 := by linarith
  refine (exp_small (by positivity) (by linarith)).trans ?_
  linarith

variable (w : ℝ → ℝ) (hw : ∀ ξ, 0 ≤ w ξ)

lemma segment {m count : ℕ} (hl : 32 ≤ ℓ) (hh : H = ⌈ℓ^d⌉₊) (hm : m ≤ 16*H)
    (hd : D ≤ 16*H) (hc : count ≤ 16*H)
    (h₁ : start w hw BallCost.start d ≤ ℓ)
    (h₂ : start w hw correctionCost d ≤ ℓ) :
    Real.exp (segmentError w hw (decay d) (shells ℓ) m D count) - 1 ≤ (ℓ^4)⁻¹/4 := by
  have hH : 1 ≤ H := by
    rw [hh]
    exact_mod_cast (one_le_pow₀ (by linarith : 1 ≤ ℓ) (n := d)).trans (Nat.le_ceil _)
  exact combined (thinningCost_nonneg _ _ _ _ _ _) (thinningCost_nonneg _ _ _ _ _ _)
    (z_small hl).2 hH hc (small w hw _ hl hh hm h₁) (small w hw _ hl hh hd h₂)

lemma compare (b : BallCost) (hl : 32 ≤ ℓ) (hh : H = ⌈ℓ^d⌉₊) (hd : D ≤ 16*H)
    (hbig : start w hw b d ≤ ℓ) :
    Real.exp (thinningCost w hw b (decay d) (shells ℓ) D) - 1 ≤ (ℓ^4)⁻¹/4 := by
  have hH : 1 ≤ H := by
    rw [hh]
    exact_mod_cast (one_le_pow₀ (by linarith : 1 ≤ ℓ) (n := d)).trans (Nat.le_ceil _)
  exact single (thinningCost_nonneg _ _ _ _ _ _) (z_small hl).2 hH
    (small w hw _ hl hh hd hbig)

end ThinScale

end PerturbedThermalTriviality
