-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_StaggeredHeights

/-!
# A common scale for a successful staggered window

The local cost grows linearly in the gap width. Its exponential is
therefore a power of the logarithmic scale. The tile power also pays
for the spacing and for rounding the number of opportunities up.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered

noncomputable def lowerRate (C a ℓ : ℝ) (width : ℕ) :=
  1 / (32 * Real.exp (C * (((width + ⌈a * Real.log ℓ⌉₊ : ℕ) : ℝ) + 1) + 1) ^ 4)

noncomputable def ratePower (C a : ℝ) := ⌈8*C*a⌉₊

noncomputable def rateConstant (C : ℝ) (width : ℕ) :=
  1024 * Real.exp (8 * (C * ((width : ℝ) + 2) + 1))

lemma lowerRate_bounds (width : ℕ) (a ℓ : ℝ) {C : ℝ} (hc : 0 ≤ C) :
    0 < lowerRate C a ℓ width ∧ lowerRate C a ℓ width ≤ 1 := by
  unfold lowerRate
  have hh : 1 ≤ Real.exp (C * (((width + ⌈a * Real.log ℓ⌉₊ : ℕ) : ℝ) + 1) + 1) :=
    Real.one_le_exp_iff.mpr (by positivity)
  exact ⟨by positivity, div_le_one_of_le₀ (by linarith [one_le_pow₀ hh (n := 4)]) (by positivity)⟩

lemma polynomial_rate (width : ℕ) {C a ℓ : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ a) (hℓ : 1 ≤ ℓ) :
    1 / lowerRate C a ℓ width ^ 2 ≤ rateConstant C width * ℓ ^ ratePower C a := by
  let y := C * (((width + ⌈a * Real.log ℓ⌉₊ : ℕ) : ℝ) + 1) + 1
  have hlog := Real.log_nonneg hℓ
  have hℓ' : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hceil : (⌈a * Real.log ℓ⌉₊ : ℝ) < a * Real.log ℓ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn : 8*C*a ≤ (ratePower C a : ℝ) := Nat.le_ceil _
  have he : (8 : ℝ)*y ≤ 8 * (C * ((width : ℝ) + 2) + 1) +
      (ratePower C a : ℝ) * Real.log ℓ := by
    unfold y
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hceil.le hc, mul_le_mul_of_nonneg_right hn hlog]
  calc
    _ = (32 * Real.exp y ^ 4) ^ 2 := by unfold lowerRate y; simp only [one_div, inv_pow, inv_inv]
    _ = 1024 * Real.exp (8 * y) := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul]
      ring
    _ ≤ 1024 * Real.exp (8 * (C * ((width : ℝ) + 2) + 1) + (ratePower C a : ℝ) * Real.log ℓ) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num)
    _ = _ := by
      rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log hℓ', ← mul_assoc]
      rfl

noncomputable def opportunities (p ℓ : ℝ) := ⌈ℓ / p^2⌉₊

lemma enough {p ℓ : ℝ} (hp : 0 < p) :
    ℓ ≤ p^2 * (opportunities p ℓ : ℝ) := (div_le_iff₀' (by positivity)).mp (Nat.le_ceil _)

lemma space_for_windows {p ℓ K A : ℝ} {d g : ℕ} (hp : 0 < p) (hℓ : 1 ≤ ℓ)
    (hA : 1 ≤ A) (hK : 0 ≤ K) (hr : 1 / p^2 ≤ K * ℓ^d)
    (hg : (g : ℝ) ≤ A * ℓ) (hbig : 8 * (A + (K+1)*(2*A+1)) ≤ ℓ) :
    4 * (g + opportunities p ℓ * (2*g+1)) ≤ ⌈ℓ^(d+3)⌉₊ / 2 := by
  have hp' : 0 ≤ ℓ := zero_le_one.trans hℓ
  have ha' : 0 ≤ A := zero_le_one.trans hA
  have h1 : (opportunities p ℓ : ℝ) ≤ (K+1) * ℓ^(d+1) := by
    calc
      _ ≤ ℓ / p^2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ = ℓ * (1 / p^2) + 1 := by ring
      _ ≤ ℓ * (K * ℓ^d) + ℓ^(d+1) :=
        add_le_add (mul_le_mul_of_nonneg_left hr hp') (one_le_pow₀ hℓ)
      _ = _ := by rw [pow_succ]; ring
  have h2 : 2*(g : ℝ)+1 ≤ (2*A+1)*ℓ := by linarith
  have h3 : (g : ℝ) ≤ A * ℓ^(d+2) :=
    hg.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hℓ (by omega)) ha')
  have hbound : 4 * ((g : ℝ) + opportunities p ℓ * (2*(g : ℝ)+1)) * 2 ≤ ℓ^(d+3) := by
    calc
      _ ≤ 4 * (A * ℓ^(d+2) + ((K+1)*ℓ^(d+1)) * ((2*A+1)*ℓ)) * 2 := by gcongr
      _ = 8 * (A + (K+1)*(2*A+1)) * ℓ^(d+2) := by ring
      _ ≤ ℓ * ℓ^(d+2) := mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = _ := by rw [← pow_succ']
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  exact_mod_cast (hbound.trans (Nat.le_ceil _))

/-- A seam whose response has the chosen linear coefficient has
at least the common success rate. -/
lemma common_rate {Λ : Finset Site} {k r : ℕ} {J : ℝ} {α β : Type*}
    (S : VerticalSeam Λ k r J α β) {a ℓ C : ℝ} {width : ℕ}
    (hc : S.responseCost ≤ C * (((width + ⌈a * Real.log ℓ⌉₊ : ℕ) : ℝ) + 1)) :
    lowerRate C a ℓ width ≤ 1 / (32 * S.D ^ 4) := by
  apply one_div_le_one_div_of_le (by unfold VerticalSeam.D; positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Real.exp_pos _).le (Real.exp_le_exp.mpr (add_le_add_left hc _)) _) (by norm_num)

theorem make_grid {C a ℓ A : ℝ} {L n g width : ℕ}
    (hc : 0 ≤ C) (ha : 0 ≤ a) (hℓ : 1 ≤ ℓ) (hA : 1 ≤ A) (hg : (g : ℝ) ≤ A*ℓ)
    (hbig : 8 * (A + (rateConstant C width+1)*(2*A+1)) ≤ ℓ)
    (hn : n + 1 ≤ L) :
    let H := ⌈ℓ^(ratePower C a + 3)⌉₊
    let w := L / (H/2) - 1
    let p := lowerRate C a ℓ width
    4*H ≤ L → ∃ G : Grid L H n w (opportunities p ℓ),
      G.gap = g ∧ G.stride = 2*g+1 ∧ ℓ ≤ p^2 * (opportunities p ℓ : ℝ) := by
  intro H w p hL
  have hk : 0 ≤ rateConstant C width := by unfold rateConstant; positivity
  have hp : 0 < p := (lowerRate_bounds _ _ _ hc).1
  have hs := space_for_windows hp hℓ hA hk (polynomial_rate width hc ha hℓ) hg hbig
  have h12 : 12 ≤ H := by
    have h' : 12 ≤ ℓ := by nlinarith
    have hh : ℓ ≤ ℓ^(ratePower C a+3) := le_self_pow₀ hℓ (by omega)
    exact_mod_cast h'.trans (hh.trans (Nat.le_ceil _))
  have ht : 1 ≤ L / (H/2) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < H/2)]
    omega
  have hcount : w + 1 = L / (H/2) := Nat.sub_add_cancel ht
  have hm : 0 < opportunities p ℓ := Nat.ceil_pos.mpr (div_pos (zero_lt_one.trans_le hℓ) (by positivity))
  exact ⟨⟨h12, hL, hn, hcount, 2*g+1, g, hm, hs, by omega⟩, rfl, rfl, enough hp⟩

end Staggered

end PerturbedThermalTriviality
