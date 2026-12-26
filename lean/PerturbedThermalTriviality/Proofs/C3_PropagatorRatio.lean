-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C_MatrixODE

/-!
# Relative error for a restricted thermal cut

The comparison uses the deleted generator in the interaction picture of the
restricted propagator. It also permits a fixed outer similarity. The bounds only
need to hold on the interval where the interpolation runs.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma dyson_remainder_bound {D : ℝ → Matrix ι ι ℂ}
    (hD : Continuous D) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ u, ‖D u‖ ≤ M) (a b : ℝ) :
    ‖timeOrderedExp D a b - 1‖ ≤ Real.exp (M * |b - a|) - 1 := by
  let x := M * |b - a|
  have hd := summable_dysonTerm hD a b
  have hs := Real.summable_pow_div_factorial x
  have hd' : Summable (fun k : ℕ => dysonTerm D a (k + 1) b) :=
    (summable_nat_add_iff 1).mpr hd
  have hs' : Summable (fun k : ℕ => x ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr hs
  have he : Real.exp (M * |b - a|) =
      1 + ∑' k : ℕ, x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    change Real.exp x = _
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] using hs.tsum_eq_zero_add
  rw [timeOrderedExp, hd.tsum_eq_zero_add, dysonTerm_zero, add_sub_cancel_left, he,
    add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hd'.norm).trans (Summable.tsum_le_tsum
    (fun k => norm_dysonTerm_le hD a hM (abs_nonneg (b - a))
      (fun u _ => hbound u) (k + 1) b le_rfl) hd'.norm hs')

/-- A bound on the actual time interval suffices, in either direction. -/
theorem norm_timeOrderedExp_sub_one_le {D : ℝ → Matrix ι ι ℂ}
    (hD : Continuous D) {a b M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u ∈ Set.uIcc a b, ‖D u‖ ≤ M) :
    ‖timeOrderedExp D a b - 1‖ ≤ Real.exp (M * |b - a|) - 1 := by
  let clip := fun t : ℝ => max (min a b) (min t (max a b))
  have hclip (t : ℝ) : clip t ∈ Set.uIcc a b :=
    ⟨le_max_left _ _, max_le ((min_le_left _ _).trans (le_max_left _ _)) (min_le_right _ _)⟩
  have hfix (t : ℝ) (ht : t ∈ Set.uIcc a b) : clip t = t := by
    unfold clip
    rw [min_eq_left ht.2, max_eq_right ht.1]
  have hc : Continuous (D ∘ clip) := hD.comp (by unfold clip; fun_prop)
  have he : timeOrderedExp D a b = timeOrderedExp (D ∘ clip) a b := by
    apply sub_eq_zero.mp
    rw [timeOrderedExp_sub_duhamel hD hc]
    refine Eq.trans (intervalIntegral.integral_congr (g := fun _ => 0) ?_) (by simp)
    intro t ht
    simp only [Function.comp_apply, hfix t ht, sub_self, Matrix.mul_zero, Matrix.zero_mul]
  rw [he]
  exact dyson_remainder_bound hc hM (fun u => hbound _ (hclip u)) a b

/-- Generator of the ratio P(b,s) F(s,b) after the fixed similarity X ↦ A X B. -/
noncomputable def restrictedDifference (P F : ℝ → Matrix ι ι ℂ)
    (A B : Matrix ι ι ℂ) (b s : ℝ) :=
  A * (timeOrderedExp P s b * (F s - P s) * timeOrderedExp P b s) * B

lemma continuous_restrictedDifference {P F : ℝ → Matrix ι ι ℂ}
    (hP : Continuous P) (hF : Continuous F) (A B : Matrix ι ι ℂ) (b : ℝ) :
    Continuous (restrictedDifference P F A B b) :=
  (continuous_const.mul (((continuous_timeOrderedExp_base hP b).mul
    (hF.sub hP)).mul (continuous_timeOrderedExp hP b))).mul continuous_const

theorem timeOrderedExp_ratio {P F : ℝ → Matrix ι ι ℂ}
    (hP : Continuous P) (hF : Continuous F) {A B : Matrix ι ι ℂ}
    (hAB : A * B = 1) (hBA : B * A = 1) (a b : ℝ) :
    A * (timeOrderedExp P a b * timeOrderedExp F b a) * B =
      timeOrderedExp (restrictedDifference P F A B b) b a := by
  let Y := fun s => A * (timeOrderedExp P s b * timeOrderedExp F b s) * B
  have hd (s : ℝ) : HasDerivAt Y (restrictedDifference P F A B b s * Y s) s := by
    have hp := hasDerivAt_mul_mat (hasDerivAt_timeOrderedExp_base hP b s)
      (hasDerivAt_timeOrderedExp hF b s)
    have h := hasDerivAt_mul_mat
      (hasDerivAt_mul_mat (hasDerivAt_const s A) hp) (hasDerivAt_const s B)
    convert h using 1
    simp only [Y, restrictedDifference, Matrix.zero_mul, Matrix.mul_zero, zero_add,
      add_zero, Matrix.mul_assoc, Matrix.neg_mul]
    rw [← Matrix.mul_assoc B A, hBA, Matrix.one_mul,
      ← Matrix.mul_assoc (timeOrderedExp P b s) (timeOrderedExp P s b),
      timeOrderedExp_inv_mul hP s b, Matrix.one_mul, Matrix.sub_mul,
      sub_eq_neg_add]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have h0 : Y b = 1 := by simp only [Y, timeOrderedExp_self, Matrix.mul_one, hAB]
  have he := matrixODE_unique (continuous_restrictedDifference hP hF A B b) b hd a
  rw [h0, Matrix.mul_one] at he
  exact he

/-- Two-sided relative control with a single bound on the conjugated deletion.
There is no norm of the inverse full propagator on the right-hand side. -/
theorem timeOrderedExp_ratio_bound {P F : ℝ → Matrix ι ι ℂ}
    (hP : Continuous P) (hF : Continuous F) {A B : Matrix ι ι ℂ}
    (hAB : A * B = 1) (hBA : B * A = 1) {a b M : ℝ} (hM : 0 ≤ M)
    (hdel : ∀ s ∈ Set.uIcc a b, ‖restrictedDifference P F A B b s‖ ≤ M) :
    ‖A * (timeOrderedExp P a b * timeOrderedExp F b a) * B - 1‖ ≤
        Real.exp (M * |b - a|) - 1 ∧
    ‖A * (timeOrderedExp F a b * timeOrderedExp P b a) * B - 1‖ ≤
        Real.exp (M * |b - a|) - 1 := by
  let D := restrictedDifference P F A B b
  have hc : Continuous D := continuous_restrictedDifference hP hF A B b
  have he := timeOrderedExp_ratio hP hF hAB hBA a b
  have hi : A * (timeOrderedExp F a b * timeOrderedExp P b a) * B = timeOrderedExp D a b := by
    let X := A * (timeOrderedExp F a b * timeOrderedExp P b a) * B
    have hprod : X * timeOrderedExp D b a = 1 := by
      change X * timeOrderedExp (restrictedDifference P F A B b) b a = 1
      rw [← he]
      simp only [X, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc B A, hBA, Matrix.one_mul,
        ← Matrix.mul_assoc (timeOrderedExp P b a) (timeOrderedExp P a b),
        timeOrderedExp_inv_mul hP a b, Matrix.one_mul,
        ← Matrix.mul_assoc (timeOrderedExp F a b) (timeOrderedExp F b a),
        timeOrderedExp_inv_mul hF b a, Matrix.one_mul, hAB]
    calc X = X * (timeOrderedExp D b a * timeOrderedExp D a b) := by
            rw [timeOrderedExp_inv_mul hc a b, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hprod, Matrix.one_mul]
  rw [he, hi]
  refine ⟨?_, norm_timeOrderedExp_sub_one_le hc hM hdel⟩
  rw [abs_sub_comm]
  exact norm_timeOrderedExp_sub_one_le hc hM (by rw [Set.uIcc_comm]; exact hdel)

end PerturbedThermalTriviality
