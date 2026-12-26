-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.MatrixBasics
public import PerturbedThermalTriviality.Proofs.MajoranaCAR
public import PerturbedThermalTriviality.Proofs.C_FilterAndPurify
public import PerturbedThermalTriviality.Proofs.C_GradedEngine

/-!
# Appendix C Foundation: Continuous Matrix ODEs (`C_MatrixODE.lean`)

Constructs the time-ordered exponential `timeOrderedExp D s₀ t` solving the linear matrix ODE
`Y'(t) = D(t) * Y(t)`, `Y(s₀) = 1` for any continuous `D : ℝ → Matrix ι ι ℂ` via the convergent
Dyson series, and proves:
1. Integral equation, differentiability (`HasDerivAt`), and uniqueness of ODE solutions.
2. Cocycle property `U(t, s₁) * U(s₁, s₀) = U(t, s₀)`, invertibility `U(t, s₀)⁻¹ = U(s₀, t)`,
   and basepoint derivative `∂_s U(t, s) = -U(t, s) * D(s)`.
3. Unitarity when `D(t) = i • K(t)` with `K(t)` Hermitian (`IsUnitaryMat`).
4. Norm bound `opNorm (U(t, s₀)) ≤ exp (M * |t - s₀|)`.
5. Duhamel difference formula and interaction-picture factorization `U_{A+B} = U_A * U_int`.
6. Preservation of `IsParityEven`, `IsFermSupportedOn S`, and commutation with constant matrices.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

section MatrixODE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `k`-th iterated Dyson integral `D_k(t)` starting from `s₀`:
`D_0(t) = 1`, `D_{k+1}(t) = ∫ u in s₀..t, D(u) * D_k(u)`. -/
noncomputable def dysonTerm (D : ℝ → Matrix ι ι ℂ) (s₀ : ℝ) : ℕ → ℝ → Matrix ι ι ℂ
  | 0, _ => 1
  | k + 1, t => ∫ u in s₀..t, D u * dysonTerm D s₀ k u

/-- Time-ordered exponential `U(t, s₀) = ∑_{k=0}^∞ D_k(t)` solving `U'(t) = D(t) U(t)`, `U(s₀) = 1`. -/
noncomputable def timeOrderedExp (D : ℝ → Matrix ι ι ℂ) (s₀ t : ℝ) : Matrix ι ι ℂ :=
  ∑' k : ℕ, dysonTerm D s₀ k t

lemma dysonTerm_zero (D : ℝ → Matrix ι ι ℂ) (s₀ t : ℝ) :
    dysonTerm D s₀ 0 t = 1 := rfl

lemma dysonTerm_at_base (D : ℝ → Matrix ι ι ℂ) (s₀ : ℝ) :
    ∀ k : ℕ, dysonTerm D s₀ (k + 1) s₀ = 0 := by
  intro k
  simp [dysonTerm]

lemma continuous_dysonTerm {D : ℝ → Matrix ι ι ℂ} (hD : Continuous D) (s₀ : ℝ) :
    ∀ k : ℕ, Continuous (dysonTerm D s₀ k)
  | 0 => continuous_const
  | k + 1 => by
    have hmul : Continuous (fun u => D u * dysonTerm D s₀ k u) :=
      hD.mul (continuous_dysonTerm hD s₀ k)
    exact intervalIntegral.continuous_primitive (fun a b => hmul.intervalIntegrable a b) s₀

lemma hasDerivAt_dysonTerm_succ {D : ℝ → Matrix ι ι ℂ} (hD : Continuous D) (s₀ : ℝ)
    (k : ℕ) (t : ℝ) :
    HasDerivAt (dysonTerm D s₀ (k + 1)) (D t * dysonTerm D s₀ k t) t := by
  have hmul : Continuous (fun u => D u * dysonTerm D s₀ k u) :=
    hD.mul (continuous_dysonTerm hD s₀ k)
  exact intervalIntegral.integral_hasDerivAt_right
    (hmul.intervalIntegrable s₀ t)
    (hmul.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
    hmul.continuousAt

/-- Elementary interval integral of `|u - s₀|^k`. -/
lemma integral_abs_sub_pow (s₀ t : ℝ) (k : ℕ) :
    |∫ u in s₀..t, |u - s₀| ^ k| = |t - s₀| ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  by_cases hle : s₀ ≤ t
  · have heq : Set.EqOn (fun u => |u - s₀| ^ k) (fun u => (u - s₀) ^ k) (Set.uIcc s₀ t) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      dsimp only
      rw [abs_of_nonneg (by linarith [hu.1])]
    rw [intervalIntegral.integral_congr heq]
    have hftc : ∫ u in s₀..t, (u - s₀) ^ k = (t - s₀) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
      have hderiv : ∀ x ∈ Set.uIcc s₀ t,
          HasDerivAt (fun u : ℝ => (u - s₀) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) ((x - s₀) ^ k) x := by
        intro x _
        have h1 : HasDerivAt (fun u : ℝ => u - s₀) 1 x := (hasDerivAt_id x).sub_const s₀
        have h2 := h1.pow (k + 1)
        have h3 := h2.div_const ((k + 1 : ℕ) : ℝ)
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        convert h3 using 1
        simp only [Nat.add_sub_cancel]
        field_simp [hne]
      have hcont : Continuous (fun u : ℝ => (u - s₀) ^ k) :=
        (continuous_id.sub continuous_const).pow k
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable s₀ t)]
      simp
    rw [hftc, abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
  · push Not at hle
    have hlt : t ≤ s₀ := le_of_lt hle
    have heq : Set.EqOn (fun u => |u - s₀| ^ k) (fun u => (s₀ - u) ^ k) (Set.uIcc t s₀) := by
      intro u hu
      rw [Set.uIcc_of_le hlt] at hu
      dsimp only
      rw [abs_of_nonpos (by linarith [hu.2]), neg_sub]
    rw [intervalIntegral.integral_symm t s₀, abs_neg, intervalIntegral.integral_congr heq]
    have hftc : ∫ u in t..s₀, (s₀ - u) ^ k = (s₀ - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
      have hderiv : ∀ x ∈ Set.uIcc t s₀,
          HasDerivAt (fun u : ℝ => -((s₀ - u) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) ((s₀ - x) ^ k) x := by
        intro x _
        have h1 : HasDerivAt (fun u : ℝ => s₀ - u) (-1) x := by
          have h0 : HasDerivAt (fun u : ℝ => s₀ - u) (0 - 1) x :=
            (hasDerivAt_const x s₀).sub (hasDerivAt_id x)
          simpa using h0
        have h2 := h1.pow (k + 1)
        have h3 := (h2.div_const ((k + 1 : ℕ) : ℝ)).neg
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        convert h3 using 1
        simp only [Nat.add_sub_cancel]
        field_simp [hne]
      have hcont : Continuous (fun u : ℝ => (s₀ - u) ^ k) :=
        (continuous_const.sub continuous_id).pow k
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable t s₀)]
      simp
    rw [hftc, abs_of_nonneg (by positivity), abs_of_nonpos (by linarith), neg_sub]

/-- Inductive norm bound on the `k`-th Dyson term on any interval where `‖D u‖ ≤ M`. -/
lemma norm_dysonTerm_le {D : ℝ → Matrix ι ι ℂ} (hD : Continuous D) (s₀ : ℝ)
    {M R : ℝ} (hM : 0 ≤ M) (_hR : 0 ≤ R)
    (hbound : ∀ u, |u - s₀| ≤ R → ‖D u‖ ≤ M) :
    ∀ (k : ℕ) (t : ℝ), |t - s₀| ≤ R →
      ‖dysonTerm D s₀ k t‖ ≤ (M * |t - s₀|) ^ k / (k.factorial : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro t _
    simp only [dysonTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact opNorm_one_le
  | succ k ih =>
    intro t ht
    rw [dysonTerm]
    have hstep1 : ‖∫ u in s₀..t, D u * dysonTerm D s₀ k u‖ ≤
        |∫ u in s₀..t, ‖D u * dysonTerm D s₀ k u‖| :=
      intervalIntegral.norm_integral_le_abs_integral_norm
    have hsub : ∀ u ∈ Set.uIcc s₀ t, |u - s₀| ≤ R := by
      intro u hu
      rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith)]
        have : t - s₀ ≤ |t - s₀| := le_abs_self _
        linarith
      · rw [abs_of_nonpos (by linarith)]
        have : -(t - s₀) ≤ |t - s₀| := neg_le_abs _
        linarith
    have hpt : ∀ u ∈ Set.uIcc s₀ t,
        ‖D u * dysonTerm D s₀ k u‖ ≤ M ^ (k + 1) / (k.factorial : ℝ) * |u - s₀| ^ k := by
      intro u hu
      have huR := hsub u hu
      calc ‖D u * dysonTerm D s₀ k u‖
          ≤ ‖D u‖ * ‖dysonTerm D s₀ k u‖ := opNorm_mul_le _ _
        _ ≤ M * ((M * |u - s₀|) ^ k / (k.factorial : ℝ)) :=
            mul_le_mul (hbound u huR) (ih u huR) (norm_nonneg _) hM
        _ = M ^ (k + 1) / (k.factorial : ℝ) * |u - s₀| ^ k := by
            rw [mul_pow, pow_succ']; ring
    have hcont1 : Continuous (fun u => ‖D u * dysonTerm D s₀ k u‖) :=
      (hD.mul (continuous_dysonTerm hD s₀ k)).norm
    have hcont2 : Continuous (fun u : ℝ => M ^ (k + 1) / (k.factorial : ℝ) * |u - s₀| ^ k) :=
      continuous_const.mul ((continuous_id.sub continuous_const).abs.pow k)
    have hstep2 : |∫ u in s₀..t, ‖D u * dysonTerm D s₀ k u‖| ≤
        |∫ u in s₀..t, M ^ (k + 1) / (k.factorial : ℝ) * |u - s₀| ^ k| := by
      by_cases hle : s₀ ≤ t
      · have h1 : 0 ≤ ∫ u in s₀..t, ‖D u * dysonTerm D s₀ k u‖ :=
          intervalIntegral.integral_nonneg hle fun u _ => norm_nonneg _
        have h2 : 0 ≤ ∫ u in s₀..t, M ^ (k + 1) / (k.factorial : ℝ) * |u - s₀| ^ k :=
          intervalIntegral.integral_nonneg hle fun u _ => by positivity
        rw [abs_of_nonneg h1, abs_of_nonneg h2]
        exact intervalIntegral.integral_mono_on hle
          (hcont1.intervalIntegrable s₀ t) (hcont2.intervalIntegrable s₀ t)
          fun u hu => hpt u (Set.uIcc_of_le hle ▸ hu)
      · push Not at hle
        have hlt : t ≤ s₀ := le_of_lt hle
        rw [intervalIntegral.integral_symm t s₀, intervalIntegral.integral_symm t s₀,
          abs_neg, abs_neg]
        have h1 : 0 ≤ ∫ u in t..s₀, ‖D u * dysonTerm D s₀ k u‖ :=
          intervalIntegral.integral_nonneg hlt fun u _ => norm_nonneg _
        have h2 : 0 ≤ ∫ u in t..s₀, M ^ (k + 1) / (k.factorial : ℝ) * |u - s₀| ^ k :=
          intervalIntegral.integral_nonneg hlt fun u _ => by positivity
        rw [abs_of_nonneg h1, abs_of_nonneg h2]
        exact intervalIntegral.integral_mono_on hlt
          (hcont1.intervalIntegrable t s₀) (hcont2.intervalIntegrable t s₀)
          fun u hu => hpt u (Set.uIcc_of_ge hlt ▸ hu)
    have hstep3 : |∫ u in s₀..t, M ^ (k + 1) / (k.factorial : ℝ) * |u - s₀| ^ k| =
        (M * |t - s₀|) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_const_mul, abs_mul,
        abs_of_nonneg (show 0 ≤ M ^ (k + 1) / (k.factorial : ℝ) by positivity),
        integral_abs_sub_pow, mul_pow, Nat.factorial_succ, Nat.cast_mul]
      ring
    linarith

/-- On any radius `R ≥ 0` around `s₀`, continuous `D` has a uniform norm bound `M ≥ 0`. -/
lemma exists_norm_bound_ball {D : ℝ → Matrix ι ι ℂ} (hD : Continuous D) (s₀ : ℝ)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u, |u - s₀| ≤ R → ‖D u‖ ≤ M := by
  have hcomp : IsCompact (Set.Icc (s₀ - R) (s₀ + R)) := isCompact_Icc
  have hne : (Set.Icc (s₀ - R) (s₀ + R)).Nonempty := ⟨s₀, by constructor <;> linarith⟩
  obtain ⟨u₀, _, hu₀⟩ := hcomp.exists_isMaxOn hne hD.norm.continuousOn
  refine ⟨‖D u₀‖, norm_nonneg _, fun u hu => ?_⟩
  have hmem : u ∈ Set.Icc (s₀ - R) (s₀ + R) := by
    rw [abs_le] at hu
    constructor <;> linarith
  exact hu₀ hmem

/-- Summability of the Dyson series at every point `t`. -/
lemma summable_dysonTerm {D : ℝ → Matrix ι ι ℂ} (hD : Continuous D) (s₀ t : ℝ) :
    Summable (fun k => dysonTerm D s₀ k t) := by
  obtain ⟨M, hM, hbound⟩ := exists_norm_bound_ball hD s₀ (abs_nonneg (t - s₀))
  refine Summable.of_norm_bounded (g := fun k => (M * |t - s₀|) ^ k / (k.factorial : ℝ)) ?_ ?_
  · exact Real.summable_pow_div_factorial (M * |t - s₀|)
  · intro k
    exact norm_dysonTerm_le hD s₀ hM (abs_nonneg _) hbound k t le_rfl

/-- Norm bound `‖timeOrderedExp D s₀ t‖ ≤ exp (M * |t - s₀|)` whenever `‖D u‖ ≤ M` on `[s₀, t]`. -/
lemma norm_timeOrderedExp_le {D : ℝ → Matrix ι ι ℂ} (hD : Continuous D) (s₀ t : ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ u, |u - s₀| ≤ |t - s₀| → ‖D u‖ ≤ M) :
    ‖timeOrderedExp D s₀ t‖ ≤ Real.exp (M * |t - s₀|) := by
  unfold timeOrderedExp
  have hsum_dom : Summable (fun k => (M * |t - s₀|) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (M * |t - s₀|)
  calc ‖∑' k : ℕ, dysonTerm D s₀ k t‖
      ≤ ∑' k : ℕ, ‖dysonTerm D s₀ k t‖ := norm_tsum_le_tsum_norm (summable_dysonTerm hD s₀ t).norm
    _ ≤ ∑' k : ℕ, (M * |t - s₀|) ^ k / (k.factorial : ℝ) :=
        Summable.tsum_le_tsum
          (fun k => norm_dysonTerm_le hD s₀ hM (abs_nonneg _) hbound k t le_rfl)
          (summable_dysonTerm hD s₀ t).norm hsum_dom
    _ = Real.exp (M * |t - s₀|) := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- At the basepoint `t = s₀`, `timeOrderedExp D s₀ s₀ = 1`. -/
lemma timeOrderedExp_self (D : ℝ → Matrix ι ι ℂ) (s₀ : ℝ) :
    timeOrderedExp D s₀ s₀ = 1 := by
  unfold timeOrderedExp
  rw [tsum_eq_single 0]
  · rfl
  · intro k hk
    cases k with
    | zero => exact absurd rfl hk
    | succ k => exact dysonTerm_at_base D s₀ k

/-- Continuity of `t ↦ timeOrderedExp D s₀ t`. -/
lemma continuous_timeOrderedExp {D : ℝ → Matrix ι ι ℂ} (hD : Continuous D) (s₀ : ℝ) :
    Continuous (timeOrderedExp D s₀) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let R : ℝ := |t₀ - s₀| + 1
  have hR : 0 ≤ R := by positivity
  obtain ⟨M, hM, hbound⟩ := exists_norm_bound_ball hD s₀ hR
  have hunif : TendstoUniformlyOn
      (fun n t => ∑ k ∈ Finset.range n, dysonTerm D s₀ k t)
      (timeOrderedExp D s₀) Filter.atTop (Set.Icc (s₀ - R) (s₀ + R)) := by
    refine tendstoUniformlyOn_tsum_nat (u := fun k => (M * R) ^ k / (k.factorial : ℝ))
      (Real.summable_pow_div_factorial (M * R)) fun k t ht => ?_
    have htr : |t - s₀| ≤ R := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    calc ‖dysonTerm D s₀ k t‖
        ≤ (M * |t - s₀|) ^ k / (k.factorial : ℝ) := norm_dysonTerm_le hD s₀ hM hR hbound k t htr
      _ ≤ (M * R) ^ k / (k.factorial : ℝ) := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          exact pow_le_pow_left₀ (mul_nonneg hM (abs_nonneg _))
            (mul_le_mul_of_nonneg_left htr hM) k
  have hcont_range : ∀ n : ℕ, Continuous (fun t => ∑ k ∈ Finset.range n, dysonTerm D s₀ k t) := by
    intro n
    induction n with
    | zero => simp; exact continuous_const
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (continuous_dysonTerm hD s₀ n)
  have hcontOn : ContinuousOn (timeOrderedExp D s₀) (Set.Icc (s₀ - R) (s₀ + R)) :=
    hunif.continuousOn (Filter.Frequently.of_forall fun n => (hcont_range n).continuousOn)
  have hnhds : Set.Icc (s₀ - R) (s₀ + R) ∈ nhds t₀ := by
    apply Icc_mem_nhds
    · have : -(t₀ - s₀) ≤ |t₀ - s₀| := neg_le_abs _
      linarith
    · have : t₀ - s₀ ≤ |t₀ - s₀| := le_abs_self _
      linarith
  exact hcontOn.continuousAt hnhds

/-- Integral equation: `timeOrderedExp D s₀ t = 1 + ∫ u in s₀..t, D u * timeOrderedExp D s₀ u`. -/
lemma timeOrderedExp_integral_eq {D : ℝ → Matrix ι ι ℂ} (hD : Continuous D) (s₀ t : ℝ) :
    timeOrderedExp D s₀ t = 1 + ∫ u in s₀..t, D u * timeOrderedExp D s₀ u := by
  let R : ℝ := |t - s₀|
  have hR : 0 ≤ R := abs_nonneg _
  obtain ⟨M, hM, hbound⟩ := exists_norm_bound_ball hD s₀ hR
  -- Partial sums converge uniformly on uIcc s₀ t
  have hsub : ∀ u ∈ Set.uIcc s₀ t, |u - s₀| ≤ R := by
    intro u hu
    rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg (by linarith)]; exact le_trans (by linarith) (le_abs_self _)
    · rw [abs_of_nonpos (by linarith)]; exact le_trans (by linarith) (neg_le_abs _)
  have hcont_range : ∀ n : ℕ, Continuous (fun u => ∑ k ∈ Finset.range n, dysonTerm D s₀ k u) := by
    intro n
    induction n with
    | zero => simp; exact continuous_const
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (continuous_dysonTerm hD s₀ n)
  have hpart : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), dysonTerm D s₀ k t =
      1 + ∫ u in s₀..t, D u * ∑ k ∈ Finset.range n, dysonTerm D s₀ k u := by
    intro n
    induction n with
    | zero => simp [dysonTerm]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : ∀ u, D u * ∑ k ∈ Finset.range (n + 1), dysonTerm D s₀ k u =
          D u * (∑ k ∈ Finset.range n, dysonTerm D s₀ k u) + D u * dysonTerm D s₀ n u := by
        intro u; rw [Finset.sum_range_succ, Matrix.mul_add]
      simp_rw [h1]
      have hadd_int := intervalIntegral.integral_add (μ := MeasureTheory.volume)
        (f := fun u => D u * ∑ k ∈ Finset.range n, dysonTerm D s₀ k u)
        (g := fun u => D u * dysonTerm D s₀ n u)
        ((hD.mul (hcont_range n)).intervalIntegrable s₀ t)
        ((hD.mul (continuous_dysonTerm hD s₀ n)).intervalIntegrable s₀ t)
      rw [hadd_int]
      change (1 + ∫ u in s₀..t, D u * ∑ k ∈ Finset.range n, dysonTerm D s₀ k u) +
          (∫ u in s₀..t, D u * dysonTerm D s₀ n u) = _
      abel
  -- Pass to limit as n → ∞
  have hlhs : Filter.Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), dysonTerm D s₀ k t)
      Filter.atTop (nhds (timeOrderedExp D s₀ t)) :=
    ((summable_dysonTerm hD s₀ t).hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  have hrhs_int : Filter.Tendsto
      (fun n => ∫ u in s₀..t, D u * ∑ k ∈ Finset.range n, dysonTerm D s₀ k u)
      Filter.atTop (nhds (∫ u in s₀..t, D u * timeOrderedExp D s₀ u)) := by
    have hunif : TendstoUniformlyOn
        (fun n u => D u * ∑ k ∈ Finset.range n, dysonTerm D s₀ k u)
        (fun u => D u * timeOrderedExp D s₀ u) Filter.atTop (Set.uIcc s₀ t) := by
      have hunif0 : TendstoUniformlyOn
          (fun n u => ∑ k ∈ Finset.range n, dysonTerm D s₀ k u)
          (timeOrderedExp D s₀) Filter.atTop (Set.uIcc s₀ t) := by
        refine tendstoUniformlyOn_tsum_nat (u := fun k => (M * R) ^ k / (k.factorial : ℝ))
          (Real.summable_pow_div_factorial (M * R)) fun k u hu => ?_
        have hur := hsub u hu
        calc ‖dysonTerm D s₀ k u‖
            ≤ (M * |u - s₀|) ^ k / (k.factorial : ℝ) := norm_dysonTerm_le hD s₀ hM hR hbound k u hur
          _ ≤ (M * R) ^ k / (k.factorial : ℝ) :=
              div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (mul_nonneg hM (abs_nonneg _)) (mul_le_mul_of_nonneg_left hur hM) k)
                (Nat.cast_nonneg _)
      rw [Metric.tendstoUniformlyOn_iff] at hunif0 ⊢
      intro ε hε
      have hM1 : 0 < M + 1 := by linarith
      filter_upwards [hunif0 (ε / (M + 1)) (div_pos hε hM1)] with n hn u hu
      rw [dist_eq_norm, ← Matrix.mul_sub]
      calc ‖D u * (timeOrderedExp D s₀ u - ∑ k ∈ Finset.range n, dysonTerm D s₀ k u)‖
          ≤ ‖D u‖ * ‖timeOrderedExp D s₀ u - ∑ k ∈ Finset.range n, dysonTerm D s₀ k u‖ :=
            opNorm_mul_le _ _
        _ ≤ M * (ε / (M + 1)) := by
            have h1 := hbound u (hsub u hu)
            have h2 : ‖timeOrderedExp D s₀ u - ∑ k ∈ Finset.range n, dysonTerm D s₀ k u‖ <
                ε / (M + 1) := by
              simpa [dist_eq_norm] using hn u hu
            exact mul_le_mul h1 (le_of_lt h2) (norm_nonneg _) hM
        _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ hM1]
            nlinarith
    exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => M * Real.exp (M * R))
      (Filter.Eventually.of_forall fun n =>
        ((hD.mul (hcont_range n)).stronglyMeasurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall fun u hu => by
        have hur : |u - s₀| ≤ R := hsub u (Set.uIoc_subset_uIcc hu)
        calc ‖D u * ∑ k ∈ Finset.range n, dysonTerm D s₀ k u‖
            ≤ ‖D u‖ * ‖∑ k ∈ Finset.range n, dysonTerm D s₀ k u‖ := opNorm_mul_le _ _
          _ ≤ M * ∑ k ∈ Finset.range n, ‖dysonTerm D s₀ k u‖ :=
              mul_le_mul (hbound u hur) (norm_sum_le _ _) (norm_nonneg _) hM
          _ ≤ M * ∑ k ∈ Finset.range n, (M * R) ^ k / (k.factorial : ℝ) := by
              apply mul_le_mul_of_nonneg_left _ hM
              apply Finset.sum_le_sum; intro k _
              exact le_trans (norm_dysonTerm_le hD s₀ hM hR hbound k u hur)
                (div_le_div_of_nonneg_right
                  (pow_le_pow_left₀ (mul_nonneg hM (abs_nonneg _)) (mul_le_mul_of_nonneg_left hur hM) k)
                  (Nat.cast_nonneg _))
          _ ≤ M * Real.exp (M * R) := by
              apply mul_le_mul_of_nonneg_left _ hM
              rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
              exact Summable.sum_le_tsum (Finset.range n) (fun k _ => by positivity)
                (Real.summable_pow_div_factorial (M * R)))
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun u hu =>
        (hunif.tendsto_at (Set.uIoc_subset_uIcc hu)))
  have hrhs := (tendsto_const_nhds (x := (1 : Matrix ι ι ℂ))).add hrhs_int
  have heq_seq : (fun n => ∑ k ∈ Finset.range (n + 1), dysonTerm D s₀ k t) =
      (fun n => 1 + ∫ u in s₀..t, D u * ∑ k ∈ Finset.range n, dysonTerm D s₀ k u) :=
    funext hpart
  rw [heq_seq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- `timeOrderedExp D s₀` solves `Y'(t) = D(t) * Y(t)` everywhere on `ℝ`. -/
theorem hasDerivAt_timeOrderedExp {D : ℝ → Matrix ι ι ℂ} (hD : Continuous D) (s₀ t : ℝ) :
    HasDerivAt (timeOrderedExp D s₀) (D t * timeOrderedExp D s₀ t) t := by
  have heq : timeOrderedExp D s₀ = fun x => 1 + ∫ u in s₀..x, D u * timeOrderedExp D s₀ u :=
    funext (timeOrderedExp_integral_eq hD s₀)
  rw [heq]
  have hmul : Continuous (fun u => D u * timeOrderedExp D s₀ u) :=
    hD.mul (continuous_timeOrderedExp hD s₀)
  have h1 := intervalIntegral.integral_hasDerivAt_right
    (hmul.intervalIntegrable s₀ t)
    (hmul.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
    hmul.continuousAt
  have hadd := (hasDerivAt_const t (1 : Matrix ι ι ℂ)).add h1
  rw [zero_add] at hadd
  change HasDerivAt (fun x => 1 + ∫ u in s₀..x, D u * timeOrderedExp D s₀ u)
    (D t * (1 + ∫ u in s₀..t, D u * timeOrderedExp D s₀ u)) t
  rw [← timeOrderedExp_integral_eq hD s₀ t]
  exact hadd

/-- Uniqueness of solutions to the homogeneous linear matrix ODE `Y'(t) = D(t) * Y(t)` with `Y(s₀) = 0`. -/
theorem matrixODE_unique_zero {D Y : ℝ → Matrix ι ι ℂ} (hD : Continuous D) (s₀ : ℝ)
    (hY : ∀ t, HasDerivAt Y (D t * Y t) t) (h0 : Y s₀ = 0) :
    ∀ t, Y t = 0 := by
  intro t
  let R : ℝ := |t - s₀|
  have hR : 0 ≤ R := abs_nonneg _
  obtain ⟨M, hM, hbound⟩ := exists_norm_bound_ball hD s₀ hR
  have hYcont : Continuous Y := continuous_iff_continuousAt.mpr fun x => (hY x).continuousAt
  obtain ⟨C, hC, hCbound⟩ := exists_norm_bound_ball hYcont s₀ hR
  have hiter : ∀ (k : ℕ) (x : ℝ), |x - s₀| ≤ R →
      ‖Y x‖ ≤ C * ((M * |x - s₀|) ^ k / (k.factorial : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      exact hCbound x hx
    | succ k ih =>
      intro x hx
      have hint : Y x = ∫ u in s₀..x, D u * Y u := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ => hY u) ((hD.mul hYcont).intervalIntegrable s₀ x)
        rw [h0, sub_zero] at h
        exact h.symm
      rw [hint]
      have hsub : ∀ u ∈ Set.uIcc s₀ x, |u - s₀| ≤ R := by
        intro u hu
        rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith)]
          exact le_trans (by linarith) (le_trans (le_abs_self _) hx)
        · rw [abs_of_nonpos (by linarith)]
          exact le_trans (by linarith) (le_trans (neg_le_abs _) hx)
      have hpt : ∀ u ∈ Set.uIcc s₀ x,
          ‖D u * Y u‖ ≤ (C * M ^ (k + 1) / (k.factorial : ℝ)) * |u - s₀| ^ k := by
        intro u hu
        have hur := hsub u hu
        calc ‖D u * Y u‖
            ≤ ‖D u‖ * ‖Y u‖ := opNorm_mul_le _ _
          _ ≤ M * (C * ((M * |u - s₀|) ^ k / (k.factorial : ℝ))) :=
              mul_le_mul (hbound u hur) (ih u hur) (norm_nonneg _) hM
          _ = (C * M ^ (k + 1) / (k.factorial : ℝ)) * |u - s₀| ^ k := by
              rw [mul_pow, pow_succ']; ring
      have hcont1 : Continuous (fun u => ‖D u * Y u‖) := (hD.mul hYcont).norm
      have hcont2 : Continuous (fun u : ℝ => (C * M ^ (k + 1) / (k.factorial : ℝ)) * |u - s₀| ^ k) :=
        continuous_const.mul ((continuous_id.sub continuous_const).abs.pow k)
      have hstep1 : ‖∫ u in s₀..x, D u * Y u‖ ≤ |∫ u in s₀..x, ‖D u * Y u‖| :=
        intervalIntegral.norm_integral_le_abs_integral_norm
      have hstep2 : |∫ u in s₀..x, ‖D u * Y u‖| ≤
          |∫ u in s₀..x, (C * M ^ (k + 1) / (k.factorial : ℝ)) * |u - s₀| ^ k| := by
        by_cases hle : s₀ ≤ x
        · have h1 : 0 ≤ ∫ u in s₀..x, ‖D u * Y u‖ :=
            intervalIntegral.integral_nonneg hle fun u _ => norm_nonneg _
          have h2 : 0 ≤ ∫ u in s₀..x, (C * M ^ (k + 1) / (k.factorial : ℝ)) * |u - s₀| ^ k :=
            intervalIntegral.integral_nonneg hle fun u _ => by positivity
          rw [abs_of_nonneg h1, abs_of_nonneg h2]
          exact intervalIntegral.integral_mono_on hle
            (hcont1.intervalIntegrable s₀ x) (hcont2.intervalIntegrable s₀ x)
            fun u hu => hpt u (Set.uIcc_of_le hle ▸ hu)
        · push Not at hle
          have hlt : x ≤ s₀ := le_of_lt hle
          rw [intervalIntegral.integral_symm x s₀, intervalIntegral.integral_symm x s₀,
            abs_neg, abs_neg]
          have h1 : 0 ≤ ∫ u in x..s₀, ‖D u * Y u‖ :=
            intervalIntegral.integral_nonneg hlt fun u _ => norm_nonneg _
          have h2 : 0 ≤ ∫ u in x..s₀, (C * M ^ (k + 1) / (k.factorial : ℝ)) * |u - s₀| ^ k :=
            intervalIntegral.integral_nonneg hlt fun u _ => by positivity
          rw [abs_of_nonneg h1, abs_of_nonneg h2]
          exact intervalIntegral.integral_mono_on hlt
            (hcont1.intervalIntegrable x s₀) (hcont2.intervalIntegrable x s₀)
            fun u hu => hpt u (Set.uIcc_of_ge hlt ▸ hu)
      have hstep3 : |∫ u in s₀..x, (C * M ^ (k + 1) / (k.factorial : ℝ)) * |u - s₀| ^ k| =
          C * ((M * |x - s₀|) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
        rw [intervalIntegral.integral_const_mul, abs_mul,
          abs_of_nonneg (show 0 ≤ C * M ^ (k + 1) / (k.factorial : ℝ) by positivity),
          integral_abs_sub_pow, mul_pow, Nat.factorial_succ, Nat.cast_mul]
        ring
      linarith
  have htend : Filter.Tendsto (fun k : ℕ => C * ((M * R) ^ k / (k.factorial : ℝ)))
      Filter.atTop (nhds 0) := by
    have h0 := (Real.summable_pow_div_factorial (M * R)).tendsto_atTop_zero
    simpa using (tendsto_const_nhds (x := C)).mul h0
  have hnorm0 : ‖Y t‖ ≤ 0 :=
    ge_of_tendsto htend (Filter.Eventually.of_forall fun k => hiter k t le_rfl)
  exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))

/-- Uniqueness of solutions to `Y'(t) = D(t) * Y(t)` with arbitrary initial value `Y(s₀) = Y₀`. -/
theorem matrixODE_unique {D Y : ℝ → Matrix ι ι ℂ} (hD : Continuous D) (s₀ : ℝ)
    (hY : ∀ t, HasDerivAt Y (D t * Y t) t) :
    ∀ t, Y t = timeOrderedExp D s₀ t * Y s₀ := by
  let Z : ℝ → Matrix ι ι ℂ := fun t => Y t - timeOrderedExp D s₀ t * Y s₀
  have hZ : ∀ t, HasDerivAt Z (D t * Z t) t := by
    intro t
    have h1 := hY t
    have h2 := (hasDerivAt_timeOrderedExp hD s₀ t).mul_const (Y s₀)
    convert h1.sub h2 using 1
    simp only [Z, Matrix.mul_sub, Matrix.mul_assoc]
  have hZ0 : Z s₀ = 0 := by simp [Z, timeOrderedExp_self]
  intro t
  exact sub_eq_zero.mp (matrixODE_unique_zero hD s₀ hZ hZ0 t)

/-- Cocycle property: `U(t, s₁) * U(s₁, s₀) = U(t, s₀)`. -/
theorem timeOrderedExp_mul_timeOrderedExp {D : ℝ → Matrix ι ι ℂ} (hD : Continuous D)
    (s₀ s₁ t : ℝ) :
    timeOrderedExp D s₁ t * timeOrderedExp D s₀ s₁ = timeOrderedExp D s₀ t := by
  exact (matrixODE_unique hD s₁ (hasDerivAt_timeOrderedExp hD s₀) t).symm

/-- Left inverse: `U(s₀, t) * U(t, s₀) = 1`. -/
theorem timeOrderedExp_inv_mul {D : ℝ → Matrix ι ι ℂ} (hD : Continuous D) (s₀ t : ℝ) :
    timeOrderedExp D t s₀ * timeOrderedExp D s₀ t = 1 := by
  rw [timeOrderedExp_mul_timeOrderedExp hD s₀ t s₀, timeOrderedExp_self]

/-- Right inverse: `U(t, s₀) * U(s₀, t) = 1`. -/
theorem timeOrderedExp_mul_inv {D : ℝ → Matrix ι ι ℂ} (hD : Continuous D) (s₀ t : ℝ) :
    timeOrderedExp D s₀ t * timeOrderedExp D t s₀ = 1 :=
  timeOrderedExp_inv_mul hD t s₀

/-- Invertibility of `timeOrderedExp D s₀ t`. -/
lemma timeOrderedExp_isUnit_det {D : ℝ → Matrix ι ι ℂ} (hD : Continuous D) (s₀ t : ℝ) :
    IsUnit (timeOrderedExp D s₀ t).det := by
  refine isUnit_of_mul_isUnit_right (x := (timeOrderedExp D t s₀).det) ?_
  rw [← Matrix.det_mul, timeOrderedExp_inv_mul hD s₀ t, Matrix.det_one]
  exact isUnit_one

/-- Matrix inverse of `timeOrderedExp D s₀ t` equals `timeOrderedExp D t s₀`. -/
lemma timeOrderedExp_inv_eq {D : ℝ → Matrix ι ι ℂ} (hD : Continuous D) (s₀ t : ℝ) :
    (timeOrderedExp D s₀ t)⁻¹ = timeOrderedExp D t s₀ := by
  have hu := timeOrderedExp_isUnit_det hD s₀ t
  calc (timeOrderedExp D s₀ t)⁻¹
      = timeOrderedExp D t s₀ * (timeOrderedExp D s₀ t * (timeOrderedExp D s₀ t)⁻¹) := by
        rw [← Matrix.mul_assoc, timeOrderedExp_inv_mul hD s₀ t, Matrix.one_mul]
    _ = timeOrderedExp D t s₀ := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

/-- Derivative with respect to the basepoint: `∂_s U(t, s) = -U(t, s) * D(s)`. -/
theorem hasDerivAt_timeOrderedExp_base {D : ℝ → Matrix ι ι ℂ} (hD : Continuous D) (t s : ℝ) :
    HasDerivAt (fun x => timeOrderedExp D x t) (-(timeOrderedExp D s t * D s)) s := by
  -- Use U(t, x) = U(t, s) * U(s, x) and differentiate U(t, x) * U(x, s) = U(t, s)
  have h1 : ∀ x, timeOrderedExp D x t = timeOrderedExp D s t * timeOrderedExp D x s := fun x =>
    (timeOrderedExp_mul_timeOrderedExp hD x s t).symm
  -- Direct slope proof via U(t, x) - U(t, s) = -U(t, x) * (U(x, s) - 1)
  have hcont_base : ContinuousAt (fun x => timeOrderedExp D x t) s := by
    -- Bound ‖U(t, x) - U(t, s)‖ = ‖U(t, x) * (1 - U(x, s))‖ ≤ C * ‖U(x, s) - 1‖ → 0
    let R₀ : ℝ := |t - s| + 2
    obtain ⟨M, hM, hMbd⟩ := exists_norm_bound_ball hD s (by positivity : 0 ≤ R₀)
    have hU_bd : ∀ x, |x - s| ≤ 1 → ‖timeOrderedExp D x t‖ ≤ Real.exp (M * (|t - s| + 1)) := by
      intro x hx
      have h1 : ∀ u, |u - x| ≤ |t - x| → ‖D u‖ ≤ M := by
        intro u hu
        apply hMbd u
        have htx : |t - x| ≤ |t - s| + 1 := by
          calc |t - x| = |(t - s) - (x - s)| := by ring_nf
            _ ≤ |t - s| + |x - s| := abs_sub _ _
            _ ≤ |t - s| + 1 := by linarith
        calc |u - s| = |(u - x) + (x - s)| := by ring_nf
          _ ≤ |u - x| + |x - s| := abs_add_le _ _
          _ ≤ |t - x| + 1 := by linarith
          _ ≤ R₀ := by linarith
      calc ‖timeOrderedExp D x t‖
          ≤ Real.exp (M * |t - x|) := norm_timeOrderedExp_le hD x t hM h1
        _ ≤ Real.exp (M * (|t - s| + 1)) := by
            apply Real.exp_le_exp.mpr
            apply mul_le_mul_of_nonneg_left _ hM
            calc |t - x| = |(t - s) - (x - s)| := by ring_nf
              _ ≤ |t - s| + |x - s| := abs_sub _ _
              _ ≤ |t - s| + 1 := by linarith
    have hlim1 : Filter.Tendsto (fun x => ‖timeOrderedExp D s x - 1‖) (nhds s) (nhds 0) := by
      have hcont : Filter.Tendsto (timeOrderedExp D s) (nhds s) (nhds (timeOrderedExp D s s)) :=
        (continuous_timeOrderedExp hD s).continuousAt.tendsto
      rw [timeOrderedExp_self] at hcont
      simpa using (hcont.sub (tendsto_const_nhds (x := (1 : Matrix ι ι ℂ)))).norm
    have hlim2 : Filter.Tendsto (fun x => Real.exp (M * (|t - s| + 1)) * ‖timeOrderedExp D s x - 1‖)
        (nhds s) (nhds 0) := by
      simpa using (tendsto_const_nhds (x := Real.exp (M * (|t - s| + 1)))).mul hlim1
    rw [Metric.continuousAt_iff]
    intro ε hε
    rw [Metric.tendsto_nhds] at hlim2
    have hev := (hlim2 ε hε).and (Metric.ball_mem_nhds s zero_lt_one)
    rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := hball hx
    have hxs1 : |x - s| ≤ 1 := by
      rw [Real.dist_eq] at h2; exact le_of_lt h2
    have hdiff : timeOrderedExp D x t - timeOrderedExp D s t =
        -(timeOrderedExp D x t * (timeOrderedExp D s x - 1)) := by
      rw [Matrix.mul_sub, Matrix.mul_one, timeOrderedExp_mul_timeOrderedExp hD s x t]
      abel
    rw [dist_eq_norm, hdiff, norm_neg]
    calc ‖timeOrderedExp D x t * (timeOrderedExp D s x - 1)‖
        ≤ ‖timeOrderedExp D x t‖ * ‖timeOrderedExp D s x - 1‖ := opNorm_mul_le _ _
      _ ≤ Real.exp (M * (|t - s| + 1)) * ‖timeOrderedExp D s x - 1‖ :=
          mul_le_mul_of_nonneg_right (hU_bd x hxs1) (norm_nonneg _)
      _ < ε := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
          exact h1
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hright := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_timeOrderedExp hD s s)
  rw [timeOrderedExp_self, Matrix.mul_one] at hright
  have hneg : Filter.Tendsto (fun h : ℝ => -timeOrderedExp D (s + h) t)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-timeOrderedExp D s t)) := by
    have hadd_cont : Continuous (fun h : ℝ => s + h) := by fun_prop
    have hadd : Filter.Tendsto (fun h : ℝ => s + h) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds s) := by
      have h0 : Filter.Tendsto (fun h : ℝ => s + h) (nhds (0 : ℝ)) (nhds (s + 0)) :=
        hadd_cont.continuousAt.tendsto
      rw [add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    exact (hcont_base.neg.tendsto).comp hadd
  have hprod := hneg.mul hright
  rw [Matrix.neg_mul] at hprod
  refine hprod.congr fun h => ?_
  simp only [Matrix.neg_mul, mul_smul_comm]
  congr 1
  rw [Matrix.mul_sub, Matrix.mul_one, timeOrderedExp_mul_timeOrderedExp hD s (s + h) t, neg_sub]

/-- Continuity in the basepoint `s ↦ timeOrderedExp D s t`. -/
lemma continuous_timeOrderedExp_base {D : ℝ → Matrix ι ι ℂ} (hD : Continuous D) (t : ℝ) :
    Continuous (fun s => timeOrderedExp D s t) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_timeOrderedExp_base hD t s).continuousAt

/-- Unitarity: if `D(t) = i • K(t)` with `K(t)` Hermitian for all `t`, then `timeOrderedExp D s₀ t`
is unitary (`Uᴴ * U = 1`). -/
theorem timeOrderedExp_isUnitary {K : ℝ → Matrix ι ι ℂ} (hK : Continuous K)
    (hHerm : ∀ t, (K t).IsHermitian) (s₀ t : ℝ) :
    IsUnitaryMat (timeOrderedExp (fun u => Complex.I • K u) s₀ t) := by
  let D : ℝ → Matrix ι ι ℂ := fun u => Complex.I • K u
  have hD : Continuous D := by fun_prop
  let U : ℝ → Matrix ι ι ℂ := timeOrderedExp D s₀
  let f : ℝ → Matrix ι ι ℂ := fun x => (U x)ᴴ * U x
  have hderiv : ∀ x, HasDerivAt f 0 x := by
    intro x
    have hUx := hasDerivAt_timeOrderedExp hD s₀ x
    have hUstar : HasDerivAt (fun y => (U y)ᴴ) (D x * U x)ᴴ x := by
      let hstar_lin : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
        { toFun := Matrix.conjTranspose
          map_add' := fun A B => Matrix.conjTranspose_add A B
          map_smul' := fun r A => by
            simp only [RingHom.id_apply, ← Complex.coe_smul, Matrix.conjTranspose_smul,
              Complex.star_def, Complex.conj_ofReal]
          cont := continuous_star }
      exact hstar_lin.hasFDerivAt.comp_hasDerivAt x hUx
    have hprod := hasDerivAt_mul_mat hUstar hUx
    convert hprod using 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hDstar : (D x)ᴴ = -D x := by
      simp only [D, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
        (hHerm x).eq, neg_smul]
    rw [hDstar, Matrix.neg_mul, Matrix.mul_neg, neg_add_cancel]
  have hconst : ∀ x, f x = f s₀ := fun x =>
    is_const_of_deriv_eq_zero (fun y => (hderiv y).differentiableAt)
      (fun y => (hderiv y).deriv) x s₀
  unfold IsUnitaryMat
  change f t = 1
  rw [hconst t]
  simp [f, U, timeOrderedExp_self]

/-- Time-independent specialization: `timeOrderedExp (fun _ => A) s₀ t = matExp ((t - s₀) • A)`. -/
theorem timeOrderedExp_const (A : Matrix ι ι ℂ) (s₀ t : ℝ) :
    timeOrderedExp (fun _ => A) s₀ t = matExp (((t - s₀ : ℝ) : ℂ) • A) := by
  let Y : ℝ → Matrix ι ι ℂ := fun x => matExp (((x - s₀ : ℝ) : ℂ) • A)
  have hY : ∀ x, HasDerivAt Y (A * Y x) x := by
    intro x
    have h1 : ∀ y : ℝ, Y y = NormedSpace.exp ((y - s₀) • A) := by
      intro y
      simp only [Y, matExp, ← Complex.coe_smul]
    simp_rw [h1]
    have hsub : HasDerivAt (fun y : ℝ => y - s₀) 1 x := (hasDerivAt_id x).sub_const s₀
    have hexp := hasDerivAt_exp_smul_const A (x - s₀)
    have hcomp := hexp.scomp x hsub
    simp only [one_smul] at hcomp
    have hcomm : Commute A ((x - s₀) • A) :=
      (mul_smul_comm (x - s₀) A A).trans (smul_mul_assoc (x - s₀) A A).symm
    have hcomm_exp : A * NormedSpace.exp ((x - s₀) • A) = NormedSpace.exp ((x - s₀) • A) * A :=
      Commute.exp_right hcomm
    have hfn : Y = (fun u : ℝ => NormedSpace.exp (u • A)) ∘ (fun y : ℝ => y - s₀) := funext h1
    rw [hfn, hcomm_exp]
    exact hcomp
  have h := matrixODE_unique continuous_const s₀ hY t
  have hY0 : Y s₀ = 1 := by simp [Y, matExp]
  rw [hY0, Matrix.mul_one] at h
  exact h.symm

/-- Duhamel difference formula:
`U₁(t, s₀) - U₂(t, s₀) = ∫ u in s₀..t, U₁(t, u) * (D₁(u) - D₂(u)) * U₂(u, s₀)`. -/
theorem timeOrderedExp_sub_duhamel {D₁ D₂ : ℝ → Matrix ι ι ℂ}
    (hD₁ : Continuous D₁) (hD₂ : Continuous D₂) (s₀ t : ℝ) :
    timeOrderedExp D₁ s₀ t - timeOrderedExp D₂ s₀ t =
      ∫ u in s₀..t, timeOrderedExp D₁ u t * (D₁ u - D₂ u) * timeOrderedExp D₂ s₀ u := by
  let g : ℝ → Matrix ι ι ℂ := fun u => -(timeOrderedExp D₁ u t * timeOrderedExp D₂ s₀ u)
  have hderiv : ∀ u, HasDerivAt g
      (timeOrderedExp D₁ u t * (D₁ u - D₂ u) * timeOrderedExp D₂ s₀ u) u := by
    intro u
    have h1 := hasDerivAt_timeOrderedExp_base hD₁ t u
    have h2 := hasDerivAt_timeOrderedExp hD₂ s₀ u
    have h3 := (hasDerivAt_mul_mat h1 h2).neg
    convert h3 using 1
    simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hcont : Continuous (fun u => timeOrderedExp D₁ u t * (D₁ u - D₂ u) * timeOrderedExp D₂ s₀ u) :=
    ((continuous_timeOrderedExp_base hD₁ t).mul (hD₁.sub hD₂)).mul (continuous_timeOrderedExp hD₂ s₀)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hderiv u) (hcont.intervalIntegrable s₀ t)
  rw [hftc]
  simp only [g, timeOrderedExp_self, Matrix.one_mul, Matrix.mul_one]
  abel

/-- Interaction-picture factorization:
`U_{A+B}(t, s₀) = U_A(t, s₀) * U_{D_int}(t, s₀)` where `D_int(u) = U_A(s₀, u) * B(u) * U_A(u, s₀)`. -/
theorem timeOrderedExp_add_interaction {A B : ℝ → Matrix ι ι ℂ}
    (hA : Continuous A) (hB : Continuous B) (s₀ t : ℝ) :
    timeOrderedExp (fun u => A u + B u) s₀ t =
      timeOrderedExp A s₀ t *
        timeOrderedExp (fun u => timeOrderedExp A u s₀ * B u * timeOrderedExp A s₀ u) s₀ t := by
  let D_int : ℝ → Matrix ι ι ℂ := fun u => timeOrderedExp A u s₀ * B u * timeOrderedExp A s₀ u
  have hD_int : Continuous D_int :=
    ((continuous_timeOrderedExp_base hA s₀).mul hB).mul (continuous_timeOrderedExp hA s₀)
  let Y : ℝ → Matrix ι ι ℂ := fun x => timeOrderedExp A s₀ x * timeOrderedExp D_int s₀ x
  have hY : ∀ x, HasDerivAt Y ((A x + B x) * Y x) x := by
    intro x
    have h1 := hasDerivAt_timeOrderedExp hA s₀ x
    have h2 := hasDerivAt_timeOrderedExp hD_int s₀ x
    have h3 := hasDerivAt_mul_mat h1 h2
    convert h3 using 1
    simp only [Y, D_int, Matrix.add_mul, Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc (timeOrderedExp A s₀ x) (timeOrderedExp A x s₀),
      timeOrderedExp_mul_inv hA s₀ x, Matrix.one_mul]
  have h := matrixODE_unique (hA.add hB) s₀ hY t
  have hY0 : Y s₀ = 1 := by simp [Y, timeOrderedExp_self]
  rw [hY0, Matrix.mul_one] at h
  exact h.symm

/-- If a constant matrix `C` commutes with `D(u)` for all `u`, then `C` commutes with `timeOrderedExp D s₀ t`. -/
theorem commute_timeOrderedExp {D : ℝ → Matrix ι ι ℂ} (hD : Continuous D)
    {C : Matrix ι ι ℂ} (hC : ∀ u, C * D u = D u * C) (s₀ t : ℝ) :
    C * timeOrderedExp D s₀ t = timeOrderedExp D s₀ t * C := by
  have hterm : ∀ k u, C * dysonTerm D s₀ k u = dysonTerm D s₀ k u * C := by
    intro k
    induction k with
    | zero => intro u; simp [dysonTerm]
    | succ k ih =>
      intro u
      simp only [dysonTerm]
      have hint : IntervalIntegrable (fun x => D x * dysonTerm D s₀ k x) MeasureTheory.volume s₀ u :=
        (hD.mul (continuous_dysonTerm hD s₀ k)).intervalIntegrable s₀ u
      let hL : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
        { toFun := fun X => C * X
          map_add' := fun X Y => Matrix.mul_add C X Y
          map_smul' := fun r X => by simp [← Complex.coe_smul]
          cont := continuous_const.mul continuous_id }
      let hR : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
        { toFun := fun X => X * C
          map_add' := fun X Y => Matrix.add_mul X Y C
          map_smul' := fun r X => by simp [← Complex.coe_smul]
          cont := continuous_id.mul continuous_const }
      change hL (∫ x in s₀..u, D x * dysonTerm D s₀ k x) =
        hR (∫ x in s₀..u, D x * dysonTerm D s₀ k x)
      rw [← hL.intervalIntegral_comp_comm hint, ← hR.intervalIntegral_comp_comm hint]
      apply intervalIntegral.integral_congr; intro x _
      change C * (D x * dysonTerm D s₀ k x) = (D x * dysonTerm D s₀ k x) * C
      rw [← Matrix.mul_assoc, hC x, Matrix.mul_assoc, ih x, Matrix.mul_assoc]
  unfold timeOrderedExp
  have hsum := summable_dysonTerm hD s₀ t
  let hL : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    { toFun := fun X => C * X
      map_add' := fun X Y => Matrix.mul_add C X Y
      map_smul' := fun r X => by simp [← Complex.coe_smul]
      cont := continuous_const.mul continuous_id }
  let hR : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    { toFun := fun X => X * C
      map_add' := fun X Y => Matrix.add_mul X Y C
      map_smul' := fun r X => by simp [← Complex.coe_smul]
      cont := continuous_id.mul continuous_const }
  change hL (∑' k, dysonTerm D s₀ k t) = hR (∑' k, dysonTerm D s₀ k t)
  rw [hL.map_tsum hsum, hR.map_tsum hsum]
  exact tsum_congr fun k => hterm k t

end MatrixODE

/-! ## Fermionic parity and support preservation for `timeOrderedExp` -/

section FermMatrixODE

/-- Parity-even generators produce parity-even time-ordered exponentials. -/
theorem timeOrderedExp_isParityEven {Λ : Finset Site} {k₀ : ℕ}
    {D : ℝ → ClOp Λ k₀} (hD : Continuous D)
    (hEven : ∀ u, IsParityEven (D u)) (s₀ t : ℝ) :
    IsParityEven (timeOrderedExp D s₀ t) :=
  commute_timeOrderedExp hD hEven s₀ t

/-- `carCondExp S` as a real-linear continuous map on `ClOp Λ k₀`. -/
noncomputable def carCondExpCLM (Λ : Finset Site) (k₀ : ℕ) (S : Finset Site) :
    ClOp Λ k₀ →L[ℝ] ClOp Λ k₀ :=
  { toFun := carCondExp S
    map_add' := fun X Y => by
      simp only [carCondExp, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
    map_smul' := fun r X => by
      simp only [RingHom.id_apply, carCondExp]
      rw [← Complex.coe_smul]
      have h1 : ∀ I ∈ (modesOf Λ k₀ (Λ \ S)).powerset,
          (majoranaMonomial I)ᴴ * ((r : ℂ) • X) * majoranaMonomial I =
          (r : ℂ) • ((majoranaMonomial I)ᴴ * X * majoranaMonomial I) := by
        intro I _; rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [Finset.sum_congr rfl h1, ← Finset.smul_sum, smul_comm]
      rw [Complex.coe_smul]
    cont := by
      unfold carCondExp
      fun_prop }

/-- Parity-even generators supported on `S` produce time-ordered exponentials supported on `S`. -/
theorem timeOrderedExp_isFermSupportedOn {Λ : Finset Site} {k₀ : ℕ}
    {S : Finset Site} {D : ℝ → ClOp Λ k₀} (hD : Continuous D)
    (hSupp : ∀ u, IsFermSupportedOn S (D u)) (hEven : ∀ u, IsParityEven (D u)) (s₀ t : ℝ) :
    IsFermSupportedOn S (timeOrderedExp D s₀ t) := by
  -- Use carCondExp S: for parity-even X supported on S, carCondExp S X = X
  have hfix_supp : ∀ X : ClOp Λ k₀, IsFermSupportedOn S X → IsParityEven X →
      carCondExp S X = X := by
    intro X hXs hXe
    unfold carCondExp
    have hcomm : ∀ I ∈ (modesOf Λ k₀ (Λ \ S)).powerset,
        (majoranaMonomial I)ᴴ * X * majoranaMonomial I = X := by
      intro I hI
      have hI_out : ∀ a ∈ I, (a.1.1 : Site) ∉ S := by
        intro a ha
        have hmem := Finset.mem_powerset.mp hI ha
        simp only [modesOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hmem
        exact hmem.2
      rw [Matrix.mul_assoc, even_supp_comm_monomial hXs hXe hI_out, ← Matrix.mul_assoc,
        majoranaMonomial_isUnitary I, Matrix.one_mul]
    rw [Finset.sum_congr rfl hcomm, Finset.sum_const, Finset.card_powerset]
    have hcard : (modesOf Λ k₀ (Λ \ S)).card = 2 * k₀ * (Λ \ S).card := by
      -- modesOf = (Λ \ S) × Fin k₀ × Fin 2
      have hbij : (modesOf Λ k₀ (Λ \ S)).card =
          ((Λ \ S).attach ×ˢ (Finset.univ : Finset (Fin k₀)) ×ˢ (Finset.univ : Finset (Fin 2))).card := by
        apply Finset.card_bij
          (fun a _ => (⟨a.1.1.1, by
            have := (Finset.mem_filter.mp (by assumption)).2
            exact Finset.mem_sdiff.mpr ⟨a.1.1.2, by
              simp only [Finset.mem_sdiff] at this; exact this.2⟩⟩, (a.1.2, a.2)))
        · intro a ha
          simp only [modesOf, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          simp [Finset.mem_product]
        · intro a₁ _ a₂ _ h
          rcases a₁ with ⟨⟨⟨x₁, hx₁⟩, i₁⟩, j₁⟩
          rcases a₂ with ⟨⟨⟨x₂, hx₂⟩, i₂⟩, j₂⟩
          simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          rfl
        · intro b _
          rcases b with ⟨⟨x, hx⟩, ⟨i, j⟩⟩
          have hxΛ : x ∈ Λ := (Finset.mem_sdiff.mp hx).1
          refine ⟨((⟨x, hxΛ⟩, i), j), ?_, rfl⟩
          simp only [modesOf, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hx
      rw [hbij, Finset.card_product, Finset.card_product, Finset.card_attach,
        Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
      ring
    rw [hcard, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hne : (2 : ℂ) ^ (2 * k₀ * (Λ \ S).card) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast
    rw [inv_mul_cancel₀ hne, one_smul]
  have hterm : ∀ k u, carCondExp S (dysonTerm D s₀ k u) = dysonTerm D s₀ k u ∧
      IsParityEven (dysonTerm D s₀ k u) := by
    intro k
    induction k with
    | zero =>
      intro u
      exact ⟨hfix_supp 1 (isFermSupportedOn_one S) isParityEven_one, isParityEven_one⟩
    | succ k ih =>
      intro u
      have hmul_even : ∀ x, IsParityEven (D x * dysonTerm D s₀ k x) := fun x =>
        isParityEven_mul (hEven x) (ih x).2
      have hmul_supp : ∀ x, IsFermSupportedOn S (D x * dysonTerm D s₀ k x) := fun x => by
        have hdk_supp : IsFermSupportedOn S (dysonTerm D s₀ k x) := by
          rw [← (ih x).1]
          exact (lemma_C_2_part2_carCondExp S S S _ (ih x).2).2.2.1
        exact isFermSupportedOn_mul_cg (hSupp x) hdk_supp
      have hint : IntervalIntegrable (fun x => D x * dysonTerm D s₀ k x) MeasureTheory.volume s₀ u :=
        (hD.mul (continuous_dysonTerm hD s₀ k)).intervalIntegrable s₀ u
      have hce : carCondExp S (dysonTerm D s₀ (k + 1) u) = dysonTerm D s₀ (k + 1) u := by
        simp only [dysonTerm]
        change carCondExpCLM Λ k₀ S (∫ x in s₀..u, D x * dysonTerm D s₀ k x) = _
        rw [← (carCondExpCLM Λ k₀ S).intervalIntegral_comp_comm hint]
        apply intervalIntegral.integral_congr; intro x _
        exact hfix_supp _ (hmul_supp x) (hmul_even x)
      have hev : IsParityEven (dysonTerm D s₀ (k + 1) u) := by
        unfold IsParityEven dysonTerm
        let hL : ClOp Λ k₀ →L[ℝ] ClOp Λ k₀ :=
          { toFun := fun X => parityOp * X
            map_add' := fun X Y => Matrix.mul_add _ X Y
            map_smul' := fun r X => by simp [← Complex.coe_smul]
            cont := continuous_const.mul continuous_id }
        let hR : ClOp Λ k₀ →L[ℝ] ClOp Λ k₀ :=
          { toFun := fun X => X * parityOp
            map_add' := fun X Y => Matrix.add_mul X Y _
            map_smul' := fun r X => by simp [← Complex.coe_smul]
            cont := continuous_id.mul continuous_const }
        exact (hL.intervalIntegral_comp_comm hint).symm.trans
          ((intervalIntegral.integral_congr fun x _ => hmul_even x).trans
            (hR.intervalIntegral_comp_comm hint))
      exact ⟨hce, hev⟩
  have hce_tot : carCondExp S (timeOrderedExp D s₀ t) = timeOrderedExp D s₀ t := by
    unfold timeOrderedExp
    change carCondExpCLM Λ k₀ S (∑' k, dysonTerm D s₀ k t) = _
    rw [(carCondExpCLM Λ k₀ S).map_tsum (summable_dysonTerm hD s₀ t)]
    exact tsum_congr fun k => (hterm k t).1
  rw [← hce_tot]
  exact (lemma_C_2_part2_carCondExp S S S _ (timeOrderedExp_isParityEven hD hEven s₀ t)).2.2.1

end FermMatrixODE

end PerturbedThermalTriviality
