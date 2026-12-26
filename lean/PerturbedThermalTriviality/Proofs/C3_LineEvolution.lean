-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_PropagatorRatio
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Conjugation along a line of local terms

Split off the evolution inside each ball, so that only a term meeting its
outermost level can enlarge the support. The induction runs from larger
balls to smaller ones and estimates the time integral exactly.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

section Evolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def lineConjugate (D : ℝ → Matrix ι ι ℂ) (a b : ℝ) (X : Matrix ι ι ℂ) :=
  timeOrderedExp D a b * X * timeOrderedExp D b a

lemma lineConjugate_duhamel {D P : ℝ → Matrix ι ι ℂ}
    (hD : Continuous D) (hP : Continuous P) (a b : ℝ) (X : Matrix ι ι ℂ) :
    lineConjugate D a b X - lineConjugate P a b X =
      ∫ u in a..b, lineConjugate D u b
        ((D u - P u) * lineConjugate P a u X - lineConjugate P a u X * (D u - P u)) := by
  let Y := fun u => lineConjugate P a u X
  let F := fun u => -lineConjugate D u b (Y u)
  let G := fun u => lineConjugate D u b ((D u - P u) * Y u - Y u * (D u - P u))
  have hd (u : ℝ) : HasDerivAt F (G u) u := by
    have hy := hasDerivAt_mul_mat ((hasDerivAt_timeOrderedExp hP a u).mul_const X)
      (hasDerivAt_timeOrderedExp_base hP a u)
    have hf := (hasDerivAt_mul_mat
      (hasDerivAt_mul_mat (hasDerivAt_timeOrderedExp_base hD b u) hy)
      (hasDerivAt_timeOrderedExp hD b u)).neg
    convert hf using 1 <;> try rfl
    simp only [G, Y, lineConjugate, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    abel
  have hy : Continuous Y := ((continuous_timeOrderedExp hP a).mul continuous_const).mul
    (continuous_timeOrderedExp_base hP a)
  have hg : Continuous G := ((continuous_timeOrderedExp_base hD b).mul
    (((hD.sub hP).mul hy).sub (hy.mul (hD.sub hP)))).mul (continuous_timeOrderedExp hD b)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hd u) (hg.intervalIntegrable a b)
  change _ = ∫ u in a..b, G u
  rw [hftc]
  simp only [F, Y, lineConjugate, timeOrderedExp_self, Matrix.one_mul, Matrix.mul_one]
  abel

lemma norm_lineConjugate_le {P : ℝ → Matrix ι ι ℂ}
    (hP : Continuous P) {a b M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u ∈ Set.uIcc a b, ‖P u‖ ≤ M) (X : Matrix ι ι ℂ) :
    ‖lineConjugate P a b X‖ ≤ Real.exp (2 * M * |b - a|) * ‖X‖ := by
  have he {s t : ℝ} (hs : ∀ u ∈ Set.uIcc s t, ‖P u‖ ≤ M) :
      ‖timeOrderedExp P s t‖ ≤ Real.exp (M * |t - s|) := by
    have h := norm_timeOrderedExp_sub_one_le hP hM hs
    have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := opNorm_one_le
    have ha := norm_add_le (timeOrderedExp P s t - 1) (1 : Matrix ι ι ℂ)
    rw [sub_add_cancel] at ha
    linarith
  have hrev := he (s := b) (t := a) (by rw [Set.uIcc_comm]; exact hbound)
  rw [abs_sub_comm] at hrev
  calc
    _ ≤ ‖timeOrderedExp P a b * X‖ * ‖timeOrderedExp P b a‖ := opNorm_mul_le _ _
    _ ≤ Real.exp (M * |b - a|) * ‖X‖ * Real.exp (M * |b - a|) :=
      mul_le_mul ((opNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (he hbound)
        (norm_nonneg _))) hrev (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_right_comm, ← Real.exp_add]; congr 2; ring

private lemma line_integral_exp (a b C : ℝ) :
    (∫ u in a..b, C * Real.exp (C * (b - u))) = Real.exp (C * (b - a)) - 1 := by
  have hd (u : ℝ) : HasDerivAt (fun v => -Real.exp (C * (b - v))) (C * Real.exp (C * (b - u))) u := by
    convert ((((hasDerivAt_id' u).const_sub b).const_mul C).exp).neg using 1
    ring
  have hc : Continuous (fun u => C * Real.exp (C * (b - u))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hc.intervalIntegrable a b),
    sub_self, mul_zero, Real.exp_zero]
  ring

/-- Integrate the contribution of the first enlargement. -/
private lemma line_first_exit {D P : ℝ → Matrix ι ι ℂ} (hD : Continuous D)
    (hP : Continuous P) {a b B C : ℝ} (hab : a ≤ b) (X : Matrix ι ι ℂ)
    (R : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ)
    (hp : ‖R (lineConjugate P a b X)‖ ≤ B)
    (he : ∀ u ∈ Set.Icc a b, ‖R (lineConjugate D u b
        ((D u - P u) * lineConjugate P a u X - lineConjugate P a u X * (D u - P u)))‖ ≤
      B * (C * Real.exp (C * (b - u)))) :
    ‖R (lineConjugate D a b X)‖ ≤ B * Real.exp (C * (b - a)) := by
  have hc : Continuous (fun u => B * (C * Real.exp (C * (b - u)))) := by fun_prop
  have hy : Continuous (fun u => lineConjugate P a u X) :=
    ((continuous_timeOrderedExp hP a).mul continuous_const).mul (continuous_timeOrderedExp_base hP a)
  have hg : Continuous (fun u => lineConjugate D u b
        ((D u - P u) * lineConjugate P a u X - lineConjugate P a u X * (D u - P u))) :=
    ((continuous_timeOrderedExp_base hD b).mul
      (((hD.sub hP).mul hy).sub (hy.mul (hD.sub hP)))).mul (continuous_timeOrderedExp hD b)
  have hdiff : ‖R (lineConjugate D a b X) - R (lineConjugate P a b X)‖ ≤
      B * (Real.exp (C * (b - a)) - 1) := by
    rw [← map_sub, lineConjugate_duhamel hD hP, ← R.intervalIntegral_comp_comm
      (hg.intervalIntegrable a b), ← line_integral_exp, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun u hu => he u (Set.Ioc_subset_Icc_self hu))
      (hc.intervalIntegrable a b)
  have h := norm_add_le (R (lineConjugate D a b X) - R (lineConjugate P a b X)) (R (lineConjugate P a b X))
  rw [sub_add_cancel] at h
  linarith only [h, hp, hdiff]

end Evolution

section Levels

variable {Λ : Finset Site} {k₀ : ℕ} {α : Type*}

/-- A finite collection of continuous even terms. Its level interval is measured
from c, and its weight bound is only required during the cut. -/
structure LevelTerms (Λ : Finset Site) (k₀ : ℕ) (α : Type*) where
  c : Site
  labels : Finset α
  term : α → ℝ → ClOp Λ k₀
  lo : α → ℕ
  hi : α → ℕ
  w : α → ℝ
  range : α → Finset Site
  ordered : ∀ i ∈ labels, lo i ≤ hi i
  band : ∀ i ∈ labels, ∀ x ∈ range i, x ∈ Λ ∧ l1Dist c x ∈ Finset.Icc (lo i) (hi i)
  cont : ∀ i ∈ labels, Continuous (term i)
  supp : ∀ i ∈ labels, ∀ t, IsFermSupportedOn (range i) (term i t)
  even : ∀ i ∈ labels, ∀ t, IsParityEven (term i t)
  nonneg : ∀ i ∈ labels, 0 ≤ w i
  bound : ∀ i ∈ labels, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖term i t‖ ≤ w i

namespace LevelTerms

variable (L : LevelTerms Λ k₀ α)

def moment (ξ M : ℝ) : Prop :=
  ∀ n : ℕ, ∑ i ∈ L.labels.filter (fun i => n ∈ Finset.Icc (L.lo i) (L.hi i)),
    Real.exp (ξ * ((Finset.Icc (L.lo i) (L.hi i)).card : ℝ)) * L.w i ≤ M

noncomputable def full (t : ℝ) := ∑ i ∈ L.labels, L.term i t

noncomputable def inside (n : ℕ) (t : ℝ) :=
  ∑ i ∈ L.labels.filter (fun i => L.hi i ≤ n), L.term i t

def crossing (n : ℕ) := L.labels.filter (fun i => L.lo i ≤ n ∧ n < L.hi i)

lemma full_continuous : Continuous L.full :=
  continuous_finsetSum _ L.cont

lemma inside_continuous (n : ℕ) : Continuous (L.inside n) :=
  continuous_finsetSum _ (fun i hi => L.cont i (Finset.mem_filter.mp hi).1)

lemma inside_even (n : ℕ) (t : ℝ) : IsParityEven (L.inside n t) :=
  isParityEven_sum _ _ fun i hi => L.even i (Finset.mem_filter.mp hi).1 t

lemma term_supp_ball (i : α) (hi : i ∈ L.labels) {n : ℕ} (hn : L.hi i ≤ n) (t : ℝ) :
    IsFermSupportedOn (l1Ball Λ n L.c) (L.term i t) := by
  refine isFermSupportedOn_mono_cg ?_ (L.supp i hi t)
  intro x hx
  obtain ⟨hxΛ, hd⟩ := L.band i hi x hx
  exact Finset.mem_filter.mpr ⟨hxΛ, (Finset.mem_Icc.mp hd).2.trans hn⟩

lemma inside_supp (n : ℕ) (t : ℝ) :
    IsFermSupportedOn (l1Ball Λ n L.c) (L.inside n t) := by
  unfold inside IsFermSupportedOn
  exact Submodule.sum_mem _ fun i hi => L.term_supp_ball i (Finset.mem_filter.mp hi).1
    (Finset.mem_filter.mp hi).2 t

lemma inside_bound {M : ℝ} (hM : L.moment 0 M) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖L.inside n t‖ ≤ (n + 1 : ℝ) * M := by
  let s := L.labels.filter (fun i => L.hi i ≤ n)
  have hmap (i : α) (hi : i ∈ s) : L.hi i ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
  calc
    _ ≤ ∑ i ∈ s, ‖L.term i t‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, L.w i := Finset.sum_le_sum fun i hi => L.bound i (Finset.mem_filter.mp hi).1 t ht
    _ ≤ ∑ _k ∈ Finset.range (n + 1), M := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := L.hi) hmap]
      apply Finset.sum_le_sum; intro k _
      have hm := hM k
      simp only [zero_mul, Real.exp_zero, one_mul] at hm
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun i hi _ => L.nonneg i (Finset.mem_filter.mp hi).1)) hm
      intro i hi
      obtain ⟨hmem, hk⟩ := Finset.mem_filter.mp hi
      have hi' := (Finset.mem_filter.mp hmem).1
      rw [← hk]
      exact Finset.mem_filter.mpr ⟨hi', Finset.mem_Icc.mpr ⟨L.ordered i hi', le_rfl⟩⟩
    _ = _ := by simp

lemma crossing_moment {ξ M : ℝ} (hM : L.moment ξ M) (n : ℕ) :
    ∑ i ∈ L.crossing n, Real.exp (ξ * ((Finset.Icc (L.lo i) (L.hi i)).card : ℝ)) * L.w i ≤ M := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun i hi _ => mul_nonneg (Real.exp_pos _).le (L.nonneg i (Finset.mem_filter.mp hi).1))) (hM n)
  intro i hi
  obtain ⟨hi, h1, h2⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi, Finset.mem_Icc.mpr ⟨h1, h2.le⟩⟩

lemma crossing_commutator (n : ℕ) (t : ℝ) {Y : ClOp Λ k₀}
    (hs : IsFermSupportedOn (l1Ball Λ n L.c) Y) (he : IsParityEven Y) :
    (L.full t - L.inside n t) * Y - Y * (L.full t - L.inside n t) =
      ∑ i ∈ L.crossing n, (L.term i t * Y - Y * L.term i t) := by
  have hsum := Finset.sum_filter_add_sum_filter_not L.labels
    (fun i => L.hi i ≤ n) (fun i => L.term i t)
  have hsub : L.full t - L.inside n t =
      ∑ i ∈ L.labels.filter (fun i => ¬ L.hi i ≤ n), L.term i t := by
    unfold full inside
    rw [← hsum, add_sub_cancel_left]
  rw [hsub, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_subset (fun i hi => ?_) ?_
  · obtain ⟨hi, _, hi'⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi, not_le.mpr hi'⟩
  · intro i hi hnot
    obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp hi
    have hn : n < L.lo i := lt_of_not_ge fun h =>
      hnot (Finset.mem_filter.mpr ⟨hi, h, not_le.mp hi'⟩)
    have hd : Disjoint (L.range i) (l1Ball Λ n L.c) := by
      rw [Finset.disjoint_left]; intro x hx hy
      exact hn.not_ge ((Finset.mem_Icc.mp (L.band i hi x hx).2).1.trans (Finset.mem_filter.mp hy).2)
    exact sub_eq_zero.mpr (lemma_C_2_part1_disjoint_even_comm _ _ _ _ hd
      (L.supp i hi t) (L.even i hi t) hs he)

end LevelTerms

end Levels

section RadiusInduction

variable {Λ : Finset Site} {k₀ : ℕ} {α : Type*}

private noncomputable def insideCost (M : ℝ) (n : ℕ) (a b : ℝ) :=
  Real.exp (2 * (((n : ℝ) + 1) * M) * (b - a))

private noncomputable def weightedCost (M K ξ : ℝ) (n : ℕ) (a b : ℝ) :=
  K * Real.exp (ξ * n) * insideCost M n a b

/-- The time spent in the original ball is counted only once. An enlargement
costs at most its interval width, charged to the exponential moment. -/
private lemma enlargement_cost {M K ξ a u b : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hξ : 0 ≤ ξ)
    (hu : 0 ≤ u) (hb : b ≤ 1)
    {l n m : ℕ} (hl : l ≤ n) (hn : n < m) :
    weightedCost M K ξ m u b * insideCost M n a u ≤
      weightedCost M K ξ n a b * Real.exp ((2 * M + ξ) * ((Finset.Icc l m).card : ℝ)) := by
  have hcard : (m : ℝ) ≤ n + ((Finset.Icc l m).card : ℝ) := by
    have hc : m ≤ n + (Finset.Icc l m).card := by rw [Nat.card_Icc]; omega
    exact_mod_cast hc
  have hdiff : ((m : ℝ) - n) * (b - u) ≤ ((Finset.Icc l m).card : ℝ) := by
    have h0 : (n : ℝ) ≤ m := by exact_mod_cast hn.le
    exact le_trans (mul_le_of_le_one_right (sub_nonneg.mpr h0) (by linarith)) (by linarith)
  unfold weightedCost insideCost
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK
  simp only [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hdiff hM, mul_le_mul_of_nonneg_left hcard hξ]

namespace LevelTerms

variable (L : LevelTerms Λ k₀ α) {M W : ℝ}

private lemma inside_action (hM : 0 ≤ M) (hm : L.moment 0 M)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {n : ℕ} {X : ClOp Λ k₀}
    (hs : IsFermSupportedOn (l1Ball Λ n L.c) X) (he : IsParityEven X) :
    let Y := lineConjugate (L.inside n) a b X
    IsFermSupportedOn (l1Ball Λ n L.c) Y ∧ IsParityEven Y ∧
      ‖Y‖ ≤ insideCost M n a b * ‖X‖ := by
  intro Y
  have hc := L.inside_continuous n
  have h1 := timeOrderedExp_isFermSupportedOn hc (L.inside_supp n) (L.inside_even n)
  have h2 := timeOrderedExp_isParityEven hc (L.inside_even n)
  refine ⟨isFermSupportedOn_mul_cg (isFermSupportedOn_mul_cg (h1 a b) hs) (h1 b a),
    isParityEven_mul (isParityEven_mul (h2 a b) he) (h2 b a), ?_⟩
  have hbound : ∀ u ∈ Set.uIcc a b, ‖L.inside n u‖ ≤ ((n : ℝ) + 1) * M := by
    rw [Set.uIcc_of_le hab]
    exact fun u hu => L.inside_bound hm n ⟨ha.trans hu.1, hu.2.trans hb⟩
  simpa only [insideCost, abs_of_nonneg (sub_nonneg.mpr hab)] using
    norm_lineConjugate_le hc (by positivity) hbound X

private lemma exit_action {K ξ : ℝ} (R : ClOp Λ k₀ →L[ℝ] ClOp Λ k₀)
    (hK : 0 ≤ K) (hξ : 0 ≤ ξ)
    (hM : 0 ≤ M) {a u b : ℝ} (hu : 0 ≤ u) (hub : u ≤ b) (hb : b ≤ 1)
    {n : ℕ} {X Y : ClOp Λ k₀} (hs : IsFermSupportedOn (l1Ball Λ n L.c) Y)
    (he : IsParityEven Y) (hy : ‖Y‖ ≤ insideCost M n a u * ‖X‖)
    {i : α} (hi : i ∈ L.crossing n)
    (ih : ∀ Z : ClOp Λ k₀, IsFermSupportedOn (l1Ball Λ (L.hi i) L.c) Z → IsParityEven Z →
      ‖R (lineConjugate L.full u b Z)‖ ≤ weightedCost M K ξ (L.hi i) u b * ‖Z‖ * Real.exp (2 * W * (b - u))) :
    ‖R (lineConjugate L.full u b (L.term i u * Y - Y * L.term i u))‖ ≤
      (weightedCost M K ξ n a b * ‖X‖) * (2 * Real.exp (2 * W * (b - u))) *
        (Real.exp ((2 * M + ξ) * ((Finset.Icc (L.lo i) (L.hi i)).card : ℝ)) * L.w i) := by
  obtain ⟨hi, hlo, hhi⟩ := Finset.mem_filter.mp hi
  have hs' : IsFermSupportedOn (l1Ball Λ (L.hi i) L.c) Y :=
    isFermSupportedOn_mono_cg (fun y hy' => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hy').1, (Finset.mem_filter.mp hy').2.trans hhi.le⟩) hs
  have ht := L.term_supp_ball i hi le_rfl u
  have ht' := L.even i hi u
  have hcomm := ih (L.term i u * Y - Y * L.term i u)
    (isFermSupportedOn_sub (isFermSupportedOn_mul_cg ht hs') (isFermSupportedOn_mul_cg hs' ht))
    (isParityEven_sub (isParityEven_mul ht' he) (isParityEven_mul he ht'))
  have hw := L.nonneg i hi
  have hbound := L.bound i hi u ⟨hu, hub.trans hb⟩
  have hnorm : ‖L.term i u * Y - Y * L.term i u‖ ≤
      2 * L.w i * (insideCost M n a u * ‖X‖) := by
    have hprod := mul_le_mul hbound hy (norm_nonneg _) hw
    have h1 : ‖L.term i u * Y‖ ≤ ‖L.term i u‖ * ‖Y‖ := opNorm_mul_le _ _
    have h2 : ‖Y * L.term i u‖ ≤ ‖Y‖ * ‖L.term i u‖ := opNorm_mul_le _ _
    linarith only [h1, h2, hprod, norm_sub_le (L.term i u * Y) (Y * L.term i u)]
  have hcost := enlargement_cost (a := a) hM hK hξ hu hb hlo hhi
  have hpos : 0 ≤ weightedCost M K ξ (L.hi i) u b := by unfold weightedCost insideCost; positivity
  refine hcomm.trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hnorm hpos) (Real.exp_pos _).le).trans ?_
  have h := mul_le_mul_of_nonneg_right hcost
    (show 0 ≤ 2 * L.w i * ‖X‖ * Real.exp (2 * W * (b - u)) by positivity)
  linarith only [h]

end LevelTerms

end RadiusInduction

namespace LevelTerms

variable {Λ : Finset Site} {k₀ : ℕ} {α : Type*}
    (L : LevelTerms Λ k₀ α) {M W : ℝ}

private lemma line_bound_step {K ξ : ℝ} (hK : 0 ≤ K) (hξ : 0 ≤ ξ)
    (R : ClOp Λ k₀ →L[ℝ] ClOp Λ k₀)
    (hR : ∀ n Z, IsFermSupportedOn (l1Ball Λ n L.c) Z → IsParityEven Z →
      ‖R Z‖ ≤ K * Real.exp (ξ * n) * ‖Z‖)
    (hM : 0 ≤ M) (hm : L.moment 0 M)
    (hw : L.moment (2 * M + ξ) W) {n : ℕ}
    (ih : ∀ i ∈ L.crossing n, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      ∀ Z : ClOp Λ k₀, IsFermSupportedOn (l1Ball Λ (L.hi i) L.c) Z → IsParityEven Z →
      ‖R (lineConjugate L.full a b Z)‖ ≤ weightedCost M K ξ (L.hi i) a b * ‖Z‖ * Real.exp (2 * W * (b - a)))
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (X : ClOp Λ k₀)
    (hs : IsFermSupportedOn (l1Ball Λ n L.c) X) (he : IsParityEven X) :
    ‖R (lineConjugate L.full a b X)‖ ≤ weightedCost M K ξ n a b * ‖X‖ * Real.exp (2 * W * (b - a)) := by
  obtain ⟨h1, h2, h3⟩ := L.inside_action hM hm ha hab hb hs he
  have hp := (hR n _ h1 h2).trans (mul_le_mul_of_nonneg_left h3
    (mul_nonneg hK (Real.exp_pos _).le))
  rw [← mul_assoc (K * Real.exp (ξ * n))] at hp
  apply line_first_exit L.full_continuous (L.inside_continuous n) hab X R hp
  intro u hu
  let Y := lineConjugate (L.inside n) a u X
  obtain ⟨hys, hye, hyn⟩ := L.inside_action hM hm ha hu.1 (hu.2.trans hb) hs he
  let cost := weightedCost M K ξ n a b * ‖X‖ * (2 * Real.exp (2 * W * (b - u)))
  have hcost : 0 ≤ cost := by unfold cost weightedCost insideCost; positivity
  let comm := fun i => L.term i u * Y - Y * L.term i u
  have hsum : lineConjugate L.full u b (∑ i ∈ L.crossing n, comm i) =
      ∑ i ∈ L.crossing n, lineConjugate L.full u b (comm i) := by
    simp only [lineConjugate, Finset.mul_sum, Finset.sum_mul]
  rw [L.crossing_commutator n u hys hye, hsum, map_sum]
  calc
    _ ≤ ∑ i ∈ L.crossing n, ‖R (lineConjugate L.full u b (comm i))‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ L.crossing n, cost *
        (Real.exp ((2 * M + ξ) * ((Finset.Icc (L.lo i) (L.hi i)).card : ℝ)) * L.w i) :=
      Finset.sum_le_sum fun i hi =>
        L.exit_action R hK hξ hM (ha.trans hu.1) hu.2 hb hys hye hyn hi
          (ih i hi u b (ha.trans hu.1) hu.2 hb)
    _ ≤ cost * W := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (L.crossing_moment hw n) hcost
    _ = _ := by unfold cost weightedCost; ring

/-- A final fixed linear observation may grow exponentially with the support radius.
Its rate is added to the interval moment, independently of the initial radius. -/
theorem line_weighted_bound {K ξ : ℝ} (hK : 0 ≤ K) (hξ : 0 ≤ ξ)
    (R : ClOp Λ k₀ →L[ℝ] ClOp Λ k₀)
    (hR : ∀ n Z, IsFermSupportedOn (l1Ball Λ n L.c) Z → IsParityEven Z →
      ‖R Z‖ ≤ K * Real.exp (ξ * n) * ‖Z‖)
    (hM : 0 ≤ M) (hm : L.moment 0 M)
    (hw : L.moment (2 * M + ξ) W) {n : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {X : ClOp Λ k₀}
    (hs : IsFermSupportedOn (l1Ball Λ n L.c) X) (he : IsParityEven X) :
    ‖R (lineConjugate L.full a b X)‖ ≤ K * Real.exp (ξ * n) *
      Real.exp ((2 * ((n : ℝ) + 1) * M + 2 * W) * (b - a)) * ‖X‖ := by
  let N := L.labels.sup L.hi
  have haux : ∀ d m : ℕ, N ≤ m + d →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      ∀ Z : ClOp Λ k₀, IsFermSupportedOn (l1Ball Λ m L.c) Z → IsParityEven Z →
      ‖R (lineConjugate L.full s t Z)‖ ≤ weightedCost M K ξ m s t * ‖Z‖ * Real.exp (2 * W * (t - s)) := by
    intro d
    induction d with
    | zero =>
      intro m hm'
      apply L.line_bound_step hK hξ R hR hM hm hw
      intro i hi
      obtain ⟨hi, _, hi'⟩ := Finset.mem_filter.mp hi
      have hle : L.hi i ≤ N := Finset.le_sup (f := L.hi) hi
      omega
    | succ d ih =>
      intro m hm'
      apply L.line_bound_step hK hξ R hR hM hm hw
      intro i hi
      have hlt := (Finset.mem_filter.mp hi).2.2
      exact ih (L.hi i) (by omega)
  refine (haux N n (by omega) a b ha hab hb X hs he).trans_eq ?_
  unfold weightedCost insideCost
  have ht : (2 * ((n : ℝ) + 1) * M + 2 * W) * (b - a) =
      2 * ((n + 1) * M) * (b - a) + 2 * W * (b - a) := by ring
  rw [ht, Real.exp_add]
  ring

theorem line_conjugation_bound (hM : 0 ≤ M) (hm : L.moment 0 M)
    (hw : L.moment (2 * M) W) {n : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {X : ClOp Λ k₀}
    (hs : IsFermSupportedOn (l1Ball Λ n L.c) X) (he : IsParityEven X) :
    ‖lineConjugate L.full a b X‖ ≤
      Real.exp ((2 * ((n : ℝ) + 1) * M + 2 * W) * (b - a)) * ‖X‖ := by
  simpa using L.line_weighted_bound (K := 1) (ξ := 0) zero_le_one le_rfl
    (ContinuousLinearMap.id ℝ _) (by intros; simp)
    hM hm (W := W) (by simpa using hw) ha hab hb hs he

end LevelTerms

namespace LevelTerms

variable {Λ : Finset Site} {k₀ : ℕ} {α : Type*} (L : LevelTerms Λ k₀ α)

private lemma car_fixed_on_ball {n p : ℕ} (hn : n ≤ p) {X : ClOp Λ k₀}
    (hs : IsFermSupportedOn (l1Ball Λ n L.c) X) (he : IsParityEven X) :
    X = carCondExp (l1Ball Λ p L.c) X := by
  let S := l1Ball Λ p L.c
  have hs' : IsFermSupportedOn S X := isFermSupportedOn_mono_cg (fun x hx =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hn⟩) hs
  obtain ⟨_, _, _, _, _, _, I, hi, hw⟩ := lemma_C_2_part2_carCondExp S S S X he
  have hout : ∀ a ∈ I, (a.1.1 : Site) ∉ S := by
    intro a ha
    have h := Finset.mem_powerset.mp hi ha
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).2).2
  rw [even_supp_comm_monomial hs' he hout, sub_self, opNorm, opNorm, norm_zero] at hw
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hw)

/-- Exponentially small tail outside a ball enlarged by j. The coefficient of
the seed radius n in the exponent is independent of the requested rate ξ. -/
theorem line_conjugation_tail {M W ξ : ℝ} (hM : 0 ≤ M) (hξ : 0 ≤ ξ)
    (hm : L.moment 0 M) (hw : L.moment (2 * M + ξ) W)
    {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {X : ClOp Λ k₀} (hs : IsFermSupportedOn (l1Ball Λ n L.c) X) (he : IsParityEven X)
    (j : ℕ) :
    let Y := lineConjugate L.full a b X
    ‖Y - carCondExp (l1Ball Λ (n + j) L.c) Y‖ ≤
      2 * Real.exp ((2 * ((n : ℝ) + 1) * M + 2 * W) * (b - a) - ξ * j) * ‖X‖ := by
  let S := l1Ball Λ (n + j) L.c
  let R := ContinuousLinearMap.id ℝ (ClOp Λ k₀) - carCondExpCLM Λ k₀ S
  let K := 2 * Real.exp (-ξ * ((n + j : ℕ) : ℝ))
  have hK : 0 ≤ K := by unfold K; positivity
  have hR : ∀ m Z, IsFermSupportedOn (l1Ball Λ m L.c) Z → IsParityEven Z →
      ‖R Z‖ ≤ K * Real.exp (ξ * m) * ‖Z‖ := by
    intro m Z hsz hez
    change ‖Z - carCondExp S Z‖ ≤ _
    by_cases h : m ≤ n + j
    · rw [show Z - carCondExp S Z = 0 from sub_eq_zero.mpr (L.car_fixed_on_ball h hsz hez),
        norm_zero]
      positivity
    have hle : (2 : ℝ) ≤ K * Real.exp (ξ * m) := by
      unfold K
      rw [mul_assoc, ← Real.exp_add, neg_mul, ← sub_eq_neg_add, ← mul_sub]
      have hmn : ((n + j : ℕ) : ℝ) ≤ m := by exact_mod_cast (not_le.mp h).le
      exact le_mul_of_one_le_right zero_le_two (Real.one_le_exp_iff.mpr
        (mul_nonneg hξ (sub_nonneg.mpr hmn)))
    have hce : ‖carCondExp S Z‖ ≤ ‖Z‖ := (lemma_C_2_part2_carCondExp S S S Z hez).2.2.2.2.1
    exact (norm_sub_le _ _).trans ((show ‖Z‖ + ‖carCondExp S Z‖ ≤ 2 * ‖Z‖ by
      linarith only [hce]).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg Z)))
  intro Y
  refine (L.line_weighted_bound hK hξ R hR hM hm hw ha hab hb hs he).trans_eq ?_
  unfold K
  rw [mul_assoc (2 : ℝ) (Real.exp _), ← Real.exp_add, mul_assoc (2 : ℝ) (Real.exp _),
    ← Real.exp_add, Nat.cast_add]
  congr 3; ring

end LevelTerms

end PerturbedThermalTriviality
