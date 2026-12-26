-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_HorizontalCuts

/-!
# Shell thinning for an arbitrary retained subfamily

The lower level of every omitted interval is within a fixed segment
length of a common origin. The interval length is at least its shell
radius. A higher moment therefore pays for the deleted tail and for
conjugation by the incoming frame, uniformly in the rest of the seam.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace GaussianLineData

open Classical

variable {Λ : Finset Site} {k r : ℕ} {J : ℝ} {α : Type*}
  (A : GaussianLineData Λ k r J α) (z : ℝ)

noncomputable def sumOn (I : Finset (ℕ × α)) (t : ℝ) :=
  ∑ p ∈ I, A.shell z p.2 p.1 t

lemma sumOn_continuous (I : Finset (ℕ × α)) : Continuous (A.sumOn z I) :=
  continuous_finsetSum _ fun p _ => A.shell_continuous z p.2 p.1

noncomputable def flow (I : Finset (ℕ × α)) := timeOrderedExp (A.sumOn z I) 0 1

lemma flow_unit (I : Finset (ℕ × α)) : IsUnit (A.flow z I).det :=
  timeOrderedExp_isUnit_det (A.sumOn_continuous z I) 0 1

lemma flow_all (N : ℕ) : A.flow z (Finset.range (N+1) ×ˢ A.seeds) =
    timeOrderedExp (A.truncated z N) 0 1 := by
  rw [← A.levelTerms_full (0,0) z N]
  rfl

variable {I : Finset (ℕ × α)} {N : ℕ}
    (hI : I ⊆ Finset.range (N+1) ×ˢ A.seeds)

include hI in
lemma sumOn_even (s : ℝ) : IsParityEven (A.sumOn z I s) :=
  isParityEven_sum _ _ fun p hp => (A.levelTerms (0,0) z (Finset.range (N+1))).even p (hI hp) s

include hI in
lemma flow_local {R : Finset Site} (hR : ∀ p ∈ I, qbpBall Λ (A.center p.2) r p.1 ⊆ R) :
    IsFermSupportedOn R (A.flow z I) ∧ IsParityEven (A.flow z I) := by
  have he := A.sumOn_even z hI
  refine ⟨timeOrderedExp_isFermSupportedOn (A.sumOn_continuous z I) ?_ he 0 1,
    timeOrderedExp_isParityEven (A.sumOn_continuous z I) he 0 1⟩
  intro t
  exact Submodule.sum_mem _ fun p hp => isFermSupportedOn_mono (hR p hp)
    ((A.levelTerms (0,0) z (Finset.range (N+1))).supp p (hI hp) t)

include hI in
lemma flow_cost {w : ℝ → ℝ} (hw : ∀ ξ, 0 ≤ w ξ) (hm : A.intervalCost z = w)
    (b : BallCost) {U : ClOp Λ k} (hu : b.Controls U) :
    (b.step w hw).Controls (U * A.flow z I) := by
  refine b.line w hw _ (A.sumOn_continuous z I)
    (fun c => (A.levelTerms c z (Finset.range (N+1))).keep I hI)
    (fun _ => rfl) (fun _ => rfl) ?_ hu
  intro c ξ hξ
  rw [← hm]
  exact (A.levelTerms c z (Finset.range (N+1))).keep_moment hI
    (A.interval_moment _ _ _ hξ)

include hI in
lemma observe_part (b : BallCost) {U : ClOp Λ k} (hu : b.Controls U)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} {c : Site} {X : ClOp Λ k}
    (hx : IsFermSupportedOn (l1Ball Λ n c) X) (ex : IsParityEven X) :
    let d := b.step (A.intervalCost z) (A.intervalCost_nonneg z)
    ‖U * lineConjugate (A.sumOn z I) s 1 X * U⁻¹‖ ≤ d.C * Real.exp (d.rate*n) * ‖X‖ := by
  let M := A.intervalCost z 0
  let W := A.intervalCost z (2*M + b.rate)
  have hM : 0 ≤ M := A.intervalCost_nonneg _ _
  have hW : 0 ≤ W := A.intervalCost_nonneg _ _
  let L := A.levelTerms c z (Finset.range (N+1))
  have h := (L.keep I hI).line_weighted_bound b.hc b.hr (BallCost.observe U)
    (hu c) hM (L.keep_moment hI (A.interval_moment _ _ _ le_rfl))
    (L.keep_moment hI (A.interval_moment _ _ _ (add_nonneg (mul_nonneg zero_le_two hM) b.hr)))
    hs.1 hs.2 le_rfl hx ex
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg X))
  change b.C * Real.exp (b.rate * n) * Real.exp ((2*((n:ℝ)+1)*M+2*W)*(1-s)) ≤
    b.C * Real.exp (2*M+2*W) * Real.exp ((2*M+b.rate)*n)
  rw [mul_assoc,mul_assoc b.C,← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ b.hc
  apply Real.exp_le_exp.mpr
  have ht := mul_le_of_le_one_right (show 0 ≤ 2*((n:ℝ)+1)*M+2*W by positivity)
    (show 1-s ≤ 1 by linarith [hs.1])
  linarith only [ht]

def shortPart (I : Finset (ℕ × α)) (j : ℕ) := I.filter fun p => p.1 ≤ j

lemma short_sub (I : Finset (ℕ × α)) (j : ℕ) : shortPart I j ⊆ I := Finset.filter_subset _ _

lemma card_ge (c : Site) (N : ℕ) (p : ℕ × α) :
    let L := A.levelTerms c z (Finset.range (N+1))
    VerticalSeam.radius r p.1 ≤ (Finset.Icc (L.lo p) (L.hi p)).card := by
  simp only [levelTerms,VerticalSeam.radius,Nat.card_Icc]
  omega

include hI in
lemma tail_term (b : BallCost) {U : ClOp Λ k} (hu : b.Controls U)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (c : Site)
    {lam : ℝ} (hlam : 0 ≤ lam) (j : ℕ) {p : ℕ × α} (hp : p ∈ I \ shortPart I j) :
    let d := b.step (A.intervalCost z) (A.intervalCost_nonneg z)
    let L := A.levelTerms c z (Finset.range (N+1))
    ‖U * lineConjugate (A.sumOn z (shortPart I j)) s 1 (A.shell z p.2 p.1 s) * U⁻¹‖ ≤
      d.C * Real.exp (-lam*j) *
      (Real.exp ((d.rate+lam) * ((Finset.Icc (L.lo p) (L.hi p)).card : ℝ)) * L.w p) := by
  intro d L
  obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hp
  have hj : j < p.1 := lt_of_not_ge fun hh => hn (Finset.mem_filter.mpr ⟨hp,hh⟩)
  have h := A.observe_part z ((short_sub I j).trans hI) b hu hs
    (c := A.center p.2) (n := VerticalSeam.radius r p.1) (L.supp p (hI hp) s)
    (L.even p (hI hp) s)
  have hw := L.bound p (hI hp) s hs
  let R := VerticalSeam.radius r p.1
  let len := (Finset.Icc (L.lo p) (L.hi p)).card
  have h₁ : (R : ℝ) ≤ len := by exact_mod_cast A.card_ge z c N p
  have h₂ : (j : ℝ) ≤ len := by
    have hle := A.card_ge z c N p
    have : j ≤ VerticalSeam.radius r p.1 := by unfold VerticalSeam.radius; rw [Nat.mul_succ]; omega
    exact_mod_cast this.trans hle
  refine h.trans ((mul_le_mul_of_nonneg_left hw (mul_nonneg d.hc (Real.exp_pos _).le)).trans ?_)
  rw [← mul_assoc _ (Real.exp ((d.rate+lam) * _)), mul_assoc d.C (Real.exp _)
    (Real.exp _), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (L.nonneg _ (hI hp))
  apply mul_le_mul_of_nonneg_left _ d.hc
  apply Real.exp_le_exp.mpr
  change d.rate * R ≤ -lam * j + (d.rate+lam) * len
  linarith only [mul_le_mul_of_nonneg_left h₁ d.hr,mul_le_mul_of_nonneg_left h₂ hlam]

noncomputable def thinningCost (w : ℝ → ℝ) (hw : ∀ ξ, 0 ≤ w ξ)
    (b : BallCost) (lam : ℝ) (j D : ℕ) :=
  let d := b.step w hw
  d.C * Real.exp (-lam*j) * (((D:ℝ)+1) * w (d.rate+lam))

lemma thinningCost_nonneg (w : ℝ → ℝ) (hw : ∀ ξ, 0 ≤ w ξ)
    (b : BallCost) (lam : ℝ) (j D : ℕ) : 0 ≤ thinningCost w hw b lam j D :=
  mul_nonneg (mul_nonneg (b.step w hw).hc (Real.exp_pos _).le)
    (mul_nonneg (by positivity) (hw _))

include hI in
lemma restricted_bound (b : BallCost) {U : ClOp Λ k} (hu : b.Controls U)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (c : Site)
    {lam : ℝ} (hlam : 0 ≤ lam) (j D : ℕ) (hd : ∀ p ∈ I, l1Dist c (A.center p.2) ≤ D) :
    ‖restrictedDifference (A.sumOn z (shortPart I j)) (A.sumOn z I) U U⁻¹ 1 s‖ ≤
      thinningCost (A.intervalCost z) (A.intervalCost_nonneg z) b lam j D := by
  let L := A.levelTerms c z (Finset.range (N+1))
  let d := b.step (A.intervalCost z) (A.intervalCost_nonneg z)
  let T := I \ shortPart I j
  let Y := fun p : ℕ × α =>
    U * lineConjugate (A.sumOn z (shortPart I j)) s 1 (A.shell z p.2 p.1 s) * U⁻¹
  have he : restrictedDifference (A.sumOn z (shortPart I j)) (A.sumOn z I) U U⁻¹ 1 s =
      ∑ p ∈ T, Y p := by
    have h : A.sumOn z I s - A.sumOn z (shortPart I j) s = A.sumOn z T s :=
      (Finset.sum_sdiff_eq_sub (short_sub I j)).symm
    rw [restrictedDifference,h]
    simp only [sumOn,Y,lineConjugate,Finset.sum_mul,Finset.mul_sum]
  have hsub : T ⊆ I := Finset.sdiff_subset
  have hm := A.interval_moment c z (Finset.range (N+1)) (add_nonneg d.hr hlam)
  have ht := L.initial_moment hm T (hsub.trans hI) D
    (fun p hp => (Nat.sub_le _ _).trans (hd p (hsub hp)))
  rw [he]
  calc
    _ ≤ ∑ p ∈ T, ‖Y p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ T, d.C * Real.exp (-lam*j) *
        (Real.exp ((d.rate+lam) * ((Finset.Icc (L.lo p) (L.hi p)).card : ℝ)) * L.w p) :=
      Finset.sum_le_sum fun p hp => A.tail_term z hI b hu hs c hlam j hp
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ht (mul_nonneg d.hc (Real.exp_pos _).le)

include hI in
/-- The bound is uniform over all retained subsets of the shells and
does not count the length of the uncut part of the original seam. -/
theorem thin_ratio {w : ℝ → ℝ} (hw : ∀ ξ, 0 ≤ w ξ) (hm : A.intervalCost z = w)
    (b : BallCost) {U : ClOp Λ k} (hu : b.Controls U) (hi : IsUnit U.det)
    (c : Site) {lam : ℝ} (hlam : 0 ≤ lam) (j D : ℕ)
    (hd : ∀ p ∈ I, l1Dist c (A.center p.2) ≤ D) :
    let Q := A.flow z (shortPart I j)
    let F := A.flow z I
    let err := Real.exp (thinningCost w hw b lam j D) - 1
    ‖U * (Q * F⁻¹) * U⁻¹ - 1‖ ≤ err ∧ ‖U * (F * Q⁻¹) * U⁻¹ - 1‖ ≤ err := by
  subst w
  have hc := A.sumOn_continuous z (shortPart I j)
  have hf := A.sumOn_continuous z I
  have hh := timeOrderedExp_ratio_bound (a := 0) (b := 1) hc hf
    (Matrix.mul_nonsing_inv _ hi) (Matrix.nonsing_inv_mul _ hi)
    (thinningCost_nonneg _ hw b lam j D) (by
      rw [Set.uIcc_of_le zero_le_one]
      exact fun _ hs => A.restricted_bound z hI b hu hs c hlam j D hd)
  simpa only [sub_zero,abs_one,mul_one,flow,timeOrderedExp_inv_eq hc,
    timeOrderedExp_inv_eq hf] using hh

lemma short_all {j N : ℕ} (hj : j ≤ N) :
    shortPart (Finset.range (N+1) ×ˢ A.seeds) j = Finset.range (j+1) ×ˢ A.seeds := by
  ext p
  simp only [shortPart,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  constructor
  · rintro ⟨⟨_,hp⟩,hh⟩; exact ⟨by omega,hp⟩
  · rintro ⟨hh,hp⟩; exact ⟨⟨by omega,hp⟩,by omega⟩

theorem compare_cutoffs {w : ℝ → ℝ} (hw : ∀ ξ, 0 ≤ w ξ) (hm : A.intervalCost z = w)
    (b : BallCost) {U : ClOp Λ k} (hu : b.Controls U) (hi : IsUnit U.det)
    (c : Site) {lam : ℝ} (hlam : 0 ≤ lam) {j N : ℕ} (hj : j ≤ N) (D : ℕ)
    (hd : ∀ i ∈ A.seeds, l1Dist c (A.center i) ≤ D) :
    let Q := timeOrderedExp (A.truncated z j) 0 1
    let F := timeOrderedExp (A.truncated z N) 0 1
    let err := Real.exp (thinningCost w hw b lam j D) - 1
    ‖U * (Q * F⁻¹) * U⁻¹ - 1‖ ≤ err ∧ ‖U * (F * Q⁻¹) * U⁻¹ - 1‖ ≤ err := by
  have h := A.thin_ratio z (N := N) (Finset.Subset.refl _) hw hm b hu hi c hlam j D
    (fun p hp => hd p.2 (Finset.mem_product.mp hp).2)
  rw [A.short_all hj,A.flow_all,A.flow_all] at h
  exact h

/-- A finite but arbitrarily large shell family gives the exact cut.
In particular the same local length bound applies to an interior cut. -/
theorem compare_exact {w : ℝ → ℝ} (hw : ∀ ξ, 0 ≤ w ξ) (hm : A.intervalCost z = w)
    (b : BallCost) {U : ClOp Λ k} (hu : b.Controls U) (hi : IsUnit U.det)
    (c : Site) {lam : ℝ} (hlam : 0 ≤ lam) (j D : ℕ)
    (hd : ∀ i ∈ A.seeds, l1Dist c (A.center i) ≤ D) :
    let Q := timeOrderedExp (A.truncated z j) 0 1
    let F := timeOrderedExp (A.generator z) 0 1
    let err := Real.exp (thinningCost w hw b lam j D) - 1
    ‖U * (Q * F⁻¹) * U⁻¹ - 1‖ ≤ err ∧ ‖U * (F * Q⁻¹) * U⁻¹ - 1‖ ≤ err := by
  let N := max j (A.seeds.sup (fun i => Λ.sup (l1Dist (A.center i))))
  have hr : ∀ i ∈ A.seeds, ∀ y ∈ Λ, l1Dist (A.center i) y ≤ N := by
    intro i hi y hy
    exact (Finset.le_sup (f := l1Dist (A.center i)) hy).trans
      ((Finset.le_sup (f := fun i => Λ.sup (l1Dist (A.center i))) hi).trans (le_max_right _ _))
  have he : A.generator z = A.truncated z N := (A.truncated_full z N hr).symm
  rw [he]
  exact A.compare_cutoffs z hw hm b hu hi c hlam (le_max_left _ _) D hd

end GaussianLineData

end PerturbedThermalTriviality
