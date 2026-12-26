-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_CompensationError

/-!
# Thinning a seam with its gap corrections

Shortening the permissible shells does not move a mark or change
the normalization of a trial. The two localized propagators in every
gap ratio are shortened by the same filter on their shell labels.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace VerticalSeam

open Classical GapTrial GaussianLineData

variable {Λ : Finset Site} {k r : ℕ} {J ℓ : ℝ} {α β : Type*}
  (S : VerticalSeam Λ k r J α β) {j : ℕ} (hj : j ≤ S.N)

def slim (hj : j ≤ S.N) : VerticalSeam Λ k r J α β where
  G := S.G
  z := S.z
  mark := S.mark
  width := S.width
  b := S.b
  N := j
  m := S.m
  positive := S.positive
  along := S.along
  fits := by
    have := Nat.mul_le_mul_right (r+1) hj
    have := S.fits
    omega
  apart := S.apart

lemma slim_clearance (hc : S.clearanceCost ℓ ≤ 3*S.m) :
    (S.slim hj).clearanceCost ℓ ≤ 3*(S.slim hj).m := by
  have h : ((S.slim hj).reach : ℝ) ≤ S.reach := by
    have h' : (S.slim hj).reach ≤ S.reach := by
      change S.width + S.b + 2 * radius r j ≤ S.width + S.b + 2 * radius r S.N
      unfold radius
      have := Nat.mul_le_mul_right (r+1) hj
      omega
    exact_mod_cast h'
  have hm := S.moment_nonneg 0
  have h1 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*S.moment 0 + 3)
  have h2 := mul_le_mul_of_nonneg_right h hm
  apply le_trans _ hc
  unfold clearanceCost
  dsimp only
  change ℓ + Real.log 1024 + 2*(S.responseCost+1) +
    (2*S.moment 0+3)*(S.slim hj).reach + 2*(((S.slim hj).reach:ℝ)+1)*S.moment 0 +
    2*S.moment (2*S.moment 0+(2*S.moment 0+3)) + 2*S.moment 0 +
    2*S.moment (2*S.moment 0) + S.deletedMass 0 + S.moment (2*S.moment 0+3) ≤ _
  linarith only [h1,h2]

lemma short_labels : (S.slim hj).labels = shortPart S.labels j :=
  (S.G.short_all hj).symm

lemma short_zone : (S.slim hj).zone ⊆ S.zone := by
  intro y hy
  obtain ⟨p,hp,hy⟩ := Finset.mem_biUnion.mp hy
  rw [S.short_labels hj] at hp
  exact Finset.mem_biUnion.mpr ⟨p, short_sub _ _ hp, hy⟩

lemma short_box (i : β) : (S.slim hj).box i ⊆ S.box i :=
  Finset.inter_subset_inter (S.short_zone hj) (Finset.Subset.refl _)

lemma short_live (s : Finset β) : (S.slim hj).live s = shortPart (S.live s) j := by
  unfold live
  rw [S.short_labels hj]
  ext p
  have hh : (S.slim hj).hit = S.hit := rfl
  simp only [shortPart, Finset.mem_filter, hh]
  tauto

lemma shorter {s : Finset β} {p : ℕ × α} (hp : p ∈ (S.slim hj).live s) :
    p ∈ S.live s ∧ radius r p.1 ≤ radius r j := by
  rw [S.short_live hj] at hp
  obtain ⟨hp,hj⟩ := Finset.mem_filter.mp hp
  exact ⟨hp,Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _⟩

noncomputable def vicinity (i : β) (s : Finset β) :=
  (S.live s).filter fun p => (S.levels (S.mark i)).hi p ≤ S.m

lemma vicinity_sub (i : β) (s : Finset β) : S.vicinity i s ⊆ S.labels :=
  (Finset.filter_subset _ _).trans (S.live_sub s)

lemma vicinity_distance (i : β) (s : Finset β) (p : ℕ × α) (hp : p ∈ S.vicinity i s) :
    l1Dist (S.mark i) (S.G.center p.2) ≤ S.m :=
  (Nat.le_add_right _ (radius r p.1)).trans (Finset.mem_filter.mp hp).2

lemma short_vicinity (i : β) (s : Finset β) :
    (S.slim hj).vicinity i s = shortPart (S.vicinity i s) j := by
  unfold vicinity
  rw [S.short_live hj]
  have he : ((S.slim hj).levels ((S.slim hj).mark i)).hi = (S.levels (S.mark i)).hi := rfl
  have hm : (S.slim hj).m = S.m := rfl
  ext p
  simp only [shortPart,Finset.mem_filter,he,hm]
  tauto

variable [DecidableEq β]

omit [DecidableEq β] in
lemma vicinity_split (i : β) :
    S.vicinity i ∅ = S.vicinity i {i} ∪ S.removed i ∧
    Disjoint (S.vicinity i {i}) (S.removed i) := by
  have hl (p : ℕ × α) (hp : p ∈ S.removed i) :
      (S.levels (S.mark i)).hi p ≤ S.m := (S.levels_high hp).trans S.fits
  constructor
  · ext p
    simp only [vicinity,live,removed,Finset.mem_filter,Finset.notMem_empty,
      false_implies,implies_true,and_true,Finset.mem_union,Finset.mem_singleton,
      forall_eq]
    by_cases hh : S.hit i p
    · have h := fun hp => hl p (Finset.mem_filter.mpr ⟨hp,hh⟩)
      tauto
    · tauto
  · refine Finset.disjoint_left.mpr fun p hp hy => ?_
    obtain ⟨hp,_⟩ := Finset.mem_filter.mp hp
    exact (Finset.mem_filter.mp hp).2 i (Finset.mem_singleton_self _)
      (Finset.mem_filter.mp hy).2

lemma ratio_eq (i : β) : S.ratio i =
    S.G.flow S.z (S.vicinity i {i}) * (S.G.flow S.z (S.vicinity i ∅))⁻¹ := by
  have he : S.G.sumOn S.z (S.vicinity i ∅) =
      (S.after ∅ i).inside S.m + S.deletion i := by
    obtain ⟨hh,hd⟩ := S.vicinity_split i
    funext t
    rw [sumOn,hh,Finset.sum_union hd]
    rfl
  rw [flow,flow,he]
  exact (deletion_eq ((S.after ∅ i).inside_continuous _) (S.deletion_cont i)).symm

omit [DecidableEq β] in
lemma vicinity_ratio (i : β) (s : Finset β) {lam : ℝ} (hlam : 0 ≤ lam) :
    let X := S.G.flow S.z (S.vicinity i s)
    let Y := S.G.flow S.z ((S.slim hj).vicinity i s)
    ‖X * Y⁻¹ - 1‖ ≤ Real.exp (thinningCost S.moment S.moment_nonneg BallCost.start
      lam j S.m) - 1 := by
  rw [S.short_vicinity hj]
  have h := (S.G.thin_ratio S.z (S.vicinity_sub i s) S.moment_nonneg rfl BallCost.start
    BallCost.identity (by simp) (S.mark i) hlam j S.m (S.vicinity_distance i s)).2
  simpa only [Matrix.one_mul,inv_one,Matrix.mul_one] using h

theorem gap_change (i : β) (hℓ : 0 ≤ ℓ) (hc : S.clearanceCost ℓ ≤ 3*S.m)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖(S.slim hj).ratio i - S.ratio i‖ ≤ 2*S.D *
      (Real.exp (thinningCost S.moment S.moment_nonneg BallCost.start lam j S.m) - 1) := by
  have h₁ : ‖S.ratio i‖ ≤ S.D := (S.ratios hℓ hc).bound i
  have h₂ : ‖(S.slim hj).ratio i‖ ≤ S.D :=
    ((S.slim hj).ratios hℓ (S.slim_clearance hj hc)).bound i
  rw [S.ratio_eq i] at h₁ ⊢
  rw [(S.slim hj).ratio_eq i] at h₂ ⊢
  exact ratio_difference (S.G.flow_unit _ _) (S.G.flow_unit _ _) h₁ h₂
    (S.vicinity_ratio hj i {i} hlam) (S.vicinity_ratio hj i ∅ hlam)

noncomputable def segmentLabels (s t v : Finset β) :=
  (S.live s).filter fun p => S.profile t (S.G.center p.2).2 = v

noncomputable def segmentFailures (f t v : Finset β) :=
  f.filter fun i => S.profile t (S.mark i).2 = v

noncomputable def segment (s f t v : Finset β) :=
  factors S.D S.ratio (S.segmentFailures f t v) * S.G.flow S.z (S.segmentLabels s t v)

noncomputable def segmentWeight (s f t v : Finset β) :=
  (S.segment s f t v)ᴴ * S.segment s f t v

lemma segment_sub (s t v : Finset β) : S.segmentLabels s t v ⊆ S.labels :=
  (Finset.filter_subset _ _).trans (S.live_sub _)

lemma short_segment (s t v : Finset β) :
    (S.slim hj).segmentLabels s t v = shortPart (S.segmentLabels s t v) j := by
  unfold segmentLabels
  rw [S.short_live hj]
  have he : (S.slim hj).profile = S.profile := rfl
  have hg : (S.slim hj).G = S.G := rfl
  ext p
  simp only [shortPart,Finset.mem_filter,he,hg]
  tauto

lemma segment_unit (h : LocalRatios S.D S.box S.ratio) (s f t v : Finset β) :
    IsUnit (S.segment s f t v).det := by
  rw [segment,Matrix.det_mul]
  exact (factors_invertible h.one _ h.bound _).mul (S.G.flow_unit _ _)

noncomputable def correctionCost : BallCost :=
  ⟨Real.exp 1,2,(Real.exp_pos _).le,zero_le_two⟩

noncomputable def segmentError (w : ℝ → ℝ) (hw : ∀ ξ, 0 ≤ w ξ) (lam : ℝ)
    (j m D count : ℕ) :=
  count * (2 * (Real.exp (thinningCost w hw BallCost.start lam j m) - 1)) +
    thinningCost w hw correctionCost lam j D

theorem segment_ratio {s f t v : Finset β} (hℓ : 0 ≤ ℓ) (hc : S.clearanceCost ℓ ≤ 3*S.m)
    (c : Site) (D : ℕ) (hd : ∀ p ∈ S.segmentLabels s t v, l1Dist c (S.G.center p.2) ≤ D)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖(S.slim hj).segment s f t v * (S.segment s f t v)⁻¹ - 1‖ ≤
      Real.exp (segmentError S.moment S.moment_nonneg lam j S.m D
        (S.segmentFailures f t v).card) - 1 := by
  let T := S.segmentFailures f t v
  have ho := S.ratios hℓ hc
  have hn := (S.slim hj).ratios hℓ (S.slim_clearance hj hc)
  have hi := factors_invertible ho.one S.ratio ho.bound T
  have ha := compensation_product ho hn (S.short_box hj) T
    (fun i _ => S.gap_change hj i hℓ hc hlam)
  have hb := (S.G.thin_ratio S.z (S.segment_sub s t v) S.moment_nonneg rfl
    correctionCost (ho.ball_bound T) hi c hlam j D hd).1
  rw [← S.short_segment hj] at hb
  exact frame_ratio hi ha hb

theorem segment_order {s f t v : Finset β} (hℓ : 0 ≤ ℓ) (hc : S.clearanceCost ℓ ≤ 3*S.m)
    (c : Site) (D : ℕ) (hd : ∀ p ∈ S.segmentLabels s t v, l1Dist c (S.G.center p.2) ≤ D)
    {lam z : ℝ} (hlam : 0 ≤ lam) (hz : z ≤ 1/4)
    (he : Real.exp (segmentError S.moment S.moment_nonneg lam j S.m D
      (S.segmentFailures f t v).card) - 1 ≤ z/4) :
    let X := S.segmentWeight s f t v
    let Y := (S.slim hj).segmentWeight s f t v
    loewnerLe (((1-z:ℝ):ℂ) • X) Y ∧ loewnerLe Y (((1+z:ℝ):ℂ) • X) :=
  ratio_order (S.segment_unit (S.ratios hℓ hc) s f t v) hz
    ((S.segment_ratio hj hℓ hc c D hd hlam).trans he)

end VerticalSeam

end PerturbedThermalTriviality
