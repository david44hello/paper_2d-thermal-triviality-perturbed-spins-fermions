-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_ThinSeam

/-!
# The physical segment weights

Group the surviving intervals and all failed compensations by the
chosen successful gaps. Both products use the same segment order.
The scalar mass of the vertical word stays outside the products.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace VerticalSeam

open Classical GapTrial LegProduct

variable {Λ : Finset Site} {k r : ℕ} {J : ℝ} {α β : Type*} [DecidableEq β]
  (S : VerticalSeam Λ k r J α β) {s f t : Finset β}

lemma segment_ball (ht : t ⊆ s) {v : Finset β} (p : ℕ × α)
    (hp : p ∈ S.segmentLabels s t v) :
    qbpBall Λ (S.G.center p.2) r p.1 ⊆ S.piece t v := by
  obtain ⟨hl,rfl⟩ := Finset.mem_filter.mp hp
  exact S.live_interval ht hl

lemma segment_generator (ht : t ⊆ s) (v : Finset β) (u : ℝ) :
    IsFermSupportedOn (S.piece t v) (S.G.sumOn S.z (S.segmentLabels s t v) u) ∧
    IsParityEven (S.G.sumOn S.z (S.segmentLabels s t v) u) := by
  refine ⟨Submodule.sum_mem _ fun p hp => ?_,S.G.sumOn_even S.z (S.segment_sub _ _ _) _⟩
  exact isFermSupportedOn_mono (S.segment_ball ht p hp)
    ((S.levels (0,0)).supp p (S.segment_sub s t v hp) u)

lemma segment_flow_local (ht : t ⊆ s) :
    Local (S.piece t) (fun v => S.G.flow S.z (S.segmentLabels s t v)) :=
  fun v => S.G.flow_local S.z (S.segment_sub s t v) (S.segment_ball ht)

lemma segment_factors_local (h : LocalRatios S.D S.box S.ratio) (hf : Disjoint t f) :
    Local (S.piece t) (fun v => factors S.D S.ratio (S.segmentFailures f t v)) := by
  intro v
  have hs (i) (hi : i ∈ (S.segmentFailures f t v).toList) :
      IsFermSupportedOn (S.piece t v) (compensation S.D (S.ratio i)) ∧
      IsParityEven (compensation S.D (S.ratio i)) := by
    obtain ⟨hi,hv⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hi)
    have hn : i ∉ t := fun ht => Finset.disjoint_left.mp hf ht hi
    obtain ⟨hs,he⟩ := S.ratio_piece hn
    rw [hv] at hs
    exact ⟨compensation_supported h.one (h.bound i) hs he,compensation_even h.one (h.bound i) he⟩
  change IsFermSupportedOn (S.piece t v) (factors S.D S.ratio (S.segmentFailures f t v)) ∧
    IsParityEven (factors S.D S.ratio (S.segmentFailures f t v))
  unfold factors
  generalize (S.segmentFailures f t v).toList = l at *
  induction l with
  | nil => exact ⟨isFermSupportedOn_one _, isParityEven_one⟩
  | cons i l ih =>
    obtain ⟨hi,he⟩ := hs i List.mem_cons_self
    obtain ⟨hl,hel⟩ := ih (fun j hj => hs j (List.mem_cons_of_mem _ hj))
    exact ⟨isFermSupportedOn_mul_cg hi hl,isParityEven_mul he hel⟩

lemma segment_local (h : LocalRatios S.D S.box S.ratio) (ht : t ⊆ s) (hf : Disjoint t f) :
    Local (S.piece t) (S.segment s f t) := by
  intro v
  obtain ⟨ha,ea⟩ := S.segment_factors_local h hf v
  obtain ⟨hb,eb⟩ := S.segment_flow_local ht v
  exact ⟨isFermSupportedOn_mul_cg ha hb,isParityEven_mul ea eb⟩

lemma segmentWeight_local (h : LocalRatios S.D S.box S.ratio) (ht : t ⊆ s) (hf : Disjoint t f) :
    Local (S.piece t) (S.segmentWeight s f t) := by
  intro v
  obtain ⟨ha,ea⟩ := S.segment_local h ht hf v
  exact ⟨isFermSupportedOn_mul_cg (isFermSupportedOn_conjTranspose ha) ha,
    isParityEven_mul (isParityEven_conjTranspose ea) ea⟩

variable (I : Finset (Finset β))

lemma prod_segments_flow (ht : t ⊆ s)
    (hI : ∀ p ∈ S.live s, S.profile t (S.G.center p.2).2 ∈ I) :
    S.propagator s =
      prod (fun v => S.G.flow S.z (S.segmentLabels s t v)) I.toList := by
  let F := fun v => S.G.sumOn S.z (S.segmentLabels s t v)
  have hsum : S.generator s = fun u => (I.toList.map (fun v => F v u)).sum := by
    funext u
    have hh : (I.toList.map (fun v => F v u)).sum = ∑ v ∈ I, F v u := by
      rw [← Multiset.sum_coe,← Multiset.map_coe,Finset.coe_toList]; rfl
    rw [hh]
    exact (Finset.sum_fiberwise_of_maps_to (s := S.live s) (t := I)
      (g := fun p => S.profile t (S.G.center p.2).2) hI (fun p => S.G.shell S.z p.2 p.1 u)).symm
  rw [propagator,hsum]
  refine timeOrderedExp_list_sum_of_commute _ (Finset.nodup_toList _) F
    (fun _ _ => S.G.sumOn_continuous _ _) ?_ 0 1
  intro v _ w _ hne u u'
  obtain ⟨hs,he⟩ := S.segment_generator ht v u
  obtain ⟨hs',he'⟩ := S.segment_generator ht w u'
  exact lemma_C_2_part1_disjoint_even_comm _ _ _ _ (S.piece_disjoint t hne) hs he hs' he'

lemma prod_segments_factors (h : LocalRatios S.D S.box S.ratio)
    (hI : ∀ i ∈ f, S.profile t (S.mark i).2 ∈ I) :
    factors S.D S.ratio f = prod (fun v => factors S.D S.ratio (S.segmentFailures f t v)) I.toList := by
  have hf : I.biUnion (S.segmentFailures f t) = f := by
    ext i
    constructor
    · intro hi
      obtain ⟨v,_,hi⟩ := Finset.mem_biUnion.mp hi
      exact (Finset.mem_filter.mp hi).1
    · intro hi
      exact Finset.mem_biUnion.mpr ⟨_,hI i hi,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  conv_lhs => rw [← hf]
  refine finset_foldr_biUnion_b1 (fun i => compensation S.D (S.ratio i)) I
    (S.segmentFailures f t) ?_ (fun i _ j _ => h.commute i j)
  intro v _ w _ hne
  exact Finset.disjoint_left.mpr fun i hv hw =>
    hne ((Finset.mem_filter.mp hv).2.symm.trans (Finset.mem_filter.mp hw).2)

theorem branch_product (h : LocalRatios S.D S.box S.ratio) (ht : t ⊆ s) (hf : Disjoint t f)
    (hp : ∀ p ∈ S.live s, S.profile t (S.G.center p.2).2 ∈ I)
    (hi : ∀ i ∈ f, S.profile t (S.mark i).2 ∈ I) :
    S.branch s f = prod (S.segment s f t) I.toList := by
  rw [branch,frame,S.prod_segments_factors I h hi,S.prod_segments_flow I ht hp,
    prod_mul _ (fun _ _ => S.piece_disjoint t) (S.segment_factors_local h hf)
      (S.segment_flow_local ht) _ (Finset.nodup_toList _)]
  rfl

theorem weight_product (h : LocalRatios S.D S.box S.ratio) (ht : t ⊆ s) (hf : Disjoint t f)
    (hp : ∀ p ∈ S.live s, S.profile t (S.G.center p.2).2 ∈ I)
    (hi : ∀ i ∈ f, S.profile t (S.mark i).2 ∈ I) (ℓ : ℝ) :
    S.weight ℓ s f = (mass S.D (S.trialError ℓ) s f : ℂ) • prod (S.segmentWeight s f t) I.toList := by
  change (mass S.D (S.trialError ℓ) s f : ℂ) • ((S.branch s f)ᴴ * S.branch s f) = _
  rw [S.branch_product I h ht hf hp hi, prod_gram _ (fun _ _ => S.piece_disjoint t)
    (S.segment_local h ht hf) _ (Finset.nodup_toList _)]
  rfl

end VerticalSeam

end PerturbedThermalTriviality
