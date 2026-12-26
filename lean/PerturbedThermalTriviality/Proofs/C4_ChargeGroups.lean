-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_AllocationReduction

/-!
# Group labels for the retained resources

A position within seven steps of a charge uses the entire connected
component as its label. All such choices give the same component.
A position farther away has a singleton label.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered.ChargeGroups

open Classical

variable (W : Finset Site) {x y : Site}

def Closed (A : Finset Site) :=
  ∀ u ∈ A, ∀ v ∈ W, linfDist u v ≤ 24 → v ∈ A

noncomputable def component (x : Site) :=
  W.filter fun v => ∀ A, Closed W A → x ∈ A → v ∈ A

lemma contains (hx : x ∈ W) : x ∈ component W x :=
  Finset.mem_filter.mpr ⟨hx,fun _ _ h => h⟩

lemma closed (x : Site) : Closed W (component W x) := by
  intro u hu v hv h
  exact Finset.mem_filter.mpr ⟨hv,fun A ha hx =>
    ha u ((Finset.mem_filter.mp hu).2 A ha hx) v hv h⟩

lemma connected (hx : x ∈ W) : IsB1Connected 4 (component W x) := by
  refine ⟨⟨x,contains W hx⟩,?_⟩
  intro A B hA hB hab hd
  by_contra! hn
  have ha : Closed W A := by
    intro u hu v hv h
    have he := closed W x u (by rw [hab]; exact Finset.mem_union_left _ hu) v hv h
    rw [hab] at he
    exact (Finset.mem_union.mp he).resolve_right fun hb => (hn u hu v hb).not_ge h
  have hb : Closed W B := by
    intro u hu v hv h
    have he := closed W x u (by rw [hab];exact Finset.mem_union_right _ hu) v hv h
    rw [hab] at he
    exact (Finset.mem_union.mp he).resolve_left fun hc =>
      (hn v hc u hu).not_ge (by rw [linfDist_symm_b1];exact h)
  have hm := contains W hx
  rw [hab] at hm
  rcases Finset.mem_union.mp hm with h|h
  · obtain ⟨y,hy⟩ := hB
    have hc : y ∈ component W x := by rw [hab];exact Finset.mem_union_right _ hy
    exact Finset.disjoint_right.mp hd hy ((Finset.mem_filter.mp hc).2 _ ha h)
  · obtain ⟨y,hy⟩ := hA
    have hc : y ∈ component W x := by rw [hab];exact Finset.mem_union_left _ hy
    exact Finset.disjoint_left.mp hd hy ((Finset.mem_filter.mp hc).2 _ hb h)

lemma adjacent_eq (hx : x ∈ W) (hy : y ∈ W) (h : linfDist x y ≤ 24) :
    component W x = component W y := by
  have h' : linfDist y x ≤ 24 := by rw [linfDist_symm_b1];exact h
  ext v
  simp only [component,Finset.mem_filter]
  exact ⟨fun ⟨hv,hc⟩ => ⟨hv,fun A ha hm => hc A ha (ha y hm x hx h')⟩,
    fun ⟨hv,hc⟩ => ⟨hv,fun A ha hm => hc A ha (ha x hm y hy h)⟩⟩

noncomputable def key (x : Site) :=
  if h : Near W 7 x then component W h.choose else {x}

lemma near_eq (hy : y ∈ W) (h : linfDist x y ≤ 7) : key W x = component W y := by
  have hn : Near W 7 x := ⟨y,hy,h⟩
  rw [key,dite_eq_left hn]
  refine adjacent_eq W hn.choose_spec.1 hy ((linfDist_triangle_b1 _ x _).trans ?_)
  rw [linfDist_symm_b1 _ x]
  have := hn.choose_spec.2
  omega

lemma key_close (x : Site) : ∃ y ∈ key W x, linfDist x y ≤ 7 := by
  unfold key
  split
  · rename_i hn
    exact ⟨_,contains W hn.choose_spec.1,hn.choose_spec.2⟩
  · exact ⟨x,Finset.mem_singleton_self _,by rw [linfDist_self_b1];decide⟩

lemma small {n w : ℕ} {s : ℕ} (hw : W ⊆ sites n w)
    (hs : ¬DefectTree.largeCluster (sites n w) 4 s W) (x : Site) :
    (key W x).card ≤ s+1 ∧ linfDiam (key W x) ≤ 24*s := by
  unfold key
  split
  · rename_i h
    have hc := connected W h.choose_spec.1
    have ht : component W h.choose ⊆ W := Finset.filter_subset _ _
    have hh : (component W h.choose).card < s :=
      lt_of_not_ge (fun hn => hs ⟨_,ht.trans hw,ht,hn,hc⟩)
    exact ⟨by omega,(linfDiam_connected_le hc).trans (by omega)⟩
  · rw [Finset.card_singleton]
    refine ⟨by omega,linfDiam_le_iff.mpr ?_⟩
    simp [linfDist_self_b1]

def around (n w : ℕ) (Z : Finset Site) :=
  Z.biUnion fun z => linfBall (sites n w) 8 z

lemma around_card {n w : ℕ} (Z : Finset Site) : (around n w Z).card ≤ 289*Z.card := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum
    (fun z _ => card_linfBall_le (sites n w) 8 z)).trans ?_)
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm]
  exact le_rfl

lemma around_diam {n w : ℕ} {Z : Finset Site} {s : ℕ} (hz : linfDiam Z ≤ 24*s)
    (hx : x ∈ around n w Z) (hy : y ∈ around n w Z) : linfDist x y ≤ 24*s+16 := by
  obtain ⟨u,hu,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨v,hv,hy⟩ := Finset.mem_biUnion.mp hy
  have hu' := (Finset.mem_filter.mp hx).2
  have hv' := (Finset.mem_filter.mp hy).2
  have := (linfDist_le_linfDiam hu hv).trans hz
  rw [linfDist_symm_b1] at hu'
  have := linfDist_triangle_b1 x u v
  have := linfDist_triangle_b1 x v y
  omega

lemma within {n w : ℕ} {z : Site} (hx : x ∈ sites n w) (h : linfDist x z ≤ 1) :
    x ∈ around n w (key W z) := by
  obtain ⟨u,hu,hd⟩ := key_close W z
  refine Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_filter.mpr ⟨hx,?_⟩⟩
  rw [linfDist_symm_b1]
  exact (linfDist_triangle_b1 _ z _).trans (by omega)

end Staggered.ChargeGroups

end PerturbedThermalTriviality
