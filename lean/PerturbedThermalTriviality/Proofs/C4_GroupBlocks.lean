-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_GridMetric
public import PerturbedThermalTriviality.Proofs.C4_ArmCharges
public import PerturbedThermalTriviality.Proofs.C4_ChargeGroups

/-!
# The noncore blocks of the partition

A marked or failed tile belongs to one block in full. Every other
tile contributes its notches to the blocks given by the pair labels.
A pair incident to an exceptional tile agrees with its block on both
sides, even at the free boundary.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered

open ChargeGroups Classical

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale} (C U : Finset Site)

def intact (t : Cell n w) := t ∈ unmarked n w C ∧ t.coord ∉ U

lemma damaged {t : Cell n w} (ht : ¬intact C U t) : Near (C ∪ U) 6 t.coord := by
  by_cases hu : t.coord ∈ U
  · exact ⟨_,Finset.mem_union_right _ hu,by rw [linfDist_self_b1];decide⟩
  by_cases hn : Near C 6 t.coord
  · exact hn.mono Finset.subset_union_left
  exact False.elim (ht ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,hu⟩)

noncomputable def labels (n w : ℕ) := (sites n w).image (key (C ∪ U))

lemma label_mem {z : Site} (hz : z ∈ sites n w) : key (C ∪ U) z ∈ labels C U n w :=
  Finset.mem_image_of_mem _ hz

namespace Schedule

variable (S : Schedule P J ℓ L H n w m) (h : Edge n w → Fin m)
    (K : LocalEvenFermHam (openSquare L) k P.r J) (b : Large P H ℓ)

def draws (Z : Finset Site) (t : Cell n w) (x : Site) :=
  (¬intact C U t ∧ key (C ∪ U) t.coord = Z) ∨
    (intact C U t ∧ ∃ i, x ∈ S.patchSites h b t i ∧ key (C ∪ U) (armCharge t i) = Z)

noncomputable def blockOf (Z : Finset Site) :=
  (openSquare L).filter fun x => ∃ t, x ∈ S.tile h t ∧ S.draws C U h b Z t x

lemma block_sub (Z : Finset Site) : S.blockOf C U h b Z ⊆ openSquare L := Finset.filter_subset _ _

lemma block_at {Z : Finset Site} {x : Site} {t : Cell n w} (hx : x ∈ S.tile h t) :
    x ∈ S.blockOf C U h b Z ↔ S.draws C U h b Z t x := by
  refine ⟨fun hy => ?_,fun hh => Finset.mem_filter.mpr ⟨S.tile_sub h t hx,t,hx,hh⟩⟩
  obtain ⟨u,hu,hh⟩ := (Finset.mem_filter.mp hy).2
  have he : u = t := by
    by_contra hn
    exact Finset.disjoint_left.mp (S.tile_disjoint h _ _ hn) hu hx
  rwa [he] at hh

lemma block_disjoint {Z Z' : Finset Site} (hne : Z ≠ Z') :
    Disjoint (S.blockOf C U h b Z) (S.blockOf C U h b Z') := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨t,ht,hh⟩ := (Finset.mem_filter.mp hx).2
  have hh' := (S.block_at C U h b ht).mp hy
  rcases hh with ⟨hn,rfl⟩|⟨ha,i,hi,rfl⟩ <;>
    rcases hh' with ⟨hn',rfl⟩|⟨ha',j,hj,rfl⟩
  · exact hne rfl
  · contradiction
  · contradiction
  · by_cases he : i = j
    · subst j; exact hne rfl
    exact Finset.disjoint_left.mp ((S.layout h t b).patches (S.corner h t) i j he) hi hj

lemma block_core {t : Cell n w} (ht : intact C U t) (Z : Finset Site) :
    Disjoint (S.blockOf C U h b Z) (S.coreSites h b t) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  have hsub := (Finset.mem_sdiff.mp (S.core_ports h b t hy)).1
  obtain ⟨_,i,hi,_⟩ := ((S.block_at C U h b hsub).mp hx).resolve_left (fun hh => hh.1 ht)
  exact Finset.disjoint_left.mp ((S.layout h t b).patch_core (S.corner h t) i) hi hy

lemma whole_block {t : Cell n w} (ht : ¬intact C U t) :
    S.tile h t ⊆ S.blockOf C U h b (key (C ∪ U) t.coord) :=
  fun _ hx => (S.block_at C U h b hx).mpr (Or.inl ⟨ht,rfl⟩)

lemma patch_block (t : Cell n w) (i : Fin t.arms.card) :
    S.patchSites h b t i ⊆ S.blockOf C U h b (key (C ∪ U) (armCharge t i)) := by
  intro x hx
  apply (S.block_at C U h b (S.patch_inside h b t i hx)).mpr
  by_cases ht : intact C U t
  · exact Or.inr ⟨ht,i,hx,rfl⟩
  obtain ⟨y,hy,hh⟩ := damaged C U ht
  refine Or.inl ⟨ht,(near_eq _ hy (hh.trans (by decide))).trans (near_eq _ hy ?_).symm⟩
  apply (linfDist_triangle_b1 _ t.coord _).trans
  rw [linfDist_symm_b1 _ t.coord]
  exact Nat.add_le_add (arm_near t i) hh

lemma vertical_block (u : PairIndex n w) :
    S.slimRegion h K b u ⊆ S.blockOf C U h b (key (C ∪ U) (charge u)) := by
  intro x hx
  obtain ⟨t,i,hi,he⟩ := S.vertical_position h K b hx
  rw [← he]
  exact S.patch_block C U h b t i hi

lemma horizontal_block {e : Edge n w} (he : e ∈ windows n w) :
    S.shortBelt h e ⊆ S.blockOf C U h b (key (C ∪ U) (rowCharge e)) := by
  intro x hx
  obtain ⟨t,i,hi,hh⟩ := S.horizontal_position h b he hx
  rw [← hh]
  exact S.patch_block C U h b t i hi

lemma exceptional_block {y : Site} (hy : y ∈ C) :
    S.neighborhood h y 4 ⊆ S.blockOf C U h b (key (C ∪ U) y) := by
  intro x hx
  obtain ⟨t,ht,hd⟩ := (S.mem_neighborhood h).mp hx
  have hn : ¬intact C U t := fun hh =>
    (Finset.mem_filter.mp hh.1).2 ⟨y,hy,by omega⟩
  have hm : y ∈ C ∪ U := Finset.mem_union_left _ hy
  rw [near_eq _ hm (by rw [linfDist_self_b1];decide),← near_eq _ hm (hd.trans (by decide))]
  exact S.whole_block C U h b hn ht

lemma block_touch {t : Cell n w} {Z : Finset Site} {x : Site}
    (hx : x ∈ S.tile h t) (hz : x ∈ S.blockOf C U h b Z) :
    ∃ z ∈ linfBall (sites n w) 1 t.coord, key (C ∪ U) z = Z := by
  rcases (S.block_at C U h b hx).mp hz with ⟨_,he⟩|⟨_,i,_,he⟩
  · exact ⟨_,Finset.mem_filter.mpr ⟨t.coord_mem,by rw [linfDist_self_b1];decide⟩,he⟩
  exact ⟨_,Finset.mem_filter.mpr ⟨arm_mem t i,arm_near t i⟩,he⟩

lemma block_around {t : Cell n w} {Z : Finset Site} {x : Site}
    (hx : x ∈ S.tile h t) (hz : x ∈ S.blockOf C U h b Z) :
    t.coord ∈ around n w Z := by
  obtain ⟨z,hm,rfl⟩ := S.block_touch C U h b hx hz
  exact within _ t.coord_mem (Finset.mem_filter.mp hm).2

lemma split_tile {t : Cell n w} {x : Site} (hx : x ∈ S.tile h t) :
    x ∈ S.coreSites h b t ∨ ∃ i, x ∈ S.patchSites h b t i := by
  by_cases hh : ∃ i, x ∈ S.patchSites h b t i
  · exact Or.inr hh
  exact Or.inl ((S.layout h t b).in_core (S.corner h t) hx (fun i hi => hh ⟨i,hi⟩))

lemma whole_size (t : Cell n w) :
    l1Diam (S.tile h t) ≤ rangeLimit H ℓ := by
  apply l1Diam_le_iff.mpr
  intro x hx y hy
  refine (S.physical_dist h hx hy (d := 0) (by rw [linfDist_self_b1])).trans
    (Nat.mul_le_mul_left H ?_)
  unfold degreeLimit
  omega

lemma block_size {Z : Finset Site} (hz : linfDiam Z ≤ 24 * ⌈ℓ / Real.log 2⌉₊) :
    l1Diam (S.blockOf C U h b Z) ≤ rangeLimit H ℓ := by
  apply l1Diam_le_iff.mpr
  intro x hx y hy
  obtain ⟨t,ht,_⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨v,hv,_⟩ := (Finset.mem_filter.mp hy).2
  have hd := around_diam hz (S.block_around C U h b ht hx) (S.block_around C U h b hv hy)
  refine (S.physical_dist h ht hv hd).trans (Nat.mul_le_mul_left H ?_)
  unfold degreeLimit
  omega

end Schedule
end Staggered

end PerturbedThermalTriviality
