-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_GridBlocks

/-!
# Assigning grid resources to every surviving outcome

List the clean tiles by their occurrence in the instrument outcome.
Use the same enumeration for the reserved core blocks. The other
blocks contain the exceptional operations and all the incident pairs.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered

open Classical RetainedLeaf ChargeGroups

variable {L H n w m k j : ℕ} {J ℓ p q δ ε : ℝ} {P : Scale} {C U : Finset Site}

namespace Listing

noncomputable def order (_L' : Listing n w j C U) :=
  Fintype.equivFin (GridIndex n w j C U)

noncomputable def coreId (L' : Listing n w j C U) :
    Fin j ↪ Fin (Fintype.card (GridIndex n w j C U)) where
  toFun i := L'.order (.inl i)
  inj' := fun _ _ he => Sum.inl.inj (L'.order.injective he)

noncomputable def groupId (L' : Listing n w j C U) (z : ↥(labels C U n w)) :=
  L'.order (.inr z)

lemma free (L' : Listing n w j C U) (z : ↥(labels C U n w)) :
    freeIndex L'.coreId (L'.groupId z) := by
  rintro ⟨i,he⟩
  have hh : (Sum.inl i : GridIndex n w j C U) = .inr z := L'.order.injective he
  contradiction

end Listing
namespace Schedule

variable (S : Schedule P J ℓ L H n w m) (h : Edge n w → Fin m)
  (K : LocalEvenFermHam (openSquare L) k P.r J) (b : Large P H ℓ)
  (test : S.Tested K b q δ p)
  (L' : Listing n w j C U) (hl : Limited n w C U ℓ)

noncomputable def regions (hl : Limited n w C U ℓ) :
    Regions (openSquare L) (Fintype.card (GridIndex n w j C U)) j (degreeLimit ℓ) (rangeLimit H ℓ) where
  res := fun i => S.resource h b L' (L'.order.symm i)
  tile := fun i => S.tile h (L'.cell i)
  sub := fun _ => S.resource_sub h b L' _
  sub' := fun _ => S.tile_sub h _
  disjoint := fun _ _ hne => S.resource_disjoint h b L' _ _ (L'.order.symm.injective.ne hne)
  disjoint' := fun _ _ hne => S.tile_disjoint h _ _ (L'.cell.injective.ne hne)
  cover := by
    refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr (fun _ _ => S.resource_sub h b L' _)) ?_
    intro x hx
    rw [← S.resource_cover h b L'] at hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨L'.order i,Finset.mem_univ _,by rw [Equiv.symm_apply_apply];exact hi⟩
  size := fun _ => S.resource_size h b L' hl _
  size' := fun _ => S.whole_size h _
  degree := fun _ => S.count_tiles h b L' hl _
  degree' := by
    intro i
    refine le_trans (Finset.card_le_card_of_injOn L'.order.symm ?_ L'.order.symm.injective.injOn)
      (S.count_resources h b L' i)
    exact fun _ hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩

lemma indexed_core (i : Fin j) :
    (S.regions h b L' hl).res (L'.coreId i) = S.coreSites h b (L'.cell i) := by
  change S.resource h b L' (L'.order.symm (L'.order (.inl i))) = _
  rw [Equiv.symm_apply_apply];rfl

lemma indexed_group (z : ↥(labels C U n w)) :
    (S.regions h b L' hl).res (L'.groupId z) = S.blockOf C U h b z.val := by
  change S.resource h b L' (L'.order.symm (L'.order (.inr z))) = _
  rw [Equiv.symm_apply_apply];rfl

lemma group_fits {z : Site} (hz : z ∈ sites n w) {R : Finset Site}
    (hr : R ⊆ S.blockOf C U h b (key (C ∪ U) z)) :
    BlockProduct.fits (S.regions h b L' hl).res (freeIndex L'.coreId) R :=
  ⟨_,L'.free ⟨_,label_mem C U hz⟩,by rw [S.indexed_group];exact hr⟩

lemma all_fit (hc : C ⊆ sites n w) :
    S.Contains h K b C U (BlockProduct.fits (S.regions h b L' hl).res (freeIndex L'.coreId)) := by
  constructor
  · intro u
    exact S.group_fits h b L' hl (Finset.mem_image_of_mem charge (Finset.mem_univ u))
      (S.vertical_block C U h K b u)
  · intro e he
    exact S.group_fits h b L' hl (rowCharge_mem e) (S.horizontal_block C U h b he)
  · rintro R ⟨y,hy,hs⟩
    exact S.group_fits h b L' hl (hc hy) (hs.trans (S.exceptional_block C U h b hy))
  · intro t ht
    exact S.group_fits h b L' hl t.coord_mem (S.whole_block C U h b (fun hh => ht hh.1))
  · intro t ht
    exact S.group_fits h b L' hl t.coord_mem (S.whole_block C U h b (fun hh => hh.2 ht))

lemma allocation (T : Fin j → CleanTile (openSquare L) k p)
    (he : ∀ i, (T i).tile = S.instrument h K b test (L'.cell i)) :
    ∃ A : Allocation (S.regions h b L' hl) T, A.index = L'.coreId := by
  have htile (i) : (S.regions h b L' hl).tile i = (T i).tile.T := by rw [he];rfl
  have hcore (i) : (S.regions h b L' hl).res (L'.coreId i) = (T i).tile.D := by
    rw [he,S.indexed_core];rfl
  refine ⟨⟨htile,L'.coreId,hcore,?_⟩,rfl⟩
  intro i
  rw [he i]
  intro a
  let t := L'.cell i
  let z : ↥(labels C U n w) := ⟨_,label_mem C U (arm_mem t a)⟩
  refine ⟨L'.groupId z,?_⟩
  rw [S.indexed_group]
  let D := S.layout h t b
  change D.collar (S.corner h t) ∩ D.arm (S.corner h t) a ⊆ _
  exact (D.leg_eq (S.corner h t) a).le.trans (S.patch_block C U h b t a)

variable {l : List (CleanTile (openSquare L) k p)} {bad : List (Failed (openSquare L) k p)}
  (hs : Selected (S.instruments h K b test C) U l bad)

include hs in
lemma listed :
    ∃ E : Listing n w l.length C U, ∀ i, (l.get i).tile = S.instrument h K b test (E.cell i) := by
  have hget (i : Fin l.length) :
      ∃ t, intact C U t ∧ (l.get i).tile = S.instrument h K b test t := by
    have hi := List.get_mem l i
    obtain ⟨t,ht,he⟩ := List.mem_map.mp (hs.good _ hi)
    have hn := hs.outside _ hi
    rw [← he] at hn
    exact ⟨t,⟨Finset.mem_toList.mp ht,hn⟩,he.symm⟩
  choose cell hc he using hget
  have hn {i j : Fin l.length} (hij : i < j) : cell i ≠ cell j := by
    intro heq
    have hh : (l.get i).tile.x ≠ (l.get j).tile.x :=
      (List.pairwise_iff_getElem.mp hs.disj i.val j.val i.isLt j.isLt hij).1
    exact hh (by rw [he i,he j,heq])
  have hin : Function.Injective cell := by
    intro i j hij
    rcases lt_trichotomy i j with ht|ht|ht
    · exact False.elim (hn ht hij)
    · exact ht
    exact False.elim (hn ht hij.symm)
  refine ⟨⟨⟨cell,hin⟩,hc,?_⟩,he⟩
  intro t ht
  have hm : S.instrument h K b test t ∈ S.instruments h K b test C :=
    List.mem_map.mpr ⟨t,Finset.mem_toList.mpr ht.1,rfl⟩
  obtain ⟨T,hT,heq⟩ := (hs.cover _ hm).resolve_left ht.2
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hT
  exact ⟨i,Cell.coord_injective (congrArg ContactTile.x ((he i).symm.trans heq))⟩

include hs in
lemma surviving (hlog : ℓ = Real.log (100*((openSquare L).card:ℝ)/ε))
    (hc : C ⊆ sites n w) (hu : survives L n w ε C U) :
    Limited n w C U ℓ := by
  have hsub : U ⊆ sites n w := by
    intro x hx
    obtain ⟨A,hA,rfl⟩ := hs.hits x hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hA
    exact t.coord_mem
  intro z hz
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
  rw [hlog]
  exact small _ (Finset.union_subset hc hsub) hu x

theorem allocate : GridAllocation := by
  intro L H n w m k J ℓ ε q δ p P S h K b test C U l bad hlog hc hu hs
  obtain ⟨E,he⟩ := S.listed h K b test hs
  have hl := S.surviving h K b test hs hlog hc hu
  obtain ⟨A,ha⟩ := S.allocation h K b test E hl l.get he
  refine ⟨_,_,A,?_⟩
  rw [ha]
  exact S.all_fit h K b E hl hc

end Schedule
end Staggered

end PerturbedThermalTriviality
