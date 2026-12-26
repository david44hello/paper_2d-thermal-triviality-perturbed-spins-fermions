-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_GroupBlocks

/-!
# The partition as a finite family

Index the resource regions by a disjoint sum. The first summand
enumerates clean cores and the second enumerates group labels.
An empty group is harmless and has no incidences.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered

open ChargeGroups Classical RetainedLeaf

variable {n w j : ℕ} {C U : Finset Site}

structure Listing (n w j : ℕ) (C U : Finset Site) where
  cell : Fin j ↪ Cell n w
  valid : ∀ i, intact C U (cell i)
  cover : ∀ t, intact C U t → ∃ i, cell i = t

abbrev GridIndex (n w j : ℕ) (C U : Finset Site) := Fin j ⊕ ↥(labels C U n w)

namespace Schedule

variable {L H m : ℕ} {J ℓ : ℝ} {P : Scale}
  (S : Schedule P J ℓ L H n w m) (h : Edge n w → Fin m)
  (b : Large P H ℓ) (L' : Listing n w j C U)

noncomputable def resource : GridIndex n w j C U → Finset Site
  | .inl i => S.coreSites h b (L'.cell i)
  | .inr z => S.blockOf C U h b z.val

lemma core_inside (t : Cell n w) : S.coreSites h b t ⊆ S.tile h t :=
  (S.layout h t b).core_sub _

lemma resource_sub (i : GridIndex n w j C U) : S.resource h b L' i ⊆ openSquare L := by
  cases i with
  | inl i => exact (S.core_inside h b _).trans (S.tile_sub h _)
  | inr z => exact S.block_sub C U h b z.val

lemma resource_disjoint (i v : GridIndex n w j C U) (hne : i ≠ v) :
    Disjoint (S.resource h b L' i) (S.resource h b L' v) := by
  cases i with
  | inl i =>
    cases v with
    | inl v =>
      exact Disjoint.mono (S.core_inside h b _) (S.core_inside h b _)
        (S.tile_disjoint h _ _ (fun he => hne (congrArg Sum.inl (L'.cell.injective he))))
    | inr z => exact (S.block_core C U h b (L'.valid i) z.val).symm
  | inr z =>
    cases v with
    | inl i => exact S.block_core C U h b (L'.valid i) z.val
    | inr y =>
      exact S.block_disjoint C U h b
        (fun he => hne (congrArg Sum.inr (Subtype.ext he)))

lemma resource_cover :
    Finset.univ.biUnion (S.resource h b L') = openSquare L := by
  refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr
    (fun i _ => S.resource_sub h b L' i)) ?_
  intro x hx
  rw [← S.partition h] at hx
  obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp hx
  by_cases ha : intact C U t
  · obtain ⟨i,rfl⟩ := L'.cover t ha
    rcases S.split_tile h b ht with hh|⟨v,hv⟩
    · exact Finset.mem_biUnion.mpr ⟨.inl i,Finset.mem_univ _,hh⟩
    exact Finset.mem_biUnion.mpr ⟨.inr ⟨_,label_mem C U (arm_mem _ v)⟩,Finset.mem_univ _,
      S.patch_block C U h b _ v hv⟩
  exact Finset.mem_biUnion.mpr ⟨.inr ⟨_,label_mem C U t.coord_mem⟩,Finset.mem_univ _,
    S.whole_block C U h b ha ht⟩

def Limited (n w : ℕ) (C U : Finset Site) (ℓ : ℝ) :=
  ∀ z ∈ labels C U n w, z.card ≤ ⌈ℓ / Real.log 2⌉₊ + 1 ∧ linfDiam z ≤ 24 * ⌈ℓ / Real.log 2⌉₊

lemma resource_size (hl : Limited n w C U ℓ) (i : GridIndex n w j C U) :
    l1Diam (S.resource h b L' i) ≤ rangeLimit H ℓ := by
  cases i with
  | inl i =>
    apply l1Diam_le_iff.mpr
    exact fun _ hx _ hy => l1Diam_le_iff.mp (S.whole_size h (L'.cell i)) _
      (S.core_inside h b _ hx) _ (S.core_inside h b _ hy)
  | inr z => exact S.block_size C U h b (hl _ z.property).2

lemma count_tiles (hl : Limited n w C U ℓ) (i : GridIndex n w j C U) :
    (Finset.univ.filter (fun a => ¬Disjoint (S.resource h b L' i) (S.tile h (L'.cell a)))).card ≤
      degreeLimit ℓ := by
  cases i with
  | inl i =>
    refine le_trans (Finset.card_le_card (t := {i}) ?_) (by
      rw [Finset.card_singleton];unfold degreeLimit;omega)
    intro a ha
    by_contra hn
    exact (Finset.mem_filter.mp ha).2 (Disjoint.mono_left (S.core_inside h b _)
      (S.tile_disjoint h _ _ (fun he => hn (Finset.mem_singleton.mpr (L'.cell.injective he).symm))))
  | inr z =>
    refine le_trans (Finset.card_le_card_of_injOn (fun i => (L'.cell i).coord)
      (t := around n w z.val) ?_ ?_) ((around_card _).trans ?_)
    · intro i hi
      obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
      exact S.block_around C U h b hy hx
    · exact (Cell.coord_injective.comp L'.cell.injective).injOn
    · have := (hl _ z.property).1
      unfold degreeLimit
      omega

lemma count_resources (i : Fin j) :
    (Finset.univ.filter (fun a => ¬Disjoint (S.resource h b L' a) (S.tile h (L'.cell i)))).card ≤
      degreeLimit ℓ := by
  let t := L'.cell i
  let origin := fun x : Site =>
    if hx : x ∈ sites n w then Sum.inr (⟨_,label_mem C U hx⟩ : ↥(labels C U n w))
    else Sum.inl i
  let I := linfBall (sites n w) 1 t.coord
  refine le_trans (Finset.card_le_card (t := insert (.inl i) (I.image origin)) ?_) ?_
  · intro a ha
    have hn := (Finset.mem_filter.mp ha).2
    cases a with
    | inl v =>
      by_cases he : v = i
      · subst v;exact Finset.mem_insert_self ..
      exact False.elim (hn (Disjoint.mono_left (S.core_inside h b _)
        (S.tile_disjoint h _ _ (fun hh => he (L'.cell.injective hh)))))
    | inr z =>
      obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp hn
      obtain ⟨y,hy',he⟩ := S.block_touch C U h b (Z := z.val) hy hx
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y,hy',?_⟩)
      unfold origin
      rw [dite_eq_left (Finset.mem_filter.mp hy').1]
      exact congrArg Sum.inr (Subtype.ext he)
  · have hi := card_linfBall_le (sites n w) 1 t.coord
    have hsize : I.card ≤ 9 := hi
    have him : (I.image origin).card ≤ I.card := Finset.card_image_le
    refine (Finset.card_insert_le _ _).trans ?_
    unfold degreeLimit
    omega

end Schedule
end Staggered

end PerturbedThermalTriviality
