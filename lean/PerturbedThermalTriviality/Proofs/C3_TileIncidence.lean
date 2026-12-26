-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_NotchInstrument

/-!
# Incidence on the clean legs of one tile

The vertical labels come from its two sides and at most two slots.
The horizontal labels come from the cuts directly above and below.
The corresponding regions meet the tile only on the input legs.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered

open Classical

variable {n w : ℕ}

namespace Cell

noncomputable def verticalPairs (t : Cell n w) : Finset (PairIndex n w) :=
  Finset.univ.filter fun u => adjacent u.1 t.col ∧ owner t.col u.2 = t

noncomputable def horizontalPairs (t : Cell n w) : Finset (Edge n w) :=
  (windows n w).filter fun e => below e = t ∨ above e = t

lemma near_v {t : Cell n w} {u : PairIndex n w} (hu : u ∈ t.verticalPairs) :
    linfDist t.coord (charge u) ≤ 1 := by
  obtain ⟨ha,he⟩ := (Finset.mem_filter.mp hu).2
  have hh := owner_bounds t.col u.2
  rw [he] at hh
  have := t.top
  unfold coord charge linfDist
  rcases ha with h|h <;> rw [h] <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega

lemma h_col {t : Cell n w} {e : Edge n w} (he : e ∈ t.horizontalPairs) : e.1 = t.col := by
  rcases (Finset.mem_filter.mp he).2 with h|h <;> rw [← h] <;> exact (owner_col _ _).symm

lemma near_h {t : Cell n w} {e : Edge n w} (he : e ∈ t.horizontalPairs) :
    linfDist t.coord (rowCharge e) ≤ 1 := by
  have hx := h_col he
  obtain ⟨hh,hl⟩ := active e (Finset.mem_filter.mp he).1
  have := t.top
  unfold coord charge rowCharge linfDist
  simp only [Fin.val_castSucc,hx]
  rcases (Finset.mem_filter.mp he).2 with h|h
  · rw [h] at hh
    have heq := congrArg Fin.val hh
    rw [Fin.val_castSucc] at heq; omega
  · rw [h] at hl
    have heq := congrArg Fin.val hl
    rw [Fin.val_succ] at heq; omega

lemma v_count (t : Cell n w) : t.verticalPairs.card ≤ 4 := by
  let C := ({t.col.castSucc,t.col.succ} : Finset (Fin (n+1)))
  have hc : C.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hs : t.verticalPairs ⊆ C ×ˢ (Finset.univ.filter fun q => owner t.col q = t) := by
    intro u hu
    obtain ⟨ha,he⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_product.mpr ⟨by simpa [C,adjacent] using ha,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  refine (Finset.card_le_card hs).trans ?_
  rw [Finset.card_product]
  exact Nat.mul_le_mul hc t.count

lemma h_count (t : Cell n w) : t.horizontalPairs.card ≤ 2 := by
  let tag := fun e : Edge n w => decide (below e = t)
  have hinj : Set.InjOn tag t.horizontalPairs := by
    intro e he f hf h
    obtain ⟨he₁,he₂⟩ := active e (Finset.mem_filter.mp he).1
    obtain ⟨hf₁,hf₂⟩ := active f (Finset.mem_filter.mp hf).1
    refine Prod.ext ((h_col he).trans (h_col hf).symm) ?_
    have he' := (Finset.mem_filter.mp he).2
    have hf' := (Finset.mem_filter.mp hf).2
    have hi : below e = t ↔ below f = t := by simpa [tag] using h
    by_cases hb : below e = t
    · rw [hb] at he₁
      rw [hi.mp hb] at hf₁
      exact Fin.castSucc_injective _ (he₁.symm.trans hf₁)
    · rw [he'.resolve_left hb] at he₂
      rw [hf'.resolve_left (mt hi.mpr hb)] at hf₂
      exact Fin.succ_injective _ (he₂.symm.trans hf₂)
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_univ _).trans (by simp)

end Cell

namespace Schedule

variable {L H m k : ℕ} {J ℓ : ℝ} {P : Scale} (S : Schedule P J ℓ L H n w m)
    (h : Edge n w → Fin m) (K : LocalEvenFermHam (openSquare L) k P.r J)
    (b : Large P H ℓ) (t : Cell n w)

noncomputable def ports := (S.layout h t b).inputs (S.corner h t)

noncomputable def vRegion := t.verticalPairs.biUnion (S.slimRegion h K b)

noncomputable def hRegion := t.horizontalPairs.biUnion (S.shortBelt h)

lemma vertical_touch {u : PairIndex n w} {x : Site} (hx : x ∈ S.tile h t)
    (hu : x ∈ S.slimRegion h K b u) : u ∈ t.verticalPairs ∧ x ∈ S.ports h b t := by
  obtain ⟨j,i,ha,_,_,_,hl⟩ := S.slim_legs h K b hu
  have he : Cell.owner j u.2 = t := by
    by_contra hn
    exact Finset.disjoint_left.mp (S.tile_disjoint h _ _ hn) (S.leg_sub h b _ i hl) hx
  have hj : t.col = j := by rw [← he,Cell.owner_col]
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hj]; exact ⟨ha,he⟩⟩,
    he ▸ (show x ∈ S.ports h b (Cell.owner j u.2) from
      Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hl⟩)⟩

include b in
lemma horizontal_touch {e : Edge n w} (he : e ∈ windows n w) {x : Site}
    (hx : x ∈ S.tile h t) (hu : x ∈ S.shortBelt h e) :
    e ∈ t.horizontalPairs ∧ x ∈ S.ports h b t := by
  obtain ⟨y,i,hy,hl⟩ := S.short_legs h b he hu
  have heq : y = t := by
    by_contra hn
    exact Finset.disjoint_left.mp (S.tile_disjoint h _ _ hn) (S.leg_sub h b _ i hl) hx
  subst y
  exact ⟨Finset.mem_filter.mpr ⟨he,hy.imp (fun h => h.1.symm) (fun h => h.1.symm)⟩,
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hl⟩⟩

lemma h_inside : S.hRegion h t ⊆ column L H n t.col := by
  refine Finset.biUnion_subset.mpr ?_
  intro e he
  rw [← Cell.h_col he]
  exact Finset.inter_subset_left

lemma no_overlap : Disjoint (S.vRegion h K b t) (S.hRegion h t) := by
  rw [vRegion,hRegion,Finset.disjoint_biUnion_left]
  intro i _
  rw [Finset.disjoint_biUnion_right]
  exact fun e he => (Disjoint.mono_right (S.slim_sub h K b i)
    (S.short_disjoint h K b (Finset.mem_filter.mp he).1 i)).symm

lemma clear_port : Disjoint (S.tile h t \ S.ports h b t)
    (S.vRegion h K b t ∪ S.hRegion h t) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  rcases Finset.mem_union.mp hy with hy|hy
  · obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp hy
    exact hn (S.vertical_touch h K b t hx hu).2
  · obtain ⟨e,he,hu⟩ := Finset.mem_biUnion.mp hy
    exact hn (S.horizontal_touch h b t (Finset.mem_filter.mp he).1 hx hu).2

end Schedule
end Staggered

end PerturbedThermalTriviality
