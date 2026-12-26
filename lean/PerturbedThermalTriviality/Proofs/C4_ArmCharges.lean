-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_TileIncidence

/-!
# Assigning each notch to a coarse position

A vertical leg uses the seam and slot of the paired segment. A top
leg uses the last slot of its tile and a bottom leg uses the preceding
slot. Both halves of a horizontal pair receive the same position.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered.Schedule

open TileGeometry Classical

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale} (S : Schedule P J ℓ L H n w m)
    (h : Edge n w → Fin m) (K : LocalEvenFermHam (openSquare L) k P.r J)
    (b : Large P H ℓ)

noncomputable def armPair (t : Cell n w) (i : Fin t.arms.card) : PairIndex n w :=
  if vertical (t.armSide i) then (sideWall t (t.armSide i),t.armSlot i)
  else if t.armSide i = .bottom then (t.col.castSucc,⟨t.low.val-1,by omega⟩)
  else (t.col.castSucc,t.high)

noncomputable def armCharge (t : Cell n w) (i : Fin t.arms.card) := charge (armPair t i)

lemma arm_mem (t : Cell n w) (i : Fin t.arms.card) : armCharge t i ∈ sites n w :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma arm_near (t : Cell n w) (i : Fin t.arms.card) : linfDist t.coord (armCharge t i) ≤ 1 := by
  by_cases hv : vertical (t.armSide i)
  · have hi := t.vert hv
    have hp : armPair t i ∈ t.verticalPairs := by
      rw [armPair,ite_eq_left hv]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,side_adjacent t _,Cell.unique hi.1 hi.2⟩
    exact Cell.near_v hp
  have := t.top
  simp only [Cell.coord,armCharge,armPair,hv,↓reduceIte]
  split <;> simp only [linfDist,charge,Fin.val_castSucc] <;> omega

noncomputable def patchSites (t : Cell n w) (i : Fin t.arms.card) :=
  (S.layout h t b).patch (S.corner h t) i

lemma patch_inside (t : Cell n w) (i : Fin t.arms.card) :
    S.patchSites h b t i ⊆ S.tile h t :=
  ((S.layout h t b).notch_collar _ i).trans ((S.layout h t b).collar_sub _)

lemma leg_patch (t : Cell n w) (i : Fin t.arms.card) :
    S.leg h b t i ⊆ S.patchSites h b t i := by
  intro x hx
  have ht := S.leg_sub h b t i hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact (TileShift.mem _ _).mpr (mem_enlarge.mpr
    ⟨(TileShift.mem _ _).mp ht,y,hy,by simp [linfDist]⟩)

lemma vertical_position {u : PairIndex n w} {x : Site} (hx : x ∈ S.slimRegion h K b u) :
    ∃ (t : Cell n w) (i : Fin t.arms.card),
      x ∈ S.patchSites h b t i ∧ armCharge t i = charge u := by
  obtain ⟨j,i,_,hv,hw,hq,hl⟩ := S.slim_legs h K b hx
  refine ⟨_,i,S.leg_patch h b _ _ hl,?_⟩
  rw [armCharge,armPair,ite_eq_left hv,hw,hq]

lemma horizontal_position {e : Edge n w} (he : e ∈ windows n w) {x : Site}
    (hx : x ∈ S.shortBelt h e) :
    ∃ (t : Cell n w) (i : Fin t.arms.card),
      x ∈ S.patchSites h b t i ∧ armCharge t i = rowCharge e := by
  obtain ⟨t,i,ht,hl⟩ := S.short_legs h b he hx
  refine ⟨t,i,S.leg_patch h b _ _ hl,?_⟩
  obtain ⟨h₁,h₂⟩ := Cell.active e he
  rcases ht with ⟨rfl,hi⟩|⟨rfl,hi⟩
  · have hc : (Cell.below e).col = e.1 := Cell.owner_col _ _
    simp [armCharge,armPair,hi,hc,h₁,vertical,charge,rowCharge]
  · have hc : (Cell.above e).col = e.1 := Cell.owner_col _ _
    simp [armCharge,armPair,hi,hc,h₂,vertical,charge,rowCharge]

end Staggered.Schedule

end PerturbedThermalTriviality
