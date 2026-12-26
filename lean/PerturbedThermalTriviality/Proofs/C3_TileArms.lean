-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_ArmIntervals

/-!
# Indexing the arms of a tile

One slot contributes one vertical arm on each side. At the top
or bottom include a horizontal arm exactly when the corresponding
edge is a cut. An exterior vertical arm carries an identity input.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered

abbrev Arm (w : ℕ) := RectSide × Fin (w+1)

namespace Cell

open Classical

variable {n w : ℕ} (t : Cell n w)

def sideSlots (s : RectSide) : Finset (Fin (w+1)) :=
  match s with
  | .left | .right => Finset.Icc t.low t.high
  | .bottom => if t.low.val = 0 then ∅ else {0}
  | .top => if t.high.val = w then ∅ else {0}

def limit (s : RectSide) : ℕ :=
  match s with
  | .left | .right => 2
  | .bottom | .top => 1

lemma limit_card (s : RectSide) : (t.sideSlots s).card ≤ limit s := by
  have hh : (Finset.Icc t.low t.high).card ≤ 2 := by
    rw [Fin.card_Icc];have := t.top;omega
  cases s <;> simp only [sideSlots,limit]
  · exact hh
  · exact hh
  · split <;> simp
  · split <;> simp

def sides : Finset RectSide := {.left,.right,.bottom,.top}

lemma in_sides (s : RectSide) : s ∈ sides := by cases s <;> decide

def arms : Finset (Arm w) := sides.biUnion fun s => (t.sideSlots s).image (fun q => (s,q))

lemma arm_iff (s : RectSide) (q : Fin (w+1)) : (s,q) ∈ t.arms ↔ q ∈ t.sideSlots s := by
  constructor
  · intro h
    obtain ⟨s',_,h'⟩ := Finset.mem_biUnion.mp h
    obtain ⟨q',hq',he⟩ := Finset.mem_image.mp h'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact hq'
  · intro h
    exact Finset.mem_biUnion.mpr ⟨s,in_sides s,Finset.mem_image.mpr ⟨q,h,rfl⟩⟩

lemma arm_count : 1 ≤ t.arms.card ∧ t.arms.card ≤ 6 := by
  constructor
  · apply Finset.card_pos.mpr
    exact ⟨(.left,t.low),(t.arm_iff _ _).mpr (Finset.mem_Icc.mpr ⟨le_rfl,t.top.2.1⟩)⟩
  · have h : ∑ s ∈ sides, limit s = 6 := by decide
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum ?_).trans_eq h)
    exact fun s _ => Finset.card_image_le.trans (t.limit_card s)

noncomputable def armEquiv : Fin t.arms.card ≃ ↥t.arms :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe t.arms)).symm

noncomputable def arm (i : Fin t.arms.card) : Arm w := (t.armEquiv i).val
noncomputable def armSide (i : Fin t.arms.card) := (t.arm i).1
noncomputable def armSlot (i : Fin t.arms.card) := (t.arm i).2

lemma arm_valid (i : Fin t.arms.card) : t.armSlot i ∈ t.sideSlots (t.armSide i) :=
  (t.arm_iff _ _).mp (t.armEquiv i).property

lemma arm_exists (s : RectSide) (q : Fin (w+1)) (hq : q ∈ t.sideSlots s) :
    ∃ i, t.armSide i = s ∧ t.armSlot i = q := by
  obtain ⟨i,hi⟩ := t.armEquiv.surjective ⟨(s,q),(t.arm_iff s q).mpr hq⟩
  exact ⟨i, by simp [armSide,arm,hi],by simp [armSlot,arm,hi]⟩

lemma arm_unique {i j : Fin t.arms.card} (hs : t.armSide i = t.armSide j)
    (hq : t.armSlot i = t.armSlot j) : i = j :=
  t.armEquiv.injective (Subtype.ext (Prod.ext hs hq))

lemma count_on (s : RectSide) :
    (Finset.univ.filter (fun i => t.armSide i = s)).card ≤ limit s := by
  refine le_trans (Finset.card_le_card_of_injOn t.armSlot ?_ ?_) (t.limit_card s)
  · intro i hi
    rw [← (Finset.mem_filter.mp hi).2]
    exact t.arm_valid i
  · intro i hi j hj he
    exact t.arm_unique ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) he

lemma vert {i : Fin t.arms.card} (hv : t.armSide i = .left ∨ t.armSide i = .right) :
    t.low.val ≤ (t.armSlot i).val ∧ (t.armSlot i).val ≤ t.high.val := by
  change t.low ≤ t.armSlot i ∧ t.armSlot i ≤ t.high
  have hm := t.arm_valid i
  rcases hv with hv|hv <;> rw [hv,sideSlots] at hm <;> exact Finset.mem_Icc.mp hm

lemma bot {i : Fin t.arms.card} (hi : t.armSide i = .bottom) :
    t.low.val ≠ 0 ∧ t.armSlot i = 0 := by
  have h := t.arm_valid i
  rw [hi,sideSlots] at h
  split at h
  · simp at h
  · exact ⟨by assumption, Finset.mem_singleton.mp h⟩

lemma up {i : Fin t.arms.card} (hi : t.armSide i = .top) :
    t.high.val ≠ w ∧ t.armSlot i = 0 := by
  have h := t.arm_valid i
  rw [hi,sideSlots] at h
  split at h
  · simp at h
  · exact ⟨by assumption, Finset.mem_singleton.mp h⟩

end Cell
namespace Schedule

open TileGeometry

variable {L H n w m : ℕ} {J ℓ : ℝ} {P : Scale} (S : Schedule P J ℓ L H n w m)
    (h : Edge n w → Fin m) (t : Cell n w)

def sideWall (t : Cell n w) (s : RectSide) :=
  if s = .left then t.col.castSucc else t.col.succ

lemma side_adjacent (t : Cell n w) (s : RectSide) : adjacent (sideWall t s) t.col := by
  unfold sideWall adjacent
  split <;> tauto

def vertical (s : RectSide) : Prop := s = .left ∨ s = .right

open Classical in
noncomputable def armLo (i : Fin t.arms.card) : ℤ :=
  if vertical (t.armSide i) then
    S.firstRow h (sideWall t (t.armSide i)) (t.armSlot i) - S.bottomY h t
  else 1

open Classical in
noncomputable def armHi (i : Fin t.arms.card) : ℤ :=
  if vertical (t.armSide i) then
    S.lastRow h (sideWall t (t.armSide i)) (t.armSlot i) - S.bottomY h t
  else S.sizeX t

lemma arm_ok (i : Fin t.arms.card) :
    1 ≤ S.armLo h t i ∧ S.armLo h t i ≤ S.armHi h t i ∧
      S.armHi h t i ≤ length (S.sizeX t) (S.sizeY h t) (t.armSide i) := by
  by_cases hv : vertical (t.armSide i)
  · have h₀ := t.vert hv
    have hfit := S.row_fit h (side_adjacent t (t.armSide i)) h₀.1 h₀.2
    have he : length (S.sizeX t) (S.sizeY h t) (t.armSide i) = S.sizeY h t := by
      rcases hv with hv|hv <;> rw [hv] <;> rfl
    simp only [armLo,armHi,hv,↓reduceIte,he]
    exact hfit.1
  · have he : length (S.sizeX t) (S.sizeY h t) (t.armSide i) = S.sizeX t := by
      cases h' : t.armSide i <;> simp [length,vertical,h'] at hv ⊢
    simp only [armLo,armHi,hv,↓reduceIte,he]
    have := (S.sizes h t).1
    have := S.grid.size
    omega

lemma ends (i j : Fin t.arms.card) :
    trimmed S.gapWidth (S.sizeY h t) (t.armSide i) (t.armSide j) (S.armLo h t i) (S.armHi h t i) := by
  by_cases hv : vertical (t.armSide i)
  · have h₀ := t.vert hv
    have hfit := (S.row_fit h (side_adjacent t (t.armSide i)) h₀.1 h₀.2).2
    simp only [armLo,armHi,hv,↓reduceIte]
    cases hj : t.armSide j with
    | bottom =>
      have ht := hfit.1 (t.bot hj).1
      rcases hv with hv|hv <;> rw [hv] at ht ⊢ <;> exact ht
    | top =>
      have ht := hfit.2 (t.up hj).1
      rcases hv with hv|hv <;> rw [hv] at ht ⊢ <;> exact ht
    | left | right => cases t.armSide i <;> trivial
  · cases hi : t.armSide i <;> simp [hi,vertical] at hv <;> trivial

lemma arm_order (i j : Fin t.arms.card) (hne : i ≠ j) (he : t.armSide i = t.armSide j) :
    S.armHi h t i + ((S.gapWidth/2:ℕ):ℤ) ≤ S.armLo h t j ∨
      S.armHi h t j + ((S.gapWidth/2:ℕ):ℤ) ≤ S.armLo h t i := by
  have hneq : (t.armSlot i).val ≠ (t.armSlot j).val :=
    fun hq => hne (t.arm_unique he (Fin.ext hq))
  have hv : vertical (t.armSide j) := by
    cases hj : t.armSide j with
    | left => exact Or.inl rfl
    | right => exact Or.inr rfl
    | bottom =>
      have h := (t.bot (he.trans hj)).2.trans (t.bot hj).2.symm
      exact False.elim (hneq (congrArg Fin.val h))
    | top =>
      have h := (t.up (he.trans hj)).2.trans (t.up hj).2.symm
      exact False.elim (hneq (congrArg Fin.val h))
  simp only [armLo,armHi,he,hv,↓reduceIte]
  rcases lt_or_gt_of_ne hneq with hlt|hlt
  · have := S.row_order h (sideWall t (t.armSide j)) hlt
    omega
  · have := S.row_order h (sideWall t (t.armSide j)) hlt
    omega

noncomputable def layout (b : Large P H ℓ) :
    Layout (S.sizeX t) (S.sizeY h t) (S.gapWidth / 100) ((S.gapWidth+3)/4) t.arms.card H :=
  ofHalfGaps (S.gap_large b) (S.room h t).1 (S.room h t).2
    (by exact_mod_cast (show 0 < H by have := S.grid.size;omega))
    (S.aspect h t).1 (S.aspect h t).2 t.armSide (S.armLo h t) (S.armHi h t)
    t.arm_count.1 t.arm_count.2 (t.count_on .left) (t.count_on .right)
    (t.count_on .bottom) (t.count_on .top) (S.arm_ok h t) (fun i j _ => S.ends h t i j)
    (S.arm_order h t)

theorem tile_test (b : Large P H ℓ) {r k : ℕ} {J₀ β c q ε : ℝ}
    {K : LocalEvenFermHam (openSquare L) k r J₀}
    (hl : ℓ = Real.log (100 * ((openSquare L).card:ℝ) / ε))
    (ht : TileContactInput K β P.a c q ε P.degree) :
    let A := S.layout h t b
    let u := S.corner h t
    SatisfiesFermContactLoewner (A.strips_sub u) q (c * ℓ ^ (-3:ℤ))
      (gibbsUnnorm β (K.HCore ((A.core_sub u).trans (S.tile_sub h t)))) := by
  have he := b.size
  subst H
  subst ℓ
  exact TileGeometry.Layout.test ht (b := S.gapWidth) rfl (S.layout h t b)
    (S.corner h t) (S.tile_sub h t)

end Schedule

end Staggered

end PerturbedThermalTriviality
