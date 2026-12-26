-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_TileIndex

/-!
# Heights with the two free boundaries included

Assign a cut ordinate to every slot boundary. Unused window
ordinates only serve to locate the slot containing a site. Actual
tile boundaries depend solely on the windows of their column.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered.Grid

variable {L H n w m : ℕ} (G : Grid L H n w m) {b : ℕ}
    (a : Fin w → Fin m)

def level (b : ℕ) (i : ℕ) :=
  if hi : i = 0 then 0
  else if hj : i ≤ w then G.cut b (⟨i-1,by omega⟩,a ⟨i-1,by omega⟩) else L

@[simp] lemma level_zero (b : ℕ) : G.level a b 0 = 0 := by simp [level]

@[simp] lemma level_end (b : ℕ) : G.level a b (w+1) = L := by simp [level]

lemma level_inner (b : ℕ) (i : Fin w) : G.level a b (i.val+1) = G.cut b (i,a i) := by
  simp [level,show i.val+1 ≤ w from i.isLt]

include G in
lemma slots : 6 ≤ w := by
  have h := G.bins.2
  have := G.large
  by_contra! hs
  have hle := Nat.mul_le_mul_right (H/2) (show w+2 ≤ 7 by omega)
  omega

lemma level_lt (hb : b ≤ G.gap) {i j : ℕ} (h : i < j) (hj : j ≤ w+1) :
    G.level a b i < G.level a b j ∧ H ≤ 3*(G.level a b j - G.level a b i) := by
  have hl := G.large
  have hH := G.size
  by_cases hi : i = 0
  · subst i
    rw [level_zero]
    by_cases he : j = w+1
    · rw [he,level_end];omega
    let y : Fin w := ⟨j-1,by omega⟩
    rw [show j = y.val+1 by dsimp [y];omega,level_inner]
    have := G.edge_room hb (y,a y)
    omega
  let x : Fin w := ⟨i-1,by omega⟩
  rw [show i = x.val+1 by dsimp [x];omega,level_inner]
  by_cases he : j = w+1
  · rw [he,level_end]
    have := G.edge_room hb (x,a x)
    omega
  let y : Fin w := ⟨j-1,by omega⟩
  rw [show j = y.val+1 by dsimp [y];omega,level_inner]
  exact G.ordered hb (a := (x,a x)) (a' := (y,a y)) (by dsimp [x,y];omega)

lemma level_mono (hb : b ≤ G.gap) {i j : ℕ} (h : i ≤ j) (hj : j ≤ w+1) :
    G.level a b i ≤ G.level a b j := by
  rcases h.eq_or_lt with h|h
  · rw [h]
  · exact (G.level_lt a hb h hj).1.le

lemma range (hb : b ≤ G.gap) {i : ℕ} (hi : i ≤ w+1) : G.level a b i ≤ L := by
  simpa only [level_end] using G.level_mono a hb hi le_rfl

lemma find_slot (_hb : b ≤ G.gap) (z : ℤ) (hz : 1 ≤ z) (hl : z ≤ L) :
    ∃ q : Fin (w+1), (G.level a b q.val:ℤ) < z ∧ z ≤ G.level a b (q.val+1) := by
  let I := (Finset.range (w+1)).filter fun j => (G.level a b j:ℤ) < z
  have h₀ : 0 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    by rw [level_zero];omega⟩
  have hne : I.Nonempty := ⟨0,h₀⟩
  let i := I.max' hne
  obtain ⟨hi,hz'⟩ := Finset.mem_filter.mp (I.max'_mem hne)
  have h : i < w+1 := Finset.mem_range.mp hi
  refine ⟨⟨i,h⟩,hz',?_⟩
  change z ≤ G.level a b (i+1)
  by_contra! h'
  have hle : i+1 < w+1 := by
    by_contra! hh
    rw [show i+1 = w+1 by omega,level_end] at h'
    omega
  have hm : i+1 ≤ i := Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hle,h'⟩)
  omega

lemma height_bounds (hb : b ≤ G.gap) (t : Cell n w) :
    let y := G.level a b t.low.val
    let y' := G.level a b (t.high.val+1)
    y < y' ∧ H ≤ 3*(y'-y) ∧ y'-y ≤ 3*H := by
  have ht := t.top
  have h₀ := t.bottom
  have h₁ := G.level_lt a hb (i := t.low.val) (j := t.high.val+1) (by omega) (by omega)
  refine ⟨h₁.1,h₁.2,?_⟩
  have hw := G.slots
  by_cases hx : t.low.val = 0
  · let i : Fin w := ⟨t.high.val,by omega⟩
    rw [hx,level_zero,Nat.sub_zero]
    change G.level a b (i.val+1) ≤ _
    rw [level_inner]
    exact G.first_height hb _ (by dsimp [i];omega)
  let i : Fin w := ⟨t.low.val-1,by omega⟩
  have hi : t.low.val = i.val+1 := by dsimp [i];omega
  rw [hi,level_inner]
  by_cases hy : t.high.val = w
  · rw [hy,level_end]
    exact G.last_height hb _ (by dsimp;omega)
  let j : Fin w := ⟨t.high.val,by omega⟩
  change G.level a b (j.val+1) - _ ≤ _
  rw [level_inner]
  exact G.inner_height hb _ _ (by dsimp [i,j]; omega)

end Staggered.Grid

end PerturbedThermalTriviality
