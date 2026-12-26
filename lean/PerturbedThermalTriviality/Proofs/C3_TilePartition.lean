-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_CellHeights

/-!
# The physical partition by translated rectangles

In column i use the lower and upper ordinates of each tile. The
first and last are measured against the two free boundaries. For
each side of a tile the same two ordinates are obtained by using
the selected marks on that side.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered

variable {L H n w m : ℕ} {J ℓ : ℝ} {P : Scale}

lemma rect_mem (u x : Site) (a b : ℕ) : x ∈ shiftedRect u a b ↔
    (u.1 < x.1 ∧ x.1 ≤ u.1+a) ∧ (u.2 < x.2 ∧ x.2 ≤ u.2+b) := by
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    simp only [openRect,Finset.mem_product,Finset.mem_Icc] at hy
    unfold translateSite;dsimp;omega
  · intro hx
    refine Finset.mem_image.mpr ⟨(x.1-u.1,x.2-u.2),?_,?_⟩
    · simp only [openRect,Finset.mem_product,Finset.mem_Icc]
      omega
    · apply Prod.ext <;> simp [translateSite]

namespace Schedule

open Classical

variable (S : Schedule P J ℓ L H n w m) (h : Edge n w → Fin m)

noncomputable def gapWidth (_S : Schedule P J ℓ L H n w m) := ⌈P.a * Real.log ℓ⌉₊

lemma width_fits : S.gapWidth ≤ S.grid.gap := by
  have := S.fits
  unfold gapWidth
  omega

noncomputable def ordinate (i : Fin n) := S.grid.level (fun y => h (i,y)) S.gapWidth

noncomputable def bottomY (t : Cell n w) := S.ordinate h t.col t.low.val
noncomputable def topY (t : Cell n w) := S.ordinate h t.col (t.high.val+1)

def sizeX (_S : Schedule P J ℓ L H n w m) (t : Cell n w) : ℕ :=
  (wall L H n (t.col.val+1) - wall L H n t.col.val).toNat

noncomputable def sizeY (t : Cell n w) := S.topY h t - S.bottomY h t

noncomputable def corner (t : Cell n w) : Site := (wall L H n t.col.val,S.bottomY h t)

noncomputable def tile (t : Cell n w) :=
  shiftedRect (S.corner h t) (S.sizeX t) (S.sizeY h t)

lemma sizes (t : Cell n w) : H ≤ S.sizeX t ∧ S.sizeX t ≤ 2*H ∧
    H ≤ 3*S.sizeY h t ∧ S.sizeY h t ≤ 3*H := by
  have hw := wall_width (by have := S.grid.size;omega : 0 < H) S.strips t.col.isLt
  have ht := S.grid.height_bounds (fun y => h (t.col,y)) S.width_fits t
  exact ⟨by unfold sizeX;omega,by unfold sizeX;omega,ht.2⟩

lemma y_interval (t : Cell n w) : S.bottomY h t < S.topY h t ∧ S.topY h t ≤ L :=
  ⟨(S.grid.height_bounds (fun y => h (t.col,y)) S.width_fits t).1,
    S.grid.range (fun y => h (t.col,y)) S.width_fits (i := t.high.val+1) (by omega)⟩

include S in
lemma x_interval (t : Cell n w) :
    0 ≤ wall L H n t.col.val ∧ wall L H n (t.col.val+1) ≤ (L:ℤ) := by
  have h₁ : (t.col.val+1)*H ≤ L :=
    (Nat.mul_le_mul_right H t.col.isLt).trans (by rw [S.strips];exact Nat.div_mul_le_self _ _)
  simp only [wall]
  split_ifs <;> omega

lemma tile_mem (t : Cell n w) (x : Site) : x ∈ S.tile h t ↔
    (wall L H n t.col.val < x.1 ∧ x.1 ≤ wall L H n (t.col.val+1)) ∧
    ((S.bottomY h t:ℤ) < x.2 ∧ x.2 ≤ S.topY h t) := by
  have hw := wall_width (by have := S.grid.size;omega : 0 < H) S.strips t.col.isLt
  have hy := S.y_interval h t
  rw [tile,rect_mem]
  unfold corner sizeX sizeY
  dsimp only
  omega

lemma tile_sub (t : Cell n w) : S.tile h t ⊆ openSquare L := by
  intro x hx
  rw [S.tile_mem] at hx
  have hy := S.y_interval h t
  have hw := S.x_interval t
  simp only [openSquare,openRect,Finset.mem_product,Finset.mem_Icc]
  omega

lemma tile_column (t : Cell n w) : S.tile h t ⊆ column L H n t.col :=
  fun _ hx => Finset.mem_filter.mpr ⟨S.tile_sub h t hx, ((S.tile_mem h t _).mp hx).1⟩

lemma tile_disjoint (t u : Cell n w) (htu : t ≠ u) : Disjoint (S.tile h t) (S.tile h u) := by
  by_cases hc : t.col = u.col
  · have aux {t u : Cell n w} (hx : t.col = u.col) (hy : t.low.val < u.low.val) :
        S.topY h t ≤ S.bottomY h u := by
      rw [topY,bottomY,hx]
      exact S.grid.level_mono _ S.width_fits (Nat.succ_le_of_lt (Cell.separation hx hy)) (by omega)
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have h₁ := ((S.tile_mem h _ _).mp hx).2
    have h₂ := ((S.tile_mem h _ _).mp hy).2
    rcases lt_trichotomy t.low.val u.low.val with ht|ht|ht
    · have := aux hc ht; omega
    · exact htu (Cell.ext hc (Fin.ext ht))
    · have := aux hc.symm ht;omega
  · exact Disjoint.mono (S.tile_column h t) (S.tile_column h u) (column_disjoint S.strips hc)

lemma in_owner (i : Fin n) (q : Fin (w+1)) {x : Site} (hx : x ∈ column L H n i)
    (hy : (S.ordinate h i q.val:ℤ) < x.2) (hz : x.2 ≤ S.ordinate h i (q.val+1)) :
    x ∈ S.tile h (Cell.owner i q) := by
  obtain ⟨hlo,hhi⟩ := Cell.owner_bounds i q
  have h₁ : S.ordinate h i (Cell.owner i q).low.val ≤ S.ordinate h i q.val :=
    S.grid.level_mono _ S.width_fits hlo (by omega)
  have h₂ : S.ordinate h i (q.val+1) ≤ S.ordinate h i ((Cell.owner i q).high.val+1) :=
    S.grid.level_mono _ S.width_fits (Nat.succ_le_succ hhi) (by omega)
  rw [S.tile_mem,bottomY,topY,Cell.owner_col]
  exact ⟨(Finset.mem_filter.mp hx).2,by omega⟩

theorem partition : (Finset.univ : Finset (Cell n w)).biUnion (S.tile h) = openSquare L := by
  refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr (fun t _ => S.tile_sub h t)) ?_
  intro x hx
  obtain ⟨i,hi⟩ := column_cover (by have := S.grid.size; omega : 0 < H)
    (by have := S.n_large; omega : 0 < n) hx
  simp only [openSquare,openRect,Finset.mem_product,Finset.mem_Icc] at hx
  obtain ⟨q,h₁,h₂⟩ := S.grid.find_slot (fun y => h (i,y)) S.width_fits x.2 hx.2.1 hx.2.2
  exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,S.in_owner h i q hi h₁ h₂⟩

noncomputable def seamY (i : Fin (n+1)) := S.grid.level (S.heights h i) S.gapWidth

lemma same_ends {t : Cell n w} {i : Fin (n+1)} (hi : adjacent i t.col) :
    S.seamY h i t.low.val = S.bottomY h t ∧
    S.seamY h i (t.high.val+1) = S.topY h t := by
  unfold seamY bottomY topY ordinate
  constructor
  · rcases t.bottom with h0|h0
    · simp only [h0,Grid.level_zero]
    · by_cases hzero : t.low.val = 0
      · simp only [hzero,Grid.level_zero]
      let y : Fin w := ⟨t.low.val-1,by omega⟩
      have he : t.low.val = y.val+1 := by dsimp [y];omega
      have hp : present i y t.col :=
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0.symm⟩,hi⟩
      rw [he,Grid.level_inner,Grid.level_inner,S.heights_eq h hp]
  · by_cases he : t.high.val = w
    · simp only [he,Grid.level_end]
    let y : Fin w := ⟨t.high.val,by omega⟩
    have hp : present i y t.col :=
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(t.top.1.resolve_left he).symm⟩,hi⟩
    rw [show t.high.val = y.val from rfl,Grid.level_inner,Grid.level_inner,S.heights_eq h hp]

lemma in_side_slot (i : Fin (n+1)) (j : Fin n) (hi : adjacent i j)
    (q : Fin (w+1)) {x : Site} (hx : x ∈ column L H n j)
    (hy : (S.seamY h i q.val:ℤ) < x.2) (hz : x.2 ≤ S.seamY h i (q.val+1)) :
    x ∈ S.tile h (Cell.owner j q) := by
  let t := Cell.owner j q
  have hc : t.col = j := Cell.owner_col j q
  have hi' : adjacent i t.col := by rwa [hc]
  obtain ⟨hlo,hhi⟩ := Cell.owner_bounds j q
  have h₁ : S.seamY h i t.low.val ≤ S.seamY h i q.val :=
    S.grid.level_mono _ S.width_fits hlo (by omega)
  have h₂ : S.seamY h i (q.val+1) ≤ S.seamY h i (t.high.val+1) :=
    S.grid.level_mono _ S.width_fits (Nat.succ_le_succ hhi) (by omega)
  rw [(S.same_ends h hi').1] at h₁
  rw [(S.same_ends h hi').2] at h₂
  change x ∈ S.tile h t
  rw [S.tile_mem,hc]
  exact ⟨(Finset.mem_filter.mp hx).2,by omega⟩

lemma cross_height (e : Edge n w) (he : e ∈ windows n w) :
    (S.topY h (Cell.below e):ℤ) = S.height h e ∧
      (S.bottomY h (Cell.above e):ℤ) = S.height h e := by
  obtain ⟨h₁,h₂⟩ := Cell.active e he
  unfold topY bottomY ordinate
  rw [h₁,h₂]
  simp only [Cell.below,Cell.above,Cell.owner_col,Fin.val_castSucc, Fin.val_succ,
    Grid.level_inner]
  exact ⟨rfl,rfl⟩

end Schedule
end Staggered

end PerturbedThermalTriviality
