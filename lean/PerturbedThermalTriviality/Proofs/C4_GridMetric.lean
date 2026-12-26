-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_TilePartition

/-!
# Coarse and physical distances

The rounded row coordinate is multiplied by twice the half-height.
This accounts for every odd tile scale without any loss proportional
to the number of rows.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered.Schedule

variable {L H n w m : ℕ} {J ℓ : ℝ} {P : Scale} (S : Schedule P J ℓ L H n w m)
    (h : Edge n w → Fin m)

def rowIndex (t : Cell n w) := (t.low.val+1)/2

lemma base_row (t : Cell n w) :
    t.low.val*(H/2) ≤ S.bottomY h t ∧ S.bottomY h t ≤ t.low.val*(H/2) + H := by
  unfold bottomY ordinate
  by_cases he : t.low.val = 0
  · simp [he]
  let j : Fin w := ⟨t.low.val-1,by omega⟩
  have hj : t.low.val = j.val+1 := by dsimp [j];omega
  have hc := S.grid.cut_window S.width_fits (j,h (t.col,j))
  rw [hj,Grid.level_inner]
  exact ⟨hc.1,by dsimp only at hc;omega⟩

lemma physical_box {t : Cell n w} {x : Site} (hx : x ∈ S.tile h t) :
    (t.col.val*H : ℕ) ≤ x.1 ∧ x.1 ≤ (t.col.val*H : ℕ) + 2*(H:ℤ) ∧
    ((rowIndex t * (2*(H/2)):ℕ):ℤ) - H ≤ x.2 ∧
    x.2 ≤ (rowIndex t * (2*(H/2)):ℕ) + 4*(H:ℤ) := by
  have hx' := (S.tile_mem h t x).mp hx
  have hw := (wall_width (L := L) (H := H) (by have := S.grid.size;omega)
    S.strips t.col.isLt).2
  have he : wall L H n t.col.val = (t.col.val*H:ℕ) := by rw [wall,ite_eq_left t.col.isLt]
  have hy := S.base_row h t
  have ht := (S.sizes h t).2.2.2
  unfold sizeY at ht
  have h₁ := Nat.mul_le_mul_right (H/2) (show t.low.val ≤ rowIndex t * 2 by unfold rowIndex;omega)
  have h₂ := Nat.mul_le_mul_right (H/2) (show rowIndex t * 2 ≤ t.low.val + 1 by unfold rowIndex;omega)
  rw [Nat.mul_assoc] at h₁
  rw [Nat.mul_assoc,Nat.add_mul,one_mul] at h₂
  omega

lemma coordinate_dist {x y : ℤ} {i j d a : ℕ} (ha : a ≤ H)
    (h : ((i:ℤ)-j).natAbs ≤ d)
    (hx : ((i*a:ℕ):ℤ)-H ≤ x ∧ x ≤ ((i*a:ℕ):ℤ)+4*H)
    (hy : ((j*a:ℕ):ℤ)-H ≤ y ∧ y ≤ ((j*a:ℕ):ℤ)+4*H) :
    (x-y).natAbs ≤ d*H+5*H := by
  have hi := Nat.mul_le_mul_right a (show i ≤ j+d by omega)
  have hj := Nat.mul_le_mul_right a (show j ≤ i+d by omega)
  rw [Nat.add_mul] at hi hj
  have := Nat.mul_le_mul_left d ha
  omega

lemma physical_dist {t t' : Cell n w} {x y : Site} {d : ℕ}
    (hx : x ∈ S.tile h t) (hy : y ∈ S.tile h t') (hd : linfDist t.coord t'.coord ≤ d) :
    l1Dist x y ≤ H * (2*d+10) := by
  obtain ⟨hx₁,hx₂,hx'⟩ := S.physical_box h hx
  obtain ⟨hy₁,hy₂,hy'⟩ := S.physical_box h hy
  have ht : ((t.col.val:ℤ)-t'.col.val).natAbs ≤ d ∧
      ((rowIndex t:ℤ)-rowIndex t').natAbs ≤ d := max_le_iff.mp hd
  have ha := coordinate_dist (x := x.1) (y := y.1) (H := H) le_rfl ht.1 (by omega) (by omega)
  have hb := coordinate_dist (H := H) (show 2*(H/2) ≤ H by omega) ht.2 hx' hy'
  unfold l1Dist
  rw [Nat.mul_comm H,Nat.add_mul,Nat.mul_assoc]
  omega

end Staggered.Schedule

end PerturbedThermalTriviality
