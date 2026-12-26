-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_TilePartition

/-!
# Intervals on the left and right sides of each physical tile

A selected gap removes its entire block of rows. The outside of the
square is left untrimmed. The remaining intervals have the correct
separation from one another and from each incident horizontal leg.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered.Schedule

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale} (S : Schedule P J ℓ L H n w m)
  (h : Edge n w → Fin m)

lemma gap_small : 8 * S.gapWidth ≤ H := by
  have := S.grid.space
  have := S.width_fits
  omega

lemma gap_large (b : Large P H ℓ) : 100 ≤ S.gapWidth := by
  have h := ThinScale.log_large b.lower
  have ha := b.gaps
  unfold ThinScale.minimum at ha
  have hh : 100 ≤ P.a * Real.log ℓ := by
    have hr := Nat.cast_nonneg (α := ℝ) P.r
    nlinarith
  exact_mod_cast hh.trans (Nat.le_ceil _)

lemma room (t : Cell n w) : S.gapWidth ≤ S.sizeX t ∧ S.gapWidth ≤ S.sizeY h t := by
  have := S.gap_small
  have := S.sizes h t
  omega

lemma aspect (t : Cell n w) :
    ((3:ℝ)⁻¹ * H ≤ S.sizeX t ∧ (S.sizeX t:ℝ) ≤ 3*H) ∧
    ((3:ℝ)⁻¹ * H ≤ S.sizeY h t ∧ (S.sizeY h t:ℝ) ≤ 3*H) := by
  obtain ⟨h1,h2,h3,h4⟩ := S.sizes h t
  have hx : (H:ℝ) ≤ 3 * S.sizeX t := by exact_mod_cast (show H ≤ 3*S.sizeX t by omega)
  have hy : (H:ℝ) ≤ 3 * S.sizeY h t := by exact_mod_cast h3
  exact ⟨⟨by linarith,by exact_mod_cast (show S.sizeX t ≤ 3*H by omega)⟩,
    ⟨by linarith,by exact_mod_cast h4⟩⟩

noncomputable def firstRow (i : Fin (n+1)) (q : Fin (w+1)) : ℤ :=
  S.seamY h i q.val +
    (if q.val = 0 then (1:ℤ) else (S.gapWidth:ℤ) - (S.gapWidth/2:ℕ))

noncomputable def lastRow (i : Fin (n+1)) (q : Fin (w+1)) : ℤ :=
  (S.seamY h i (q.val+1):ℤ) -
    (if q.val = w then (0:ℤ) else ((S.gapWidth/2:ℕ):ℤ) + 1)

lemma row_range (i : Fin (n+1)) (q : Fin (w+1)) :
    S.seamY h i q.val < S.firstRow h i q ∧
    S.firstRow h i q ≤ S.lastRow h i q ∧
    S.lastRow h i q ≤ S.seamY h i (q.val+1) := by
  have hb : 0 < S.gapWidth := S.gap
  have h₁ := S.grid.level_lt (S.heights h i) S.width_fits (j := q.val+1)
    (Nat.lt_succ_self q.val) q.isLt
  have h₂ := S.gap_small
  have h₃ := S.grid.size
  unfold firstRow lastRow seamY
  split_ifs <;> omega

lemma row_order (i : Fin (n+1)) {q q' : Fin (w+1)} (hqq : q.val < q'.val) :
    S.lastRow h i q + (S.gapWidth:ℤ) < S.firstRow h i q' := by
  have h₁ : S.seamY h i (q.val+1) ≤ S.seamY h i q'.val :=
    S.grid.level_mono _ S.width_fits (Nat.succ_le_of_lt hqq) (by omega)
  unfold lastRow firstRow
  split_ifs <;> omega

lemma row_fit {i : Fin (n+1)} {t : Cell n w} {q : Fin (w+1)}
    (hi : adjacent i t.col) (hlo : t.low.val ≤ q.val) (hhi : q.val ≤ t.high.val) :
    let lo := S.firstRow h i q - S.bottomY h t
    let up := S.lastRow h i q - S.bottomY h t
    (1 ≤ lo ∧ lo ≤ up ∧ up ≤ S.sizeY h t) ∧
    (t.low.val ≠ 0 → (S.gapWidth/2:ℕ) ≤ lo) ∧
    (t.high.val ≠ w → up + (S.gapWidth/2:ℕ) ≤ S.sizeY h t) := by
  have h₁ : S.seamY h i t.low.val ≤ S.seamY h i q.val :=
    S.grid.level_mono _ S.width_fits hlo (by omega)
  have h₂ : S.seamY h i (q.val+1) ≤ S.seamY h i (t.high.val+1) :=
    S.grid.level_mono _ S.width_fits (Nat.succ_le_succ hhi) (by omega)
  rw [(S.same_ends h hi).1] at h₁
  rw [(S.same_ends h hi).2] at h₂
  obtain ⟨ha,hb,hc⟩ := S.row_range h i q
  have ht := S.y_interval h t
  dsimp only [sizeY]
  refine ⟨by omega,?_,?_⟩
  · intro hl
    unfold firstRow
    split <;> omega
  · intro hh
    unfold lastRow
    split <;> omega

lemma piece_rows (K : LocalEvenFermHam (openSquare L) k P.r J)
    {u : PairIndex n w} {y : Site} (hy : y ∈ S.region h K u) :
    S.firstRow h u.1 u.2 ≤ y.2 ∧ y.2 ≤ S.lastRow h u.1 u.2 := by
  let i := u.1
  let q := u.2
  let a := S.heights h i
  obtain ⟨hz,hd,hv⟩ := (S.seam K i).piece_mem (chosen a) (lower a q) hy
  have hy' := (Finset.mem_filter.mp (S.inside K i hz)).1
  simp only [openSquare,openRect,Finset.mem_product,Finset.mem_Icc] at hy'
  have hiff (d : Fin w) : (S.grid.row (d,a d):ℤ) + S.gapWidth ≤ y.2 ↔ d.val < q.val := by
    exact (S.profile_iff K i a d y.2).symm.trans (by rw [hv]; exact mem_lower a q d)
  change S.firstRow h i q ≤ y.2 ∧ y.2 ≤ S.lastRow h i q
  unfold firstRow lastRow seamY
  constructor
  · split
    · rename_i hq
      rw [hq,Grid.level_zero]; omega
    · let d : Fin w := ⟨q.val-1,by omega⟩
      have hd' : q.val = d.val+1 := by dsimp [d];omega
      have hh := (hiff d).mpr (by omega)
      rw [hd',Grid.level_inner,Grid.cut]
      unfold a at hh
      omega
  · split
    · rename_i hq
      rw [hq,Grid.level_end];omega
    · let d : Fin w := ⟨q.val,by omega⟩
      have he := hd (d,a d) (mem_chosen a d)
      change y.2 < (S.grid.row (d,a d):ℤ) ∨ (S.grid.row (d,a d):ℤ) + S.gapWidth ≤ y.2 at he
      have hh := he.resolve_right (mt (hiff d).mp (lt_irrefl q.val))
      rw [show q.val = d.val from rfl,Grid.level_inner,Grid.cut]
      unfold a at hh
      omega

end Staggered.Schedule

end PerturbedThermalTriviality
