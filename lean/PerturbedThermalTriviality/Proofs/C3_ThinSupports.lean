-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_TileArms

/-!
# Support of thin vertical and horizontal pairs

Each vertical slot reaches exactly the assigned column or columns.
The selected gaps trim its longitudinal interval. Every short
horizontal factor lies on the facing top and bottom legs of the
two tiles separated by that window.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered.Schedule

open TileGeometry LegProduct

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale}
    (S : Schedule P J ℓ L H n w m) (h : Edge n w → Fin m)
    (K : LocalEvenFermHam (openSquare L) k P.r J) (b : Large P H ℓ)

noncomputable def leg (t : Cell n w) (i : Fin t.arms.card) :=
  shiftedSites (S.corner h t) ((S.layout h t b).leg i)

lemma leg_sub (t : Cell n w) (i : Fin t.arms.card) : S.leg h b t i ⊆ S.tile h t :=
  TileShift.subset _ (fun _ hx => by
    obtain ⟨hx,_⟩ := Finset.mem_filter.mp hx
    generalize (S.layout h t b).side i = s at hx
    cases s <;> exact (Finset.mem_filter.mp hx).1)

lemma band_depth (S : Schedule P J ℓ L H n w m) (b : Large P H ℓ) :
    4 * (P.r + VerticalSeam.radius P.r (ThinScale.shells ℓ)) ≤ S.gapWidth/100 :=
  ThinScale.fits b.lower b.gaps

lemma vertical_leg {t : Cell n w} {s : RectSide} (hv : vertical s) {q : Fin (w+1)}
    (hlo : t.low.val ≤ q.val) (hhi : q.val ≤ t.high.val)
    {x : Site} (hx : x ∈ S.tile h t)
    (hx' : (wall L H n (sideWall t s).val - x.1).natAbs ≤
      P.r + VerticalSeam.radius P.r (ThinScale.shells ℓ))
    (hy : S.firstRow h (sideWall t s) q ≤ x.2 ∧ x.2 ≤ S.lastRow h (sideWall t s) q) :
    ∃ i, t.armSide i = s ∧ t.armSlot i = q ∧ x ∈ S.leg h b t i := by
  have hq : q ∈ t.sideSlots s := by
    rcases hv with hv|hv <;> rw [hv,Cell.sideSlots] <;> exact Finset.mem_Icc.mpr ⟨hlo,hhi⟩
  obtain ⟨i,hi,hj⟩ := t.arm_exists s q hq
  refine ⟨i,hi,hj,?_⟩
  obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp hx
  rw [leg,TileShift.mem]
  change y ∈ tileLeg (S.sizeX t) (S.sizeY h t) (S.gapWidth / 100) (t.armSide i)
    (S.armLo h t i) (S.armHi h t i)
  have hsize := S.band_depth b
  have ht := S.gap_large b
  have hw := wall_width (by have := S.grid.size;omega : 0 < H) S.strips t.col.isLt
  have he : (S.sizeX t:ℤ) = wall L H n (t.col.val+1) - wall L H n t.col.val := by
    unfold sizeX;omega
  simp only [armLo,armHi,hi,hj,hv,↓reduceIte,tileLeg,Finset.mem_filter]
  simp only [translateSite,corner] at hx' hy
  rcases hv with hv|hv <;> rw [hv] at hx' hy ⊢ <;>
    simp [sideCollar,sideLongCoord,sideWall,hy'] at hx' hy ⊢ <;> omega

noncomputable def slimRegion (u : PairIndex n w) :=
  (S.shortened K b u.1).piece (chosen (S.heights h u.1)) (lower (S.heights h u.1) u.2)

lemma slim_sub (u : PairIndex n w) : S.slimRegion h K b u ⊆ S.region h K u :=
  (S.seam K u.1).slim_piece _ _ _

lemma slim_local {s f : Finset (Label n w m)} (hs : Disjoint s f) (hh : Paired s h) :
    Local (S.slimRegion h K b) (S.smallFrame h K s f b.lower) :=
  fun u => (S.shortened K b u.1).aligned_local (S.short_ratios K b u.1)
    ((S.aligned h K u.1 hs hh).slim (S.cutoff_le b.lower)) _

lemma thin_weight {s f : Finset (Label n w m)} (hs : Disjoint s f) (hh : Paired s h)
    (u : PairIndex n w) : LocalWeight (S.slimRegion h K b u) (S.thinPair h K s f b.lower u) := by
  obtain ⟨hu,he⟩ := S.slim_local h K b hs hh u
  exact ⟨Matrix.posSemidef_conjTranspose_mul_self _,
    isFermSupportedOn_mul_cg (isFermSupportedOn_conjTranspose hu) hu,
    isParityEven_mul (isParityEven_conjTranspose he) he⟩

lemma slim_width {u : PairIndex n w} {x : Site} (hx : x ∈ S.slimRegion h K b u) :
    x ∈ openSquare L ∧ (wall L H n u.1.val - x.1).natAbs ≤
      P.r + VerticalSeam.radius P.r (ThinScale.shells ℓ) := by
  have hz := (S.shortened K b u.1).piece_sub _ _ hx
  obtain ⟨p,hp,hx⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨hj,hX⟩ := Finset.mem_product.mp hp
  exact Finset.mem_filter.mp (StripCuts.ball_in_band K true (wall L H n) (ThinScale.shells ℓ)
    (j := u.1.val) hX (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hx)

theorem slim_legs {u : PairIndex n w} {x : Site} (hx : x ∈ S.slimRegion h K b u) :
    ∃ (j : Fin n) (i : Fin (Cell.owner j u.2).arms.card),
      adjacent u.1 j ∧ vertical ((Cell.owner j u.2).armSide i) ∧
      sideWall (Cell.owner j u.2) ((Cell.owner j u.2).armSide i) = u.1 ∧
      (Cell.owner j u.2).armSlot i = u.2 ∧ x ∈ S.leg h b (Cell.owner j u.2) i := by
  obtain ⟨hsub,hw⟩ := S.slim_width h K b hx
  have hz := S.slim_sub h K b u hx
  obtain ⟨j,hj⟩ := column_cover (by have := S.grid.size; omega : 0 < H)
    (by have := S.n_large; omega : 0 < n) hsub
  have hi : adjacent u.1 j := by
    by_contra h'
    have hd := S.remote K j u.1 (fun e => h' (Or.inl e)) (fun e => h' (Or.inr e))
    exact Finset.disjoint_left.mp hd (S.region_sub h K u hz) hj
  obtain ⟨hy₁,hy₂⟩ := S.piece_rows h K hz
  obtain ⟨ha,_,hc⟩ := S.row_range h u.1 u.2
  have ht := S.in_side_slot h u.1 j hi u.2 hj (ha.trans_le hy₁) (hy₂.trans hc)
  obtain ⟨s,hv,he⟩ : ∃ s, vertical s ∧ sideWall (Cell.owner j u.2) s = u.1 := by
    rcases hi with h'|h'
    · exact ⟨.left, Or.inl rfl, by simp [sideWall,Cell.owner_col,h']⟩
    · exact ⟨.right, Or.inr rfl, by simp [sideWall,Cell.owner_col,h']⟩
  obtain ⟨hl,hh⟩ := Cell.owner_bounds j u.2
  obtain ⟨i,hs,hq,hx⟩ := S.vertical_leg h b hv hl hh ht
    (by rw [he]; exact hw) (by rw [he];exact ⟨hy₁,hy₂⟩)
  exact ⟨j,i,hi,by rwa [hs],by rw [hs,he],hq,hx⟩

lemma horizontal_leg {t : Cell n w} {x : Site} {s : RectSide} (hx : x ∈ S.tile h t)
    (hs : (s = .bottom ∧ t.low.val ≠ 0 ∧ x.2 ≤ (S.bottomY h t:ℤ) + (S.gapWidth/100:ℕ)) ∨
      (s = .top ∧ t.high.val ≠ w ∧ (S.topY h t:ℤ) < x.2 + (S.gapWidth/100:ℕ))) :
    ∃ i, t.armSide i = s ∧ x ∈ S.leg h b t i := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  have hw := S.y_interval h t
  have ht := S.gap_large b
  have hy' := hy
  simp only [openRect,Finset.mem_product, Finset.mem_Icc] at hy'
  simp only [translateSite,corner] at hs
  rcases hs with ⟨rfl,hbot,hx⟩ | ⟨rfl,htop,hx⟩
  · obtain ⟨i,hi,_⟩ := t.arm_exists .bottom 0 (by simp [Cell.sideSlots,hbot])
    refine ⟨i,hi,?_⟩
    rw [leg,TileShift.mem]
    change y ∈ tileLeg (S.sizeX t) (S.sizeY h t) (S.gapWidth/100)
      (t.armSide i) (S.armLo h t i) (S.armHi h t i)
    simp [armLo,armHi,hi,vertical,tileLeg,sideCollar,sideLongCoord,hy]
    omega
  · obtain ⟨i,hi,_⟩ := t.arm_exists .top 0 (by simp [Cell.sideSlots,htop])
    refine ⟨i,hi,?_⟩
    rw [leg,TileShift.mem]
    change y ∈ tileLeg (S.sizeX t) (S.sizeY h t) (S.gapWidth/100)
      (t.armSide i) (S.armLo h t i) (S.armHi h t i)
    simp [armLo,armHi,hi,vertical,tileLeg,sideCollar,sideLongCoord,hy]
    unfold sizeY
    omega

theorem short_legs {e : Edge n w} (he : e ∈ windows n w) {x : Site}
    (hx : x ∈ S.shortBelt h e) :
    ∃ (t : Cell n w) (i : Fin t.arms.card),
      ((t = Cell.below e ∧ t.armSide i = .top) ∨ (t = Cell.above e ∧ t.armSide i = .bottom)) ∧
      x ∈ S.leg h b t i := by
  obtain ⟨hc,hw⟩ := Finset.mem_inter.mp hx
  have hcol := (Finset.mem_filter.mp hc).2
  have hd := (Finset.mem_filter.mp hw).2
  change (S.height h e - x.2).natAbs ≤ P.r + VerticalSeam.radius P.r (ThinScale.shells ℓ) at hd
  have hsmall := S.band_depth b
  have hbig := S.gap_large b
  obtain ⟨h₁,h₂⟩ := S.cross_height h e he
  obtain ⟨hlo,hhi⟩ := Cell.active e he
  by_cases hy : x.2 ≤ S.height h e
  · have hsize := (S.room h (Cell.below e)).2
    unfold sizeY at hsize
    have ht : x ∈ S.tile h (Cell.below e) := by
      rw [S.tile_mem,show (Cell.below e).col = e.1 from Cell.owner_col _ _]
      exact ⟨hcol,by omega⟩
    obtain ⟨i,hi,hi'⟩ := S.horizontal_leg h b ht (Or.inr ⟨rfl,by rw [hlo,Fin.val_castSucc];omega,
      by omega⟩)
    exact ⟨_,i,Or.inl ⟨rfl,hi⟩,hi'⟩
  · have hsize := (S.room h (Cell.above e)).2
    unfold sizeY at hsize
    have ht : x ∈ S.tile h (Cell.above e) := by
      rw [S.tile_mem,show (Cell.above e).col = e.1 from Cell.owner_col _ _]
      exact ⟨hcol,by omega⟩
    obtain ⟨i,hi,hi'⟩ := S.horizontal_leg h b ht (Or.inl ⟨rfl,by rw [hhi,Fin.val_succ];omega,
      by omega⟩)
    exact ⟨_,i,Or.inr ⟨rfl,hi⟩,hi'⟩

end Staggered.Schedule

end PerturbedThermalTriviality
