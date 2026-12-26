-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_VerticalPairs

/-!
# Pair incidence of a horizontal operation

At most the two slots on each of the two neighboring seams can
meet a horizontal band. The short band lies in the selected gap and
misses all four. A short vertical factor can therefore be separated
from a short horizontal one without moving any weights.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale}

def touches (e : Edge n w) (u : PairIndex n w) :=
  adjacent u.1 e.1 ∧ (u.2.val = e.2.val ∨ u.2.val = e.2.val+1)

open Classical in
noncomputable def neighbors (e : Edge n w) : Finset (PairIndex n w) :=
  Finset.univ.filter (touches e)

lemma mem_neighbors {e : Edge n w} {u : PairIndex n w} :
    u ∈ neighbors e ↔ touches e u := by
  classical
  simp [neighbors]

def rowCharge (e : Edge n w) : Site := (e.1.val,((e.2.val+1)/2 : ℕ))

lemma rowCharge_mem (e : Edge n w) : rowCharge e ∈ sites n w :=
  Finset.mem_image.mpr ⟨(e.1.castSucc,e.2.castSucc), Finset.mem_univ _,rfl⟩

lemma rowCharge_inj : Set.InjOn (rowCharge (n := n) (w := w)) (windows n w) := by
  intro e he d hd h
  have hx : e.1.val % 2 = e.2.val % 2 := (Finset.mem_filter.mp he).2
  have hy : d.1.val % 2 = d.2.val % 2 := (Finset.mem_filter.mp hd).2
  simp only [rowCharge,Prod.mk.injEq,Nat.cast_inj] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext (by omega))

lemma near_charge {e : Edge n w} {u : PairIndex n w} (hu : u ∈ neighbors e) :
    linfDist (rowCharge e) (charge u) ≤ 1 := by
  obtain ⟨ha,hb⟩ := mem_neighbors.mp hu
  unfold linfDist rowCharge charge
  rcases ha with ha|ha <;> rw [ha] <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

namespace Schedule

variable (S : Schedule P J ℓ L H n w m) (h : Edge n w → Fin m)
  (K : LocalEvenFermHam (openSquare L) k P.r J)

noncomputable def shortBelt (e : Edge n w) :=
  column L H n e.1 ∩ StripCuts.band (openSquare L) false (S.height h e) P.r (ThinScale.shells ℓ)

lemma short_sub (b : Large P H ℓ) (e : Edge n w) : S.shortBelt h e ⊆ S.belt h e := by
  intro y hy
  obtain ⟨hc,hx⟩ := Finset.mem_inter.mp hy
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_inter.mpr ⟨hc, Finset.mem_filter.mpr ⟨h₁,h₂.trans ?_⟩⟩
  unfold VerticalSeam.radius
  exact Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (S.cutoff_le b.lower)) _) _

lemma side {e : Edge n w} {u : PairIndex n w} {y : Site} (hy : y ∈ S.belt h e)
    (hz : y ∈ S.region h K u) : adjacent u.1 e.1 := by
  by_contra ha
  have hd := S.remote K e.1 u.1 (fun he => ha (Or.inl he)) (fun he => ha (Or.inr he))
  exact Finset.disjoint_left.mp hd (S.region_sub h K u hz) (S.belt_sub h e hy)

lemma belt_height {e : Edge n w} {y : Site} (hy : y ∈ S.belt h e) :
    let a := S.grid.row (e.2,h e)
    (a : ℤ) - S.grid.gap ≤ y.2 ∧ y.2 ≤ (a : ℤ) + S.grid.gap := by
  have hw := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
  simp only [height, Grid.cut, AxisCut.coord,Bool.false_eq_true,↓reduceIte] at hw
  have ht := S.fits
  dsimp only
  omega

lemma incidence {e : Edge n w} {u : PairIndex n w} {y : Site} (hy : y ∈ S.belt h e)
    (hz : y ∈ S.region h K u) : u ∈ neighbors e := by
  refine mem_neighbors.mpr ⟨S.side h K hy hz,?_⟩
  let a := S.heights h u.1
  have hv := ((S.seam K u.1).piece_mem (chosen a) (lower a u.2) hz).2.2
  have hiff (d : Fin w) :
      (S.grid.row (d,a d) : ℤ) + (⌈P.a * Real.log ℓ⌉₊ : ℕ) ≤ y.2 ↔ d.val < u.2.val := by
    rw [← S.profile_iff K u.1 a d y.2,hv,mem_lower]
  obtain ⟨h₁,h₂⟩ := S.belt_height h hy
  have hf := S.fits
  have lo : e.2.val ≤ u.2.val := by
    by_contra! hlt
    let d : Fin w := ⟨u.2.val,by omega⟩
    have hh := S.grid.row_lt (a := (d,a d)) (b := (e.2,h e)) hlt
    exact (lt_irrefl u.2.val) ((hiff d).mp (by omega))
  have hi : u.2.val ≤ e.2.val+1 := by
    by_contra! hlt
    let d : Fin w := ⟨e.2.val+1,by omega⟩
    have hh := S.grid.row_lt (a := (e.2,h e)) (b := (d,a d)) (Nat.lt_succ_self _)
    have := (hiff d).mpr hlt
    omega
  omega

lemma not_incident {e : Edge n w} {u : PairIndex n w} (hu : u ∉ neighbors e) :
    Disjoint (S.belt h e) (S.region h K u) :=
  Finset.disjoint_left.mpr fun _ hy hz => hu (S.incidence h K hy hz)

lemma short_disjoint (b : Large P H ℓ) {e : Edge n w} (he : e ∈ windows n w)
    (u : PairIndex n w) : Disjoint (S.shortBelt h e) (S.region h K u) := by
  refine Finset.disjoint_left.mpr fun y hy hz => ?_
  have ha := S.side h K (S.short_sub h b e hy) hz
  have hp : present u.1 e.2 e.1 := ⟨he,ha⟩
  let a := S.heights h u.1
  have hm := mem_chosen a e.2
  rw [show a e.2 = h e from S.heights_eq h hp] at hm
  have hgap := ((S.seam K u.1).piece_mem (chosen a) (lower a u.2) hz).2.1 _ hm
  change y.2 < (S.grid.row (e.2,h e):ℤ) ∨
    (S.grid.row (e.2,h e):ℤ) + (⌈P.a * Real.log ℓ⌉₊ : ℕ) ≤ y.2 at hgap
  have hw := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
  simp only [height,Grid.cut,AxisCut.coord,Bool.false_eq_true,↓reduceIte] at hw
  have ht := ThinScale.fits b.lower b.gaps
  have := S.gap
  omega

lemma row_distance (e : Edge n w) (X : Finset Site) (hx : X ∈ (S.rowData h K e).seeds) :
    l1Dist (wall L H n e.1.val,S.height h e) ((S.rowData h K e).center X) ≤ 16*H := by
  have hc := S.row_center h K e X hx
  have hcol := S.above_sub h e (S.row_inside h K e X hx hc)
  have h₁ := (Finset.mem_filter.mp hcol).2
  have h₂ : (S.height h e - (AxisCut.center X).2).natAbs ≤ P.r :=
    AxisCut.in_band _ _ _ (S.row_subset h K e hx) hc
  have hw := wall_width (by have := S.grid.size; omega : 0 < H) S.strips e.1.isLt
  have := S.fits
  have := S.grid.space
  change l1Dist _ (AxisCut.center X) ≤ _
  unfold l1Dist
  omega

end Schedule
end Staggered

end PerturbedThermalTriviality
