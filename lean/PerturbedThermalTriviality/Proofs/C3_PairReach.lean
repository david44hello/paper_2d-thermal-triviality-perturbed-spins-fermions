-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_TileIncidence

/-!
# Coarse support of the full pair operations

The full belts reach the two tiles next to their edge. The entire
vertical segment lies in the tiles assigned to its slot. These
statements also cover unshortened operations at skipped positions.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale}

def prior (D : Finset (PairIndex n w)) (F : Finset (Edge n w)) :=
  D.image charge ∪ F.image rowCharge

lemma prior_sub (D : Finset (PairIndex n w)) (F : Finset (Edge n w)) :
    prior D F ⊆ sites n w :=
  Finset.union_subset (Finset.image_mono charge (Finset.subset_univ _))
    (Finset.image_subset_iff.mpr (fun e _ => rowCharge_mem e))

lemma row_blocked {D : Finset (PairIndex n w)} {F : Finset (Edge n w)}
    {e : Edge n w} (he : ¬Clean D F e) :
    ∃ y ∈ prior D F, linfDist (rowCharge e) y ≤ 2 := by
  rcases blocked he with ⟨u,hu,hh⟩|⟨f,hf,u,h₁,h₂⟩
  · exact ⟨_,Finset.mem_union_left _ (Finset.mem_image_of_mem charge hu),(near_charge hh).trans
      (by decide)⟩
  · refine ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem rowCharge hf),
      (linfDist_triangle_b1 _ (charge u) _).trans ?_⟩
    rw [linfDist_symm_b1 (charge u)]
    exact Nat.add_le_add (near_charge h₂) (near_charge h₁)

open Classical
namespace Schedule

variable (S : Schedule P J ℓ L H n w m) (h : Edge n w → Fin m)
  (K : LocalEvenFermHam (openSquare L) k P.r J) (b : Large P H ℓ)

noncomputable def neighborhood (c : Site) (d : ℕ) :=
  (Finset.univ.filter (fun j : Cell n w => linfDist j.coord c ≤ d)).biUnion (S.tile h)

lemma mem_neighborhood {x c : Site} {d : ℕ} :
    x ∈ S.neighborhood h c d ↔ ∃ j, x ∈ S.tile h j ∧ linfDist j.coord c ≤ d := by
  simp only [neighborhood,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and]
  exact exists_congr fun _ => and_comm

lemma neighborhood_sub {c : Site} {d : ℕ} : S.neighborhood h c d ⊆ openSquare L := by
  intro x hx
  obtain ⟨t,hx,_⟩ := (S.mem_neighborhood h).mp hx
  exact S.tile_sub h t hx

lemma neighborhood_mono {c c' : Site} {d d' : ℕ} (hc : linfDist c c' + d ≤ d') :
    S.neighborhood h c d ⊆ S.neighborhood h c' d' := by
  intro x hx
  obtain ⟨t,hx,ht⟩ := (S.mem_neighborhood h).mp hx
  exact (S.mem_neighborhood h).mpr ⟨t,hx,(linfDist_triangle_b1 _ c _).trans (by omega)⟩

lemma tile_near (t : Cell n w) {c : Site} {d : ℕ} (hh : linfDist t.coord c ≤ d) :
    S.tile h t ⊆ S.neighborhood h c d :=
  fun _ hx => (S.mem_neighborhood h).mpr ⟨t,hx,hh⟩

lemma near_tile {c : Site} {d : ℕ} {t : Cell n w} {x : Site}
    (hx : x ∈ S.tile h t) (hy : x ∈ S.neighborhood h c d) : linfDist t.coord c ≤ d := by
  obtain ⟨j,hj,hh⟩ := (S.mem_neighborhood h).mp hy
  have he : t = j := by
    by_contra hn
    exact Finset.disjoint_left.mp (S.tile_disjoint h _ _ hn) hx hj
  rwa [he]

lemma region_near (u : PairIndex n w) : S.region h K u ⊆ S.neighborhood h (charge u) 1 := by
  intro x hx
  have hsub : x ∈ openSquare L := (Finset.mem_filter.mp (S.inside K u.1
    (S.region_sub h K u hx))).1
  obtain ⟨j,hj⟩ := column_cover (by have := S.grid.size;omega : 0 < H)
    (by have := S.n_large;omega : 0 < n) hsub
  have hi : adjacent u.1 j := by
    by_contra hn
    have hd := S.remote K j u.1 (fun e => hn (Or.inl e)) (fun e => hn (Or.inr e))
    exact Finset.disjoint_left.mp hd (S.region_sub h K u hx) hj
  obtain ⟨hy₁,hy₂⟩ := S.piece_rows h K hx
  obtain ⟨ha,_,hc⟩ := S.row_range h u.1 u.2
  have ht := S.in_side_slot h u.1 j hi u.2 hj (ha.trans_le hy₁) (hy₂.trans hc)
  have hu : u ∈ (Cell.owner j u.2).verticalPairs := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [Cell.owner_col]
    exact ⟨hi,rfl⟩
  exact S.tile_near h _ (Cell.near_v hu) ht

lemma belt_near {e : Edge n w} (he : e ∈ windows n w) :
    S.belt h e ⊆ S.neighborhood h (rowCharge e) 1 := by
  intro x hx
  obtain ⟨hc,hw⟩ := Finset.mem_inter.mp hx
  have hcol := (Finset.mem_filter.mp hc).2
  have hd := (Finset.mem_filter.mp hw).2
  change (S.height h e - x.2).natAbs ≤ P.r + VerticalSeam.radius P.r ⌈P.cutoff*ℓ⌉₊ at hd
  have := S.fits
  have := S.grid.space
  have := S.grid.size
  obtain ⟨h₁,h₂⟩ := S.cross_height h e he
  by_cases hy : x.2 ≤ S.height h e
  · have hsize := (S.sizes h (Cell.below e)).2.2.1
    unfold sizeY at hsize
    have hu : e ∈ (Cell.below e).horizontalPairs := Finset.mem_filter.mpr ⟨he,Or.inl rfl⟩
    apply S.tile_near h _ (Cell.near_h hu)
    rw [S.tile_mem,show (Cell.below e).col = e.1 from Cell.owner_col _ _]
    exact ⟨hcol,by omega⟩
  · have hsize := (S.sizes h (Cell.above e)).2.2.1
    unfold sizeY at hsize
    have hu : e ∈ (Cell.above e).horizontalPairs := Finset.mem_filter.mpr ⟨he,Or.inr rfl⟩
    apply S.tile_near h _ (Cell.near_h hu)
    rw [S.tile_mem,show (Cell.above e).col = e.1 from Cell.owner_col _ _]
    exact ⟨hcol,by omega⟩

lemma footprint_near {e : Edge n w} (he : e ∈ windows n w) :
    S.footprint h K e ⊆ S.neighborhood h (rowCharge e) 2 := by
  refine Finset.union_subset ((S.belt_near h he).trans (S.neighborhood_mono h
    (by rw [linfDist_self_b1]; decide))) (Finset.biUnion_subset.mpr ?_)
  intro u hu
  apply (S.region_near h K u).trans
  apply S.neighborhood_mono
  rw [linfDist_symm_b1]
  exact Nat.add_le_add (near_charge hu) le_rfl

lemma star_near (t : Cell n w) :
    S.tile h t ∪ (S.vRegion h K b t ∪ S.hRegion h t) ⊆ S.neighborhood h t.coord 2 := by
  refine Finset.union_subset (S.tile_near h t (by rw [linfDist_self_b1]; decide))
    (Finset.union_subset (Finset.biUnion_subset.mpr ?_) (Finset.biUnion_subset.mpr ?_))
  · intro i hi
    refine (S.slim_sub h K b i).trans ((S.region_near h K i).trans (S.neighborhood_mono h ?_))
    rw [linfDist_symm_b1]
    exact Nat.add_le_add (Cell.near_v hi) le_rfl
  · intro e he
    refine (S.short_sub h b e).trans ((S.belt_near h (Finset.mem_filter.mp he).1).trans
      (S.neighborhood_mono h ?_))
    rw [linfDist_symm_b1]
    exact Nat.add_le_add (Cell.near_h he) le_rfl

end Schedule
end Staggered

end PerturbedThermalTriviality
