-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_ThinSupports

/-!
# Terms of the Hamiltonian after the two cut schedules

An interaction is retained precisely when its declared set lies in a
single tile. In particular the empty-set term is never cut.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered.Schedule

open AxisCut Classical

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale} (S : Schedule P J ℓ L H n w m)
    (h : Edge n w → Fin m) (K : LocalEvenFermHam (openSquare L) k P.r J)

lemma horizontal_side (t : Cell n w) (e : Edge n w) (he : e ∈ windows n w)
    (hc : e.1 = t.col) :
    S.height h e ≤ S.bottomY h t ∨ (S.topY h t:ℤ) ≤ S.height h e := by
  have hp : e.1.val%2 = e.2.val%2 := (Finset.mem_filter.mp he).2
  rw [hc] at hp
  have hab : e.2.val < t.low.val ∨ t.high.val ≤ e.2.val := by
    have := t.top
    have hh := t.high_iff e.2.succ
    rw [Fin.val_succ] at hh
    omega
  have hh : S.height h e = S.ordinate h t.col (e.2.val+1) := by
    rw [ordinate,Grid.level_inner,← hc]
    rfl
  rw [hh,bottomY,topY]
  rcases hab with hle|hle
  · left; exact_mod_cast (S.grid.level_mono (fun y => h (t.col,y)) S.width_fits
      (Nat.succ_le_of_lt hle) (by omega) :
      S.ordinate h t.col (e.2.val+1) ≤ S.ordinate h t.col t.low.val)
  · right; exact_mod_cast (S.grid.level_mono (fun y => h (t.col,y)) S.width_fits
      (Nat.succ_le_succ hle) (by omega) :
      S.ordinate h t.col (t.high.val+1) ≤ S.ordinate h t.col (e.2.val+1))

include S in
lemma vertical_side (i : Fin n) (j : ℕ) (hj : j ≤ n) :
    wall L H n j ≤ wall L H n i.val ∨ wall L H n (i.val+1) ≤ wall L H n j := by
  rcases le_or_gt j i.val with h|h
  · left
    rcases h.eq_or_lt with h|h
    · rw [h]
    · have := wall_separated S.strips h i.isLt.le
      omega
  · right
    rcases Nat.eq_or_lt_of_le (show i.val+1 ≤ j from h) with h|h
    · rw [h]
    · have := wall_separated S.strips h hj
      omega

noncomputable def finalHam := S.cutSystem h K (windows n w)

lemma keeps (t : Cell n w) {X : Finset Site} (hx : X ⊆ S.tile h t) :
    (S.finalHam h K).h X = K.h X := by
  have hc := hx.trans (S.tile_column h t)
  have hn : ¬ ∃ e ∈ windows n w, S.straddles h e X := by
    rintro ⟨e,he,hsub,⟨y,hy,hy'⟩,z,hz,hz'⟩
    have he' : e.1 = t.col := by
      by_contra hn
      exact Finset.disjoint_left.mp (column_disjoint S.strips hn) (hsub hy) (hc hy)
    have hle : y.2 ≤ S.height h e := hy'
    have hgt : S.height h e < z.2 := hz'
    have := ((S.tile_mem h t _).mp (hx hy)).2
    have := ((S.tile_mem h t _).mp (hx hz)).2
    have := S.horizontal_side h t e he he'
    omega
  have hv : ¬ ∃ j < n+1, crosses true (wall L H n j) X := by
    rintro ⟨j,hj,⟨y,hy,hy'⟩,z,hz,hz'⟩
    have hle : y.1 ≤ wall L H n j := hy'
    have hgt : wall L H n j < z.1 := hz'
    have := (Finset.mem_filter.mp (hc hy)).2
    have := (Finset.mem_filter.mp (hc hz)).2
    have := S.vertical_side t.col j (by omega)
    omega
  rw [finalHam,S.cut_terms,ite_eq_right hn,stripsHam,StripCuts.terms,ite_eq_right hv]

lemma bottom_window (t : Cell n w) (h₀ : t.low.val ≠ 0) :
    ∃ e ∈ windows n w, e.1 = t.col ∧ S.height h e = S.bottomY h t := by
  let j : Fin w := ⟨t.low.val-1,by omega⟩
  have hj : j.val+1 = t.low.val := by dsimp [j];omega
  refine ⟨(t.col,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,(t.bottom.resolve_left h₀).symm⟩,
    rfl,?_⟩
  rw [bottomY,ordinate,← hj,Grid.level_inner]
  rfl

lemma top_window (t : Cell n w) (h₀ : t.high.val ≠ w) :
    ∃ e ∈ windows n w, e.1 = t.col ∧ S.height h e = S.topY h t := by
  let j : Fin w := ⟨t.high.val,by omega⟩
  refine ⟨(t.col,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,(t.top.1.resolve_left h₀).symm⟩,
    rfl,?_⟩
  rw [topY,ordinate,show t.high.val = j.val from rfl,Grid.level_inner]
  rfl

theorem tile_isolated (t : Cell n w) :
    ActiveRegion.Isolated (S.finalHam h K) (S.tile h t) := by
  intro X hn
  by_cases hd : Disjoint X (S.tile h t)
  · exact Or.inr hd
  obtain ⟨y,hy,ht⟩ := Finset.not_disjoint_iff.mp hd
  have hsub := (S.old_column h K (windows n w) t.col X hn).resolve_right
    (fun h' => Finset.disjoint_left.mp h' hy (S.tile_column h t ht))
  have hno (e) (he : e ∈ windows n w) (hc : e.1 = t.col) :
      ¬crosses false (S.height h e) X := by
    intro hcross
    apply hn
    rw [finalHam,S.cut_terms]
    exact ite_eq_left ⟨e,he,by rw [straddles,hc];exact ⟨hsub,hcross⟩⟩
  have hy' := ((S.tile_mem h t y).mp ht).2
  refine Or.inl fun z hz => (S.tile_mem h t z).mpr ⟨(Finset.mem_filter.mp (hsub hz)).2,?_,?_⟩
  have hmem := (Finset.mem_filter.mp (hsub hz)).1
  simp only [openSquare,openRect,Finset.mem_product,Finset.mem_Icc] at hmem
  · by_cases h₀ : t.low.val = 0
    · rw [bottomY,ordinate,h₀,Grid.level_zero];omega
    obtain ⟨e,he,hc,heq⟩ := S.bottom_window h t h₀
    have hh := hno e he hc
    rw [heq] at hh
    exact lt_of_not_ge fun h' => hh ⟨⟨z,hz,h'⟩,y,hy,hy'.1⟩
  · by_cases h₀ : t.high.val = w
    · rw [topY,ordinate,h₀,Grid.level_end]
      have hmem := (Finset.mem_filter.mp (hsub hz)).1
      simp only [openSquare,openRect,Finset.mem_product,Finset.mem_Icc] at hmem
      exact hmem.2.2
    obtain ⟨e,he,hc,heq⟩ := S.top_window h t h₀
    have hh := hno e he hc
    rw [heq] at hh
    exact le_of_not_gt fun h' => hh ⟨⟨y,hy,hy'.2⟩,z,hz,h'⟩

theorem whole_term (X : Finset Site) :
    (S.finalHam h K).h X = if ∃ t, X ⊆ S.tile h t then K.h X else 0 := by
  split
  · rename_i ht
    obtain ⟨t,ht⟩ := ht
    exact S.keeps h K t ht
  · rename_i ht
    by_contra hn
    have h₁ : 0 < L := by have := S.grid.size; have := S.grid.large; omega
    have hmem : (1,1) ∈ openSquare L := by
      simp only [openSquare,openRect,Finset.mem_product,Finset.mem_Icc];omega
    by_cases hem : X = ∅
    · obtain ⟨t,_,_⟩ := Finset.mem_biUnion.mp (show (1,1) ∈
        Finset.univ.biUnion (S.tile h) by rwa [S.partition h])
      exact ht ⟨t,by simp [hem]⟩
    obtain ⟨x,hx⟩ := Finset.ne_empty_iff_nonempty.mp hem
    have hsub := (S.finalHam h K).h_sub X hn hx
    rw [← S.partition h] at hsub
    obtain ⟨t,_,hy⟩ := Finset.mem_biUnion.mp hsub
    exact ht ⟨t,(S.tile_isolated h K t X hn).resolve_right
      (fun hd => Finset.disjoint_left.mp hd hx hy)⟩

end Staggered.Schedule

end PerturbedThermalTriviality
