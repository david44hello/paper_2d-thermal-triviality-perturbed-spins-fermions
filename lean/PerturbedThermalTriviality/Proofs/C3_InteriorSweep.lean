-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_PrepareInteriors

/-!
# Interior trials in grid order

Skip a tile within six coarse steps of a failure already recorded.
A skip performs its unsplit root and adds no charge. The terminal
condition needs only the tiles outside the final marked set.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered

open Classical

variable {L H n w m k : ℕ} {J ℓ p B ε : ℝ} {P : Scale}

noncomputable def unmarked (n w : ℕ) (C : Finset Site) :=
  Finset.univ.filter fun t : Cell n w => ¬Near C 6 t.coord

def survives (L n w : ℕ) (ε : ℝ) (C U : Finset Site) :=
  ¬DefectTree.largeCluster (sites n w) 4 (DefectTree.cutoff (openSquare L).card ε) (C ∪ U)

lemma insert_survives (L n w : ℕ) (ε : ℝ) (C : Finset Site) (x : Site) :
    survives L n w ε (insert x C) = fun U => survives L n w ε C (insert x U) := by
  funext U
  simp only [survives,Finset.insert_union,Finset.union_insert]

namespace Schedule

open PhysicalCuts TrialAssembly

variable (S : Schedule P J ℓ L H n w m) (h : Edge n w → Fin m)
    (K : LocalEvenFermHam (openSquare L) k P.r J) (s f : Finset (Label n w m))
    (b : Large P H ℓ)

def EndTiles (ε p B : ℝ) : Prop :=
  ∀ s f : Finset (Label n w m), Disjoint s f →
    ∀ h : Edge n w → Fin m, Paired s h →
    ∀ C A X, C ⊆ sites n w → unmarked n w C ⊆ A → S.Supplied h K s f b C X →
      Thinning (sites n w) p B (fun _ => 4) (survives L n w ε C) (S.stage h K b A X)

theorem sweep_tiles (hs : Disjoint s f) (hh : Paired s h)
    (hbig : TileGeometry.Layout.threshold P.r K.hJ 0 P.tileCost P.degree ≤ ℓ)
    (hp : 2*(ℓ^4)⁻¹ ≤ p) (hend : S.EndTiles K b ε p B)
    (l : List (Cell n w)) (hl : l.Nodup) (C : Finset Site) (hc : C ⊆ sites n w)
    (A : Finset (Cell n w)) (ha : ∀ t ∈ l, t ∉ A)
    (hd : ∀ t ∉ l, ¬Near C 6 t.coord → t ∈ A)
    (cap : Site → ℕ) (hcap : ∀ x, 4 ≤ cap x) (hleft : ∀ t ∈ l, 5 ≤ cap t.coord)
    (X : ClOp (openSquare L) k) (hx : S.Supplied h K s f b C X) :
    Thinning (sites n w) p B cap (survives L n w ε C) (S.stage h K b A X) := by
  induction l generalizing C A cap X with
  | nil =>
    have hu : unmarked n w C ⊆ A := fun t ht => hd t (by simp) (Finset.mem_filter.mp ht).2
    exact (hend s f hs h hh C A X hc hu hx).weaken hcap
  | cons t l ih =>
    obtain ⟨ht,hl⟩ := List.nodup_cons.mp hl
    have ha' (i) (hi : i ∈ l) := ha i (List.mem_cons_of_mem _ hi)
    have hl' (i) (hi : i ∈ l) := hleft i (List.mem_cons_of_mem _ hi)
    by_cases hn : Near C 6 t.coord
    · refine ih hl C hc A ha' ?_ cap hcap hl' X hx
      intro i hi hi'
      exact hd i (by simp [show i ≠ t by rintro rfl;contradiction,hi]) hi'
    have ha'' (i) (hi : i ∈ l) : i ∉ insert t A :=
      fun hm => (Finset.mem_insert.mp hm).elim (fun e => ht (e ▸ hi)) (ha' i hi)
    have hd' (i) (hi : i ∉ l) (hi' : ¬Near C 6 i.coord) : i ∈ insert t A := by
      by_cases h : i = t
      · subst i; exact Finset.mem_insert_self ..
      exact Finset.mem_insert_of_mem (hd i (by simp [hi,h]) hi')
    have hc' := hleft t List.mem_cons_self
    have hcap' (x : Site) : 4 ≤ spend t.coord cap x := by
      by_cases he : t.coord = x
      · subst x; simp only [spend,↓reduceIte];omega
      simpa only [spend,he,↓reduceIte,Nat.sub_zero] using hcap x
    have hleft' (i) (hi : i ∈ l) : 5 ≤ spend t.coord cap i.coord := by
      have hne : t.coord ≠ i.coord := fun he => ht (Cell.coord_injective he ▸ hi)
      simpa only [spend,hne,↓reduceIte,Nat.sub_zero] using hl' i hi
    obtain ⟨Y,hy,heq,hbad⟩ := S.supplied_trial h K s f b t hs hh hbig hx hn
    refine S.trial h K s f b t hs hh hbig hp (by omega) (ha _ List.mem_cons_self) hy heq
      (ih hl C hc _ ha'' hd' _ hcap' hleft' _ (S.supplied_scale h K s f b hx (positive_scalar b))) ?_
    rw [← insert_survives]
    exact ih hl _ (Finset.insert_subset t.coord_mem hc) _ ha''
      (fun i hi hne => hd' i hi (fun hn' => hne (hn'.mono (Finset.subset_insert _ _))))
      _ hcap' hleft' _ hbad

theorem interiors_of_end (hbig : TileGeometry.Layout.threshold P.r K.hJ 0 P.tileCost P.degree ≤ ℓ)
    (hp : 2*(ℓ^4)⁻¹ ≤ p) (hend : S.EndTiles K b ε p B) : S.Interiors K b ε p B := by
  intro s f hs _ h hh D I F Z hi hb hz
  obtain ⟨c,hc,he⟩ := S.stage_start h K s f b I (S.vprod h K s f b hs hh D (used F)ᶜ * Z)
  have hx := S.supplied_scale h K s f b (S.prepare h K s f b hs hh D I F hi hb hz) hc
  rw [he]
  have hr := S.sweep_tiles h K s f b hs hh hbig hp hend Finset.univ.toList
    (Finset.nodup_toList _) _ (prior_sub D F) ∅ (by simp) (by simp)
    (fun _ => 5) (by simp) (by simp) _ hx
  unfold survives prior at hr
  simpa only [Finset.union_assoc] using hr

end Schedule
end Staggered

end PerturbedThermalTriviality
