-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_LocalProducts

/-!
# Independent pairs outside the affected regions

Separate the vertical and horizontal thin products from the
exceptional resources. A missing vertical or horizontal label is
close to an actual failure.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered.Schedule

open LegProduct Classical

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale} (S : Schedule P J ℓ L H n w m)
  (h : Edge n w → Fin m) (K : LocalEvenFermHam (openSquare L) k P.r J)
  (s f : Finset (Label n w m)) (b : Large P H ℓ)
  (V : Finset (PairIndex n w)) (G : Finset (Edge n w))

noncomputable def slimSet := V.biUnion (S.slimRegion h K b)
noncomputable def shortSet := G.biUnion (S.shortBelt h)
noncomputable def pairSet := S.slimSet h K b V ∪ S.shortSet h G

noncomputable def vWeight := prod (S.thinPair h K s f b.lower) V.toList
noncomputable def hWeight := prod (S.shortGram h K) G.toList
noncomputable def pairsWeight := S.vWeight h K s f b V * S.hWeight h K G

lemma shortGram_local : Local (S.shortBelt h) (S.shortGram h K) := by
  intro i
  obtain ⟨hs,he,_⟩ := S.short_props h K i
  exact ⟨isFermSupportedOn_mul_cg (isFermSupportedOn_conjTranspose hs) hs,
    isParityEven_mul (isParityEven_conjTranspose he) he⟩

lemma shortGram_weight (e : Edge n w) : LocalWeight (S.shortBelt h e) (S.shortGram h K e) :=
  ⟨Matrix.posSemidef_conjTranspose_mul_self _,(S.shortGram_local h K e).1,(S.shortGram_local h K e).2⟩

lemma slim_separate (i j : PairIndex n w) (hne : i ≠ j) :
    Disjoint (S.slimRegion h K b i) (S.slimRegion h K b j) :=
  Disjoint.mono (S.slim_sub h K b i) (S.slim_sub h K b j) (S.region_disjoint h K i j hne)

include b in
lemma short_separate (i j : Edge n w) (hne : i ≠ j) :
    Disjoint (S.shortBelt h i) (S.shortBelt h j) :=
  Disjoint.mono (S.short_sub h b i) (S.short_sub h b j) (S.belts h i j hne)

lemma v_weight (hs : Disjoint s f) (hh : Paired s h) :
    LocalWeight (S.slimSet h K b V) (S.vWeight h K s f b V) :=
  LocalWeight.product (S.slim_separate h K b) (fun u =>
    ⟨(S.thin_weight h K b hs hh u).supp,(S.thin_weight h K b hs hh u).even⟩) _
    (fun i _ => (S.thin_weight h K b hs hh i).pos)

include b in
lemma h_weight : LocalWeight (S.shortSet h G) (S.hWeight h K G) :=
  LocalWeight.product (S.short_separate h b) (S.shortGram_local h K) _
    (fun e _ => (S.shortGram_weight h K e).pos)

lemma v_h_disjoint (hg : G ⊆ windows n w) : Disjoint (S.slimSet h K b V) (S.shortSet h G) := by
  rw [slimSet,shortSet,Finset.disjoint_biUnion_left]
  intro u _
  rw [Finset.disjoint_biUnion_right]
  exact fun e he => (Disjoint.mono_right (S.slim_sub h K b u)
    (S.short_disjoint h K b (hg he) u)).symm

lemma pairs_local (hs : Disjoint s f) (hh : Paired s h) (hg : G ⊆ windows n w) :
    LocalWeight (S.pairSet h K b V G) (S.pairsWeight h K s f b V G) :=
  (S.v_weight h K s f b V hs hh).mul (S.h_weight h K b G) (S.v_h_disjoint h K b V G hg)

lemma incident_eq (t : Cell n w) (hs : Disjoint s f) (hh : Paired s h) :
    S.incidentWeight h K s f b t =
      S.pairsWeight h K s f b t.verticalPairs t.horizontalPairs := by
  let T := S.verticalInput h K s f b t
  let U := S.horizontalInput h K t
  have ht : Tᴴ * T = S.vWeight h K s f b t.verticalPairs :=
    prod_gram _ (S.slim_separate h K b) (S.slim_local h K b hs hh) _ (Finset.nodup_toList _)
  have hu : Uᴴ * U = S.hWeight h K t.horizontalPairs :=
    prod_gram _ (S.short_separate h b) (S.row_local h K) _ (Finset.nodup_toList _)
  have hv := S.v_weight h K s f b t.verticalPairs hs hh
  have hh' := S.horizontal_local h K t
  have hcomm : Uᴴ * S.vWeight h K s f b t.verticalPairs =
      S.vWeight h K s f b t.verticalPairs * Uᴴ :=
    lemma_C_2_part1_disjoint_even_comm _ _ _ _ (S.no_overlap h K b t).symm
      (isFermSupportedOn_conjTranspose hh'.1) (isParityEven_conjTranspose hh'.2) hv.supp hv.even
  change (T*U)ᴴ * (T*U) = _
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Tᴴ,ht,
    ← Matrix.mul_assoc,hcomm,Matrix.mul_assoc,hu]
  rfl

lemma split_pairs (t : Cell n w) (hs : Disjoint s f) (hh : Paired s h)
    (hv : t.verticalPairs ⊆ V) (hg : t.horizontalPairs ⊆ G) :
    S.pairsWeight h K s f b V G =
      S.incidentWeight h K s f b t *
        S.pairsWeight h K s f b (V \ t.verticalPairs) (G \ t.horizontalPairs) := by
  have hv' : S.vWeight h K s f b V = S.vWeight h K s f b t.verticalPairs *
      S.vWeight h K s f b (V \ t.verticalPairs) :=
    split_prod (S.region_disjoint h K) (S.thin_local h K s f b.lower hs hh) hv
  have hg' : S.hWeight h K G = S.hWeight h K t.horizontalPairs *
      S.hWeight h K (G \ t.horizontalPairs) :=
    split_prod (S.short_separate h b) (S.shortGram_local h K) hg
  have hc := (S.v_weight h K s f b (V \ t.verticalPairs) hs hh).commute
    (S.h_weight h K b t.horizontalPairs) (S.v_h_disjoint h K b _ _ (Finset.filter_subset _ _))
  rw [S.incident_eq h K s f b t hs hh]
  unfold pairsWeight
  rw [hv',hg',Matrix.mul_assoc,← Matrix.mul_assoc (S.vWeight h K s f b (V \ t.verticalPairs)),hc]
  simp only [Matrix.mul_assoc]

structure Stock (C : Finset Site) (V : Finset (PairIndex n w)) (G : Finset (Edge n w))
    (R : Finset Site) (Z : ClOp (openSquare L) k) : Prop where
  rows : G ⊆ windows n w
  absentV : ∀ u ∉ V, Near C 3 (charge u)
  absentH : ∀ e ∈ windows n w, e ∉ G → Near C 3 (rowCharge e)
  separate : Disjoint (S.pairSet h K b V G) R
  rest : LocalProduct (S.clustered h C) R Z

variable {C R : Finset Site} {Z : ClOp (openSquare L) k}

lemma complete (t : Cell n w) (hz : S.Stock h K b C V G R Z) (ht : ¬Near C 6 t.coord) :
    t.verticalPairs ⊆ V ∧ t.horizontalPairs ⊆ G := by
  constructor
  · intro u hu
    by_contra hn
    exact ht ((hz.absentV _ hn).step (by have := Cell.near_v hu; omega))
  · intro e he
    by_contra hn
    exact ht ((hz.absentH e (Finset.mem_filter.mp he).1 hn).step
      (by have := Cell.near_h he; omega))

lemma pairSet_sub (t : Cell n w) :
    S.pairSet h K b (V \ t.verticalPairs) (G \ t.horizontalPairs) ⊆ S.pairSet h K b V G :=
  Finset.union_subset_union (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.sdiff_subset)
    (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.sdiff_subset)

lemma drop_incident (t : Cell n w) (hg : G ⊆ windows n w) :
    Disjoint (S.starRegion h K b t) (S.pairSet h K b (V \ t.verticalPairs) (G \ t.horizontalPairs)) := by
  have hg' : G \ t.horizontalPairs ⊆ windows n w := Finset.sdiff_subset.trans hg
  rw [starRegion,Finset.disjoint_union_left,Finset.disjoint_union_left,pairSet]
  refine ⟨Finset.disjoint_union_right.mpr ⟨?_,?_⟩,Finset.disjoint_union_right.mpr
    ⟨?_,S.v_h_disjoint h K b _ _ hg'⟩,Finset.disjoint_union_right.mpr
    ⟨(S.v_h_disjoint h K b _ t.horizontalPairs (Finset.filter_subset _ _)).symm,?_⟩⟩
  · rw [slimSet,Finset.disjoint_biUnion_right]
    intro u hu
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      (Finset.mem_sdiff.mp hu).2 (S.vertical_touch h K b t hx hy).1
  · rw [shortSet,Finset.disjoint_biUnion_right]
    intro e he
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      (Finset.mem_sdiff.mp he).2 (S.horizontal_touch h b t (hg' he) hx hy).1
  · rw [vRegion,slimSet,Finset.disjoint_biUnion_left]
    intro i hi
    rw [Finset.disjoint_biUnion_right]
    exact fun j hj => S.slim_separate h K b _ _ (by
      rintro rfl;exact (Finset.mem_sdiff.mp hj).2 hi)
  · rw [hRegion,shortSet,Finset.disjoint_biUnion_left]
    intro i hi
    rw [Finset.disjoint_biUnion_right]
    exact fun j hj => S.short_separate h b _ _ (by
      rintro rfl;exact (Finset.mem_sdiff.mp hj).2 hi)

def Supplied (C : Finset Site) (X : ClOp (openSquare L) k) :=
  ∃ V G R Z, S.Stock h K b C V G R Z ∧ X = S.pairsWeight h K s f b V G * Z

variable {X : ClOp (openSquare L) k}

lemma supplied_scale (hx : S.Supplied h K s f b C X) {c : ℝ} (hc : 0 ≤ c) :
    S.Supplied h K s f b C ((c:ℂ) • X) := by
  obtain ⟨V,G,R,Z,hz,rfl⟩ := hx
  exact ⟨V,G,R,_,{hz with rest := hz.rest.scale hc},by rw [Matrix.mul_smul]⟩

lemma supplied_trial (t : Cell n w) (hs : Disjoint s f) (hh : Paired s h)
    (hbig : TileGeometry.Layout.threshold P.r K.hJ 0 P.tileCost P.degree ≤ ℓ)
    (hx : S.Supplied h K s f b C X) (ht : ¬Near C 6 t.coord) :
    ∃ Y, Spectator (S.starRegion h K b t) Y ∧ X = S.incidentWeight h K s f b t * Y ∧
      S.Supplied h K s f b (insert t.coord C) (S.interiorBad h K s f b t * Y) := by
  obtain ⟨A,B,R,Z,hz,rfl⟩ := hx
  obtain ⟨hv,hg⟩ := S.complete h K b A B t hz ht
  let A' := A \ t.verticalPairs
  let B' := B \ t.horizontalPairs
  let T := S.pairsWeight h K s f b A' B'
  let M := S.interiorBad h K s f b t
  let R' := S.starRegion h K b t
  have hT : LocalWeight (S.pairSet h K b A' B') T :=
    S.pairs_local h K s f b _ _ hs hh (Finset.sdiff_subset.trans hz.rows)
  have htr : Disjoint (S.pairSet h K b A' B') R :=
    Disjoint.mono_left (S.pairSet_sub h K b A B t) hz.separate
  have hsr : Disjoint R' R :=
    Disjoint.mono_left (S.star_near h K b t) (S.away_cluster h hz.rest ht)
  have hst : Disjoint R' (S.pairSet h K b A' B') := S.drop_incident h K b A B t hz.rows
  have hm : LocalWeight R' M := S.bad_weight h K s f b t hs hh hbig
  have hm' : S.clustered h (insert t.coord C) R' :=
    ⟨_,Finset.mem_insert_self ..,(S.star_near h K b t).trans (S.neighborhood_mono h
      (by rw [linfDist_self_b1];decide))⟩
  have hC := Finset.subset_insert t.coord C
  have hZ := (LocalProduct.atom hm' hm).mul (hz.rest.mono
    (fun _ => S.clustered_mono h hC)) hsr
  refine ⟨T*Z,(hT.mul hz.rest.weight htr).spectator
    (Finset.disjoint_union_right.mpr ⟨hst,hsr⟩),?_,A',B',R' ∪ R,M*Z,
    ⟨Finset.sdiff_subset.trans hz.rows,?_,?_,Finset.disjoint_union_right.mpr ⟨hst.symm,htr⟩,hZ⟩,?_⟩
  · rw [S.split_pairs h K s f b A B t hs hh hv hg,Matrix.mul_assoc]
  · intro i hi
    by_cases ha : i ∈ A
    · have he : i ∈ t.verticalPairs := by
        by_contra hn;exact hi (Finset.mem_sdiff.mpr ⟨ha,hn⟩)
      refine ⟨_,Finset.mem_insert_self ..,?_⟩
      rw [linfDist_symm_b1]; exact (Cell.near_v he).trans (by decide)
    exact (hz.absentV i ha).mono hC
  · intro e he he'
    by_cases hg : e ∈ B
    · have hh' : e ∈ t.horizontalPairs := by
        by_contra hn; exact he' (Finset.mem_sdiff.mpr ⟨hg,hn⟩)
      refine ⟨_,Finset.mem_insert_self ..,?_⟩
      rw [linfDist_symm_b1]; exact (Cell.near_h hh').trans (by decide)
    exact (hz.absentH e he hg).mono hC
  · change M * (T*Z) = T * (M*Z)
    rw [← Matrix.mul_assoc,hm.commute hT hst,Matrix.mul_assoc]

end Staggered.Schedule

end PerturbedThermalTriviality
