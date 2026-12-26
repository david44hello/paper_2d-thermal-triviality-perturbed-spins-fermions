-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_InteriorSweep
public import PerturbedThermalTriviality.Proofs.C3_OuterCircuit

/-!
# Instruments on the final unmarked tiles

The inputs to these instruments have support outside each tested
core. Absorb all other output congruences before running the
instruments. The outer circuit is applied last.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered.Schedule

open LegProduct PhysicalCuts Classical TileGeometry

variable {L H n w m k : ℕ} {J ℓ p B ε q δ : ℝ} {P : Scale} (S : Schedule P J ℓ L H n w m)
  (h : Edge n w → Fin m) (K : LocalEvenFermHam (openSquare L) k P.r J)
  (s f : Finset (Label n w m)) (b : Large P H ℓ)

def Tested (q δ p : ℝ) :=
  ∀ (h : Edge n w → Fin m) (t : Cell n w),
    (S.layout h t b).Eligible (S.corner h t) K (S.tile_sub h t) ℓ P.degree q δ p

variable (test : S.Tested K b q δ p)

noncomputable def instrument (test : S.Tested K b q δ p) (t : Cell n w) :=
  (S.layout h t b).device (S.corner h t) K (S.tile_sub h t) (test h t) t.coord

lemma distinct {l : List (Cell n w)} (hl : l.Nodup) :
    (l.map (S.instrument h K b test)).Pairwise ContactTile.Separate := by
  rw [List.pairwise_map]
  exact hl.imp fun {i j} hn => ⟨fun he => hn (Cell.coord_injective he),S.tile_disjoint h i j hn⟩

lemma instrument_run (l : List (Cell n w)) (hl : l.Nodup) {R : ClOp (openSquare L) k}
    (hr : R.PosSemidef) (he : IsParityEven R) (hs : ∀ t ∈ l, (S.instrument h K b test t).Ready R) :
    ContactTile.run (l.map (S.instrument h K b test)) R =
      congruence (prod (S.innerOutput h K b) l) R := by
  induction l with
  | nil => simp [ContactTile.run,prod,congruence]
  | cons t l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hl
    let A := S.instrument h K b test t
    let L' := l.map (S.instrument h K b test)
    have hs' (i) (hi : i ∈ l) := hs i (List.mem_cons_of_mem _ hi)
    have hh (B) (hb : B ∈ L') : B.Ready R := by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
      exact hs' i hi
    have hd (B) (hb : B ∈ L') : Disjoint A.T B.T := by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
      exact S.tile_disjoint h t i (by rintro rfl;contradiction)
    have hy := A.run_ready L' (hs t List.mem_cons_self) hd
    have ey := (ContactTile.run_positive L' (S.distinct h K b test hl) hr he hh).2
    have ha : A.act A.W (ContactTile.run L' R) = S.innerOutput h K b t *
        ContactTile.run L' R * (S.innerOutput h K b t)ᴴ :=
      (S.layout h t b).device_action (S.corner h t) K (S.tile_sub h t) (test h t) t.coord hy ey
    change A.act A.W (ContactTile.run L' R) = _
    rw [ha,show ContactTile.run L' R = _ from ih hl hs']
    simp only [prod,congruence,LinearMap.coe_mk,AddHom.coe_mk,List.foldr_cons,
      Matrix.conjTranspose_mul,Matrix.mul_assoc]

noncomputable def coreSites (t : Cell n w) :=
  shiftedSites (S.corner h t) (S.layout h t b).core

lemma core_ports (t : Cell n w) :
    S.coreSites h b t ⊆ S.tile h t \ S.ports h b t := by
  let A := S.layout h t b
  let u := S.corner h t
  intro x hx
  refine Finset.mem_sdiff.mpr ⟨A.core_sub u hx,?_⟩
  intro hp
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
  have hB : x ∈ shiftedSites u (A.notch i) := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
    apply (TileShift.mem u _).mpr
    exact mem_enlarge.mpr ⟨(TileShift.mem u _).mp (A.core_sub u hx),y,hy,by simp [linfDist]⟩
  exact (Finset.mem_sdiff.mp (A.notch_collar u i hB)).2 hx

lemma pairs_outside (t : Cell n w) {V G} (hg : G ⊆ windows n w) :
    S.pairSet h K b V G ⊆ openSquare L \ S.coreSites h b t := by
  intro x hx
  rcases Finset.mem_union.mp hx with hv|hg'
  · obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp hv
    refine Finset.mem_sdiff.mpr ⟨(S.slim_width h K b hu).1,?_⟩
    intro hh
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp (S.core_ports h b t hh)
    exact hn (S.vertical_touch h K b t ht hu).2
  · obtain ⟨e,he,hu⟩ := Finset.mem_biUnion.mp hg'
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).1,?_⟩
    intro hh
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp (S.core_ports h b t hh)
    exact hn (S.horizontal_touch h b t (hg he) ht hu).2

lemma supplied_weight (hs : Disjoint s f) (hh : Paired s h) {C X}
    (hx : S.Supplied h K s f b C X) (t : Cell n w) (ht : t ∈ unmarked n w C) :
    LocalWeight (openSquare L \ S.coreSites h b t) X := by
  obtain ⟨V,G,R,Z,hz,rfl⟩ := hx
  have hd := S.away_cluster h hz.rest (Finset.mem_filter.mp ht).2
  have hsub : R ⊆ openSquare L :=
    hz.rest.covered (by rintro _ ⟨y,_,hy⟩;exact hy.trans (S.neighborhood_sub h))
  refine ((S.pairs_local h K s f b V G hs hh hz.rows).mul hz.rest.weight hz.separate).extend
    (Finset.union_subset (S.pairs_outside h K b t hz.rows) ?_)
  intro x hx
  refine Finset.mem_sdiff.mpr ⟨hsub hx,fun hh => Finset.disjoint_left.mp hd ?_ hx⟩
  exact S.tile_near h t (by rw [linfDist_self_b1];decide) (Finset.mem_sdiff.mp (S.core_ports h b t hh)).1

noncomputable def markedPanel (A : Finset (Cell n w)) (C : Finset Site) :=
  prod (S.panel h K b A) (Finset.univ \ unmarked n w C).toList

noncomputable def beforeTest (A : Finset (Cell n w)) (C : Finset Site) :=
  congruence (S.markedPanel h K b A C)

lemma before_weight (hs : Disjoint s f) (hh : Paired s h) {A C X}
    (hx : S.Supplied h K s f b C X) :
    (S.beforeTest h K b A C X).PosSemidef ∧ IsParityEven (S.beforeTest h K b A C X) ∧
    ∀ t ∈ unmarked n w C, IsFermSupportedOn (openSquare L \ S.coreSites h b t)
      (S.beforeTest h K b A C X) := by
  have hw : X.PosSemidef ∧ IsParityEven X := by
    obtain ⟨V,G,R,Z,hz,rfl⟩ := hx
    have h' := (S.pairs_local h K s f b V G hs hh hz.rows).mul hz.rest.weight hz.separate
    exact ⟨h'.pos,h'.even⟩
  let M := S.markedPanel h K b A C
  have hm := prod_local _ (S.panel_local h K b A) (Finset.univ \ unmarked n w C).toList
  rw [Finset.toList_toFinset] at hm
  change IsFermSupportedOn ((Finset.univ \ unmarked n w C).biUnion (S.tile h)) M ∧
    IsParityEven M at hm
  simp only [beforeTest,congruence,LinearMap.coe_mk,AddHom.coe_mk]
  refine ⟨hw.1.mul_mul_conjTranspose_same M,isParityEven_mul (isParityEven_mul hm.2 hw.2)
    (isParityEven_conjTranspose hm.2),?_⟩
  intro t ht
  have hsub : IsFermSupportedOn (openSquare L \ S.coreSites h b t) M := by
    refine isFermSupportedOn_mono (Finset.biUnion_subset.mpr ?_) hm.1
    intro i hi x hxi
    have hn : i ≠ t := by rintro rfl;exact (Finset.mem_sdiff.mp hi).2 ht
    exact Finset.mem_sdiff.mpr ⟨S.tile_sub h i hxi,fun ht' =>
      Finset.disjoint_left.mp (S.tile_disjoint h i t hn) hxi
        (Finset.mem_sdiff.mp (S.core_ports h b t ht')).1⟩
  exact isFermSupportedOn_mul_cg (isFermSupportedOn_mul_cg hsub
    (S.supplied_weight h K s f b hs hh hx t ht).supp) (isFermSupportedOn_conjTranspose hsub)

noncomputable def instruments (test : S.Tested K b q δ p) (C : Finset Site) :=
  (unmarked n w C).toList.map (S.instrument h K b test)

theorem stage_run (hs : Disjoint s f) (hh : Paired s h) {A C X}
    (ha : unmarked n w C ⊆ A) (hx : S.Supplied h K s f b C X)
    (test : S.Tested K b q δ p) :
    let U := S.rotation h K (windows n w)
    S.stage h K b A X = U * ContactTile.run (S.instruments h K b test C)
      (S.beforeTest h K b A C X) * Uᴴ := by
  intro U
  let D := unmarked n w C
  have hm : S.panels h K b A = prod (S.innerOutput h K b) D.toList *
      S.markedPanel h K b A C := by
    have he : prod (S.panel h K b A) D.toList = prod (S.innerOutput h K b) D.toList :=
      foldr_mul_congr_b1 _ _ _ fun i hi => ite_eq_left (ha (Finset.mem_toList.mp hi))
    rw [panels,split_prod (S.tile_disjoint h) (S.panel_local h K b A) (Finset.subset_univ D),he]
    rfl
  obtain ⟨hp,he,hr⟩ := S.before_weight h K s f b (A := A) hs hh hx
  have hi := S.instrument_run h K b test D.toList (Finset.nodup_toList _) hp he
    (fun i hi => hr i (Finset.mem_toList.mp hi))
  rw [stage,hm,show ContactTile.run (S.instruments h K b test C)
    (S.beforeTest h K b A C X) = _ from hi]
  simp only [U,beforeTest,congruence,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- The remaining target is a local circuit and resource realization
for each surviving positive instrument outcome. -/
def Leaves (test : S.Tested K b q δ p) (ε B : ℝ) : Prop :=
  ∀ s f : Finset (Label n w m), Disjoint s f →
    ∀ h : Edge n w → Fin m, Paired s h →
    ∀ C A X, C ⊆ sites n w → unmarked n w C ⊆ A → S.Supplied h K s f b C X →
    ∀ U Y, ContactTile.Outcome (S.instruments h K b test C) (S.beforeTest h K b A C X) U Y →
      survives L n w ε C U → 0 < Y.trace.re →
      let V := S.rotation h K (windows n w)
      LocalLeaf B (V * Y * Vᴴ)

theorem end_of_leaves (hL : S.Leaves K b test ε B) : S.EndTiles K b ε p B := by
  intro s f hs h hh C A X hc ha hx
  obtain ⟨hr,he,hw⟩ := S.before_weight h K s f b (A := A) hs hh hx
  have hrun := S.stage_run h K s f b hs hh ha hx test
  rw [hrun]
  refine Thinning.rotated _ (S.distinct h K b test (Finset.nodup_toList _))
    hr he ?_ (fun _ _ => by decide) (S.rotation_unitary h K _) (hL s f hs h hh C A X hc ha hx)
  intro T hT
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hT
  exact hw t (Finset.mem_toList.mp ht)

end Staggered.Schedule

end PerturbedThermalTriviality
