-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_RowRemainder

/-!
# Preparing the interior sweep

Execute the pending horizontal operations on the exceptional weight.
A free vertical slot meets none of them, and the independent horizontal
pairs occupy disjoint belts.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered.Schedule

open LegProduct PhysicalCuts Classical

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale} (S : Schedule P J ℓ L H n w m)
    (h : Edge n w → Fin m) (K : LocalEvenFermHam (openSquare L) k P.r J)
    (s f : Finset (Label n w m)) (b : Large P H ℓ) (hs : Disjoint s f) (hh : Paired s h)
    (D : Finset (PairIndex n w)) (I F : Finset (Edge n w))

noncomputable def vRest := (absorbed D I F).biUnion (S.region h K)

def independent (I F : Finset (Edge n w)) := (windows n w \ I) \ F

lemma independent_sub : independent I F ⊆ windows n w :=
  Finset.sdiff_subset.trans Finset.sdiff_subset

lemma rest_apart : Disjoint (S.vRest h K D I F) (S.rowRemainder F h K) := by
  rw [vRest,rowRemainder,Finset.disjoint_biUnion_left]
  intro i hi
  have hn := Finset.mem_compl.mp (Finset.mem_sdiff.mp hi).1
  rw [Finset.disjoint_biUnion_right]
  exact fun e he => (S.remote_pair h K (fun hh => hn (Finset.mem_biUnion.mpr ⟨e,he,hh⟩))).symm

include b in
lemma good_apart : Disjoint (S.shortSet h (independent I F)) (S.vRest h K D I F) := by
  rw [shortSet,vRest,Finset.disjoint_biUnion_left]
  intro e he
  rw [Finset.disjoint_biUnion_right]
  exact fun i _ => S.short_disjoint h K b (independent_sub I F he) i

lemma independent_apart :
    Disjoint (S.pairSet h K b (freePairs D I F) (independent I F))
      (I.biUnion (S.belt h) ∪ (S.vRest h K D I F ∪ S.rowRemainder F h K)) := by
  rw [pairSet,Finset.disjoint_union_left,Finset.disjoint_union_right,
    Finset.disjoint_union_right,Finset.disjoint_union_right,Finset.disjoint_union_right]
  refine ⟨⟨?_,?_,?_⟩,?_,S.good_apart h K b D I F,?_⟩
  · rw [slimSet,Finset.disjoint_biUnion_left]
    intro u hu
    rw [Finset.disjoint_biUnion_right]
    intro e he
    have hn := (free_far D I F hu).2.2
    exact Disjoint.mono_left (S.slim_sub h K b u)
      (S.not_incident h K (fun hi => hn (Finset.mem_biUnion.mpr ⟨e,he,hi⟩))).symm
  · rw [slimSet,vRest,Finset.disjoint_biUnion_left]
    intro i hi
    rw [Finset.disjoint_biUnion_right]
    exact fun j hj => Disjoint.mono_left (S.slim_sub h K b i)
      (S.region_disjoint h K _ _ (by rintro rfl;exact (Finset.mem_sdiff.mp hj).2 hi))
  · rw [slimSet,rowRemainder,Finset.disjoint_biUnion_left]
    intro u hu
    have hn := (free_far D I F hu).1
    rw [Finset.disjoint_biUnion_right]
    exact fun e he => Disjoint.mono_left (S.slim_sub h K b _)
      (S.remote_pair h K (fun hi => hn (Finset.mem_biUnion.mpr ⟨e,he,hi⟩))).symm
  · rw [shortSet,Finset.disjoint_biUnion_left]
    intro e he
    rw [Finset.disjoint_biUnion_right]
    exact fun d hd => Disjoint.mono_left (S.short_sub h b e) (S.belts h _ _ (by
      rintro rfl;exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).2 hd))
  · rw [shortSet,rowRemainder,Finset.disjoint_biUnion_left]
    intro e he
    rw [Finset.disjoint_biUnion_right]
    intro d hd
    rw [footprint,Finset.disjoint_union_right,Finset.disjoint_biUnion_right]
    exact ⟨Disjoint.mono_left (S.short_sub h b e) (S.belts h _ _ (by
      rintro rfl;exact (Finset.mem_sdiff.mp he).2 hd)),
      fun i _ => S.short_disjoint h K b (independent_sub I F he) i⟩

lemma apply_pending (hi : I ⊆ windows n w) (hb : ∀ e ∈ I, ¬Clean D F e)
    {R Z} (hz : LocalProduct (S.clustered h (prior D F)) R Z) :
    LocalProduct (S.clustered h (prior D F)) (I.biUnion (S.belt h) ∪ R)
      (congruence (S.rows h K (1/2) I)ᴴ Z) := by
  induction I using Finset.induction_on with
  | empty => simpa [rows,prod,congruence] using hz
  | @insert e I he ih =>
    have hi' := (Finset.subset_insert e I).trans hi
    have hh := ih hi' (fun i h => hb i (Finset.mem_insert_of_mem h))
    have he' := Finset.mem_insert_self e I
    have hn : Near (prior D F) 2 (rowCharge e) := row_blocked (hb e he')
    have hc := S.clustered_of_near h (S.belt_near h (hi he')) hn (by decide)
    obtain ⟨hs,hev,_⟩ := S.supported h K e (1/2)
    have ha := hh.applyOp hc (isFermSupportedOn_conjTranspose hs)
      (isParityEven_conjTranspose hev)
    rw [Finset.biUnion_insert,Finset.union_assoc,S.add_row h K _ he]
    simpa only [congruence,LinearMap.coe_mk,AddHom.coe_mk,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc] using ha

lemma commute_pending {R : Finset Site} {X Z : ClOp (openSquare L) k}
    (hx : LocalWeight R X) (hd : Disjoint R (I.biUnion (S.belt h))) :
    congruence (S.rows h K (1/2) I)ᴴ (X*Z) = X * congruence (S.rows h K (1/2) I)ᴴ Z := by
  have hh := prod_local _ (S.local_rows h K (1/2)) I.toList
  rw [Finset.toList_toFinset] at hh
  have hc : (S.rows h K (1/2) I)ᴴ * X = X * (S.rows h K (1/2) I)ᴴ :=
    lemma_C_2_part1_disjoint_even_comm _ _ _ _ hd.symm
      (isFermSupportedOn_conjTranspose hh.1) (isParityEven_conjTranspose hh.2) hx.supp hx.even
  simp only [congruence,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ X,hc,Matrix.mul_assoc]

theorem prepare (hi : I ⊆ windows n w) (hb : ∀ e ∈ I, ¬Clean D F e)
    {Z : ClOp (openSquare L) k} (hz : S.Carried h K s f b D (windows n w \ I) F Z) :
    S.Supplied h K s f b (prior D F) (congruence (S.rows h K (1/2) I)ᴴ
      (S.vprod h K s f b hs hh D (used F)ᶜ * Z)) := by
  obtain ⟨M,hm,he⟩ := S.vertical_split D I F h K s f b hs hh hb
  obtain ⟨N,hn,he'⟩ := S.row_split D h K s f b hz hs hh
  have hp := S.apply_pending h K D I F hi hb (hm.mul hn (S.rest_apart h K D I F))
  have hg := independent_sub I F
  have hd := S.independent_apart h K b D I F
  have ht := S.pairs_local h K s f b (freePairs D I F) _ hs hh hg
  have hc := (S.h_weight h K b _).commute hm.weight (S.good_apart h K b D I F)
  have heq : S.vprod h K s f b hs hh D (used F)ᶜ * Z =
      S.pairsWeight h K s f b (freePairs D I F) (independent I F) * (M*N) := by
    rw [he,he']
    unfold pairsWeight independent at *
    rw [Matrix.mul_assoc,← Matrix.mul_assoc M,← hc]
    simp only [Matrix.mul_assoc]
  rw [heq,S.commute_pending h K I ht (Disjoint.mono_right Finset.subset_union_left hd)]
  exact ⟨_,_,_,_,⟨hg,fun _ => missing_pair D I F hb,missing_row D I F hb,hd,hp⟩,rfl⟩

end Staggered.Schedule

end PerturbedThermalTriviality
