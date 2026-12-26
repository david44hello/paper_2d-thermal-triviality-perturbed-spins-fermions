-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_PairInventory

/-!
# Separating successful rows from exceptional resources

A failed row absorbs the adjacent vertical slots. A skipped row can
join only vertical slots from its own footprint. The other successes
remain independent pairs.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered

open Classical

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale}
  (D : Finset (PairIndex n w)) (I F : Finset (Edge n w))

noncomputable def freePairs := (used F)ᶜ \ (D ∪ used I)
noncomputable def absorbed := (used F)ᶜ \ freePairs D I F

lemma free_far {u : PairIndex n w} (hu : u ∈ freePairs D I F) :
    u ∉ used F ∧ u ∉ D ∧ u ∉ used I := by
  simpa [freePairs] using hu

lemma missing_pair (hb : ∀ e ∈ I, ¬Clean D F e) {u : PairIndex n w}
    (hu : u ∉ freePairs D I F) : Near (prior D F) 3 (charge u) := by
  by_cases hf : u ∈ used F
  · obtain ⟨e,he,hi⟩ := Finset.mem_biUnion.mp hf
    refine ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem rowCharge he),?_⟩
    rw [linfDist_symm_b1]
    exact (near_charge hi).trans (by decide)
  by_cases hd : u ∈ D
  · exact ⟨_,Finset.mem_union_left _ (Finset.mem_image_of_mem charge hd),by
      rw [linfDist_self_b1];decide⟩
  have hi : u ∈ used I := by
    by_contra hn
    exact hu (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hf,fun h =>
      (Finset.mem_union.mp h).elim hd hn⟩)
  obtain ⟨e,he,hi⟩ := Finset.mem_biUnion.mp hi
  have h : Near (prior D F) 2 (rowCharge e) := row_blocked (hb e he)
  exact h.step (by rw [linfDist_symm_b1]; exact Nat.add_le_add (near_charge hi) le_rfl)

lemma missing_row (hb : ∀ e ∈ I, ¬Clean D F e) (e : Edge n w) (he : e ∈ windows n w)
    (hg : e ∉ (windows n w \ I) \ F) : Near (prior D F) 3 (rowCharge e) := by
  by_cases hf : e ∈ F
  · exact ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem rowCharge hf),
      by rw [linfDist_self_b1];decide⟩
  have hi : e ∈ I := by
    by_contra hn
    exact hg (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨he,hn⟩,hf⟩)
  obtain ⟨y,hy,hd⟩ := row_blocked (hb e hi)
  exact ⟨y,hy,by omega⟩

namespace Schedule

open LegProduct

variable (S : Schedule P J ℓ L H n w m) (h : Edge n w → Fin m)
  (K : LocalEvenFermHam (openSquare L) k P.r J) (s f : Finset (Label n w m))
  (b : Large P H ℓ) (hs : Disjoint s f) (hh : Paired s h)

noncomputable def rowRemainder := F.biUnion (S.footprint h K)

lemma row_split {A F Z} (hz : S.Carried h K s f b D A F Z) (hs : Disjoint s f) (hh : Paired s h) :
    ∃ M, LocalProduct (S.clustered h (prior D F)) (S.rowRemainder F h K) M ∧
      Z = S.hWeight h K (A \ F) * M := by
  induction hz with
  | empty =>
    refine ⟨1,?_,by simp [hWeight,prod]⟩
    rw [rowRemainder]
    simpa using (LocalProduct.one (ok := S.clustered h (prior D ∅)) (Λ := openSquare L) (k := k))
  | @good A F Z e old he hn hc ih =>
    obtain ⟨M,hm,rfl⟩ := ih
    have hf := (S.carried_props h K s f b hs hh old).2.1
    have heq : insert e A \ F = insert e (A \ F) := by
      ext i
      by_cases hi : i = e
      · subst i; simp [show e ∉ F from fun h => hn (hf h)]
      simp [hi]
    refine ⟨_,hm.scale (positive_scalar b),?_⟩
    rw [heq,hWeight,hWeight,prepend _ (S.short_separate h b) (S.shortGram_local h K)
      (fun h => hn (Finset.mem_sdiff.mp h).1),pass,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
  | @bad A F Z e old he hn hc ih =>
    obtain ⟨M,hm,rfl⟩ := ih
    obtain ⟨ha,hf,_⟩ := S.carried_props h K s f b hs hh old
    have hd := S.carried_next h K b ha hf hn hc.2
    have hsub : prior D F ⊆ prior D (insert e F) :=
      Finset.union_subset_union (Finset.Subset.refl _) (Finset.image_mono _ (Finset.subset_insert _ _))
    have hnear : S.clustered h (prior D (insert e F)) (S.footprint h K e) :=
      ⟨rowCharge e,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self ..)),
        (S.footprint_near h K he).trans (S.neighborhood_mono h
          (by rw [linfDist_self_b1];decide))⟩
    have hf' := S.fail_local h K s f b hs hh he
    have hm' := (LocalProduct.atom hnear hf').mul (hm.mono (fun _ => S.clustered_mono h hsub))
      (Disjoint.mono_right Finset.subset_union_right hd)
    have hcomm := hf'.commute (S.h_weight h K b (A \ F)) (Disjoint.mono_right
      ((Finset.biUnion_subset_biUnion_of_subset_left _ Finset.sdiff_subset).trans
        Finset.subset_union_left) hd)
    have heq : insert e A \ insert e F = A \ F := by
      ext i; by_cases hi : i = e
      · subst i; simp [hn]
      simp [hi]
    refine ⟨S.fail h K s f b e * M,?_,?_⟩
    · rw [rowRemainder,Finset.biUnion_insert];exact hm'
    · rw [heq,← Matrix.mul_assoc,hcomm,Matrix.mul_assoc]

lemma vertical_split (hb : ∀ e ∈ I, ¬Clean D F e) :
    ∃ M, LocalProduct (S.clustered h (prior D F)) ((absorbed D I F).biUnion (S.region h K)) M ∧
      S.vprod h K s f b hs hh D (used F)ᶜ = S.vWeight h K s f b (freePairs D I F) * M := by
  let T := S.verticalPairs h K s f b hs hh
  let V := freePairs D I F
  let c := 1-(ℓ^4)⁻¹
  have hz := ThinScale.z_small b.lower
  have hr : LocalProduct (S.clustered h (prior D F)) ((absorbed D I F).biUnion (S.region h K))
      (S.vprod h K s f b hs hh D (absorbed D I F)) := by
    refine LocalProduct.product _ (S.region_disjoint h K) ?_
    intro i hi
    refine .atom (S.clustered_of_near h (S.region_near h K i)
      (missing_pair D I F hb (Finset.mem_sdiff.mp hi).2) le_rfl) ?_
    exact ⟨T.leaf_pos hz.1.le (by linarith [hz.2]) D i,(T.leaf_local D i).1,(T.leaf_local D i).2⟩
  have hv : S.vprod h K s f b hs hh D V = ((c^V.card:ℝ):ℂ) • S.vWeight h K s f b V := by
    have he : prod (T.leaf D) V.toList =
        prod (fun i => (c:ℂ) • S.thinPair h K s f b.lower i) V.toList := by
      refine foldr_mul_congr_b1 _ _ _ ?_
      intro i hi
      have hne := (free_far D I F (Finset.mem_toList.mp hi)).2.1
      rw [PhysicalCuts.Pairs.leaf,ite_eq_right hne];rfl
    change prod (T.leaf D) _ = _
    rw [he,scalar (S.thinPair h K s f b.lower) (fun _ => c)]
    simp [vWeight,List.map_const']
  have hp : S.vprod h K s f b hs hh D (used F)ᶜ = S.vprod h K s f b hs hh D V *
      S.vprod h K s f b hs hh D (absorbed D I F) :=
    split_prod (S.region_disjoint h K) (T.leaf_local D) (show V ⊆ (used F)ᶜ from Finset.sdiff_subset)
  exact ⟨_,hr.scale (pow_nonneg (positive_scalar b) V.card),by
    rw [hp,hv,Matrix.smul_mul,Matrix.mul_smul]⟩

end Schedule
end Staggered

end PerturbedThermalTriviality
