-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_SeamSlots
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Positive thinning on disjoint pairs

Conditioning on one pair leaves a positive continuation on the rest.
The continuation inserts the chosen weight by its positive square root.
It agrees with multiplication on all the remaining disjoint factors.
The number of charges is bounded separately at every coarse site.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace PhysicalCuts

open TrialAssembly LegProduct

variable {Λ tiles : Finset Site} {k : ℕ} {p B z : ℝ} {E : Finset Site → Prop}
    {cap cap' : Site → ℕ} {α : Type}

lemma Thinning.weaken {X : ClOp Λ k} (h : Thinning tiles p B cap E X) (hc : cap ≤ cap') :
    Thinning tiles p B cap' E X := by
  induction h generalizing cap' with
  | terminal l hl hr he hs hk out ht hp hw =>
    exact .terminal l hl hr he hs (fun A ha => (hk A ha).trans (hc _)) out ht hp hw
  | split x hx L hL hm hn hz hz' hp hl hu _ _ ha hb =>
    have hle := fun y => Nat.sub_le_sub_right (hc y) (if x = y then 1 else 0)
    exact .split x (hx.trans (hc x)) L hL hm hn hz hz' hp hl hu (ha hle) (hb hle)

lemma insert_positive {A W : ClOp Λ k} (ha : A.PosSemidef) (h : A*W = W*A) :
    congruence (CFC.sqrt A) W = A * W := by
  have hs : Commute W (CFC.sqrt A) := by
    rw [CFC.sqrt_eq_cfc]
    exact (Commute.cfc_nnreal (show Commute A W from h) NNReal.sqrt).symm
  change CFC.sqrt A * W * (CFC.sqrt A)ᴴ = _
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,
    Matrix.mul_assoc, hs.eq, ← Matrix.mul_assoc,CFC.sqrt_mul_sqrt_self _ ha.nonneg]

structure Pairs (Λ : Finset Site) (k : ℕ) (α : Type) (z : ℝ) where
  charge : α → Site
  region : α → Finset Site
  separate : ∀ i j, i ≠ j → Disjoint (region i) (region j)
  full : α → ClOp Λ k
  thin : α → ClOp Λ k
  full_local : Local region full
  thin_local : Local region thin
  full_pos : ∀ i, (full i).PosSemidef
  thin_pos : ∀ i, (thin i).PosSemidef
  lower : ∀ i, loewnerLe (((1-z:ℝ):ℂ) • full i) (thin i)
  upper : ∀ i, loewnerLe (thin i) (((1+z:ℝ):ℂ) • full i)

namespace Pairs

variable (T : Pairs Λ k α z)

noncomputable def good (i : α) := ((1-z:ℝ):ℂ) • T.thin i
noncomputable def bad (i : α) := T.full i - T.good i

lemma good_local : Local T.region T.good :=
  fun i => ⟨isFermSupportedOn_smul _ (T.thin_local i).1,isParityEven_smul _ (T.thin_local i).2⟩

lemma bad_local : Local T.region T.bad :=
  fun i => ⟨isFermSupportedOn_sub (T.full_local i).1 (T.good_local i).1,
    isParityEven_sub (T.full_local i).2 (T.good_local i).2⟩

lemma children (hz : 0 ≤ z) (hz' : z ≤ 1) (i : α) :
    (T.good i).PosSemidef ∧ (T.bad i).PosSemidef := by
  obtain ⟨R,hr,h,_,hg⟩ := GapTrial.local_thinning (T.full_pos i) (T.thin_pos i) hz hz'
    (T.lower i) (T.upper i)
  exact ⟨hg, by rw [bad,h,good,add_sub_cancel_left]; exact hr⟩

lemma comm {f g : α → ClOp Λ k} (hf : Local T.region f) (hg : Local T.region g)
    {i j : α} (hne : i ≠ j) : f i * g j = g j * f i :=
  lemma_C_2_part1_disjoint_even_comm _ _ _ _ (T.separate i j hne)
    (hf i).1 (hf i).2 (hg j).1 (hg j).2

lemma spectator {f g : α → ClOp Λ k} (hf : Local T.region f) (hg : Local T.region g)
    {i : α} {l : List α} (hi : i ∉ l) :
    f i * prod g l = prod g l * f i :=
  foldr_mul_comm_left_b1 g l _ fun j hj => T.comm hf hg (by rintro rfl; contradiction)

lemma full_product_pos (l : List α) : (prod T.full l).PosSemidef := by
  refine posSemidef_foldr_mul_b1 _ _ (fun i _ => T.full_pos i) ?_
  intro i _ j _
  by_cases h : i = j
  · rw [h]
  · exact T.comm T.full_local T.full_local h

variable [DecidableEq α]

noncomputable def leaf (F : Finset α) (i : α) := if i ∈ F then T.bad i else T.good i

lemma leaf_local (F : Finset α) : Local T.region (T.leaf F) := by
  intro i
  unfold leaf
  split
  · exact T.bad_local i
  · exact T.good_local i

lemma leaf_pos (hz : 0 ≤ z) (hz' : z ≤ 1) (F : Finset α) (i : α) :
    (T.leaf F i).PosSemidef := by
  unfold leaf; split
  · exact (T.children hz hz' i).2
  · exact (T.children hz hz' i).1

lemma leaf_add {F : Finset α} {i : α} {l : List α} (hi : i ∉ l) :
    prod (T.leaf (insert i F)) (i::l) = T.bad i * prod (T.leaf F) l := by
  change T.leaf (insert i F) i * prod (T.leaf (insert i F)) l = _
  rw [show T.leaf (insert i F) i = T.bad i by simp [leaf]]
  congr 1
  refine foldr_mul_congr_b1 _ _ _ ?_
  intro j hj
  have h : j ≠ i := by rintro rfl; contradiction
  simp [leaf,h]

def calls (l : List α) (x : Site) := (l.toFinset.filter (fun i => T.charge i = x)).card

lemma calls_cons {i : α} {l : List α} (hi : i ∉ l) (x : Site) :
    T.calls (i::l) x = T.calls l x + if T.charge i = x then 1 else 0 := by
  have hn : i ∉ l.toFinset := by simpa
  unfold calls
  rw [List.toFinset_cons,Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (fun h => hn (Finset.mem_filter.mp h).1)]
  · simp

/-- Any positive continuation is permitted, even when later skip
decisions use the full set of failed pair trials. -/
theorem run (hz : 0 ≤ z) (hz' : z ≤ 1) (hp : 2*z ≤ p)
    (l : List α) (hl : l.Nodup) (c : ℕ) (hc : ∀ x, c + T.calls l x ≤ cap x)
    (L : ClOp Λ k →ₗ[ℂ] ClOp Λ k) (hL : ∀ X, X.PosSemidef → (L X).PosSemidef)
    (hb : ∀ F ⊆ l.toFinset, Thinning tiles p B (fun _ => c)
      (fun U => E (F.image T.charge ∪ U)) (L (prod (T.leaf F) l))) :
    Thinning tiles p B cap E (L (prod T.full l)) := by
  induction l generalizing L cap E with
  | nil =>
    have h := hb ∅ (Finset.empty_subset _)
    simp only [Finset.image_empty, Finset.empty_union, prod, List.foldr_nil] at h
    exact h.weaken (fun x => (Nat.le_add_right _ _).trans (hc x))
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hc' (x) := hc x
    simp only [T.calls_cons hi] at hc'
    have hcap (x) : c + T.calls l x ≤ spend (T.charge i) cap x := by
      specialize hc' x
      unfold spend
      omega
    have hx : 1 ≤ cap (T.charge i) := by
      specialize hc' (T.charge i)
      simp only [ite_true] at hc'
      omega
    have hr := T.full_product_pos l
    have hM := T.spectator T.full_local T.full_local hi
    have hN := T.spectator T.thin_local T.full_local hi
    have hm := posSemidef_mul_comm_b1 (T.full_pos i) hr hM
    have hn := posSemidef_mul_comm_b1 (T.thin_pos i) hr hN
    have low := loewnerLe_mul_comm_right (T.lower i) hr
      (by rw [Matrix.smul_mul,Matrix.mul_smul,hM]) hN
    have up := loewnerLe_mul_comm_right (T.upper i) hr hN
      (by rw [Matrix.smul_mul,Matrix.mul_smul,hM])
    rw [Matrix.smul_mul] at low up
    refine Thinning.split _ hx L hL hm hn hz hz' hp low up ?_ ?_
    · have hg := (T.children hz hz' i).1
      let R := congruence (CFC.sqrt (T.good i))
      have hR (X : ClOp Λ k) (hx : X.PosSemidef) : (R X).PosSemidef :=
        hx.mul_mul_conjTranspose_same _
      have he : ((1-z:ℝ):ℂ) • (T.thin i * prod T.full l) = R (prod T.full l) := by
        rw [← Matrix.smul_mul]
        exact (insert_positive hg (T.spectator T.good_local T.full_local hi)).symm
      rw [he]
      refine ih hl hcap (L.comp R) (fun X h => hL _ (hR X h)) ?_
      intro F hF
      have hs := hb F (hF.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert _ _))
      have hnot : i ∉ F := fun h => hi (List.mem_toFinset.mp (hF h))
      have heq : prod (T.leaf F) (i::l) = R (prod (T.leaf F) l) := by
        change T.leaf F i * prod (T.leaf F) l = _
        rw [show T.leaf F i = T.good i by simp [leaf,hnot]]
        exact (insert_positive hg (T.spectator T.good_local (T.leaf_local F) hi)).symm
      rw [heq] at hs
      exact hs
    · have hbad := (T.children hz hz' i).2
      let R := congruence (CFC.sqrt (T.bad i))
      have hR (X : ClOp Λ k) (hx : X.PosSemidef) : (R X).PosSemidef :=
        hx.mul_mul_conjTranspose_same _
      have he : T.full i * prod T.full l - ((1-z:ℝ):ℂ) • (T.thin i * prod T.full l) =
          R (prod T.full l) := by
        rw [← Matrix.smul_mul,← Matrix.sub_mul]
        exact (insert_positive hbad (T.spectator T.bad_local T.full_local hi)).symm
      rw [show prod T.full (i::l) = T.full i * prod T.full l from rfl,he]
      refine ih hl hcap (L.comp R) (fun X h => hL _ (hR X h)) ?_
      intro F hF
      have hs := hb (insert i F) (by rw [List.toFinset_cons]; exact Finset.insert_subset_insert i hF)
      have heq : prod (T.leaf (insert i F)) (i::l) = R (prod (T.leaf F) l) := by
        rw [T.leaf_add hi]
        exact (insert_positive hbad (T.spectator T.bad_local (T.leaf_local F) hi)).symm
      simp only [heq, Finset.image_insert,Finset.insert_union] at hs
      exact hs

end Pairs
end PhysicalCuts

end PerturbedThermalTriviality
