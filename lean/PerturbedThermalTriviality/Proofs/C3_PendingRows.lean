-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_RowComparison

/-!
# Postponing skipped horizontal operations

A pending set consists of all unvisited windows and the windows
skipped so far. A skip leaves its original operation in that set.
Only genuine failures spend a mark in the exceptional set.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered.Schedule

open PhysicalCuts TrialAssembly

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale}
    (S : Schedule P J ℓ L H n w m) (h : Edge n w → Fin m)
    (K : LocalEvenFermHam (openSquare L) k P.r J) (s f : Finset (Label n w m))

noncomputable def pending (I : Finset (Edge n w)) : ClOp (openSquare L) k →ₗ[ℂ] ClOp (openSquare L) k :=
  (S.weightScalar K s f : ℂ) • (congruence (S.input h K (windows n w))).comp
    (congruence (S.rows h K (1/2) I)ᴴ)

lemma pending_pos (I : Finset (Edge n w)) (X : ClOp (openSquare L) k)
    (hx : X.PosSemidef) : (S.pending h K s f I X).PosSemidef :=
  positive_comp (S.rows h K (1/2) I)ᴴ (S.input h K (windows n w)) X
    (S.scalar_nonneg K s f) hx

noncomputable def applyRow (e : Edge n w) (X : ClOp (openSquare L) k) :=
  (S.rowFactor h K e (1/2))ᴴ * X * S.rowFactor h K e (1/2)

lemma pending_step {I : Finset (Edge n w)} {e : Edge n w} (he : e ∈ I)
    (X : ClOp (openSquare L) k) :
    S.pending h K s f I X = S.pending h K s f (I.erase e) (S.applyRow h K e X) := by
  have hrow : S.rows h K (1/2) I = S.rowFactor h K e (1/2) * S.rows h K (1/2) (I.erase e) := by
    conv_lhs => rw [← Finset.insert_erase he]
    exact LegProduct.prepend _ (S.belts h) (S.local_rows h K _) (Finset.notMem_erase _ _)
  simp only [pending,hrow,applyRow,LinearMap.smul_apply,LinearMap.comp_apply,congruence,
    LinearMap.coe_mk,AddHom.coe_mk,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

variable {p B : ℝ} {tiles : Finset Site} {E : Finset Site → Prop}

/-- A concrete step records the replacement before applying the
remaining original cuts. The two continuations use the same pending set. -/
structure RowTest (z : ℝ) (X : ClOp (openSquare L) k) (e : Edge n w) where
  replacement : ClOp (openSquare L) k
  full : (S.applyRow h K e X).PosSemidef
  pos : replacement.PosSemidef
  low : loewnerLe (((1-z:ℝ):ℂ) • S.applyRow h K e X) replacement
  high : loewnerLe replacement (((1+z:ℝ):ℂ) • S.applyRow h K e X)

namespace RowTest

variable {S h K} {z : ℝ} {X : ClOp (openSquare L) k} {e : Edge n w}
  (T : RowTest S h K z X e)

noncomputable def yes := ((1-z:ℝ):ℂ) • T.replacement
noncomputable def no := S.applyRow h K e X - T.yes

lemma children (hz : 0 ≤ z) (hz' : z ≤ 1) :
    T.yes.PosSemidef ∧ T.no.PosSemidef := by
  obtain ⟨R,hr,he,_,hg⟩ := GapTrial.local_thinning T.full T.pos hz hz' T.low T.high
  refine ⟨hg,?_⟩
  rw [no,he,yes,add_sub_cancel_left]
  exact hr

theorem process {I : Finset (Edge n w)} (he : e ∈ I) {cap : Site → ℕ}
    (hc : 1 ≤ cap (rowCharge e)) (hz : 0 ≤ z) (hz' : z ≤ 1) (hp : 2*z ≤ p)
    (ha : Thinning tiles p B (spend (rowCharge e) cap) E
      (S.pending h K s f (I.erase e) T.yes))
    (hb : Thinning tiles p B (spend (rowCharge e) cap) (fun U => E (insert (rowCharge e) U))
      (S.pending h K s f (I.erase e) T.no)) :
    Thinning tiles p B cap E (S.pending h K s f I X) := by
  rw [S.pending_step h K s f he]
  exact .split _ hc _ (S.pending_pos h K s f _) T.full T.pos hz hz' hp T.low T.high ha hb

end RowTest

/-- Unvisited rows can each spend one charge, since their coarse
indices are distinct. The rest of the budget is reserved for the tiles. -/
def rowBudget (l : List (Edge n w)) (x : Site) : ℕ :=
  if x ∈ l.map rowCharge then 6 else 5

lemma rowBudget_skip (i : Edge n w) (l : List (Edge n w)) :
    rowBudget l ≤ rowBudget (i::l) := by
  intro x
  simp only [rowBudget,List.map_cons,List.mem_cons]
  split_ifs <;> first | omega | tauto

lemma rowBudget_after {i : Edge n w} {l : List (Edge n w)} (hn : (i::l).Nodup)
    (hw : ∀ e ∈ i::l, e ∈ windows n w) :
    rowBudget l ≤ spend (rowCharge i) (rowBudget (i::l)) := by
  intro x
  by_cases h : rowCharge i = x
  · subst x
    have hnot : rowCharge i ∉ l.map rowCharge := by
      intro hh
      obtain ⟨j,hj,he⟩ := List.mem_map.mp hh
      have hji := rowCharge_inj (hw j (List.mem_cons_of_mem _ hj)) (hw i List.mem_cons_self) he
      exact (List.nodup_cons.mp hn).1 (hji ▸ hj)
    simp [spend,rowBudget,hnot]
  · simpa only [spend,h,↓reduceIte,Nat.sub_zero] using rowBudget_skip i l x

/-- An invariant can carry the current resource partition and all
choices needed after a failed trial. Skipped positions execute their
original congruences after the last attempted row. -/
theorem sweep {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hp : 2*z ≤ p)
    (Holds : List (Edge n w) → Finset (Edge n w) → Finset (Edge n w) →
      ClOp (openSquare L) k → Prop)
    (next : ∀ e l I F X, Holds (e::l) I F X → e ∈ windows n w →
      Holds l I F X ∨ ∃ T : S.RowTest h K z X e,
        Holds l (I.erase e) F T.yes ∧ Holds l (I.erase e) (insert e F) T.no)
    (endRows : ∀ I F X, Holds [] I F X →
      Thinning tiles p B (fun _ => 5) (fun U => E (F.image rowCharge ∪ U))
        (S.pending h K s f I X))
    {X : ClOp (openSquare L) k} (initial : Holds (windows n w).toList (windows n w) ∅ X) :
    Thinning tiles p B (fun _ => 6) E (S.downstream h K s f X) := by
  have induction_step (l : List (Edge n w)) (hl : l.Nodup)
      (hw : ∀ e ∈ l, e ∈ windows n w) (I F : Finset (Edge n w))
      (hs : ∀ e ∈ l, e ∈ I) (Y : ClOp (openSquare L) k) (hY : Holds l I F Y) :
      Thinning tiles p B (rowBudget l) (fun U => E (F.image rowCharge ∪ U))
        (S.pending h K s f I Y) := by
    induction l generalizing I F Y with
    | nil =>
      exact (endRows _ _ _ hY).weaken (by intro x; simp [rowBudget])
    | cons e l ih =>
      have hle := rowBudget_after hl hw
      have he := hs e List.mem_cons_self
      have hw' (i) (hi : i ∈ l) := hw i (List.mem_cons_of_mem _ hi)
      have hs' (i) (hi : i ∈ l) := hs i (List.mem_cons_of_mem _ hi)
      obtain ⟨hne,hl⟩ := List.nodup_cons.mp hl
      rcases next e l I F Y hY (hw e List.mem_cons_self) with ha|⟨T,ha,hb⟩
      · exact (ih hl hw' I F hs' Y ha).weaken (rowBudget_skip _ _)
      have hsub (i) (hi : i ∈ l) : i ∈ I.erase e :=
        Finset.mem_erase.mpr ⟨by rintro rfl;contradiction,hs' i hi⟩
      refine T.process s f he (by simp [rowBudget]) hz hz' hp
        ((ih hl hw' _ _ hsub _ ha).weaken hle) ?_
      simpa only [Finset.image_insert,Finset.insert_union,Finset.union_insert] using
        (ih hl hw' _ _ hsub _ hb).weaken hle
  have ht := induction_step _ (Finset.nodup_toList _) (fun _ => Finset.mem_toList.mp)
    (windows n w) ∅ (fun _ => Finset.mem_toList.mp) X initial
  have hcap : rowBudget (windows n w).toList ≤ fun _ => 6 := by
    intro x; change rowBudget _ _ ≤ 6; unfold rowBudget; split <;> norm_num
  simp only [Finset.image_empty,Finset.empty_union] at ht
  exact ht.weaken hcap

end Staggered.Schedule

end PerturbedThermalTriviality
