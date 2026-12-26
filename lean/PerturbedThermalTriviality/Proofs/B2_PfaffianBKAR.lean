-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.B2_Dilation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Section 6.4 (Part 1): Pfaffian Identities, BKAR Forest Factorization, and Cayley's Tree Bound

Pure algebraic, analytic, and combinatorial tools for Lemmas 6.4 and 6.5:
1. Pfaffian algebraic identities:
   - `pfaffianList_odd_zero`, `pfaffianList_swap_head`, `pfaffianList_swap_adj`.
   - `pfaffianList_append_of_ortho` (block-diagonal factorization).
   - `pfaffianList_reverse_eq_star` (Hermitian conjugation reverses the list).
   - `pfaffianList_add` (graded subset expansion of `pfaffianList (W₁ + W₂) L`).
2. Smoothness, permutation invariance, component factorization, and slot-matching upper bound
   for `iterEdgeDeriv es (pfaffianSingle C L) t`.
3. Cayley's labeled tree count via Prüfer injection (`card_labeled_trees_le`):
   `#{T : SimpleGraph (Fin m) | T.IsTree} ≤ m ^ (m - 2)` and `m ^ m / m! ≤ exp m`.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder ContDiff

attribute [local instance] Classical.propDecidable

namespace PerturbedThermalTriviality

/-! ### 1. Graded subset sign and `List` sublist helpers -/

/-- Graded sign `(-1) ^ |{(i, j) | i ∈ A, j ∉ A, j < i}|` incurred by moving elements at
positions `A` to the left of elements at positions `Aᶜ` while preserving relative orders. -/
def gradedSign {n : ℕ} (A : Finset (Fin n)) : ℂ :=
  (-1 : ℂ) ^ ((Finset.univ.filter fun p : Fin n × Fin n => p.1 ∈ A ∧ p.2 ∉ A ∧ p.2 < p.1).card)

/-- Sublist of `L` retaining positions in `A : Finset (Fin L.length)` in increasing order. -/
def sublistFinset {α : Type*} (L : List α) (A : Finset (Fin L.length)) : List α :=
  (List.finRange L.length).filterMap fun i => if i ∈ A then some L[i] else none

lemma sublistFinset_length {α : Type*} (L : List α) (A : Finset (Fin L.length)) :
    (sublistFinset L A).length = A.card := by
  unfold sublistFinset
  have h1 : ∀ (l : List (Fin L.length)), l.Nodup →
      (l.filterMap fun i => if i ∈ A then some L[i] else none).length =
        (l.toFinset ∩ A).card := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨hat, hndt⟩
      by_cases ha : a ∈ A
      · simp only [List.filterMap_cons, ha, ↓reduceIte, List.length_cons, ih hndt,
          List.toFinset_cons]
        have heq : insert a t.toFinset ∩ A = insert a (t.toFinset ∩ A) := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hxA⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx, hxA⟩
          · rintro (rfl | ⟨hx, hxA⟩)
            · exact ⟨Or.inl rfl, ha⟩
            · exact ⟨Or.inr hx, hxA⟩
        have hnot : a ∉ t.toFinset ∩ A := fun h => hat (List.mem_toFinset.mp (Finset.mem_inter.mp h).1)
        rw [heq, Finset.card_insert_of_notMem hnot]
      · simp only [List.filterMap_cons, ha, ↓reduceIte, ih hndt, List.toFinset_cons]
        have heq : insert a t.toFinset ∩ A = t.toFinset ∩ A := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hxA⟩
            · exact absurd hxA ha
            · exact ⟨hx, hxA⟩
          · rintro ⟨hx, hxA⟩; exact ⟨Or.inr hx, hxA⟩
        rw [heq]
  rw [h1 (List.finRange L.length) (List.nodup_finRange _)]
  have huniv : (List.finRange L.length).toFinset = Finset.univ := by ext i; simp [List.mem_finRange]
  rw [huniv, Finset.univ_inter]

/-! ### 2. Basic Pfaffian identities -/

lemma pfaffianList_odd_zero {κ : Type*} [Fintype κ]
    (W : Matrix κ κ ℂ) :
    ∀ (n : ℕ) (L : List (κ → ℂ)), L.length = n → Odd n → pfaffianList W L = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L hlen hOdd
    cases L with
    | nil => simp at hlen; subst hlen; exact absurd hOdd (by decide)
    | cons c₀ cs =>
      rw [pfaffianList]
      apply Finset.sum_eq_zero; intro j _
      have hlen_j : (cs.eraseIdx j.1).length = cs.length - 1 := List.length_eraseIdx_of_lt j.2
      have hlt : (cs.eraseIdx j.1).length < n := by simp at hlen; omega
      have hOdd_j : Odd (cs.eraseIdx j.1).length := by
        rcases hOdd with ⟨k, hk⟩
        simp only [List.length_cons] at hlen
        have := j.2
        exact ⟨k - 1, by omega⟩
      rw [ih _ hlt _ rfl hOdd_j, mul_zero]

/-- Commutation of two `eraseIdx` operations: erasing `k + 1` then `j` equals erasing `j` then `k` when `j ≤ k`. -/
private lemma eraseIdx_eraseIdx_of_le {α : Type*} (l : List α) {j k : ℕ} (hjk : j ≤ k) :
    (l.eraseIdx (k + 1)).eraseIdx j = (l.eraseIdx j).eraseIdx k := by
  induction l generalizing j k with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => simp [List.eraseIdx_cons_succ, List.eraseIdx_zero]
    | succ j' =>
      cases k with
      | zero => omega
      | succ k' => simp only [List.eraseIdx_cons_succ]; rw [ih (by omega)]

lemma pfaffianList_swap_head {κ : Type*} [Fintype κ]
    (W : Matrix κ κ ℂ) (a b : κ → ℂ) (cs : List (κ → ℂ))
    (hab : a ⬝ᵥ (W *ᵥ b) = 0) (hba : b ⬝ᵥ (W *ᵥ a) = 0) :
    pfaffianList W (a :: b :: cs) = -pfaffianList W (b :: a :: cs) := by
  rw [pfaffianList, pfaffianList]
  simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.getElem_fin,
    List.getElem_cons_zero, hab, hba, zero_mul, zero_add, Fin.val_succ, List.getElem_cons_succ,
    List.eraseIdx_cons_succ]
  rw [← Finset.sum_neg_distrib]
  have hL : ∀ j : Fin cs.length,
      ((-1 : ℂ) ^ ((j : ℕ) + 1)) * (a ⬝ᵥ (W *ᵥ cs[j])) * pfaffianList W (b :: cs.eraseIdx j) =
      ∑ k : Fin (cs.eraseIdx j).length,
        ((-1 : ℂ) ^ ((j : ℕ) + 1 + (k : ℕ))) * (a ⬝ᵥ (W *ᵥ cs[j])) *
          (b ⬝ᵥ (W *ᵥ (cs.eraseIdx j)[k])) * pfaffianList W ((cs.eraseIdx j).eraseIdx k) := by
    intro j
    rw [pfaffianList, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [pow_add]; ring
  have hR : ∀ j : Fin cs.length,
      -((-1 : ℂ) ^ ((j : ℕ) + 1) * (b ⬝ᵥ (W *ᵥ cs[j])) * pfaffianList W (a :: cs.eraseIdx j)) =
      ∑ k : Fin (cs.eraseIdx j).length,
        ((-1 : ℂ) ^ ((j : ℕ) + (k : ℕ))) * (b ⬝ᵥ (W *ᵥ cs[j])) *
          (a ⬝ᵥ (W *ᵥ (cs.eraseIdx j)[k])) * pfaffianList W ((cs.eraseIdx j).eraseIdx k) := by
    intro j
    rw [pfaffianList, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro k _
    rw [pow_succ, pow_add]; ring
  simp only [Fin.getElem_fin] at hL hR
  simp_rw [hL, hR]
  let toPair : (Σ j : Fin cs.length, Fin (cs.eraseIdx j).length) → Fin cs.length × Fin cs.length :=
    fun ⟨j, k⟩ =>
      have hlen : (cs.eraseIdx j.1).length = cs.length - 1 := List.length_eraseIdx_of_lt j.2
      if h : k.1 < j.1 then (j, ⟨k.1, by omega⟩) else (j, ⟨k.1 + 1, by omega⟩)
  let P := (Finset.univ : Finset (Fin cs.length × Fin cs.length)).filter fun p => p.1 ≠ p.2
  have hbij : ∀ (g : Fin cs.length → Fin cs.length → ℂ),
      (∑ j : Fin cs.length, ∑ k : Fin (cs.eraseIdx j).length,
        ((-1 : ℂ) ^ ((j : ℕ) + (k : ℕ))) *
          g j ⟨if k.1 < j.1 then k.1 else k.1 + 1, by
            have hlen : (cs.eraseIdx j.1).length = cs.length - 1 := List.length_eraseIdx_of_lt j.2
            have := k.2; split_ifs <;> omega⟩ *
          pfaffianList W ((cs.eraseIdx j).eraseIdx k)) =
      ∑ p ∈ P,
        ((-1 : ℂ) ^ ((p.1 : ℕ) + (p.2 : ℕ) - (if p.1 < p.2 then 1 else 0))) *
          g p.1 p.2 *
          pfaffianList W ((cs.eraseIdx (max p.1.1 p.2.1)).eraseIdx (min p.1.1 p.2.1)) := by
    intro g
    rw [← Fintype.sum_sigma']
    refine Finset.sum_bij (fun x _ => toPair x) ?_ ?_ ?_ ?_
    · intro ⟨j, k⟩ _
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, toPair]
      split_ifs with h <;> intro heq <;> (have := congrArg Fin.val heq; dsimp only at this; omega)
    · intro ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ heq
      simp only [toPair] at heq
      split_ifs at heq with h1 h2 h2
      · rcases Prod.mk.inj heq with ⟨rfl, hk⟩
        have hkv : k₁.1 = k₂.1 := by simpa using congrArg Fin.val hk
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hkv))
      · rcases Prod.mk.inj heq with ⟨rfl, hk⟩; have := congrArg Fin.val hk; dsimp only at this; omega
      · rcases Prod.mk.inj heq with ⟨rfl, hk⟩; have := congrArg Fin.val hk; dsimp only at this; omega
      · rcases Prod.mk.inj heq with ⟨rfl, hk⟩
        have hk' : k₁.1 = k₂.1 := by have := congrArg Fin.val hk; dsimp only at this; omega
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hk'))
    · intro ⟨j, m⟩ hjm
      have hne : j ≠ m := (Finset.mem_filter.mp hjm).2
      have hlen : (cs.eraseIdx j.1).length = cs.length - 1 := List.length_eraseIdx_of_lt j.2
      by_cases hlt : m.1 < j.1
      · exact ⟨⟨j, ⟨m.1, by omega⟩⟩, Finset.mem_univ _, by simp [toPair, hlt]⟩
      · have hgt : j.1 < m.1 := by have : j.1 ≠ m.1 := fun h => hne (Fin.ext h); omega
        refine ⟨⟨j, ⟨m.1 - 1, by omega⟩⟩, Finset.mem_univ _, ?_⟩
        simp only [toPair, show ¬ m.1 - 1 < j.1 by omega, ↓reduceDIte]
        ext <;> simp; omega
    · intro ⟨j, k⟩ _
      simp only [toPair]
      have hlen : (cs.eraseIdx j.1).length = cs.length - 1 := List.length_eraseIdx_of_lt j.2
      by_cases h : k.1 < j.1
      · simp only [h, ↓reduceDIte, ↓reduceIte, Fin.lt_def, show ¬ j.1 < k.1 by omega, Nat.sub_zero]
        rw [max_eq_left (le_of_lt h), min_eq_right (le_of_lt h)]
      · simp only [h, ↓reduceDIte, ↓reduceIte, Fin.lt_def, show j.1 < k.1 + 1 by omega,
          show j.1 + (k.1 + 1) - 1 = j.1 + k.1 by omega]
        rw [max_eq_right (by omega), min_eq_left (by omega)]
        congr 2
        exact (eraseIdx_eraseIdx_of_le cs (by omega : j.1 ≤ k.1)).symm
  have hget : ∀ (j : Fin cs.length) (k : Fin (cs.eraseIdx j).length),
      (cs.eraseIdx j)[k.1]'k.2 = cs[if k.1 < j.1 then k.1 else k.1 + 1]'(by
        have hlen : (cs.eraseIdx j.1).length = cs.length - 1 := List.length_eraseIdx_of_lt j.2
        have := k.2; split_ifs <;> omega) := by
    intro j k
    rw [List.getElem_eraseIdx]
    by_cases h : k.1 < j.1
    · rw [dif_pos h]; simp only [h, ↓reduceIte]
    · rw [dif_neg h]; simp only [h, ↓reduceIte]
  have hL_neg : (∑ j : Fin cs.length, ∑ k : Fin (cs.eraseIdx j).length,
      ((-1 : ℂ) ^ ((j : ℕ) + 1 + (k : ℕ))) * (a ⬝ᵥ (W *ᵥ cs[j.1]'j.2)) *
        (b ⬝ᵥ (W *ᵥ (cs.eraseIdx j)[k.1]'k.2)) * pfaffianList W ((cs.eraseIdx j).eraseIdx k)) =
      -(∑ p ∈ P,
        ((-1 : ℂ) ^ ((p.1 : ℕ) + (p.2 : ℕ) - (if p.1 < p.2 then 1 else 0))) *
          ((a ⬝ᵥ (W *ᵥ cs[p.1])) * (b ⬝ᵥ (W *ᵥ cs[p.2]))) *
          pfaffianList W ((cs.eraseIdx (max p.1.1 p.2.1)).eraseIdx (min p.1.1 p.2.1))) := by
    rw [← hbij (fun j m => (a ⬝ᵥ (W *ᵥ cs[j])) * (b ⬝ᵥ (W *ᵥ cs[m]))), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro k _
    simp only [Fin.getElem_fin]
    rw [hget j k, show (j : ℕ) + 1 + (k : ℕ) = ((j : ℕ) + (k : ℕ)) + 1 by omega, pow_succ]; ring
  have hR' : (∑ j : Fin cs.length, ∑ k : Fin (cs.eraseIdx j).length,
      ((-1 : ℂ) ^ ((j : ℕ) + (k : ℕ))) * (b ⬝ᵥ (W *ᵥ cs[j.1]'j.2)) *
        (a ⬝ᵥ (W *ᵥ (cs.eraseIdx j)[k.1]'k.2)) * pfaffianList W ((cs.eraseIdx j).eraseIdx k)) =
      ∑ p ∈ P,
        ((-1 : ℂ) ^ ((p.1 : ℕ) + (p.2 : ℕ) - (if p.1 < p.2 then 1 else 0))) *
          ((b ⬝ᵥ (W *ᵥ cs[p.1])) * (a ⬝ᵥ (W *ᵥ cs[p.2]))) *
          pfaffianList W ((cs.eraseIdx (max p.1.1 p.2.1)).eraseIdx (min p.1.1 p.2.1)) := by
    rw [← hbij (fun j m => (b ⬝ᵥ (W *ᵥ cs[j])) * (a ⬝ᵥ (W *ᵥ cs[m])))]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    simp only [Fin.getElem_fin]
    rw [hget j k]; ring
  rw [hL_neg, hR', ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact Ne.symm hp
  · intro p₁ _ p₂ _ h; rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1
  · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact Ne.symm hp
  · intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    rw [max_comm p.2.1 p.1.1, min_comm p.2.1 p.1.1]
    have hsign : (-1 : ℂ) ^ ((p.1 : ℕ) + (p.2 : ℕ) - (if p.1 < p.2 then 1 else 0)) =
        -((-1 : ℂ) ^ ((p.2 : ℕ) + (p.1 : ℕ) - (if p.2 < p.1 then 1 else 0))) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [hlt, lt_asymm hlt, ↓reduceIte, Nat.sub_zero]
        have hpos : 1 ≤ (p.1 : ℕ) + (p.2 : ℕ) := by have : p.1.1 < p.2.1 := hlt; omega
        rw [add_comm (p.2 : ℕ) (p.1 : ℕ)]
        conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
        ring
      · simp only [hgt, lt_asymm hgt, ↓reduceIte, Nat.sub_zero]
        have hpos : 1 ≤ (p.1 : ℕ) + (p.2 : ℕ) := by have : p.2.1 < p.1.1 := hgt; omega
        rw [add_comm (p.2 : ℕ) (p.1 : ℕ)]
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
        ring
    rw [hsign]; ring

theorem pfaffianList_append_of_ortho {κ : Type*} [Fintype κ]
    (W : Matrix κ κ ℂ) :
    ∀ (n : ℕ) (L₁ L₂ : List (κ → ℂ)), L₁.length = n →
      (∀ u ∈ L₁, ∀ v ∈ L₂, u ⬝ᵥ (W *ᵥ v) = 0 ∧ v ⬝ᵥ (W *ᵥ u) = 0) →
      pfaffianList W (L₁ ++ L₂) = pfaffianList W L₁ * pfaffianList W L₂ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L₁ L₂ hlen hortho
    cases L₁ with
    | nil => simp [pfaffianList]
    | cons c₀ cs =>
      rw [List.cons_append, pfaffianList, pfaffianList, Finset.sum_mul]
      have hlen_app : (cs ++ L₂).length = cs.length + L₂.length := List.length_append
      have hsplit :
          ∑ j : Fin (cs ++ L₂).length,
            ((-1 : ℂ) ^ (j : ℕ)) * (c₀ ⬝ᵥ (W *ᵥ (cs ++ L₂)[j])) *
              pfaffianList W ((cs ++ L₂).eraseIdx j) =
          ∑ j : Fin cs.length,
            ((-1 : ℂ) ^ (j : ℕ)) * (c₀ ⬝ᵥ (W *ᵥ cs[j])) *
              pfaffianList W ((cs.eraseIdx j) ++ L₂) := by
        let emb : Fin cs.length ↪ Fin (cs ++ L₂).length :=
          ⟨fun j => ⟨j.1, by rw [hlen_app]; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
        · rw [Finset.sum_image (fun _ _ _ _ h => emb.injective h)]
          apply Finset.sum_congr rfl; intro j _
          have hget : (cs ++ L₂)[(emb j).1]'(emb j).2 = cs[j.1]'j.2 := List.getElem_append_left j.2
          have herase : (cs ++ L₂).eraseIdx (emb j).1 = cs.eraseIdx j.1 ++ L₂ :=
            List.eraseIdx_append_of_lt_length j.2 L₂
          simp only [Fin.getElem_fin, emb] at hget herase ⊢
          rw [hget, herase]; rfl
        · intro j _ hj
          have hge : cs.length ≤ j.1 := by
            by_contra hlt; push Not at hlt
            exact hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩)
          have hmem : (cs ++ L₂)[j.1]'j.2 ∈ L₂ := by
            rw [List.getElem_append_right hge]; exact List.getElem_mem _
          simp only [Fin.getElem_fin]
          rw [(hortho c₀ List.mem_cons_self _ hmem).1, mul_zero, zero_mul]
      rw [hsplit]
      apply Finset.sum_congr rfl; intro j _
      have hlt : (cs.eraseIdx j.1).length < n := by
        rw [List.length_eraseIdx_of_lt j.2]; simp at hlen; omega
      have hortho' : ∀ u ∈ cs.eraseIdx j.1, ∀ v ∈ L₂, u ⬝ᵥ (W *ᵥ v) = 0 ∧ v ⬝ᵥ (W *ᵥ u) = 0 :=
        fun u hu v hv => hortho u (List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx hu)) v hv
      rw [ih _ hlt (cs.eraseIdx j.1) L₂ rfl hortho']; ring

lemma pfaffianList_swap_adj {κ : Type*} [Fintype κ]
    (W : Matrix κ κ ℂ) :
    ∀ (n : ℕ) (P : List (κ → ℂ)) (a b : κ → ℂ) (Q : List (κ → ℂ)),
      P.length = n → a ⬝ᵥ (W *ᵥ b) = 0 → b ⬝ᵥ (W *ᵥ a) = 0 →
      pfaffianList W (P ++ a :: b :: Q) = -pfaffianList W (P ++ b :: a :: Q) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro P a b Q hlen hab hba
    cases P with
    | nil => exact pfaffianList_swap_head W a b Q hab hba
    | cons c₀ ps =>
      simp only [List.cons_append]
      rw [pfaffianList, pfaffianList, ← Finset.sum_neg_distrib]
      have hlen1 : (ps ++ a :: b :: Q).length = ps.length + 2 + Q.length := by simp; omega
      have hlen2 : (ps ++ b :: a :: Q).length = ps.length + 2 + Q.length := by simp; omega
      let f : Fin (ps ++ a :: b :: Q).length → Fin (ps ++ b :: a :: Q).length := fun j =>
        if h1 : j.1 = ps.length then ⟨ps.length + 1, by omega⟩
        else if h2 : j.1 = ps.length + 1 then ⟨ps.length, by omega⟩
        else ⟨j.1, by omega⟩
      refine Finset.sum_bij (fun j _ => f j) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h
        simp only [f] at h
        by_cases h1 : j₁.1 = ps.length <;> by_cases h2 : j₁.1 = ps.length + 1 <;>
        by_cases h3 : j₂.1 = ps.length <;> by_cases h4 : j₂.1 = ps.length + 1 <;>
        simp only [h1, h2, h3, h4, ↓reduceDIte] at h <;>
        first
        | exact Fin.ext (by omega)
        | (have hval := congrArg Fin.val h; simp at hval; try exact Fin.ext (by omega))
      · intro j _
        by_cases h1 : j.1 = ps.length
        · exact ⟨⟨ps.length + 1, by omega⟩, Finset.mem_univ _, by ext; simp [f, h1]⟩
        · by_cases h2 : j.1 = ps.length + 1
          · exact ⟨⟨ps.length, by omega⟩, Finset.mem_univ _, by ext; simp [f, h2]⟩
          · exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, by ext; simp [f, h1, h2]⟩
      · intro j _
        simp only [f, Fin.getElem_fin]
        by_cases h1 : j.1 = ps.length
        · simp only [h1, ↓reduceDIte]
          have hg1 : (ps ++ a :: b :: Q)[ps.length]'(by omega) = a := by simp
          have hg2 : (ps ++ b :: a :: Q)[ps.length + 1]'(by omega) = a := by
            rw [List.getElem_append_right (by omega)]; simp
          have he1 : (ps ++ a :: b :: Q).eraseIdx ps.length = ps ++ b :: Q := by
            rw [List.eraseIdx_append_of_length_le (le_refl _)]; simp
          have he2 : (ps ++ b :: a :: Q).eraseIdx (ps.length + 1) = ps ++ b :: Q := by
            rw [List.eraseIdx_append_of_length_le (by omega)]; simp
          rw [hg1, hg2, he1, he2, pow_succ]; ring
        · by_cases h2 : j.1 = ps.length + 1
          · simp only [h2, show ¬ ps.length + 1 = ps.length by omega, ↓reduceDIte]
            have hg1 : (ps ++ a :: b :: Q)[ps.length + 1]'(by omega) = b := by
              rw [List.getElem_append_right (by omega)]; simp
            have hg2 : (ps ++ b :: a :: Q)[ps.length]'(by omega) = b := by simp
            have he1 : (ps ++ a :: b :: Q).eraseIdx (ps.length + 1) = ps ++ a :: Q := by
              rw [List.eraseIdx_append_of_length_le (by omega)]; simp
            have he2 : (ps ++ b :: a :: Q).eraseIdx ps.length = ps ++ a :: Q := by
              rw [List.eraseIdx_append_of_length_le (le_refl _)]; simp
            rw [hg1, hg2, he1, he2, pow_succ]; ring
          · simp only [h1, h2, ↓reduceDIte]
            by_cases hlt : j.1 < ps.length
            · have hg1 : (ps ++ a :: b :: Q)[j.1]'j.2 = ps[j.1]'hlt := List.getElem_append_left hlt
              have hg2 : (ps ++ b :: a :: Q)[j.1]'(by omega) = ps[j.1]'hlt := List.getElem_append_left hlt
              have he1 : (ps ++ a :: b :: Q).eraseIdx j.1 = ps.eraseIdx j.1 ++ a :: b :: Q :=
                List.eraseIdx_append_of_lt_length hlt _
              have he2 : (ps ++ b :: a :: Q).eraseIdx j.1 = ps.eraseIdx j.1 ++ b :: a :: Q :=
                List.eraseIdx_append_of_lt_length hlt _
              rw [hg1, hg2, he1, he2]
              have hlt' : (ps.eraseIdx j.1).length < n := by
                rw [List.length_eraseIdx_of_lt hlt]; simp at hlen; omega
              rw [ih _ hlt' (ps.eraseIdx j.1) a b Q rfl hab hba]; ring
            · have hg1 : (ps ++ a :: b :: Q)[j.1]'j.2 = Q[j.1 - ps.length - 2]'(by omega) := by
                rw [List.getElem_append_right (by omega)]
                obtain ⟨m, hm⟩ : ∃ m, j.1 - ps.length = m + 2 := ⟨j.1 - ps.length - 2, by omega⟩
                simp only [hm, List.getElem_cons_succ, Nat.add_sub_cancel]
              have hg2 : (ps ++ b :: a :: Q)[j.1]'(by omega) = Q[j.1 - ps.length - 2]'(by omega) := by
                rw [List.getElem_append_right (by omega)]
                obtain ⟨m, hm⟩ : ∃ m, j.1 - ps.length = m + 2 := ⟨j.1 - ps.length - 2, by omega⟩
                simp only [hm, List.getElem_cons_succ, Nat.add_sub_cancel]
              have he1 : (ps ++ a :: b :: Q).eraseIdx j.1 = ps ++ a :: b :: Q.eraseIdx (j.1 - ps.length - 2) := by
                rw [List.eraseIdx_append_of_length_le (by omega)]
                have hidx : j.1 - ps.length = (j.1 - ps.length - 2) + 2 := by omega
                rw [hidx]; rfl
              have he2 : (ps ++ b :: a :: Q).eraseIdx j.1 = ps ++ b :: a :: Q.eraseIdx (j.1 - ps.length - 2) := by
                rw [List.eraseIdx_append_of_length_le (by omega)]
                have hidx : j.1 - ps.length = (j.1 - ps.length - 2) + 2 := by omega
                rw [hidx]; rfl
              rw [hg1, hg2, he1, he2]
              have hlt' : ps.length < n := by simp at hlen; omega
              rw [ih _ hlt' ps a b (Q.eraseIdx (j.1 - ps.length - 2)) rfl hab hba]; ring

/-- Reversal symmetry for Hermitian two-point matrix `W`: `star (pfaffianList W L) = pfaffianList W L.reverse`. -/
theorem pfaffianList_reverse_eq_star {κ : Type*} [Fintype κ]
    {W : Matrix κ κ ℂ} (hHerm : W.IsHermitian) :
    ∀ (n : ℕ) (L : List (κ → ℂ)), L.length = n →
      (∀ c ∈ L, ∀ i, (c i).im = 0) →
      star (pfaffianList W L) = pfaffianList W L.reverse := by
  have hbil : ∀ (c₁ c₂ : κ → ℂ), (∀ i, (c₁ i).im = 0) → (∀ i, (c₂ i).im = 0) →
      star (c₁ ⬝ᵥ (W *ᵥ c₂)) = c₂ ⬝ᵥ (W *ᵥ c₁) := by
    intro c₁ c₂ h1 h2
    simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _
    have hc1 : star (c₁ i) = c₁ i := Complex.conj_eq_iff_im.mpr (h1 i)
    have hc2 : star (c₂ j) = c₂ j := Complex.conj_eq_iff_im.mpr (h2 j)
    have hW : star (W i j) = W j i := congrFun (congrFun hHerm.eq j) i
    rw [hc1, hc2, hW]; ring
  have hlast : ∀ (n : ℕ) (L : List (κ → ℂ)) (b : κ → ℂ), L.length = n →
      pfaffianList W (L ++ [b]) =
        ∑ j : Fin L.length, ((-1 : ℂ) ^ (L.length - 1 - (j : ℕ))) *
          (L[j] ⬝ᵥ (W *ᵥ b)) * pfaffianList W (L.eraseIdx j) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro L b hlen
      cases L with
      | nil => simp [pfaffianList]
      | cons a M =>
        by_cases hOdd : Odd (a :: M).length
        · rw [List.cons_append, pfaffianList]
          have hlen_mb : (M ++ [b]).length = M.length + 1 := by simp
          have hsplit_mb :
              (∑ j : Fin (M ++ [b]).length,
                ((-1 : ℂ) ^ (j : ℕ)) * (a ⬝ᵥ (W *ᵥ (M ++ [b])[j])) *
                  pfaffianList W ((M ++ [b]).eraseIdx j)) =
              (∑ j : Fin M.length,
                ((-1 : ℂ) ^ (j : ℕ)) * (a ⬝ᵥ (W *ᵥ (M ++ [b])[j.1]'(by rw [hlen_mb]; omega))) *
                  pfaffianList W ((M ++ [b]).eraseIdx j.1)) +
              ((-1 : ℂ) ^ M.length) * (a ⬝ᵥ (W *ᵥ (M ++ [b])[M.length]'(by rw [hlen_mb]; omega))) *
                pfaffianList W ((M ++ [b]).eraseIdx M.length) := by
            rw [← Equiv.sum_comp (finCongr hlen_mb).symm, Fin.sum_univ_castSucc]
            rfl
          rw [hsplit_mb]
          have hlast_term :
              ((-1 : ℂ) ^ M.length) * (a ⬝ᵥ (W *ᵥ (M ++ [b])[M.length]'(by rw [hlen_mb]; omega))) *
                pfaffianList W ((M ++ [b]).eraseIdx M.length) =
              ((-1 : ℂ) ^ ((a :: M).length - 1 - 0)) * ((a :: M)[0] ⬝ᵥ (W *ᵥ b)) *
                pfaffianList W ((a :: M).eraseIdx 0) := by
            have hg : (M ++ [b])[M.length]'(by rw [hlen_mb]; omega) = b := by rw [List.getElem_append_right (le_refl _)]; simp
            have he : (M ++ [b]).eraseIdx M.length = M := by rw [List.eraseIdx_append_of_length_le (le_refl _)]; simp
            simp [hg, he]
          have hrhs_split :
              (∑ j : Fin (a :: M).length, ((-1 : ℂ) ^ ((a :: M).length - 1 - (j : ℕ))) *
                ((a :: M)[j] ⬝ᵥ (W *ᵥ b)) * pfaffianList W ((a :: M).eraseIdx j)) =
              ((-1 : ℂ) ^ ((a :: M).length - 1 - 0)) * ((a :: M)[0] ⬝ᵥ (W *ᵥ b)) *
                pfaffianList W ((a :: M).eraseIdx 0) +
              ∑ j : Fin M.length, ((-1 : ℂ) ^ ((a :: M).length - 1 - ((j : ℕ) + 1))) *
                ((a :: M)[j.succ] ⬝ᵥ (W *ᵥ b)) * pfaffianList W ((a :: M).eraseIdx j.succ) :=
            Fin.sum_univ_succ (n := M.length) _
          rw [hrhs_split, add_comm, ← hlast_term]
          congr 1
          have hLHS :
              ∑ j : Fin M.length,
                ((-1 : ℂ) ^ (j : ℕ)) * (a ⬝ᵥ (W *ᵥ (M ++ [b])[j.1]'(by rw [hlen_mb]; omega))) *
                  pfaffianList W ((M ++ [b]).eraseIdx j.1) =
              ∑ j : Fin M.length, ∑ k : Fin (M.eraseIdx j.1).length,
                ((-1 : ℂ) ^ ((j : ℕ) + (M.length - 2 - (k : ℕ)))) *
                  (a ⬝ᵥ (W *ᵥ M[j])) * ((M.eraseIdx j.1)[k] ⬝ᵥ (W *ᵥ b)) *
                  pfaffianList W ((M.eraseIdx j.1).eraseIdx k) := by
            apply Finset.sum_congr rfl; intro j _
            have hg : (M ++ [b])[j.1]'(by rw [hlen_mb]; omega) = M[j.1]'j.2 := List.getElem_append_left j.2
            have he : (M ++ [b]).eraseIdx j.1 = M.eraseIdx j.1 ++ [b] := List.eraseIdx_append_of_lt_length j.2 [b]
            have hlt : (M.eraseIdx j.1).length < n := by rw [List.length_eraseIdx_of_lt j.2]; simp at hlen; omega
            rw [hg, he, ih _ hlt (M.eraseIdx j.1) b rfl, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k _
            have hlen_j : (M.eraseIdx j.1).length = M.length - 1 := List.length_eraseIdx_of_lt j.2
            have hlen_e : (M.eraseIdx j.1).length - 1 - k.1 = M.length - 2 - k.1 := by omega
            rw [hlen_e, pow_add]; simp only [Fin.getElem_fin]; ring
          have hRHS :
              ∑ j : Fin M.length,
                ((-1 : ℂ) ^ (M.length - (j : ℕ) - 1)) * (M[j] ⬝ᵥ (W *ᵥ b)) *
                  pfaffianList W (a :: M.eraseIdx j.1) =
              ∑ j : Fin M.length, ∑ k : Fin (M.eraseIdx j.1).length,
                ((-1 : ℂ) ^ ((M.length - (j : ℕ) - 1) + (k : ℕ))) *
                  (M[j] ⬝ᵥ (W *ᵥ b)) * (a ⬝ᵥ (W *ᵥ (M.eraseIdx j.1)[k])) *
                  pfaffianList W ((M.eraseIdx j.1).eraseIdx k) := by
            apply Finset.sum_congr rfl; intro j _
            rw [pfaffianList, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k _
            rw [pow_add]; ring
          have hRHS_clean :
              ∑ j : Fin M.length,
                ((-1 : ℂ) ^ ((a :: M).length - 1 - ((j : ℕ) + 1))) *
                  ((a :: M)[j.succ] ⬝ᵥ (W *ᵥ b)) * pfaffianList W ((a :: M).eraseIdx j.succ) =
              ∑ j : Fin M.length,
                ((-1 : ℂ) ^ (M.length - (j : ℕ) - 1)) * (M[j] ⬝ᵥ (W *ᵥ b)) *
                  pfaffianList W (a :: M.eraseIdx j.1) := by
            apply Finset.sum_congr rfl; intro j _
            simp only [Fin.getElem_fin, List.length_cons, Nat.add_sub_cancel, Fin.val_succ, List.getElem_cons_succ,
              List.eraseIdx_cons_succ]
            rw [Nat.sub_sub]
          rw [hRHS_clean, hLHS, hRHS]
          let P := (Finset.univ : Finset (Fin M.length × Fin M.length)).filter fun p => p.1 ≠ p.2
          have hMeven : Even M.length := by rcases hOdd with ⟨m, hm⟩; simp at hm; exact ⟨m, by omega⟩
          have hMneg1 : ∀ d : ℕ, d ≤ M.length → ((-1 : ℂ) ^ (M.length - d)) = (-1 : ℂ) ^ d := by
            intro d hd
            rcases hMeven with ⟨m, hm⟩
            have h1 : ((-1 : ℂ) ^ (M.length - d)) * ((-1 : ℂ) ^ d) = 1 := by
              rw [← pow_add, Nat.sub_add_cancel hd, hm, ← two_mul, pow_mul]; norm_num
            have h2 : ((-1 : ℂ) ^ d) * ((-1 : ℂ) ^ d) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
            calc (-1 : ℂ) ^ (M.length - d) = ((-1 : ℂ) ^ (M.length - d)) * (((-1 : ℂ) ^ d) * ((-1 : ℂ) ^ d)) := by rw [h2, mul_one]
              _ = (((-1 : ℂ) ^ (M.length - d)) * ((-1 : ℂ) ^ d)) * ((-1 : ℂ) ^ d) := by rw [mul_assoc]
              _ = (-1 : ℂ) ^ d := by rw [h1, one_mul]
          let toPair : (Σ j : Fin M.length, Fin (M.eraseIdx j).length) → Fin M.length × Fin M.length :=
            fun ⟨j, k⟩ =>
              have hle : (M.eraseIdx j.1).length = M.length - 1 := List.length_eraseIdx_of_lt j.2
              if h : k.1 < j.1 then (j, ⟨k.1, by omega⟩) else (j, ⟨k.1 + 1, by omega⟩)
          have hL_to_P :
              (∑ j : Fin M.length, ∑ k : Fin (M.eraseIdx j.1).length,
                ((-1 : ℂ) ^ ((j : ℕ) + (M.length - 2 - (k : ℕ)))) *
                  (a ⬝ᵥ (W *ᵥ M[j])) * ((M.eraseIdx j.1)[k] ⬝ᵥ (W *ᵥ b)) *
                  pfaffianList W ((M.eraseIdx j.1).eraseIdx k)) =
              ∑ p ∈ P,
                ((-1 : ℂ) ^ ((p.1 : ℕ) + (p.2 : ℕ) + (if p.1 < p.2 then 1 else 0))) *
                  (a ⬝ᵥ (W *ᵥ M[p.1])) * (M[p.2] ⬝ᵥ (W *ᵥ b)) *
                  pfaffianList W ((M.eraseIdx (max p.1.1 p.2.1)).eraseIdx (min p.1.1 p.2.1)) := by
            rw [← Fintype.sum_sigma']
            refine Finset.sum_bij (fun x _ => toPair x) ?_ ?_ ?_ ?_
            · intro ⟨j, k⟩ _; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, toPair]
              split_ifs with h <;> intro heq <;> (have := congrArg Fin.val heq; dsimp only at this; omega)
            · intro ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ heq; simp only [toPair] at heq
              split_ifs at heq with h1 h2 h2
              · rcases Prod.mk.inj heq with ⟨rfl, hk⟩
                have hkv : k₁.1 = k₂.1 := by simpa using congrArg Fin.val hk
                exact Sigma.ext rfl (heq_of_eq (Fin.ext hkv))
              · rcases Prod.mk.inj heq with ⟨rfl, hk⟩; have := congrArg Fin.val hk; dsimp only at this; omega
              · rcases Prod.mk.inj heq with ⟨rfl, hk⟩; have := congrArg Fin.val hk; dsimp only at this; omega
              · rcases Prod.mk.inj heq with ⟨rfl, hk⟩
                have hk' : k₁.1 = k₂.1 := by have := congrArg Fin.val hk; dsimp only at this; omega
                exact Sigma.ext rfl (heq_of_eq (Fin.ext hk'))
            · intro ⟨j, m⟩ hjm
              have hne : j ≠ m := (Finset.mem_filter.mp hjm).2
              have hle : (M.eraseIdx j.1).length = M.length - 1 := List.length_eraseIdx_of_lt j.2
              by_cases hlt : m.1 < j.1
              · exact ⟨⟨j, ⟨m.1, by omega⟩⟩, Finset.mem_univ _, by simp [toPair, hlt]⟩
              · have hgt : j.1 < m.1 := by have : j.1 ≠ m.1 := fun h => hne (Fin.ext h); omega
                refine ⟨⟨j, ⟨m.1 - 1, by omega⟩⟩, Finset.mem_univ _, ?_⟩
                simp only [toPair, show ¬ m.1 - 1 < j.1 by omega, ↓reduceDIte]
                ext <;> simp; omega
            · intro ⟨j, k⟩ _
              simp only [toPair, Fin.getElem_fin]
              have hle : (M.eraseIdx j.1).length = M.length - 1 := List.length_eraseIdx_of_lt j.2
              have hkM : k.1 + 2 ≤ M.length := by have := k.2; omega
              have hsign_k : (-1 : ℂ) ^ (M.length - 2 - k.1) = (-1 : ℂ) ^ k.1 := by
                rw [show M.length - 2 - k.1 = M.length - (k.1 + 2) by omega, hMneg1 (k.1 + 2) hkM, pow_add]; norm_num
              by_cases h : k.1 < j.1
              · simp only [h, ↓reduceDIte, Fin.lt_def, show ¬ j.1 < k.1 by omega, ↓reduceIte, add_zero]
                have hget_e : (M.eraseIdx j.1)[k.1]'k.2 = M[k.1]'(by omega) := by rw [List.getElem_eraseIdx, dif_pos h]
                rw [pow_add, hsign_k, ← pow_add, hget_e,
                  max_eq_left (le_of_lt h), min_eq_right (le_of_lt h)]
              · simp only [h, ↓reduceDIte, Fin.lt_def, show j.1 < k.1 + 1 by omega, ↓reduceIte]
                have hget_e : (M.eraseIdx j.1)[k.1]'k.2 = M[k.1 + 1]'(by omega) := by rw [List.getElem_eraseIdx, dif_neg h]
                rw [pow_add, hsign_k, ← pow_add, hget_e,
                  max_eq_right (by omega), min_eq_left (by omega),
                  (eraseIdx_eraseIdx_of_le M (by omega : j.1 ≤ k.1)).symm]
                have hpow : (-1 : ℂ) ^ (j.1 + (k.1 + 1) + 1) = (-1 : ℂ) ^ (j.1 + k.1) := by
                  rw [show j.1 + (k.1 + 1) + 1 = (j.1 + k.1) + 2 by omega, pow_add]; norm_num
                rw [hpow]
          have hR_to_P :
              (∑ j : Fin M.length, ∑ k : Fin (M.eraseIdx j.1).length,
                ((-1 : ℂ) ^ ((M.length - (j : ℕ) - 1) + (k : ℕ))) *
                  (M[j] ⬝ᵥ (W *ᵥ b)) * (a ⬝ᵥ (W *ᵥ (M.eraseIdx j.1)[k])) *
                  pfaffianList W ((M.eraseIdx j.1).eraseIdx k)) =
              ∑ p ∈ P,
                ((-1 : ℂ) ^ ((p.1 : ℕ) + (p.2 : ℕ) + (if p.2 < p.1 then 1 else 0))) *
                  (M[p.1] ⬝ᵥ (W *ᵥ b)) * (a ⬝ᵥ (W *ᵥ M[p.2])) *
                  pfaffianList W ((M.eraseIdx (max p.1.1 p.2.1)).eraseIdx (min p.1.1 p.2.1)) := by
            rw [← Fintype.sum_sigma']
            refine Finset.sum_bij (fun x _ => toPair x) ?_ ?_ ?_ ?_
            · intro ⟨j, k⟩ _; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, toPair]
              split_ifs with h <;> intro heq <;> (have := congrArg Fin.val heq; dsimp only at this; omega)
            · intro ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ heq; simp only [toPair] at heq
              split_ifs at heq with h1 h2 h2
              · rcases Prod.mk.inj heq with ⟨rfl, hk⟩
                have hkv : k₁.1 = k₂.1 := by simpa using congrArg Fin.val hk
                exact Sigma.ext rfl (heq_of_eq (Fin.ext hkv))
              · rcases Prod.mk.inj heq with ⟨rfl, hk⟩; have := congrArg Fin.val hk; dsimp only at this; omega
              · rcases Prod.mk.inj heq with ⟨rfl, hk⟩; have := congrArg Fin.val hk; dsimp only at this; omega
              · rcases Prod.mk.inj heq with ⟨rfl, hk⟩
                have hk' : k₁.1 = k₂.1 := by have := congrArg Fin.val hk; dsimp only at this; omega
                exact Sigma.ext rfl (heq_of_eq (Fin.ext hk'))
            · intro ⟨j, m⟩ hjm
              have hne : j ≠ m := (Finset.mem_filter.mp hjm).2
              have hle : (M.eraseIdx j.1).length = M.length - 1 := List.length_eraseIdx_of_lt j.2
              by_cases hlt : m.1 < j.1
              · exact ⟨⟨j, ⟨m.1, by omega⟩⟩, Finset.mem_univ _, by simp [toPair, hlt]⟩
              · have hgt : j.1 < m.1 := by have : j.1 ≠ m.1 := fun h => hne (Fin.ext h); omega
                refine ⟨⟨j, ⟨m.1 - 1, by omega⟩⟩, Finset.mem_univ _, ?_⟩
                simp only [toPair, show ¬ m.1 - 1 < j.1 by omega, ↓reduceDIte]
                ext <;> simp; omega
            · intro ⟨j, k⟩ _
              simp only [toPair, Fin.getElem_fin]
              have hle : (M.eraseIdx j.1).length = M.length - 1 := List.length_eraseIdx_of_lt j.2
              have hsign_j : (-1 : ℂ) ^ (M.length - j.1 - 1) = (-1 : ℂ) ^ (j.1 + 1) := by
                rw [show M.length - j.1 - 1 = M.length - (j.1 + 1) by omega, hMneg1 (j.1 + 1) j.2]
              by_cases h : k.1 < j.1
              · simp only [h, ↓reduceDIte, Fin.lt_def, ↓reduceIte]
                have hget_e : (M.eraseIdx j.1)[k.1]'k.2 = M[k.1]'(by omega) := by rw [List.getElem_eraseIdx, dif_pos h]
                rw [pow_add, hsign_j, ← pow_add, hget_e,
                  max_eq_left (le_of_lt h), min_eq_right (le_of_lt h),
                  show j.1 + 1 + k.1 = j.1 + k.1 + 1 by omega]
              · simp only [h, ↓reduceDIte, Fin.lt_def, show ¬ k.1 + 1 < j.1 by omega, ↓reduceIte, add_zero]
                have hget_e : (M.eraseIdx j.1)[k.1]'k.2 = M[k.1 + 1]'(by omega) := by rw [List.getElem_eraseIdx, dif_neg h]
                rw [pow_add, hsign_j, ← pow_add, hget_e,
                  max_eq_right (by omega), min_eq_left (by omega),
                  (eraseIdx_eraseIdx_of_le M (by omega : j.1 ≤ k.1)).symm,
                  show j.1 + 1 + k.1 = j.1 + (k.1 + 1) by omega]
          rw [hL_to_P, hR_to_P]
          refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro p hp; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact Ne.symm hp
          · intro p₁ _ p₂ _ h; rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1
          · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact Ne.symm hp
          · intro p _
            rw [max_comm p.2.1 p.1.1, min_comm p.2.1 p.1.1, add_comm p.2.1 p.1.1]; ring
        · have hEven : Even (a :: M).length := Nat.not_odd_iff_even.mp hOdd
          have hOdd_app : Odd ((a :: M) ++ [b]).length := by
            rcases hEven with ⟨m, hm⟩; exact ⟨m, by rw [List.length_append, List.length_singleton, hm]; ring⟩
          rw [pfaffianList_odd_zero W _ _ rfl hOdd_app]
          symm
          apply Finset.sum_eq_zero; intro j _
          have hOdd_e : Odd ((a :: M).eraseIdx j.1).length := by
            rw [List.length_eraseIdx_of_lt j.2]
            rcases hEven with ⟨m, hm⟩
            have hpos : 0 < (a :: M).length := by simp
            exact ⟨m - 1, by omega⟩
          rw [pfaffianList_odd_zero W _ _ rfl hOdd_e, mul_zero]
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L hlen hreal
    cases L with
    | nil => simp [pfaffianList]
    | cons c₀ cs =>
      rw [pfaffianList, List.reverse_cons, hlast cs.length cs.reverse c₀ (List.length_reverse)]
      rw [star_sum]
      refine Finset.sum_bij (fun j _ => ⟨cs.length - 1 - j.1, by simp; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h; have := congrArg Fin.val h; simp at this; exact Fin.ext (by omega)
      · intro k _
        refine ⟨⟨cs.length - 1 - k.1, by have := k.2; simp at this; omega⟩, Finset.mem_univ _, ?_⟩
        ext; simp only [List.length_reverse]; have := k.2; simp at this; omega
      · intro j _
        simp only [star_mul', List.length_reverse, Fin.getElem_fin]
        have hidx : cs.length - 1 - (cs.length - 1 - j.1) = j.1 := by omega
        have hget : cs.reverse[cs.length - 1 - j.1]'(by rw [List.length_reverse]; omega) = cs[j.1]'j.2 := by
          rw [List.getElem_reverse]; congr 1
        have herase : cs.reverse.eraseIdx (cs.length - 1 - j.1) = (cs.eraseIdx j.1).reverse := by
          have hlen_c : (cs.eraseIdx j.1).length = cs.length - 1 := List.length_eraseIdx_of_lt j.2
          apply List.ext_getElem
          · rw [List.length_eraseIdx_of_lt (by simp; omega), List.length_reverse, List.length_reverse, hlen_c]
          · intro i hi1 hi2
            have hi_lt : i < cs.length - 1 := by rw [List.length_reverse, hlen_c] at hi2; exact hi2
            rw [List.getElem_reverse, List.getElem_eraseIdx, List.getElem_eraseIdx]
            by_cases hlt : i < cs.length - 1 - j.1
            · rw [dif_pos hlt, dif_neg (by rw [hlen_c]; omega), List.getElem_reverse]
              congr 1; rw [hlen_c]; omega
            · rw [dif_neg hlt, dif_pos (by rw [hlen_c]; omega), List.getElem_reverse]
              congr 1; rw [hlen_c]; omega
        have hstar_pow : star ((-1 : ℂ) ^ (j : ℕ)) = (-1 : ℂ) ^ (j : ℕ) := by simp
        have hlt : (cs.eraseIdx j.1).length < n := by rw [List.length_eraseIdx_of_lt j.2]; simp at hlen; omega
        have hreal' : ∀ c ∈ cs.eraseIdx j.1, ∀ i, (c i).im = 0 := fun c hc =>
          hreal c (List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx hc))
        rw [hidx, hget, herase, hstar_pow,
          hbil c₀ cs[j.1] (hreal c₀ List.mem_cons_self) (hreal cs[j.1] (List.mem_cons_of_mem _ (List.getElem_mem _))),
          ih _ hlt (cs.eraseIdx j.1) rfl hreal']
        try ring

/-- Graded subset expansion of `pfaffianList (W₁ + W₂) L`. -/
theorem pfaffianList_add {κ : Type*} [Fintype κ]
    (W₁ W₂ : Matrix κ κ ℂ) (L : List (κ → ℂ)) :
    pfaffianList (W₁ + W₂) L =
      ∑ A : Finset (Fin L.length),
        gradedSign A * pfaffianList W₁ (sublistFinset L A) * pfaffianList W₂ (sublistFinset L Aᶜ) := by
  let Wbig : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ :=
    Matrix.of fun x y => match x, y with
      | Sum.inl i, Sum.inl j => W₁ i j
      | Sum.inr i, Sum.inr j => W₂ i j
      | _, _ => 0
  let inlV : (κ → ℂ) → (κ ⊕ κ → ℂ) := fun c x => match x with | Sum.inl i => c i | Sum.inr _ => 0
  let inrV : (κ → ℂ) → (κ ⊕ κ → ℂ) := fun c x => match x with | Sum.inl _ => 0 | Sum.inr i => c i
  have hbil_inl_inl : ∀ u v : κ → ℂ, inlV u ⬝ᵥ (Wbig *ᵥ inlV v) = u ⬝ᵥ (W₁ *ᵥ v) := fun u v => by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, inlV, Wbig, Matrix.of_apply,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hbil_inr_inr : ∀ u v : κ → ℂ, inrV u ⬝ᵥ (Wbig *ᵥ inrV v) = u ⬝ᵥ (W₂ *ᵥ v) := fun u v => by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, inrV, Wbig, Matrix.of_apply,
      mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
  have hbil_cross : ∀ u v : κ → ℂ,
      inlV u ⬝ᵥ (Wbig *ᵥ inrV v) = 0 ∧ inrV v ⬝ᵥ (Wbig *ᵥ inlV u) = 0 := fun u v => by
    constructor <;> simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, inlV, inrV, Wbig]
  have hcongr : ∀ (M₁ : Matrix κ κ ℂ) (M₂ : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ)
      (f₁ : (κ → ℂ) → κ → ℂ) (f₂ : (κ → ℂ) → κ ⊕ κ → ℂ),
      (∀ x y, f₁ x ⬝ᵥ (M₁ *ᵥ f₁ y) = f₂ x ⬝ᵥ (M₂ *ᵥ f₂ y)) →
      ∀ (m : ℕ) (xs : List (κ → ℂ)), xs.length = m →
        pfaffianList M₁ (xs.map f₁) = pfaffianList M₂ (xs.map f₂) := by
    intro M₁ M₂ f₁ f₂ hfeq m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro xs hlen
      cases xs with
      | nil => simp [pfaffianList]
      | cons x xs' =>
        simp only [List.map_cons]
        rw [pfaffianList, pfaffianList]
        refine Finset.sum_bij (fun j _ => ⟨j.1, by simpa using j.2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro k _; exact ⟨⟨k.1, by simpa using k.2⟩, Finset.mem_univ _, rfl⟩
        · intro j _
          have hj : j.1 < xs'.length := by simpa using j.2
          have hlt : (xs'.eraseIdx j.1).length < m := by
            rw [List.length_eraseIdx_of_lt hj]; simp at hlen; omega
          simp only [Fin.getElem_fin, List.getElem_map, hfeq, List.eraseIdx_map]
          rw [ih _ hlt (xs'.eraseIdx j.1) rfl]
  have hstep1 : pfaffianList (W₁ + W₂) L = pfaffianList Wbig (L.map fun c => inlV c + inrV c) := by
    simpa [List.map_id] using hcongr (W₁ + W₂) Wbig id (fun c => inlV c + inrV c) (fun u v => by
      simp only [id_eq, add_dotProduct, Matrix.mulVec_add, dotProduct_add, Matrix.add_mulVec,
        hbil_inl_inl, hbil_inr_inr, (hbil_cross u v).1, (hbil_cross v u).2, add_zero, zero_add]) L.length L rfl
  have hadd_slot : ∀ (m : ℕ) (P : List (κ ⊕ κ → ℂ)) (x y : κ ⊕ κ → ℂ) (Q : List (κ ⊕ κ → ℂ)),
      P.length = m →
      pfaffianList Wbig (P ++ (x + y) :: Q) =
        pfaffianList Wbig (P ++ x :: Q) + pfaffianList Wbig (P ++ y :: Q) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro P x y Q hlen
      cases P with
      | nil =>
        simp only [List.nil_append]
        rw [pfaffianList, pfaffianList, pfaffianList, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        rw [add_dotProduct]; ring
      | cons c₀ ps =>
        simp only [List.cons_append]
        rw [pfaffianList, pfaffianList, pfaffianList]
        have hlen_e : (ps ++ (x + y) :: Q).length = ps.length + 1 + Q.length := by simp; omega
        have hlen_x : (ps ++ x :: Q).length = ps.length + 1 + Q.length := by simp; omega
        have hlen_y : (ps ++ y :: Q).length = ps.length + 1 + Q.length := by simp; omega
        have hre_x : ∑ j : Fin (ps ++ x :: Q).length,
              ((-1 : ℂ) ^ (j : ℕ)) * (c₀ ⬝ᵥ (Wbig *ᵥ (ps ++ x :: Q)[j])) * pfaffianList Wbig ((ps ++ x :: Q).eraseIdx j) =
            ∑ j : Fin (ps ++ (x + y) :: Q).length,
              ((-1 : ℂ) ^ (j : ℕ)) * (c₀ ⬝ᵥ (Wbig *ᵥ (ps ++ x :: Q)[j.1]'(by omega))) * pfaffianList Wbig ((ps ++ x :: Q).eraseIdx j.1) := by
          symm; refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h)) (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        have hre_y : ∑ j : Fin (ps ++ y :: Q).length,
              ((-1 : ℂ) ^ (j : ℕ)) * (c₀ ⬝ᵥ (Wbig *ᵥ (ps ++ y :: Q)[j])) * pfaffianList Wbig ((ps ++ y :: Q).eraseIdx j) =
            ∑ j : Fin (ps ++ (x + y) :: Q).length,
              ((-1 : ℂ) ^ (j : ℕ)) * (c₀ ⬝ᵥ (Wbig *ᵥ (ps ++ y :: Q)[j.1]'(by omega))) * pfaffianList Wbig ((ps ++ y :: Q).eraseIdx j.1) := by
          symm; refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h)) (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        rw [hre_x, hre_y, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        simp only [Fin.getElem_fin]
        by_cases hje : j.1 = ps.length
        · have hg1 : (ps ++ (x + y) :: Q)[j.1]'j.2 = x + y := by simp [hje]
          have hg2 : (ps ++ x :: Q)[j.1]'(by omega) = x := by simp [hje]
          have hg3 : (ps ++ y :: Q)[j.1]'(by omega) = y := by simp [hje]
          have he1 : (ps ++ (x + y) :: Q).eraseIdx j.1 = ps ++ Q := by
            rw [hje, List.eraseIdx_append_of_length_le (le_refl _)]; simp
          have he2 : (ps ++ x :: Q).eraseIdx j.1 = ps ++ Q := by
            rw [hje, List.eraseIdx_append_of_length_le (le_refl _)]; simp
          have he3 : (ps ++ y :: Q).eraseIdx j.1 = ps ++ Q := by
            rw [hje, List.eraseIdx_append_of_length_le (le_refl _)]; simp
          simp only [hg1, hg2, he1, he2]
          rw [show (ps ++ y :: Q)[j.1]'(by omega) = y from hg3, he3, Matrix.mulVec_add, dotProduct_add]; ring
        · by_cases hlt : j.1 < ps.length
          · have hg1 : (ps ++ (x + y) :: Q)[j.1]'j.2 = ps[j.1]'hlt := List.getElem_append_left hlt
            have hg2 : (ps ++ x :: Q)[j.1]'(by omega) = ps[j.1]'hlt := List.getElem_append_left hlt
            have hg3 : (ps ++ y :: Q)[j.1]'(by omega) = ps[j.1]'hlt := List.getElem_append_left hlt
            have he1 : (ps ++ (x + y) :: Q).eraseIdx j.1 = ps.eraseIdx j.1 ++ (x + y) :: Q :=
              List.eraseIdx_append_of_lt_length hlt _
            have he2 : (ps ++ x :: Q).eraseIdx j.1 = ps.eraseIdx j.1 ++ x :: Q :=
              List.eraseIdx_append_of_lt_length hlt _
            have he3 : (ps ++ y :: Q).eraseIdx j.1 = ps.eraseIdx j.1 ++ y :: Q :=
              List.eraseIdx_append_of_lt_length hlt _
            have hlt' : (ps.eraseIdx j.1).length < m := by rw [List.length_eraseIdx_of_lt hlt]; simp at hlen; omega
            simp only [hg1, hg2, he1, he2]
            rw [show (ps ++ y :: Q)[j.1]'(by omega) = ps[j.1]'hlt from hg3, he3,
              ih _ hlt' (ps.eraseIdx j.1) x y Q rfl]; ring
          · have hg1 : (ps ++ (x + y) :: Q)[j.1]'j.2 = Q[j.1 - ps.length - 1]'(by omega) := by
              rw [List.getElem_append_right (by omega)]
              obtain ⟨k, hk⟩ : ∃ k, j.1 - ps.length = k + 1 := ⟨j.1 - ps.length - 1, by omega⟩
              simp only [hk, List.getElem_cons_succ, Nat.add_sub_cancel]
            have hg2 : (ps ++ x :: Q)[j.1]'(by omega) = Q[j.1 - ps.length - 1]'(by omega) := by
              rw [List.getElem_append_right (by omega)]
              obtain ⟨k, hk⟩ : ∃ k, j.1 - ps.length = k + 1 := ⟨j.1 - ps.length - 1, by omega⟩
              simp only [hk, List.getElem_cons_succ, Nat.add_sub_cancel]
            have hg3 : (ps ++ y :: Q)[j.1]'(by omega) = Q[j.1 - ps.length - 1]'(by omega) := by
              rw [List.getElem_append_right (by omega)]
              obtain ⟨k, hk⟩ : ∃ k, j.1 - ps.length = k + 1 := ⟨j.1 - ps.length - 1, by omega⟩
              simp only [hk, List.getElem_cons_succ, Nat.add_sub_cancel]
            have he1 : (ps ++ (x + y) :: Q).eraseIdx j.1 = ps ++ (x + y) :: Q.eraseIdx (j.1 - ps.length - 1) := by
              rw [List.eraseIdx_append_of_length_le (by omega)]
              have hidx : j.1 - ps.length = (j.1 - ps.length - 1) + 1 := by omega
              rw [hidx]; rfl
            have he2 : (ps ++ x :: Q).eraseIdx j.1 = ps ++ x :: Q.eraseIdx (j.1 - ps.length - 1) := by
              rw [List.eraseIdx_append_of_length_le (by omega)]
              have hidx : j.1 - ps.length = (j.1 - ps.length - 1) + 1 := by omega
              rw [hidx]; rfl
            have he3 : (ps ++ y :: Q).eraseIdx j.1 = ps ++ y :: Q.eraseIdx (j.1 - ps.length - 1) := by
              rw [List.eraseIdx_append_of_length_le (by omega)]
              have hidx : j.1 - ps.length = (j.1 - ps.length - 1) + 1 := by omega
              rw [hidx]; rfl
            have hlt' : ps.length < m := by simp at hlen; omega
            simp only [hg1, hg2, he1, he2]
            rw [show (ps ++ y :: Q)[j.1]'(by omega) = Q[j.1 - ps.length - 1]'(by omega) from hg3, he3,
              ih _ hlt' ps x y (Q.eraseIdx (j.1 - ps.length - 1)) rfl]; ring
  have hexp_pref : ∀ (P : List (κ ⊕ κ → ℂ)) (cs' : List (κ → ℂ)),
      pfaffianList Wbig (P ++ cs'.map fun c => inlV c + inrV c) =
      ∑ B : Finset (Fin cs'.length),
        pfaffianList Wbig (P ++ (List.finRange cs'.length).map fun i => if i ∈ B then inlV cs'[i] else inrV cs'[i]) := by
    intro P cs'
    induction cs' generalizing P with
    | nil => simp
    | cons d ds ihd =>
      simp only [List.map_cons]
      rw [hadd_slot P.length P (inlV d) (inrV d) _ rfl]
      have h1 := ihd (P ++ [inlV d])
      have h2 := ihd (P ++ [inrV d])
      simp only [List.append_assoc, List.singleton_append] at h1 h2
      rw [h1, h2]
      let S₁ := (Finset.univ : Finset (Finset (Fin (ds.length + 1)))).filter fun B => (0 : Fin (ds.length + 1)) ∈ B
      let S₂ := (Finset.univ : Finset (Finset (Fin (ds.length + 1)))).filter fun B => (0 : Fin (ds.length + 1)) ∉ B
      have hpart : (∑ B : Finset (Fin (ds.length + 1)),
          pfaffianList Wbig (P ++ (List.finRange (ds.length + 1)).map fun i => if i ∈ B then inlV (d :: ds)[i] else inrV (d :: ds)[i])) =
          (∑ B ∈ S₁, pfaffianList Wbig (P ++ (List.finRange (ds.length + 1)).map fun i => if i ∈ B then inlV (d :: ds)[i] else inrV (d :: ds)[i])) +
          (∑ B ∈ S₂, pfaffianList Wbig (P ++ (List.finRange (ds.length + 1)).map fun i => if i ∈ B then inlV (d :: ds)[i] else inrV (d :: ds)[i])) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun B : Finset (Fin (ds.length + 1)) => (0 : Fin (ds.length + 1)) ∈ B)]
      refine Eq.trans ?_ hpart.symm
      congr 1
      · refine Finset.sum_bij (fun B _ => insert (0 : Fin (ds.length + 1)) (B.image Fin.succ)) ?_ ?_ ?_ ?_
        · intro B _; simp [S₁]
        · intro B₁ _ B₂ _ h; ext i; have hi := Finset.ext_iff.mp h i.succ
          simp only [Finset.mem_insert, Finset.mem_image, Fin.succ_ne_zero, false_or] at hi
          constructor
          · intro h1; obtain ⟨j, hj, hji⟩ := hi.mp ⟨i, h1, rfl⟩; rwa [Fin.succ_injective _ hji] at hj
          · intro h2; obtain ⟨j, hj, hji⟩ := hi.mpr ⟨i, h2, rfl⟩; rwa [Fin.succ_injective _ hji] at hj
        · intro B hB; have h0 := (Finset.mem_filter.mp hB).2
          refine ⟨Finset.univ.filter fun i : Fin ds.length => i.succ ∈ B, Finset.mem_univ _, ?_⟩
          ext x; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine Fin.cases (by simp [h0]) (fun i => by simp [Fin.succ_ne_zero, Fin.succ_inj]) x
        · intro B _
          rw [List.finRange_succ, List.map_cons, List.map_map]
          simp only [Finset.mem_insert_self, ↓reduceIte, List.getElem_cons_zero]
          congr 2; congr 1; apply List.map_congr_left; intro i _
          simp [Function.comp_apply, Fin.succ_ne_zero, Fin.succ_inj]
      · refine Finset.sum_bij (fun B _ => B.image Fin.succ) ?_ ?_ ?_ ?_
        · intro B _; simp [S₂, Fin.succ_ne_zero]
        · intro B₁ _ B₂ _ h; ext i; have hi := Finset.ext_iff.mp h i.succ
          simp only [Finset.mem_image] at hi
          constructor
          · intro h1; obtain ⟨j, hj, hji⟩ := hi.mp ⟨i, h1, rfl⟩; rwa [Fin.succ_injective _ hji] at hj
          · intro h2; obtain ⟨j, hj, hji⟩ := hi.mpr ⟨i, h2, rfl⟩; rwa [Fin.succ_injective _ hji] at hj
        · intro B hB; have h0 := (Finset.mem_filter.mp hB).2
          refine ⟨Finset.univ.filter fun i : Fin ds.length => i.succ ∈ B, Finset.mem_univ _, ?_⟩
          ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine Fin.cases (by simp [h0, Fin.succ_ne_zero]) (fun i => by simp [Fin.succ_inj]) x
        · intro B _
          rw [List.finRange_succ, List.map_cons, List.map_map]
          have hnot : (0 : Fin (ds.length + 1)) ∉ B.image Fin.succ := by simp [Fin.succ_ne_zero]
          simp only [hnot, ↓reduceIte, List.getElem_cons_zero]
          congr 2; congr 1; apply List.map_congr_left; intro i _
          simp [Function.comp_apply, Fin.succ_inj]
  -- Bubble all `inlV` entries to the left of `inrV` entries inside any prefix `P`
  have hbubble : ∀ (xs : List (Bool × (κ → ℂ))) (P : List (κ ⊕ κ → ℂ)),
      pfaffianList Wbig (P ++ xs.map fun p => if p.1 then inlV p.2 else inrV p.2) =
      ((-1 : ℂ) ^ ((Finset.univ.filter fun q : Fin xs.length × Fin xs.length =>
          (xs[q.1]).1 = true ∧ (xs[q.2]).1 = false ∧ q.2 < q.1).card)) *
        pfaffianList Wbig (P ++ ((xs.filter fun p => p.1).map fun p => inlV p.2) ++
          ((xs.filter fun p => !p.1).map fun p => inrV p.2)) := by
    intro xs
    induction xs with
    | nil => intro P; simp
    | cons p ts ih =>
      intro P
      rcases p with ⟨b, c⟩
      cases b
      · -- `b = false`: move `inrV c` past `(ts.filter true).map inlV`
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.filter_cons_of_neg,
          Bool.not_false, List.filter_cons_of_pos]
        have h1 := ih (P ++ [inrV c])
        simp only [List.append_assoc, List.singleton_append] at h1
        rw [h1]
        have hpass : ∀ (Q : List (κ ⊕ κ → ℂ)) (U : List (Bool × (κ → ℂ))) (V : List (κ ⊕ κ → ℂ)),
            pfaffianList Wbig (Q ++ inrV c :: (U.map (fun x => inlV x.2) ++ V)) =
            ((-1 : ℂ) ^ U.length) * pfaffianList Wbig (Q ++ U.map (fun x => inlV x.2) ++ inrV c :: V) := by
          intro Q U V
          induction U generalizing Q with
          | nil => simp
          | cons u us ihu =>
            simp only [List.map_cons, List.cons_append, List.length_cons, pow_succ']
            rw [pfaffianList_swap_adj Wbig Q.length Q (inrV c) (inlV u.2) _ rfl (hbil_cross u.2 c).2 (hbil_cross u.2 c).1]
            have hnext := ihu (Q ++ [inlV u.2])
            simp only [List.append_assoc, List.singleton_append] at hnext
            rw [hnext]; simp only [List.cons_append, List.append_assoc]; ring
        have hPeq : P ++ (inrV c :: List.map (fun p => inlV p.2) (List.filter (fun p => p.1) ts) ++
              List.map (fun p => inrV p.2) (List.filter (fun p => !p.1) ts)) =
            P ++ inrV c :: (List.map (fun p => inlV p.2) (List.filter (fun p => p.1) ts) ++
              List.map (fun p => inrV p.2) (List.filter (fun p => !p.1) ts)) := rfl
        rw [hPeq, hpass P (ts.filter fun x => x.1) _, ← mul_assoc, ← pow_add]
        simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte]
        congr 1
        -- Show `(ts.filter true).length + inv(ts) = inv((false, c) :: ts)`
        have hcard_eq : (Finset.univ.filter fun q : Fin (ts.length + 1) × Fin (ts.length + 1) =>
            (((false, c) :: ts)[q.1]).1 = true ∧ (((false, c) :: ts)[q.2]).1 = false ∧ q.2 < q.1).card =
            (Finset.univ.filter fun q : Fin ts.length × Fin ts.length =>
              (ts[q.1]).1 = true ∧ (ts[q.2]).1 = false ∧ q.2 < q.1).card +
            (ts.filter fun x => x.1).length := by
          let S := Finset.univ.filter fun q : Fin (ts.length + 1) × Fin (ts.length + 1) =>
            (((false, c) :: ts)[q.1]).1 = true ∧ (((false, c) :: ts)[q.2]).1 = false ∧ q.2 < q.1
          let S0 := S.filter fun q => q.2 = 0
          let Spos := S.filter fun q => q.2 ≠ 0
          have hsplit_c : S.card = Spos.card + S0.card := by
            rw [add_comm Spos.card S0.card]
            exact (Finset.card_filter_add_card_filter_not (s := S) (p := fun q : Fin (ts.length + 1) × Fin (ts.length + 1) => q.2 = 0)).symm
          refine hsplit_c.trans ?_
          congr 1
          · refine Finset.card_bij (fun q hq => (q.1.pred (by
                have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2.2
                intro h0; rw [h0] at h2; exact Fin.not_lt_zero _ h2),
              q.2.pred (Finset.mem_filter.mp hq).2)) ?_ ?_ ?_
            · intro q hq
              have hqS := (Finset.mem_filter.mp hq).1
              have hq2 := (Finset.mem_filter.mp hq).2
              rcases (Finset.mem_filter.mp hqS).2 with ⟨h1, h2, hlt⟩
              have hq1 : q.1 ≠ 0 := fun h0 => by rw [h0] at hlt; exact Fin.not_lt_zero _ hlt
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hlt' : q.2.pred hq2 < q.1.pred hq1 := by
                rw [Fin.lt_def, Fin.val_pred, Fin.val_pred]; have := Fin.pos_iff_ne_zero.mpr hq2; omega
              have hg1 : ts[q.1.pred hq1] = ((false, c) :: ts)[q.1] := by
                rcases Fin.eq_succ_of_ne_zero hq1 with ⟨i, hi⟩; simp [hi]
              have hg2 : ts[q.2.pred hq2] = ((false, c) :: ts)[q.2] := by
                rcases Fin.eq_succ_of_ne_zero hq2 with ⟨i, hi⟩; simp [hi]
              rw [hg1, hg2]; exact ⟨h1, h2, hlt'⟩
            · intro q₁ hq₁ q₂ hq₂ heq
              rcases Prod.mk.inj heq with ⟨h1, h2⟩
              exact Prod.ext (Fin.pred_inj.mp h1) (Fin.pred_inj.mp h2)
            · intro r hr
              rcases (Finset.mem_filter.mp hr).2 with ⟨h1, h2, hlt⟩
              refine ⟨(r.1.succ, r.2.succ), ?_, by simp⟩
              simp only [Spos, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_lt_succ_iff]
              exact ⟨⟨h1, h2, hlt⟩, Fin.succ_ne_zero r.2⟩
          · -- `S0.card = (ts.filter true).length`
            have hfilt_card : (ts.filter fun x => x.1).length =
                (Finset.univ.filter fun i : Fin ts.length => (ts[i]).1 = true).card := by
              clear h1 hpass ih hsplit_c S S0 Spos hPeq
              induction ts with
              | nil => simp
              | cons a t iht =>
                by_cases ha : a.1 = true
                · rw [List.filter_cons_of_pos (by simp [ha]), List.length_cons, iht]
                  have hcard : (Finset.univ.filter fun i : Fin (a :: t).length => ((a :: t)[i]).1 = true).card =
                      (Finset.univ.filter fun i : Fin t.length => (t[i]).1 = true).card + 1 := by
                    rw [show (Finset.univ.filter fun i : Fin (a :: t).length => ((a :: t)[i]).1 = true) =
                      insert (0 : Fin (t.length + 1)) ((Finset.univ.filter fun i : Fin t.length => (t[i]).1 = true).image Fin.succ) by
                        ext i; refine Fin.cases (by simp [ha]) (fun j => by simp [Fin.succ_ne_zero, Fin.succ_inj]) i]
                    rw [Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]),
                      Finset.card_image_of_injective _ (Fin.succ_injective _)]
                  omega
                · rw [List.filter_cons_of_neg (by simp [ha]), iht]
                  rw [show (Finset.univ.filter fun i : Fin (a :: t).length => ((a :: t)[i]).1 = true) =
                    (Finset.univ.filter fun i : Fin t.length => (t[i]).1 = true).image Fin.succ by
                      ext i; refine Fin.cases (by simp [ha, Fin.succ_ne_zero]) (fun j => by simp [Fin.succ_inj]) i]
                  exact (Finset.card_image_of_injective _ (Fin.succ_injective _)).symm
            rw [hfilt_card]
            refine Finset.card_bij (fun q hq => q.1.pred (by
              have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2.2
              intro h0; rw [h0] at h2; exact Fin.not_lt_zero _ h2)) ?_ ?_ ?_
            · intro q hq
              have hqS := (Finset.mem_filter.mp hq).1
              rcases (Finset.mem_filter.mp hqS).2 with ⟨h1, _, hlt⟩
              have hq1 : q.1 ≠ 0 := fun h0 => by rw [h0] at hlt; exact Fin.not_lt_zero _ hlt
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hg1 : ts[q.1.pred hq1] = ((false, c) :: ts)[q.1] := by
                rcases Fin.eq_succ_of_ne_zero hq1 with ⟨i, hi⟩; simp [hi]
              rwa [hg1]
            · intro q₁ hq₁ q₂ hq₂ heq
              exact Prod.ext (Fin.pred_inj.mp heq)
                ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm)
            · intro i hi
              have h1 := (Finset.mem_filter.mp hi).2
              refine ⟨(i.succ, 0), ?_, by simp⟩
              simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
              exact ⟨h1, rfl, Fin.succ_pos i⟩
        exact congrArg (fun k : ℕ => (-1 : ℂ) ^ k) hcard_eq.symm
      · -- `b = true`: `inlV c` is already at the front!
        simp only [↓reduceIte, List.map_cons, List.filter_cons, Bool.not_true, Bool.false_eq_true, List.cons_append]
        have h1 := ih (P ++ [inlV c])
        simp only [List.append_assoc, List.singleton_append] at h1
        rw [h1]
        have hcard_eq : (Finset.univ.filter fun q : Fin (ts.length + 1) × Fin (ts.length + 1) =>
            (((true, c) :: ts)[q.1]).1 = true ∧ (((true, c) :: ts)[q.2]).1 = false ∧ q.2 < q.1).card =
            (Finset.univ.filter fun q : Fin ts.length × Fin ts.length =>
              (ts[q.1]).1 = true ∧ (ts[q.2]).1 = false ∧ q.2 < q.1).card := by
          refine Finset.card_bij (fun q hq => (q.1.pred (by
              have hlt := (Finset.mem_filter.mp hq).2.2.2
              intro h0; rw [h0] at hlt; exact Fin.not_lt_zero _ hlt),
            q.2.pred (by
              have h2 := (Finset.mem_filter.mp hq).2.2.1
              intro h0; rw [h0] at h2; simp at h2))) ?_ ?_ ?_
          · intro q hq
            rcases (Finset.mem_filter.mp hq).2 with ⟨h1, h2, hlt⟩
            have hq1 : q.1 ≠ 0 := fun h0 => by rw [h0] at hlt; exact Fin.not_lt_zero _ hlt
            have hq2 : q.2 ≠ 0 := fun h0 => by rw [h0] at h2; simp at h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hlt' : q.2.pred hq2 < q.1.pred hq1 := by
              rw [Fin.lt_def, Fin.val_pred, Fin.val_pred]; have := Fin.pos_iff_ne_zero.mpr hq2; omega
            have hg1 : ts[q.1.pred hq1] = ((true, c) :: ts)[q.1] := by
              rcases Fin.eq_succ_of_ne_zero hq1 with ⟨i, hi⟩; simp [hi]
            have hg2 : ts[q.2.pred hq2] = ((true, c) :: ts)[q.2] := by
              rcases Fin.eq_succ_of_ne_zero hq2 with ⟨i, hi⟩; simp [hi]
            rw [hg1, hg2]; exact ⟨h1, h2, hlt'⟩
          · intro q₁ _ q₂ _ heq
            rcases Prod.mk.inj heq with ⟨h1, h2⟩
            exact Prod.ext (Fin.pred_inj.mp h1) (Fin.pred_inj.mp h2)
          · intro r hr
            rcases (Finset.mem_filter.mp hr).2 with ⟨h1, h2, hlt⟩
            refine ⟨(r.1.succ, r.2.succ), ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_lt_succ_iff]
            exact ⟨h1, h2, hlt⟩
        congr 1
        · exact congrArg (fun k : ℕ => (-1 : ℂ) ^ k) hcard_eq.symm
        · simp only [List.append_assoc, List.cons_append]
  rw [hstep1, show pfaffianList Wbig (L.map fun c => inlV c + inrV c) =
      ∑ A : Finset (Fin L.length),
        pfaffianList Wbig ((List.finRange L.length).map fun i => if i ∈ A then inlV L[i] else inrV L[i]) from by
      simpa using hexp_pref [] L]
  apply Finset.sum_congr rfl; intro A _
  let xs : List (Bool × (κ → ℂ)) := (List.finRange L.length).map fun i => (decide (i ∈ A), L[i])
  have hxs_len : xs.length = L.length := by simp [xs]
  have hxs_map : (xs.map fun p => if p.1 then inlV p.2 else inrV p.2) =
      ((List.finRange L.length).map fun i => if i ∈ A then inlV L[i] else inrV L[i]) := by
    simp only [xs, List.map_map]
    apply List.map_congr_left; intro i _
    simp [Function.comp_apply]
  have hb := hbubble xs []
  simp only [List.nil_append, hxs_map] at hb
  rw [hb]
  have hfilt1 : (xs.filter fun p => p.1).map (fun p => inlV p.2) = (sublistFinset L A).map inlV := by
    unfold sublistFinset xs
    clear hb hxs_map hxs_len hbubble hexp_pref hadd_slot hstep1 hcongr
    generalize List.finRange L.length = l
    induction l with
    | nil => simp
    | cons i t ih =>
      by_cases hi : i ∈ A
      · simp only [List.map_cons, List.filter_cons, List.filterMap_cons, hi, decide_true, ↓reduceIte, ih]
      · simp only [List.map_cons, List.filter_cons, List.filterMap_cons, hi, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
  have hfilt2 : (xs.filter fun p => !p.1).map (fun p => inrV p.2) = (sublistFinset L Aᶜ).map inrV := by
    unfold sublistFinset xs
    clear hb hxs_map hxs_len hbubble hexp_pref hadd_slot hstep1 hcongr hfilt1
    generalize List.finRange L.length = l
    induction l with
    | nil => simp
    | cons i t ih =>
      by_cases hi : i ∈ A
      · have hnc : i ∉ Aᶜ := by simp [hi]
        simp only [List.map_cons, List.filter_cons, List.filterMap_cons, hi, hnc, decide_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, ih]
      · have hc : i ∈ Aᶜ := Finset.mem_compl.mpr hi
        simp only [List.map_cons, List.filter_cons, List.filterMap_cons, hi, hc, decide_false, Bool.not_false,
          ↓reduceIte, ih]
  rw [hfilt1, hfilt2]
  have hortho : ∀ u ∈ (sublistFinset L A).map inlV, ∀ v ∈ (sublistFinset L Aᶜ).map inrV,
      u ⬝ᵥ (Wbig *ᵥ v) = 0 ∧ v ⬝ᵥ (Wbig *ᵥ u) = 0 := by
    intro u hu v hv
    obtain ⟨u', _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨v', _, rfl⟩ := List.mem_map.mp hv
    exact hbil_cross u' v'
  rw [pfaffianList_append_of_ortho Wbig _ _ _ rfl hortho]
  have h1 : pfaffianList Wbig ((sublistFinset L A).map inlV) = pfaffianList W₁ (sublistFinset L A) := by
    simpa [List.map_id] using (hcongr W₁ Wbig id inlV (fun u v => (hbil_inl_inl u v).symm) _ (sublistFinset L A) rfl).symm
  have h2 : pfaffianList Wbig ((sublistFinset L Aᶜ).map inrV) = pfaffianList W₂ (sublistFinset L Aᶜ) := by
    simpa [List.map_id] using (hcongr W₂ Wbig id inrV (fun u v => (hbil_inr_inr u v).symm) _ (sublistFinset L Aᶜ) rfl).symm
  rw [h1, h2, ← mul_assoc]
  congr 2
  unfold gradedSign
  congr 1
  refine Finset.card_bij (fun q _ => (⟨q.1.1, by rw [← hxs_len]; exact q.1.2⟩,
    ⟨q.2.1, by rw [← hxs_len]; exact q.2.2⟩)) ?_ ?_ ?_
  · intro q hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨h1, h2, hlt⟩
    simp only [Fin.getElem_fin, xs, List.getElem_map, List.getElem_finRange, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h1, h2, hlt⟩
  · intro q₁ _ q₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val h1)) (Fin.ext (by simpa using congrArg Fin.val h2))
  · intro r hr
    rcases (Finset.mem_filter.mp hr).2 with ⟨h1, h2, hlt⟩
    refine ⟨(⟨r.1.1, by rw [hxs_len]; exact r.1.2⟩, ⟨r.2.1, by rw [hxs_len]; exact r.2.2⟩), ?_, by ext <;> rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin, xs, List.getElem_map,
      List.getElem_finRange, decide_eq_true_eq, decide_eq_false_iff_not]
    exact ⟨h1, h2, hlt⟩

/-! ### 3. `pfaffianSingle`, smoothness, `iterEdgeDeriv` permutation invariance, and slot-matching formula -/

/-- Scalar duplicated-field Pfaffian `t ↦ pfaffianList (t ⊗ C) (L.map single)`. -/
def pfaffianSingle {q : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : Matrix κ κ ℂ) (L : List (Fin q × κ)) (t : Fin q → Fin q → ℝ) : ℂ :=
  pfaffianList (fun p₁ p₂ : Fin q × κ => (t p₁.1 p₂.1 : ℂ) * C p₁.2 p₂.2)
    (L.map fun p => Pi.single p (1 : ℂ))

lemma pfaffianSingle_nil {q : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : Matrix κ κ ℂ) (t : Fin q → Fin q → ℝ) :
    pfaffianSingle C [] t = 1 := by
  let W : Matrix (Fin q × κ) (Fin q × κ) ℂ := fun p₁ p₂ => (t p₁.1 p₂.1 : ℂ) * C p₁.2 p₂.2
  change pfaffianList W [] = 1
  rw [pfaffianList]

lemma pfaffianSingle_cons {q : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : Matrix κ κ ℂ) (p₀ : Fin q × κ) (ps : List (Fin q × κ)) (t : Fin q → Fin q → ℝ) :
    pfaffianSingle C (p₀ :: ps) t =
      ∑ j : Fin ps.length,
        ((-1 : ℂ) ^ (j : ℕ)) * ((t p₀.1 (ps[j]).1 : ℂ) * C p₀.2 (ps[j]).2) *
          pfaffianSingle C (ps.eraseIdx j) t := by
  let W : Matrix (Fin q × κ) (Fin q × κ) ℂ := fun p₁ p₂ => (t p₁.1 p₂.1 : ℂ) * C p₁.2 p₂.2
  change pfaffianList W ((p₀ :: ps).map fun p => Pi.single p (1 : ℂ)) = _
  simp only [List.map_cons]
  rw [pfaffianList]
  refine Finset.sum_bij (fun j _ => ⟨j.1, by simpa using j.2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro k _; exact ⟨⟨k.1, by simpa using k.2⟩, Finset.mem_univ _, rfl⟩
  · intro j _
    simp only [Fin.getElem_fin, List.getElem_map, List.eraseIdx_map]
    congr 2
    simp [W, dotProduct, Matrix.mulVec, Pi.single_apply]

/-- `pfaffianSingle C L` is `C^∞` in `t : Fin q → Fin q → ℝ`. -/
theorem pfaffianSingle_contDiff {q : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : Matrix κ κ ℂ) :
    ∀ (n : ℕ) (L : List (Fin q × κ)), L.length = n → ContDiff ℝ ∞ (pfaffianSingle C L) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L hlen
    cases L with
    | nil =>
      rw [show pfaffianSingle C [] = fun _ : Fin q → Fin q → ℝ => (1 : ℂ) by ext t; exact pfaffianSingle_nil C t]
      exact contDiff_const
    | cons p₀ ps =>
      have heq : pfaffianSingle C (p₀ :: ps) = fun t =>
          ∑ j : Fin ps.length,
            ((-1 : ℂ) ^ (j : ℕ)) * ((t p₀.1 (ps[j]).1 : ℂ) * C p₀.2 (ps[j]).2) *
              pfaffianSingle C (ps.eraseIdx j) t := by
        ext t; exact pfaffianSingle_cons C p₀ ps t
      rw [heq]
      refine ContDiff.sum fun j _ => ?_
      have hcoord : ContDiff ℝ ∞ (fun t : Fin q → Fin q → ℝ => (t p₀.1 (ps[j]).1 : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) (ps[j]).1).contDiff.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => Fin q → ℝ) p₀.1).contDiff)
      have hlt : (ps.eraseIdx j.1).length < n := by
        rw [List.length_eraseIdx_of_lt j.2]; simp at hlen; omega
      exact (contDiff_const.mul (hcoord.mul contDiff_const)).mul (ih _ hlt (ps.eraseIdx j.1) rfl)

/-- Every iterated edge derivative of a `C^∞` function is `C^∞`. -/
lemma iterEdgeDeriv_contDiff {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (es : List (Sym2 (Fin q))) {F : (Fin q → Fin q → ℝ) → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (iterEdgeDeriv es F) := by
  induction es with
  | nil => exact hF
  | cons e es ih =>
    change ContDiff ℝ ∞ (fun t => fderiv ℝ (iterEdgeDeriv es F) t (symEdgeDir e))
    exact (ContinuousLinearMap.apply ℝ E (symEdgeDir e)).contDiff.comp
      (ih.fderiv_right (m := ∞) (by simp))

/-- Permutation invariance of `iterEdgeDeriv` for `C^∞` functions (via Schwarz symmetry of second `fderiv`). -/
theorem iterEdgeDeriv_perm {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {es₁ es₂ : List (Sym2 (Fin q))} (hp : es₁.Perm es₂)
    {F : (Fin q → Fin q → ℝ) → E} (hF : ContDiff ℝ ∞ F) :
    iterEdgeDeriv es₁ F = iterEdgeDeriv es₂ F := by
  induction hp with
  | nil => rfl
  | cons e _ ih =>
    simp only [iterEdgeDeriv, List.foldr_cons] at ih ⊢
    rw [ih]
  | swap e₂ e₁ l =>
    simp only [iterEdgeDeriv, List.foldr_cons]
    let G := l.foldr (fun e g => fun t => fderiv ℝ g t (symEdgeDir e)) F
    have hG : ContDiff ℝ ∞ G := iterEdgeDeriv_contDiff l hF
    ext t
    have hG2 : ContDiffAt ℝ 2 G t := (hG.of_le (by simp)).contDiffAt
    have hsym := hG2.isSymmSndFDerivAt (by simp)
    have h1 : ∀ u v : Fin q → Fin q → ℝ,
        fderiv ℝ (fun s => fderiv ℝ G s v) t u = fderiv ℝ (fderiv ℝ G) t u v := by
      intro u v
      have hdiff : DifferentiableAt ℝ (fderiv ℝ G) t :=
        ((hG.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
      have heval := ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.apply ℝ E v)
        |>.comp t hdiff.hasFDerivAt
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ E v) ∘ fderiv ℝ G) t u = _
      rw [heval.fderiv]; rfl
    rw [h1 (symEdgeDir e₁) (symEdgeDir e₂), h1 (symEdgeDir e₂) (symEdgeDir e₁)]
    exact hsym.eq (symEdgeDir e₁) (symEdgeDir e₂)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

set_option maxHeartbeats 800000 in
/-- First directional derivative `fderiv ℝ (pfaffianSingle C L) t (symEdgeDir e)` equals the
explicit combinatorial sum over pairs `i < j` with `s(block i, block j) = e`. -/
theorem fderiv_pfaffianSingle {q : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : Matrix κ κ ℂ) (e : Sym2 (Fin q)) :
    ∀ (n : ℕ) (L : List (Fin q × κ)), L.length = n → ∀ t : Fin q → Fin q → ℝ,
      fderiv ℝ (pfaffianSingle C L) t (symEdgeDir e) =
        ∑ i : Fin L.length, ∑ j : Fin L.length,
          if i.1 < j.1 ∧ s((L[i]).1, (L[j]).1) = e ∧ (L[i]).1 ≠ (L[j]).1 then
            ((-1 : ℂ) ^ (i.1 + j.1 - 1)) * C (L[i]).2 (L[j]).2 *
              pfaffianSingle C ((L.eraseIdx j.1).eraseIdx i.1) t
          else 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L hlen t
    cases L with
    | nil =>
      rw [show pfaffianSingle C [] = fun _ : Fin q → Fin q → ℝ => (1 : ℂ) by ext s; exact pfaffianSingle_nil C s]
      simp
    | cons p₀ ps =>
      have heq : pfaffianSingle C (p₀ :: ps) = fun s =>
          ∑ j : Fin ps.length,
            ((-1 : ℂ) ^ (j : ℕ)) * ((s p₀.1 (ps[j]).1 : ℂ) * C p₀.2 (ps[j]).2) *
              pfaffianSingle C (ps.eraseIdx j) s := by
        ext s; exact pfaffianSingle_cons C p₀ ps s
      rw [heq]
      have hterm_diff : ∀ j : Fin ps.length,
          DifferentiableAt ℝ (fun s : Fin q → Fin q → ℝ =>
            ((-1 : ℂ) ^ (j : ℕ)) * ((s p₀.1 (ps[j]).1 : ℂ) * C p₀.2 (ps[j]).2) *
              pfaffianSingle C (ps.eraseIdx j) s) t := by
        intro j
        have hlt : (ps.eraseIdx j.1).length < n := by rw [List.length_eraseIdx_of_lt j.2]; simp at hlen; omega
        have hcoord : ContDiff ℝ ∞ (fun s : Fin q → Fin q → ℝ => (s p₀.1 (ps[j]).1 : ℂ)) :=
          Complex.ofRealCLM.contDiff.comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) (ps[j]).1).contDiff.comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => Fin q → ℝ) p₀.1).contDiff)
        have h1 : ContDiff ℝ ∞ (fun s : Fin q → Fin q → ℝ =>
            ((-1 : ℂ) ^ (j : ℕ)) * ((s p₀.1 (ps[j]).1 : ℂ) * C p₀.2 (ps[j]).2)) :=
          contDiff_const.mul (hcoord.mul contDiff_const)
        exact (h1.mul (pfaffianSingle_contDiff C _ (ps.eraseIdx j) rfl)).differentiable (by simp) |>.differentiableAt
      rw [fderiv_fun_sum (fun j _ => hterm_diff j),
        show (∑ j : Fin ps.length, fderiv ℝ _ t) (symEdgeDir e) =
          ∑ j : Fin ps.length, (fderiv ℝ _ t) (symEdgeDir e) from
            map_sum (ContinuousLinearMap.apply ℝ ℂ (symEdgeDir e)) _ _]
      have hterm_fderiv : ∀ j : Fin ps.length,
          fderiv ℝ (fun s : Fin q → Fin q → ℝ =>
            ((-1 : ℂ) ^ (j : ℕ)) * ((s p₀.1 (ps[j]).1 : ℂ) * C p₀.2 (ps[j]).2) *
              pfaffianSingle C (ps.eraseIdx j) s) t (symEdgeDir e) =
          ((-1 : ℂ) ^ (j : ℕ)) * ((symEdgeDir e p₀.1 (ps[j]).1 : ℂ) * C p₀.2 (ps[j]).2) *
            pfaffianSingle C (ps.eraseIdx j) t +
          ((-1 : ℂ) ^ (j : ℕ)) * ((t p₀.1 (ps[j]).1 : ℂ) * C p₀.2 (ps[j]).2) *
            fderiv ℝ (pfaffianSingle C (ps.eraseIdx j)) t (symEdgeDir e) := by
        intro j
        let f₁ : (Fin q → Fin q → ℝ) → ℂ := fun s => ((-1 : ℂ) ^ (j : ℕ)) * ((s p₀.1 (ps[j]).1 : ℂ) * C p₀.2 (ps[j]).2)
        let f₂ : (Fin q → Fin q → ℝ) → ℂ := pfaffianSingle C (ps.eraseIdx j)
        let f₁LM : (Fin q → Fin q → ℝ) →ₗ[ℝ] ℂ :=
          { toFun := f₁
            map_add' := fun u v => by simp [f₁]; ring
            map_smul' := fun r u => by simp [f₁, Complex.real_smul]; ring }
        have hf₁_d : HasFDerivAt f₁ (LinearMap.toContinuousLinearMap f₁LM) t :=
          ContinuousLinearMap.hasFDerivAt (LinearMap.toContinuousLinearMap f₁LM)
        have hf₂_d : DifferentiableAt ℝ f₂ t :=
          (pfaffianSingle_contDiff C _ (ps.eraseIdx j) rfl).differentiable (by simp) |>.differentiableAt
        have hmul := hf₁_d.mul hf₂_d.hasFDerivAt
        have hfd_eq : fderiv ℝ (fun s => ((-1 : ℂ) ^ (j : ℕ)) * ((s p₀.1 (ps[j]).1 : ℂ) * C p₀.2 (ps[j]).2) *
            pfaffianSingle C (ps.eraseIdx j) s) t (symEdgeDir e) =
            (f₁ t • fderiv ℝ f₂ t + f₂ t • LinearMap.toContinuousLinearMap f₁LM) (symEdgeDir e) :=
          congrFun (congrArg DFunLike.coe hmul.fderiv) (symEdgeDir e)
        rw [hfd_eq]
        change f₁ t * fderiv ℝ f₂ t (symEdgeDir e) + f₂ t * f₁ (symEdgeDir e) = _
        simp only [f₁, f₂]; ring
      simp_rw [hterm_fderiv, Finset.sum_add_distrib]
      -- Split RHS over `i = 0` and `i = i'.succ`
      simp only [List.length_cons, Fin.sum_univ_succ]
      -- Match the `i = 0` sum with the first sum on LHS
      have hhead :
          ∑ j : Fin ps.length,
            ((-1 : ℂ) ^ (j : ℕ)) * ((symEdgeDir e p₀.1 (ps[j]).1 : ℂ) * C p₀.2 (ps[j]).2) *
              pfaffianSingle C (ps.eraseIdx j) t =
          (if (0 : Fin (ps.length + 1)).1 < (0 : Fin (ps.length + 1)).1 ∧
              s(((p₀ :: ps)[0]).1, ((p₀ :: ps)[0]).1) = e ∧ ((p₀ :: ps)[0]).1 ≠ ((p₀ :: ps)[0]).1 then
            ((-1 : ℂ) ^ ((0 : Fin (ps.length + 1)).1 + (0 : Fin (ps.length + 1)).1 - 1)) * C ((p₀ :: ps)[0]).2 ((p₀ :: ps)[0]).2 *
              pfaffianSingle C (((p₀ :: ps).eraseIdx (0 : Fin (ps.length + 1)).1).eraseIdx (0 : Fin (ps.length + 1)).1) t
          else 0) +
          ∑ j : Fin ps.length,
            if (0 : Fin (ps.length + 1)).1 < j.succ.1 ∧
                s(((p₀ :: ps)[0]).1, ((p₀ :: ps)[j.succ]).1) = e ∧
                ((p₀ :: ps)[0]).1 ≠ ((p₀ :: ps)[j.succ]).1 then
              ((-1 : ℂ) ^ ((0 : Fin (ps.length + 1)).1 + j.succ.1 - 1)) * C ((p₀ :: ps)[0]).2 ((p₀ :: ps)[j.succ]).2 *
                pfaffianSingle C (((p₀ :: ps).eraseIdx j.succ.1).eraseIdx (0 : Fin (ps.length + 1)).1) t
            else 0 := by
        simp only [Fin.getElem_fin, Fin.val_zero, lt_self_iff_false, false_and, ↓reduceIte, zero_add,
          Fin.val_succ, Nat.zero_lt_succ, true_and, List.getElem_cons_zero, List.getElem_cons_succ,
          Nat.add_sub_cancel, List.eraseIdx_cons_succ, List.eraseIdx_zero, List.tail_cons]
        apply Finset.sum_congr rfl; intro j _
        unfold symEdgeDir
        split_ifs with h <;> simp
      rw [hhead]
      congr 1
      -- Match the second sum on LHS with the `i = i'.succ, j = j'.succ` sum on RHS!
      have htail_rhs :
          ∑ i' : Fin ps.length,
            ((if i'.succ.1 < (0 : Fin (ps.length + 1)).1 ∧
                s(((p₀ :: ps)[i'.succ]).1, ((p₀ :: ps)[0]).1) = e ∧
                ((p₀ :: ps)[i'.succ]).1 ≠ ((p₀ :: ps)[0]).1 then
              ((-1 : ℂ) ^ (i'.succ.1 + (0 : Fin (ps.length + 1)).1 - 1)) * C ((p₀ :: ps)[i'.succ]).2 ((p₀ :: ps)[0]).2 *
                pfaffianSingle C (((p₀ :: ps).eraseIdx (0 : Fin (ps.length + 1)).1).eraseIdx i'.succ.1) t
            else 0) +
            ∑ j' : Fin ps.length,
              if i'.succ.1 < j'.succ.1 ∧
                  s(((p₀ :: ps)[i'.succ]).1, ((p₀ :: ps)[j'.succ]).1) = e ∧
                  ((p₀ :: ps)[i'.succ]).1 ≠ ((p₀ :: ps)[j'.succ]).1 then
                ((-1 : ℂ) ^ (i'.succ.1 + j'.succ.1 - 1)) * C ((p₀ :: ps)[i'.succ]).2 ((p₀ :: ps)[j'.succ]).2 *
                  pfaffianSingle C (((p₀ :: ps).eraseIdx j'.succ.1).eraseIdx i'.succ.1) t
              else 0) =
          ∑ i' : Fin ps.length, ∑ j' : Fin ps.length,
            if i'.1 < j'.1 ∧ s((ps[i']).1, (ps[j']).1) = e ∧ (ps[i']).1 ≠ (ps[j']).1 then
              ((-1 : ℂ) ^ (i'.1 + j'.1 - 1)) * C (ps[i']).2 (ps[j']).2 *
                pfaffianSingle C (p₀ :: ((ps.eraseIdx j'.1).eraseIdx i'.1)) t
            else 0 := by
        apply Finset.sum_congr rfl; intro i' _
        simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, Nat.not_lt_zero, false_and, ↓reduceIte, zero_add,
          Nat.succ_lt_succ_iff, List.getElem_cons_succ, List.eraseIdx_cons_succ]
        apply Finset.sum_congr rfl; intro j' _
        split_ifs with h
        · have hsign : (-1 : ℂ) ^ (i'.1 + 1 + (j'.1 + 1) - 1) = (-1 : ℂ) ^ (i'.1 + j'.1 - 1) := by
            have h1 : 1 ≤ i'.1 + j'.1 := by omega
            rw [show i'.1 + 1 + (j'.1 + 1) - 1 = (i'.1 + j'.1 - 1) + 2 by omega, pow_add]; norm_num
          rw [hsign]
        · rfl
      refine Eq.trans ?_ htail_rhs.symm
      -- Expand `pfaffianSingle C (p₀ :: ((ps.eraseIdx j').eraseIdx i'))` on RHS and `fderiv ... (ps.eraseIdx k)` on LHS!
      have hLHS_exp :
          ∑ k : Fin ps.length,
            ((-1 : ℂ) ^ (k : ℕ)) * ((t p₀.1 (ps[k]).1 : ℂ) * C p₀.2 (ps[k]).2) *
              fderiv ℝ (pfaffianSingle C (ps.eraseIdx k)) t (symEdgeDir e) =
          ∑ k : Fin ps.length, ∑ a : Fin (ps.eraseIdx k).length, ∑ b : Fin (ps.eraseIdx k).length,
            if a.1 < b.1 ∧ s(((ps.eraseIdx k)[a]).1, ((ps.eraseIdx k)[b]).1) = e ∧
                ((ps.eraseIdx k)[a]).1 ≠ ((ps.eraseIdx k)[b]).1 then
              ((-1 : ℂ) ^ ((k : ℕ) + (a.1 + b.1 - 1))) *
                ((t p₀.1 (ps[k]).1 : ℂ) * C p₀.2 (ps[k]).2) *
                C ((ps.eraseIdx k)[a]).2 ((ps.eraseIdx k)[b]).2 *
                pfaffianSingle C (((ps.eraseIdx k).eraseIdx b.1).eraseIdx a.1) t
            else 0 := by
        apply Finset.sum_congr rfl; intro k _
        have hlt : (ps.eraseIdx k.1).length < n := by rw [List.length_eraseIdx_of_lt k.2]; simp at hlen; omega
        rw [ih _ hlt (ps.eraseIdx k.1) rfl t, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        split_ifs with h
        · rw [pow_add]; ring
        · rw [mul_zero]
      have hRHS_exp :
          ∑ i' : Fin ps.length, ∑ j' : Fin ps.length,
            (if i'.1 < j'.1 ∧ s((ps[i']).1, (ps[j']).1) = e ∧ (ps[i']).1 ≠ (ps[j']).1 then
              ((-1 : ℂ) ^ (i'.1 + j'.1 - 1)) * C (ps[i']).2 (ps[j']).2 *
                pfaffianSingle C (p₀ :: ((ps.eraseIdx j'.1).eraseIdx i'.1)) t
            else 0) =
          ∑ i' : Fin ps.length, ∑ j' : Fin ps.length, ∑ m : Fin ((ps.eraseIdx j'.1).eraseIdx i'.1).length,
            if i'.1 < j'.1 ∧ s((ps[i']).1, (ps[j']).1) = e ∧ (ps[i']).1 ≠ (ps[j']).1 then
              ((-1 : ℂ) ^ ((i'.1 + j'.1 - 1) + m.1)) *
                ((t p₀.1 (((ps.eraseIdx j'.1).eraseIdx i'.1)[m]).1 : ℂ) *
                  C p₀.2 (((ps.eraseIdx j'.1).eraseIdx i'.1)[m]).2) *
                C (ps[i']).2 (ps[j']).2 *
                pfaffianSingle C (((ps.eraseIdx j'.1).eraseIdx i'.1).eraseIdx m.1) t
            else 0 := by
        apply Finset.sum_congr rfl; intro i' _
        apply Finset.sum_congr rfl; intro j' _
        split_ifs with h
        · rw [pfaffianSingle_cons, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m _
          rw [pow_add]; ring
        · simp
      rw [hLHS_exp, hRHS_exp]
      -- Biject both triple sums with ordered triples `(k, i', j')` in `Fin ps.length` with `i' < j'`, `k ≠ i'`, `k ≠ j'`!
      let T := (Finset.univ : Finset (Fin ps.length × Fin ps.length × Fin ps.length)).filter
        fun x => x.2.1.1 < x.2.2.1 ∧ x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2
      -- Helper: deleting 3 distinct indices `a < b < c` in any order yields the same list!
      have herase3 : ∀ (a b c : ℕ) (_h1 : a < b) (_h2 : b < c),
          ((ps.eraseIdx c).eraseIdx b).eraseIdx a = ((ps.eraseIdx c).eraseIdx a).eraseIdx (b - 1) ∧
          ((ps.eraseIdx c).eraseIdx b).eraseIdx a = ((ps.eraseIdx b).eraseIdx a).eraseIdx (c - 2) := by
        intro a b c h1 h2
        constructor
        · have h := eraseIdx_eraseIdx_of_le (ps.eraseIdx c) (j := a) (k := b - 1) (by omega)
          rwa [show b - 1 + 1 = b by omega] at h
        · have hbc := eraseIdx_eraseIdx_of_le ps (j := b) (k := c - 1) (by omega)
          rw [show c - 1 + 1 = c by omega] at hbc
          rw [hbc]
          have hab := eraseIdx_eraseIdx_of_le (ps.eraseIdx b) (j := a) (k := c - 2) (by omega)
          rw [show c - 2 + 1 = c - 1 by omega] at hab
          exact hab
      -- Rewrite LHS as sum over `T`
      have hLHS_T :
          (∑ k : Fin ps.length, ∑ a : Fin (ps.eraseIdx k).length, ∑ b : Fin (ps.eraseIdx k).length,
            if a.1 < b.1 ∧ s(((ps.eraseIdx k)[a]).1, ((ps.eraseIdx k)[b]).1) = e ∧
                ((ps.eraseIdx k)[a]).1 ≠ ((ps.eraseIdx k)[b]).1 then
              ((-1 : ℂ) ^ ((k : ℕ) + (a.1 + b.1 - 1))) *
                ((t p₀.1 (ps[k]).1 : ℂ) * C p₀.2 (ps[k]).2) *
                C ((ps.eraseIdx k)[a]).2 ((ps.eraseIdx k)[b]).2 *
                pfaffianSingle C (((ps.eraseIdx k).eraseIdx b.1).eraseIdx a.1) t
            else 0) =
          ∑ x ∈ T,
            if s((ps[x.2.1]).1, (ps[x.2.2]).1) = e ∧ (ps[x.2.1]).1 ≠ (ps[x.2.2]).1 then
              ((-1 : ℂ) ^ (x.1.1 + x.2.1.1 + x.2.2.1 - 1 - (if x.1.1 < x.2.1.1 then 1 else 0) -
                  (if x.1.1 < x.2.2.1 then 1 else 0))) *
                ((t p₀.1 (ps[x.1]).1 : ℂ) * C p₀.2 (ps[x.1]).2) *
                C (ps[x.2.1]).2 (ps[x.2.2]).2 *
                pfaffianSingle C (((ps.eraseIdx (max x.1.1 x.2.2.1)).eraseIdx
                  (max (min x.1.1 x.2.2.1) x.2.1.1)).eraseIdx (min (min x.1.1 x.2.2.1) x.2.1.1)) t
            else 0 := by
        -- Keep only `a < b` on LHS and biject `(k, a, b)` with `(k, lift_k a, lift_k b) ∈ T`
        let S_L := (Finset.univ : Finset (Σ k : Fin ps.length, Fin (ps.eraseIdx k).length × Fin (ps.eraseIdx k).length)).filter
          fun y => y.2.1.1 < y.2.2.1
        let liftIdx : (k : Fin ps.length) → Fin (ps.eraseIdx k).length → Fin ps.length := fun k a =>
          have hle : (ps.eraseIdx k.1).length = ps.length - 1 := List.length_eraseIdx_of_lt k.2
          if a.1 < k.1 then ⟨a.1, by omega⟩ else ⟨a.1 + 1, by omega⟩
        have hLHS_to_SL :
            (∑ k : Fin ps.length, ∑ a : Fin (ps.eraseIdx k).length, ∑ b : Fin (ps.eraseIdx k).length,
              if a.1 < b.1 ∧ s(((ps.eraseIdx k)[a]).1, ((ps.eraseIdx k)[b]).1) = e ∧
                  ((ps.eraseIdx k)[a]).1 ≠ ((ps.eraseIdx k)[b]).1 then
                ((-1 : ℂ) ^ ((k : ℕ) + (a.1 + b.1 - 1))) *
                  ((t p₀.1 (ps[k]).1 : ℂ) * C p₀.2 (ps[k]).2) *
                  C ((ps.eraseIdx k)[a]).2 ((ps.eraseIdx k)[b]).2 *
                  pfaffianSingle C (((ps.eraseIdx k).eraseIdx b.1).eraseIdx a.1) t
              else 0) =
            ∑ y ∈ S_L,
              if s(((ps.eraseIdx y.1)[y.2.1]).1, ((ps.eraseIdx y.1)[y.2.2]).1) = e ∧
                  ((ps.eraseIdx y.1)[y.2.1]).1 ≠ ((ps.eraseIdx y.1)[y.2.2]).1 then
                ((-1 : ℂ) ^ ((y.1 : ℕ) + (y.2.1.1 + y.2.2.1 - 1))) *
                  ((t p₀.1 (ps[y.1]).1 : ℂ) * C p₀.2 (ps[y.1]).2) *
                  C ((ps.eraseIdx y.1)[y.2.1]).2 ((ps.eraseIdx y.1)[y.2.2]).2 *
                  pfaffianSingle C (((ps.eraseIdx y.1).eraseIdx y.2.2.1).eraseIdx y.2.1.1) t
              else 0 := by
          have hps : ∀ k : Fin ps.length,
              (∑ a : Fin (ps.eraseIdx k).length, ∑ b : Fin (ps.eraseIdx k).length,
                if a.1 < b.1 ∧ s(((ps.eraseIdx k)[a]).1, ((ps.eraseIdx k)[b]).1) = e ∧
                    ((ps.eraseIdx k)[a]).1 ≠ ((ps.eraseIdx k)[b]).1 then
                  ((-1 : ℂ) ^ ((k : ℕ) + (a.1 + b.1 - 1))) *
                    ((t p₀.1 (ps[k]).1 : ℂ) * C p₀.2 (ps[k]).2) *
                    C ((ps.eraseIdx k)[a]).2 ((ps.eraseIdx k)[b]).2 *
                    pfaffianSingle C (((ps.eraseIdx k).eraseIdx b.1).eraseIdx a.1) t
                else 0) =
              ∑ p : Fin (ps.eraseIdx k).length × Fin (ps.eraseIdx k).length,
                if p.1.1 < p.2.1 ∧ s(((ps.eraseIdx k)[p.1]).1, ((ps.eraseIdx k)[p.2]).1) = e ∧
                    ((ps.eraseIdx k)[p.1]).1 ≠ ((ps.eraseIdx k)[p.2]).1 then
                  ((-1 : ℂ) ^ ((k : ℕ) + (p.1.1 + p.2.1 - 1))) *
                    ((t p₀.1 (ps[k]).1 : ℂ) * C p₀.2 (ps[k]).2) *
                    C ((ps.eraseIdx k)[p.1]).2 ((ps.eraseIdx k)[p.2]).2 *
                    pfaffianSingle C (((ps.eraseIdx k).eraseIdx p.2.1).eraseIdx p.1.1) t
                else 0 := fun k => (Fintype.sum_prod_type (fun p : Fin (ps.eraseIdx k).length × Fin (ps.eraseIdx k).length =>
                  if p.1.1 < p.2.1 ∧ s(((ps.eraseIdx k)[p.1]).1, ((ps.eraseIdx k)[p.2]).1) = e ∧
                      ((ps.eraseIdx k)[p.1]).1 ≠ ((ps.eraseIdx k)[p.2]).1 then
                    ((-1 : ℂ) ^ ((k : ℕ) + (p.1.1 + p.2.1 - 1))) *
                      ((t p₀.1 (ps[k]).1 : ℂ) * C p₀.2 (ps[k]).2) *
                      C ((ps.eraseIdx k)[p.1]).2 ((ps.eraseIdx k)[p.2]).2 *
                      pfaffianSingle C (((ps.eraseIdx k).eraseIdx p.2.1).eraseIdx p.1.1) t
                  else 0)).symm
          simp_rw [hps]; rw [← Fintype.sum_sigma', ← Finset.sum_subset (Finset.subset_univ S_L)]
          · apply Finset.sum_congr rfl; intro y hy; simp [(Finset.mem_filter.mp hy).2]
          · intro y _ hy; simp [show ¬ y.2.1.1 < y.2.2.1 from fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]
        rw [hLHS_to_SL]
        refine Finset.sum_bij (fun y _ => (y.1, liftIdx y.1 y.2.1, liftIdx y.1 y.2.2)) ?_ ?_ ?_ ?_
        · intro ⟨k, a, b⟩ hy
          have hab : a.1 < b.1 := (Finset.mem_filter.mp hy).2
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, liftIdx]
          split_ifs <;> refine ⟨by dsimp only; omega,
            fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
            fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
        · intro ⟨k₁, a₁, b₁⟩ _ ⟨k₂, a₂, b₂⟩ _ heq
          rcases Prod.mk.inj heq with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨ha, hb⟩
          simp only [liftIdx] at ha hb
          have ha' : a₁ = a₂ := by split_ifs at ha <;> (have := congrArg Fin.val ha; dsimp only at this; exact Fin.ext (by omega))
          have hb' : b₁ = b₂ := by split_ifs at hb <;> (have := congrArg Fin.val hb; dsimp only at this; exact Fin.ext (by omega))
          subst ha'; subst hb'; rfl
        · intro ⟨k, i', j'⟩ hx
          have hx' := (Finset.mem_filter.mp hx).2
          dsimp only at hx'
          rcases hx' with ⟨hij, hki, hkj⟩
          have hle : (ps.eraseIdx k.1).length = ps.length - 1 := List.length_eraseIdx_of_lt k.2
          have hki' : k.1 ≠ i'.1 := fun h => hki (Fin.ext h)
          have hkj' : k.1 ≠ j'.1 := fun h => hkj (Fin.ext h)
          let a : Fin (ps.eraseIdx k).length := if h : i'.1 < k.1 then ⟨i'.1, by omega⟩ else ⟨i'.1 - 1, by omega⟩
          let b : Fin (ps.eraseIdx k).length := if h : j'.1 < k.1 then ⟨j'.1, by omega⟩ else ⟨j'.1 - 1, by omega⟩
          refine ⟨⟨k, a, b⟩, ?_, ?_⟩
          · simp only [S_L, Finset.mem_filter, Finset.mem_univ, true_and, a, b]
            split_ifs <;> (dsimp only; omega)
          · refine Prod.ext rfl (Prod.ext ?_ ?_)
            · apply Fin.ext; simp only [liftIdx, a]
              by_cases h : i'.1 < k.1
              · simp only [h, ↓reduceDIte, ↓reduceIte]
              · simp only [h, ↓reduceDIte, ↓reduceIte, show ¬ i'.1 - 1 < k.1 by omega]; omega
            · apply Fin.ext; simp only [liftIdx, b]
              by_cases h : j'.1 < k.1
              · simp only [h, ↓reduceDIte, ↓reduceIte]
              · simp only [h, ↓reduceDIte, ↓reduceIte, show ¬ j'.1 - 1 < k.1 by omega]; omega
        · intro ⟨k, a, b⟩ hy
          dsimp only
          have hab : a.1 < b.1 := (Finset.mem_filter.mp hy).2
          have hga : (ps.eraseIdx k)[a] = ps[liftIdx k a] := by
            simp only [liftIdx, Fin.getElem_fin]; split_ifs with h
            · rw [List.getElem_eraseIdx, dif_pos h]
            · rw [List.getElem_eraseIdx, dif_neg h]
          have hgb : (ps.eraseIdx k)[b] = ps[liftIdx k b] := by
            simp only [liftIdx, Fin.getElem_fin]; split_ifs with h
            · rw [List.getElem_eraseIdx, dif_pos h]
            · rw [List.getElem_eraseIdx, dif_neg h]
          have hexp_eq : (k : ℕ) + (a.1 + b.1 - 1) =
              k.1 + (liftIdx k a).1 + (liftIdx k b).1 - 1 -
                (if k.1 < (liftIdx k a).1 then 1 else 0) -
                (if k.1 < (liftIdx k b).1 then 1 else 0) := by
            simp only [liftIdx]
            by_cases h1 : a.1 < k.1
            · by_cases h2 : b.1 < k.1
              · simp only [h1, h2, ↓reduceIte, show ¬ k.1 < a.1 by omega, show ¬ k.1 < b.1 by omega]; omega
              · simp only [h1, h2, ↓reduceIte, show ¬ k.1 < a.1 by omega, show k.1 < b.1 + 1 by omega]; omega
            · have h2 : ¬ b.1 < k.1 := by omega
              simp only [h1, h2, ↓reduceIte, show k.1 < a.1 + 1 by omega, show k.1 < b.1 + 1 by omega]; omega
          have hlist_eq : ((ps.eraseIdx k.1).eraseIdx b.1).eraseIdx a.1 =
              ((ps.eraseIdx (max k.1 (liftIdx k b).1)).eraseIdx
                (max (min k.1 (liftIdx k b).1) (liftIdx k a).1)).eraseIdx
                (min (min k.1 (liftIdx k b).1) (liftIdx k a).1) := by
            simp only [liftIdx]
            by_cases h1 : a.1 < k.1
            · by_cases h2 : b.1 < k.1
              · simp only [h1, h2, ↓reduceIte]
                rw [max_eq_left (by omega : b.1 ≤ k.1), min_eq_right (by omega : b.1 ≤ k.1),
                  max_eq_left (le_of_lt hab), min_eq_right (le_of_lt hab)]
              · simp only [h1, h2, ↓reduceIte]
                rw [max_eq_right (by omega : k.1 ≤ b.1 + 1), min_eq_left (by omega : k.1 ≤ b.1 + 1),
                  max_eq_left (le_of_lt h1), min_eq_right (le_of_lt h1)]
                exact congrArg (fun l => l.eraseIdx a.1) (eraseIdx_eraseIdx_of_le ps (by omega : k.1 ≤ b.1)).symm
            · have h2 : ¬ b.1 < k.1 := by omega
              simp only [h1, h2, ↓reduceIte]
              rw [max_eq_right (by omega : k.1 ≤ b.1 + 1), min_eq_left (by omega : k.1 ≤ b.1 + 1),
                max_eq_right (by omega : k.1 ≤ a.1 + 1), min_eq_left (by omega : k.1 ≤ a.1 + 1)]
              have hkb := eraseIdx_eraseIdx_of_le ps (by omega : k.1 ≤ b.1)
              have hka := eraseIdx_eraseIdx_of_le (ps.eraseIdx (b.1 + 1)) (by omega : k.1 ≤ a.1)
              rw [← hkb, ← hka]
          rw [hga, hgb, hexp_eq, hlist_eq]
      -- Rewrite RHS as the EXACT SAME sum over `T`!
      have hRHS_T :
          (∑ i' : Fin ps.length, ∑ j' : Fin ps.length, ∑ m : Fin ((ps.eraseIdx j'.1).eraseIdx i'.1).length,
            if i'.1 < j'.1 ∧ s((ps[i']).1, (ps[j']).1) = e ∧ (ps[i']).1 ≠ (ps[j']).1 then
              ((-1 : ℂ) ^ ((i'.1 + j'.1 - 1) + m.1)) *
                ((t p₀.1 (((ps.eraseIdx j'.1).eraseIdx i'.1)[m]).1 : ℂ) *
                  C p₀.2 (((ps.eraseIdx j'.1).eraseIdx i'.1)[m]).2) *
                C (ps[i']).2 (ps[j']).2 *
                pfaffianSingle C (((ps.eraseIdx j'.1).eraseIdx i'.1).eraseIdx m.1) t
            else 0) =
          ∑ x ∈ T,
            if s((ps[x.2.1]).1, (ps[x.2.2]).1) = e ∧ (ps[x.2.1]).1 ≠ (ps[x.2.2]).1 then
              ((-1 : ℂ) ^ (x.1.1 + x.2.1.1 + x.2.2.1 - 1 - (if x.1.1 < x.2.1.1 then 1 else 0) -
                  (if x.1.1 < x.2.2.1 then 1 else 0))) *
                ((t p₀.1 (ps[x.1]).1 : ℂ) * C p₀.2 (ps[x.1]).2) *
                C (ps[x.2.1]).2 (ps[x.2.2]).2 *
                pfaffianSingle C (((ps.eraseIdx (max x.1.1 x.2.2.1)).eraseIdx
                  (max (min x.1.1 x.2.2.1) x.2.1.1)).eraseIdx (min (min x.1.1 x.2.2.1) x.2.1.1)) t
            else 0 := by
        let S_R := (Finset.univ : Finset (Σ p : Fin ps.length × Fin ps.length,
            Fin ((ps.eraseIdx p.2.1).eraseIdx p.1.1).length)).filter fun y => y.1.1.1 < y.1.2.1
        have hS_R_eq :
            (∑ i' : Fin ps.length, ∑ j' : Fin ps.length, ∑ m : Fin ((ps.eraseIdx j'.1).eraseIdx i'.1).length,
              if i'.1 < j'.1 ∧ s((ps[i']).1, (ps[j']).1) = e ∧ (ps[i']).1 ≠ (ps[j']).1 then
                ((-1 : ℂ) ^ ((i'.1 + j'.1 - 1) + m.1)) *
                  ((t p₀.1 (((ps.eraseIdx j'.1).eraseIdx i'.1)[m]).1 : ℂ) *
                    C p₀.2 (((ps.eraseIdx j'.1).eraseIdx i'.1)[m]).2) *
                  C (ps[i']).2 (ps[j']).2 *
                  pfaffianSingle C (((ps.eraseIdx j'.1).eraseIdx i'.1).eraseIdx m.1) t
              else 0) =
            ∑ y ∈ S_R,
              if s((ps[y.1.1]).1, (ps[y.1.2]).1) = e ∧ (ps[y.1.1]).1 ≠ (ps[y.1.2]).1 then
                ((-1 : ℂ) ^ ((y.1.1.1 + y.1.2.1 - 1) + y.2.1)) *
                  ((t p₀.1 (((ps.eraseIdx y.1.2.1).eraseIdx y.1.1.1)[y.2]).1 : ℂ) *
                    C p₀.2 (((ps.eraseIdx y.1.2.1).eraseIdx y.1.1.1)[y.2]).2) *
                  C (ps[y.1.1]).2 (ps[y.1.2]).2 *
                  pfaffianSingle C (((ps.eraseIdx y.1.2.1).eraseIdx y.1.1.1).eraseIdx y.2.1) t
              else 0 := by
          rw [← Fintype.sum_prod_type', ← Fintype.sum_sigma', ← Finset.sum_subset (Finset.subset_univ S_R)]
          · apply Finset.sum_congr rfl; intro y hy; simp [(Finset.mem_filter.mp hy).2]
          · intro y _ hy; simp [show ¬ y.1.1.1 < y.1.2.1 from fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]
        rw [hS_R_eq]
        let lift2 : (p : Fin ps.length × Fin ps.length) → p.1.1 < p.2.1 →
            Fin ((ps.eraseIdx p.2.1).eraseIdx p.1.1).length → Fin ps.length := fun p hp m =>
          have h1 : (ps.eraseIdx p.2.1).length = ps.length - 1 := List.length_eraseIdx_of_lt p.2.2
          have h2 : ((ps.eraseIdx p.2.1).eraseIdx p.1.1).length = ps.length - 2 := by
            have h3 := List.length_eraseIdx_of_lt (l := ps.eraseIdx p.2.1) (i := p.1.1) (by omega)
            omega
          if hm1 : m.1 < p.1.1 then ⟨m.1, by omega⟩
          else if hm2 : m.1 + 1 < p.2.1 then ⟨m.1 + 1, by omega⟩
          else ⟨m.1 + 2, by omega⟩
        refine Finset.sum_bij (fun y hy => (lift2 y.1 (Finset.mem_filter.mp hy).2 y.2, y.1.1, y.1.2)) ?_ ?_ ?_ ?_
        · intro ⟨⟨i', j'⟩, m⟩ hy
          have hij : i'.1 < j'.1 := (Finset.mem_filter.mp hy).2
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, lift2]
          split_ifs <;> refine ⟨hij,
            fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
            fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
        · intro ⟨⟨i₁, j₁⟩, m₁⟩ hy₁ ⟨⟨i₂, j₂⟩, m₂⟩ hy₂ heq
          rcases Prod.mk.inj heq with ⟨hm, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          simp only [lift2] at hm
          have hm' : m₁ = m₂ := by split_ifs at hm <;> (have := congrArg Fin.val hm; dsimp only at this; exact Fin.ext (by omega))
          subst hm'; rfl
        · intro ⟨k, i', j'⟩ hx
          have hx' := (Finset.mem_filter.mp hx).2
          dsimp only at hx'
          rcases hx' with ⟨hij, hki, hkj⟩
          have hki' : k.1 ≠ i'.1 := fun h => hki (Fin.ext h)
          have hkj' : k.1 ≠ j'.1 := fun h => hkj (Fin.ext h)
          have h1 : (ps.eraseIdx j'.1).length = ps.length - 1 := List.length_eraseIdx_of_lt j'.2
          have h2 : ((ps.eraseIdx j'.1).eraseIdx i'.1).length = ps.length - 2 := by
            have h3 := List.length_eraseIdx_of_lt (l := ps.eraseIdx j'.1) (i := i'.1) (by omega)
            omega
          let m : Fin ((ps.eraseIdx j'.1).eraseIdx i'.1).length :=
            if hk1 : k.1 < i'.1 then ⟨k.1, by omega⟩
            else if hk2 : k.1 < j'.1 then ⟨k.1 - 1, by omega⟩
            else ⟨k.1 - 2, by omega⟩
          refine ⟨⟨(i', j'), m⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
          refine Prod.ext (Fin.ext ?_) (Prod.ext rfl rfl)
          simp only [lift2, m]
          by_cases hk1 : k.1 < i'.1
          · simp only [hk1, ↓reduceDIte]
          · by_cases hk2 : k.1 < j'.1
            · simp only [hk1, hk2, ↓reduceDIte, show ¬ k.1 - 1 < i'.1 by omega, show k.1 - 1 + 1 < j'.1 by omega]; omega
            · simp only [hk1, hk2, ↓reduceDIte, show ¬ k.1 - 2 < i'.1 by omega, show ¬ k.1 - 2 + 1 < j'.1 by omega]; omega
        · intro ⟨⟨i', j'⟩, m⟩ hy
          dsimp only
          have hij : i'.1 < j'.1 := (Finset.mem_filter.mp hy).2
          have h1 : (ps.eraseIdx j'.1).length = ps.length - 1 := List.length_eraseIdx_of_lt j'.2
          have hgm : ((ps.eraseIdx j'.1).eraseIdx i'.1)[m] = ps[lift2 (i', j') hij m] := by
            simp only [lift2, Fin.getElem_fin]
            split_ifs with hm1 hm2
            · rw [List.getElem_eraseIdx, dif_pos hm1, List.getElem_eraseIdx, dif_pos (by omega)]
            · rw [List.getElem_eraseIdx, dif_neg hm1, List.getElem_eraseIdx, dif_pos hm2]
            · rw [List.getElem_eraseIdx, dif_neg hm1, List.getElem_eraseIdx, dif_neg hm2]
          have hsign_eq : (-1 : ℂ) ^ (i'.1 + j'.1 - 1 + m.1) =
              (-1 : ℂ) ^ ((lift2 (i', j') hij m).1 + i'.1 + j'.1 - 1 -
                (if (lift2 (i', j') hij m).1 < i'.1 then 1 else 0) -
                (if (lift2 (i', j') hij m).1 < j'.1 then 1 else 0)) := by
            simp only [lift2]
            by_cases hm1 : m.1 < i'.1
            · simp only [hm1, ↓reduceDIte, ↓reduceIte, show m.1 < j'.1 by omega]
              have hge : 3 ≤ m.1 + i'.1 + j'.1 := by omega
              rw [show i'.1 + j'.1 - 1 + m.1 = (m.1 + i'.1 + j'.1 - 1 - 1 - 1) + 2 by omega, pow_add]; norm_num
            · by_cases hm2 : m.1 + 1 < j'.1
              · simp only [hm1, hm2, ↓reduceDIte, ↓reduceIte, show ¬ m.1 + 1 < i'.1 by omega]
                congr 1; omega
              · simp only [hm1, hm2, ↓reduceDIte, ↓reduceIte, show ¬ m.1 + 2 < i'.1 by omega, show ¬ m.1 + 2 < j'.1 by omega]
                rw [show m.1 + 2 + i'.1 + j'.1 - 1 - 0 - 0 = (i'.1 + j'.1 - 1 + m.1) + 2 by omega,
                  pow_add (-1 : ℂ) (i'.1 + j'.1 - 1 + m.1) 2]; norm_num
          have hlist_eq : ((ps.eraseIdx j'.1).eraseIdx i'.1).eraseIdx m.1 =
              ((ps.eraseIdx (max (lift2 (i', j') hij m).1 j'.1)).eraseIdx
                (max (min (lift2 (i', j') hij m).1 j'.1) i'.1)).eraseIdx
                (min (min (lift2 (i', j') hij m).1 j'.1) i'.1) := by
            simp only [lift2]
            by_cases hm1 : m.1 < i'.1
            · simp only [hm1, ↓reduceDIte]
              rw [max_eq_right (by omega : m.1 ≤ j'.1), min_eq_left (by omega : m.1 ≤ j'.1),
                max_eq_right (le_of_lt hm1), min_eq_left (le_of_lt hm1)]
            · by_cases hm2 : m.1 + 1 < j'.1
              · simp only [hm1, hm2, ↓reduceDIte]
                rw [max_eq_right (by omega : m.1 + 1 ≤ j'.1), min_eq_left (by omega : m.1 + 1 ≤ j'.1),
                  max_eq_left (by omega : i'.1 ≤ m.1 + 1), min_eq_right (by omega : i'.1 ≤ m.1 + 1)]
                have h := (herase3 i'.1 (m.1 + 1) j'.1 (by omega) hm2).1
                simpa using h.symm
              · simp only [hm1, hm2, ↓reduceDIte]
                rw [max_eq_left (by omega : j'.1 ≤ m.1 + 2), min_eq_right (by omega : j'.1 ≤ m.1 + 2),
                  max_eq_left (le_of_lt hij), min_eq_right (le_of_lt hij)]
                have h := (herase3 i'.1 j'.1 (m.1 + 2) hij (by omega)).2
                simpa using h.symm
          rw [hgm, hsign_eq, hlist_eq]
      rw [hLHS_T, hRHS_T]

/-- Combinatorial slot-matching expansion of `iterEdgeDeriv es (pfaffianSingle C L) t`!
Every edge `e ∈ es` removes one ordered pair `i < j` with `s(block i, block j) = e` and multiplies
by `± C (mode i) (mode j)`. -/
def pfaffEdgeDerivComb {q : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : Matrix κ κ ℂ) : List (Sym2 (Fin q)) → List (Fin q × κ) → (Fin q → Fin q → ℝ) → ℂ
  | [], L, t => pfaffianSingle C L t
  | e :: es, L, t =>
      ∑ i : Fin L.length, ∑ j : Fin L.length,
        if i.1 < j.1 ∧ s((L[i]).1, (L[j]).1) = e ∧ (L[i]).1 ≠ (L[j]).1 then
          ((-1 : ℂ) ^ (i.1 + j.1 - 1)) * C (L[i]).2 (L[j]).2 *
            pfaffEdgeDerivComb C es ((L.eraseIdx j.1).eraseIdx i.1) t
        else 0

theorem iterEdgeDeriv_pfaffianSingle_eq {q : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : Matrix κ κ ℂ) (es : List (Sym2 (Fin q))) (L : List (Fin q × κ)) (t : Fin q → Fin q → ℝ) :
    iterEdgeDeriv es (pfaffianSingle C L) t = pfaffEdgeDerivComb C es L t := by
  induction es generalizing L t with
  | nil => rfl
  | cons e es ih =>
    -- Note `iterEdgeDeriv (e :: es) F = fderiv (iterEdgeDeriv es F) (symEdgeDir e)`
    -- Use `iterEdgeDeriv_perm` to move `e` to the INSIDE (`es ++ [e]`)!
    have hperm : (e :: es).Perm (es ++ [e]) := (List.perm_append_singleton e es).symm
    rw [iterEdgeDeriv_perm hperm (pfaffianSingle_contDiff C L.length L rfl)]
    have happ : ∀ (l : List (Sym2 (Fin q))) (F : (Fin q → Fin q → ℝ) → ℂ),
        iterEdgeDeriv (l ++ [e]) F = iterEdgeDeriv l (fun s => fderiv ℝ F s (symEdgeDir e)) := by
      intro l F
      induction l with
      | nil => rfl
      | cons a l' ihl =>
        simp only [List.cons_append, iterEdgeDeriv, List.foldr_cons] at ihl ⊢
        rw [ihl]
    rw [happ es (pfaffianSingle C L)]
    have hfd : (fun s => fderiv ℝ (pfaffianSingle C L) s (symEdgeDir e)) =
        fun s => ∑ i : Fin L.length, ∑ j : Fin L.length,
          if i.1 < j.1 ∧ s((L[i]).1, (L[j]).1) = e ∧ (L[i]).1 ≠ (L[j]).1 then
            ((-1 : ℂ) ^ (i.1 + j.1 - 1)) * C (L[i]).2 (L[j]).2 *
              pfaffianSingle C ((L.eraseIdx j.1).eraseIdx i.1) s
          else 0 := by
      ext s; exact fderiv_pfaffianSingle C e L.length L rfl s
    rw [hfd]
    have hlin_sum : ∀ (s : Finset (Fin L.length)) (l : List (Sym2 (Fin q)))
        (g : Fin L.length → (Fin q → Fin q → ℝ) → ℂ),
        (∀ a ∈ s, ContDiff ℝ ∞ (g a)) →
        iterEdgeDeriv l (fun x => ∑ a ∈ s, g a x) = fun x => ∑ a ∈ s, iterEdgeDeriv l (g a) x := by
      intro s l g hg
      induction l with
      | nil => rfl
      | cons a l' ihl =>
        have hstep : ∀ F : (Fin q → Fin q → ℝ) → ℂ,
            iterEdgeDeriv (a :: l') F = fun x => fderiv ℝ (iterEdgeDeriv l' F) x (symEdgeDir a) := fun _ => rfl
        rw [hstep, ihl]
        ext x
        have hfd_sum : fderiv ℝ (fun y => ∑ b ∈ s, iterEdgeDeriv l' (g b) y) x =
            ∑ b ∈ s, fderiv ℝ (iterEdgeDeriv l' (g b)) x :=
          (HasFDerivAt.fun_sum fun b hb =>
            ((iterEdgeDeriv_contDiff l' (hg b hb)).differentiable (by simp) |>.differentiableAt (x := x)).hasFDerivAt).fderiv
        rw [hfd_sum]
        exact map_sum (ContinuousLinearMap.apply ℝ ℂ (symEdgeDir a)) _ _
    have hlin_smul : ∀ (l : List (Sym2 (Fin q))) (c : ℂ) (g : (Fin q → Fin q → ℝ) → ℂ),
        ContDiff ℝ ∞ g →
        iterEdgeDeriv l (fun x => c * g x) = fun x => c * iterEdgeDeriv l g x := by
      intro l c g hg
      induction l with
      | nil => rfl
      | cons a l' ihl =>
        have hstep : ∀ F : (Fin q → Fin q → ℝ) → ℂ,
            iterEdgeDeriv (a :: l') F = fun x => fderiv ℝ (iterEdgeDeriv l' F) x (symEdgeDir a) := fun _ => rfl
        rw [hstep, ihl]
        ext x
        have hd := (iterEdgeDeriv_contDiff l' hg).differentiable (by simp) |>.differentiableAt (x := x)
        have hsm : (fun y => c * iterEdgeDeriv l' g y) = c • iterEdgeDeriv l' g := rfl
        rw [hsm, fderiv_const_smul hd]; rfl
    have hlin_zero : ∀ (l : List (Sym2 (Fin q))),
        iterEdgeDeriv l (fun _ : Fin q → Fin q → ℝ => (0 : ℂ)) = fun _ => 0 := by
      intro l; induction l with
      | nil => rfl
      | cons a l' ihl =>
        have hstep : ∀ F : (Fin q → Fin q → ℝ) → ℂ,
            iterEdgeDeriv (a :: l') F = fun x => fderiv ℝ (iterEdgeDeriv l' F) x (symEdgeDir a) := fun _ => rfl
        rw [hstep, ihl]; ext x; simp
    let term : Fin L.length → Fin L.length → (Fin q → Fin q → ℝ) → ℂ := fun i j s =>
      if i.1 < j.1 ∧ s((L[i]).1, (L[j]).1) = e ∧ (L[i]).1 ≠ (L[j]).1 then
        ((-1 : ℂ) ^ (i.1 + j.1 - 1)) * C (L[i]).2 (L[j]).2 *
          pfaffianSingle C ((L.eraseIdx j.1).eraseIdx i.1) s
      else 0
    have hcd_term : ∀ i j : Fin L.length, ContDiff ℝ ∞ (term i j) := by
      intro i j; unfold term
      split_ifs
      · exact contDiff_const.mul (pfaffianSingle_contDiff C _ _ rfl)
      · exact contDiff_const
    have hcd_outer : ∀ i : Fin L.length, ContDiff ℝ ∞ (fun s => ∑ j : Fin L.length, term i j s) := fun i =>
      ContDiff.sum fun j _ => hcd_term i j
    change iterEdgeDeriv es (fun s => ∑ i : Fin L.length, ∑ j : Fin L.length, term i j s) t = _
    have hstep1 := congrFun (hlin_sum Finset.univ es (fun i s => ∑ j : Fin L.length, term i j s) (fun i _ => hcd_outer i)) t
    rw [hstep1]
    simp only [pfaffEdgeDerivComb]
    apply Finset.sum_congr rfl; intro i _
    have hstep2 := congrFun (hlin_sum Finset.univ es (term i) (fun j _ => hcd_term i j)) t
    rw [hstep2]
    apply Finset.sum_congr rfl; intro j _
    unfold term
    split_ifs with h
    · rw [congrFun (hlin_smul es _ _ (pfaffianSingle_contDiff C _ _ rfl)) t, ih]
    · rw [congrFun (hlin_zero es) t]

/-! ### 4. Component factorization of `iterEdgeDeriv` -/

/-- If `F₁` depends only on `t` within `S₁` and `F₂` depends only on `t` within `S₂` with
`Disjoint S₁ S₂`, and every edge in `es` lies entirely in `S₁` or entirely in `S₂`, then
`iterEdgeDeriv es (F₁ * F₂) = iterEdgeDeriv (es.filter inS₁) F₁ * iterEdgeDeriv (es.filter inS₂) F₂`. -/
theorem iterEdgeDeriv_prod_disjoint {q : ℕ}
    (S₁ S₂ : Finset (Fin q)) (hDisj : Disjoint S₁ S₂)
    (F₁ F₂ : (Fin q → Fin q → ℝ) → ℂ)
    (hF₁_cd : ContDiff ℝ ∞ F₁) (hF₂_cd : ContDiff ℝ ∞ F₂)
    (hF₁_dep : ∀ t₁ t₂, (∀ a ∈ S₁, ∀ b ∈ S₁, t₁ a b = t₂ a b) → F₁ t₁ = F₁ t₂)
    (hF₂_dep : ∀ t₁ t₂, (∀ a ∈ S₂, ∀ b ∈ S₂, t₁ a b = t₂ a b) → F₂ t₁ = F₂ t₂)
    (es : List (Sym2 (Fin q)))
    (hes : ∀ e ∈ es, (∀ v ∈ e, v ∈ S₁) ∨ (∀ v ∈ e, v ∈ S₂)) :
    iterEdgeDeriv es (fun t => F₁ t * F₂ t) =
      fun t =>
        iterEdgeDeriv (es.filter fun e => decide (∀ v ∈ e, v ∈ S₁)) F₁ t *
        iterEdgeDeriv (es.filter fun e => decide (∀ v ∈ e, v ∈ S₂)) F₂ t := by
  have hderiv_zero_of_indep : ∀ (S : Finset (Fin q)) (G : (Fin q → Fin q → ℝ) → ℂ)
      (e : Sym2 (Fin q)),
      (∀ t₁ t₂, (∀ a ∈ S, ∀ b ∈ S, t₁ a b = t₂ a b) → G t₁ = G t₂) →
      (∀ a ∈ S, ∀ b ∈ S, symEdgeDir e a b = 0) →
      ∀ t, fderiv ℝ G t (symEdgeDir e) = 0 := by
    intro S G e hdep hzero t
    by_cases hd : DifferentiableAt ℝ G t
    · have hline : HasDerivAt (fun r : ℝ => G (t + r • symEdgeDir e))
          (fderiv ℝ G t (symEdgeDir e)) 0 := by
        have h1 : HasDerivAt (fun r : ℝ => t + r • symEdgeDir e) (symEdgeDir e) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (symEdgeDir e)).const_add t
        have hhd : HasFDerivAt G (fderiv ℝ G t) (t + (0 : ℝ) • symEdgeDir e) := by
          rw [zero_smul, add_zero]; exact hd.hasFDerivAt
        exact hhd.comp_hasDerivAt 0 h1
      have hconst : (fun r : ℝ => G (t + r • symEdgeDir e)) = fun _ => G t := by
        ext r; apply hdep; intro a ha b hb
        simp [hzero a ha b hb]
      rw [hconst] at hline
      exact hline.unique (hasDerivAt_const 0 (G t))
    · simp [fderiv_zero_of_not_differentiableAt hd]
  have hdep_deriv : ∀ (S : Finset (Fin q)) (G : (Fin q → Fin q → ℝ) → ℂ) (e : Sym2 (Fin q)),
      (∀ t₁ t₂, (∀ a ∈ S, ∀ b ∈ S, t₁ a b = t₂ a b) → G t₁ = G t₂) →
      ∀ t₁ t₂, (∀ a ∈ S, ∀ b ∈ S, t₁ a b = t₂ a b) →
        fderiv ℝ G t₁ (symEdgeDir e) = fderiv ℝ G t₂ (symEdgeDir e) := by
    intro S G e hdep t₁ t₂ hEq
    have hshift : (fun h => G (t₁ + h)) = (fun h => G (t₂ + h)) := by
      ext h; apply hdep; intro a ha b hb; simp [hEq a ha b hb]
    have h1 : fderiv ℝ G t₁ = fderiv ℝ (fun h => G (t₁ + h)) 0 := by
      simpa using (fderiv_comp_add_left t₁ (f := G) (x := 0)).symm
    have h2 : fderiv ℝ G t₂ = fderiv ℝ (fun h => G (t₂ + h)) 0 := by
      simpa using (fderiv_comp_add_left t₂ (f := G) (x := 0)).symm
    rw [h1, h2, hshift]
  have hdep_iter : ∀ (S : Finset (Fin q)) (G : (Fin q → Fin q → ℝ) → ℂ) (l : List (Sym2 (Fin q))),
      (∀ t₁ t₂, (∀ a ∈ S, ∀ b ∈ S, t₁ a b = t₂ a b) → G t₁ = G t₂) →
      ∀ t₁ t₂, (∀ a ∈ S, ∀ b ∈ S, t₁ a b = t₂ a b) →
        iterEdgeDeriv l G t₁ = iterEdgeDeriv l G t₂ := by
    intro S G l hdep
    induction l with
    | nil => exact hdep
    | cons a l' ihl => exact hdep_deriv S (iterEdgeDeriv l' G) a ihl
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hes' : ∀ e' ∈ es, (∀ v ∈ e', v ∈ S₁) ∨ (∀ v ∈ e', v ∈ S₂) :=
      fun e' he' => hes e' (List.mem_cons_of_mem _ he')
    have ih' := ih hes'
    simp only [iterEdgeDeriv, List.foldr_cons] at ih' ⊢
    rw [ih']
    let G₁ := iterEdgeDeriv (es.filter fun e => decide (∀ v ∈ e, v ∈ S₁)) F₁
    let G₂ := iterEdgeDeriv (es.filter fun e => decide (∀ v ∈ e, v ∈ S₂)) F₂
    have hG₁_cd := iterEdgeDeriv_contDiff (es.filter fun e => decide (∀ v ∈ e, v ∈ S₁)) hF₁_cd
    have hG₂_cd := iterEdgeDeriv_contDiff (es.filter fun e => decide (∀ v ∈ e, v ∈ S₂)) hF₂_cd
    have hG₁_dep := hdep_iter S₁ F₁ (es.filter fun e => decide (∀ v ∈ e, v ∈ S₁)) hF₁_dep
    have hG₂_dep := hdep_iter S₂ F₂ (es.filter fun e => decide (∀ v ∈ e, v ∈ S₂)) hF₂_dep
    rcases hes e List.mem_cons_self with he1 | he2
    · have he2_not : ¬ (∀ v ∈ e, v ∈ S₂) := by
        intro h2
        induction e using Sym2.ind with | _ a b =>
          exact Finset.disjoint_left.mp hDisj (he1 a (Sym2.mem_mk_left a b)) (h2 a (Sym2.mem_mk_left a b))
      have hf1 : (e :: es).filter (fun e => decide (∀ v ∈ e, v ∈ S₁)) =
          e :: es.filter (fun e => decide (∀ v ∈ e, v ∈ S₁)) := by
        rw [List.filter_cons, if_pos (decide_eq_true he1)]
      have hf2 : (e :: es).filter (fun e => decide (∀ v ∈ e, v ∈ S₂)) =
          es.filter (fun e => decide (∀ v ∈ e, v ∈ S₂)) := by
        rw [List.filter_cons, if_neg (by simp [he2_not])]
      rw [hf1, hf2]
      ext t
      have hmul := (hG₁_cd.differentiable (by simp) |>.differentiableAt (x := t)).hasFDerivAt.mul
        (hG₂_cd.differentiable (by simp) |>.differentiableAt (x := t)).hasFDerivAt
      have hfd_eq : fderiv ℝ (fun t => G₁ t * G₂ t) t (symEdgeDir e) =
          G₁ t * fderiv ℝ G₂ t (symEdgeDir e) + G₂ t * fderiv ℝ G₁ t (symEdgeDir e) :=
        congrFun (congrArg DFunLike.coe hmul.fderiv) (symEdgeDir e)
      change fderiv ℝ (fun t => G₁ t * G₂ t) t (symEdgeDir e) = fderiv ℝ G₁ t (symEdgeDir e) * G₂ t
      rw [hfd_eq]
      have hG₂_0 : fderiv ℝ G₂ t (symEdgeDir e) = 0 := by
        apply hderiv_zero_of_indep S₂ G₂ e hG₂_dep
        intro a ha b hb
        simp only [symEdgeDir, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
        intro hEq
        have hae : a ∈ e := hEq ▸ Sym2.mem_mk_left a b
        exact absurd ha (Finset.disjoint_left.mp hDisj (he1 a hae))
      rw [hG₂_0, mul_zero, zero_add, mul_comm]
    · have he1_not : ¬ (∀ v ∈ e, v ∈ S₁) := by
        intro h1
        induction e using Sym2.ind with | _ a b =>
          exact Finset.disjoint_left.mp hDisj (h1 a (Sym2.mem_mk_left a b)) (he2 a (Sym2.mem_mk_left a b))
      have hf1 : (e :: es).filter (fun e => decide (∀ v ∈ e, v ∈ S₁)) =
          es.filter (fun e => decide (∀ v ∈ e, v ∈ S₁)) := by
        rw [List.filter_cons, if_neg (by simp [he1_not])]
      have hf2 : (e :: es).filter (fun e => decide (∀ v ∈ e, v ∈ S₂)) =
          e :: es.filter (fun e => decide (∀ v ∈ e, v ∈ S₂)) := by
        rw [List.filter_cons, if_pos (decide_eq_true he2)]
      rw [hf1, hf2]
      ext t
      have hmul := (hG₁_cd.differentiable (by simp) |>.differentiableAt (x := t)).hasFDerivAt.mul
        (hG₂_cd.differentiable (by simp) |>.differentiableAt (x := t)).hasFDerivAt
      have hfd_eq : fderiv ℝ (fun t => G₁ t * G₂ t) t (symEdgeDir e) =
          G₁ t * fderiv ℝ G₂ t (symEdgeDir e) + G₂ t * fderiv ℝ G₁ t (symEdgeDir e) :=
        congrFun (congrArg DFunLike.coe hmul.fderiv) (symEdgeDir e)
      change fderiv ℝ (fun t => G₁ t * G₂ t) t (symEdgeDir e) = G₁ t * fderiv ℝ G₂ t (symEdgeDir e)
      rw [hfd_eq]
      have hG₁_0 : fderiv ℝ G₁ t (symEdgeDir e) = 0 := by
        apply hderiv_zero_of_indep S₁ G₁ e hG₁_dep
        intro a ha b hb
        simp only [symEdgeDir, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
        intro hEq
        have hae : a ∈ e := hEq ▸ Sym2.mem_mk_left a b
        exact absurd (he2 a hae) (Finset.disjoint_left.mp hDisj ha)
      rw [hG₁_0, mul_zero, add_zero]

/-! ### 5. Cayley's labeled tree count via Prüfer encoding (`card_labeled_trees_le`) -/

/-- Every finite tree on `≥ 2` vertices has at least one vertex of degree `1` (a leaf). -/
private lemma exists_leaf_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hT : G.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∃ v : V, (G.neighborFinset v).card = 1 := by
  -- A finite acyclic graph on `n ≥ 2` vertices has `n - 1` edges, so `∑ deg = 2n - 2 < 2n`,
  -- and every vertex has `deg ≥ 1` (by connectedness), so some vertex has `deg = 1`!
  have hdeg_pos : ∀ v : V, 1 ≤ (G.neighborFinset v).card := by
    intro v
    have hex : ∃ w : V, w ≠ v := by
      by_contra hall; push Not at hall
      have h1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
      omega
    rcases hex with ⟨w, hw⟩
    obtain ⟨p⟩ := hT.1 v w
    cases p with
    | nil => exact absurd rfl hw
    | cons hadj _ => exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset v _).mpr hadj⟩
  have hsum_deg : ∑ v : V, (G.neighborFinset v).card = 2 * G.edgeFinset.card := by
    simp only [SimpleGraph.card_neighborFinset_eq_degree]
    exact G.sum_degrees_eq_twice_card_edges
  have hedge : G.edgeFinset.card + 1 = Fintype.card V := by
    have h := hT.card_edgeFinset
    omega
  by_contra hall
  push Not at hall
  have hge2 : ∀ v : V, 2 ≤ (G.neighborFinset v).card := fun v => by
    have h1 := hdeg_pos v; have hne := hall v; omega
  have hsum_ge : 2 * Fintype.card V ≤ ∑ v : V, (G.neighborFinset v).card := by
    calc 2 * Fintype.card V = ∑ _v : V, 2 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ v : V, (G.neighborFinset v).card := Finset.sum_le_sum fun v _ => hge2 v
  omega

/-- Deleting a leaf `v` from a tree `G` yields a tree on `{u : V // u ≠ v}`. -/
private lemma isTree_induce_erase_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hT : G.IsTree) {v : V} (hv : (G.neighborFinset v).card = 1) :
    (G.induce {u : V | u ≠ v}).IsTree := by
  have : Nonempty {u : V // u ≠ v} := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
    exact ⟨⟨w, (G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm⟩⟩
  refine ⟨SimpleGraph.Connected.mk ?_, ?_⟩
  · intro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨p⟩ := hT.1 a b
    let q := p.toPath
    have hq_not_v : v ∉ q.1.support := by
      intro hvq
      -- Split path `q` at `v` into `q₁ : Walk a v` and `q₂ : Walk v b`
      let htake := q.1.takeUntil v hvq
      let hdrop := q.1.dropUntil v hvq
      have htake_ne : ¬ htake.Nil := by
        intro hnil
        have : a = v := SimpleGraph.Walk.Nil.eq hnil
        exact ha this
      have hdrop_ne : ¬ hdrop.Nil := by
        intro hnil
        have : v = b := SimpleGraph.Walk.Nil.eq hnil
        exact hb this.symm
      let u₁ := htake.reverse.snd
      let u₂ := hdrop.snd
      have hu₁ : G.Adj v u₁ := htake.reverse.adj_snd (by simpa using htake_ne)
      have hu₂ : G.Adj v u₂ := hdrop.adj_snd hdrop_ne
      have hu₁_ne_u₂ : u₁ ≠ u₂ := by
        intro heq
        -- Both `u₁` and `u₂` are in `q.1.support`, before and after `v`, contradicting `q.2.support_nodup`!
        have hsupp : q.1.support = htake.support ++ hdrop.support.tail := by
          have happ := q.1.take_spec hvq
          conv_lhs => rw [← happ]
          exact SimpleGraph.Walk.support_append htake hdrop
        have hnd : q.1.support.Nodup := q.2.support_nodup
        rw [hsupp] at hnd
        have hdisj := List.disjoint_of_nodup_append hnd
        have hu₁_in : u₁ ∈ htake.support := by
          cases htr : htake.reverse with
          | nil =>
            have hnil_r : htake.reverse.Nil := by rw [htr]; exact SimpleGraph.Walk.Nil.nil
            exact absurd (by simpa using hnil_r) htake_ne
          | cons hadj' p'' =>
            have hmem : u₁ ∈ htake.reverse.support := by dsimp only [u₁]; rw [htr]; simp
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
        have hu₂_in : u₂ ∈ hdrop.support.tail := by
          cases hdr : hdrop with
          | nil => exact absurd (by simp [hdr]) hdrop_ne
          | cons hadj' p'' => simp [u₂, hdr]
        exact hdisj hu₁_in (heq ▸ hu₂_in)
      have hsub : ({u₁, u₂} : Finset V) ⊆ G.neighborFinset v := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (G.mem_neighborFinset v _).mpr hu₁
        · exact (G.mem_neighborFinset v _).mpr hu₂
      have hcard2 := Finset.card_le_card hsub
      rw [Finset.card_pair hu₁_ne_u₂, hv] at hcard2
      omega
    -- Lift walk `q.1` to `G.induce {u | u ≠ v}`
    have hlift : ∀ {x y : V} (hx : x ≠ v) (hy : y ≠ v) (w : G.Walk x y), (∀ z ∈ w.support, z ≠ v) →
        (G.induce {u : V | u ≠ v}).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hx hy w hw
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hadj w' ih =>
        have hy' : y ≠ v := hw y (by simp)
        have hw' : ∀ u ∈ w'.support, u ≠ v := fun u hu => hw u (by simp [hu])
        exact SimpleGraph.Reachable.trans
          (SimpleGraph.Adj.reachable (show (G.induce {u : V | u ≠ v}).Adj ⟨x, hx⟩ ⟨y, hy'⟩ from hadj))
          (ih hy' hy hw')
    exact hlift ha hb q.1 (fun z hz hzv => hq_not_v (hzv ▸ hz))
  · -- Acyclic: induced subgraph of an acyclic graph is acyclic
    intro x c hc
    exact hT.2 (c.map (SimpleGraph.Embedding.induce (G := G) {u : V | u ≠ v}).toHom)
      (hc.map (SimpleGraph.Embedding.induce (G := G) {u : V | u ≠ v}).injective)

/-- Prüfer encoding of a labeled tree on a linearly ordered finite type `V` of cardinality `m + 2`:
returns a list of `m` elements of `V`. -/
private noncomputable def pruferList :
    ∀ (m : ℕ) {V : Type*} [Fintype V] [LinearOrder V]
      (_hcard : Fintype.card V = m + 2)
      (G : SimpleGraph V) (_hT : G.IsTree), List V
  | 0, _, _, _, _, _, _ => []
  | m + 1, V, _, _, hcard, G, hT =>
    let leaves : Finset V := Finset.univ.filter fun v => (G.neighborFinset v).card = 1
    have hne : leaves.Nonempty := by
      obtain ⟨v, hv⟩ := exists_leaf_of_isTree hT (by omega)
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    let v : V := leaves.min' hne
    have hv_leaf : (G.neighborFinset v).card = 1 := (Finset.mem_filter.mp (leaves.min'_mem hne)).2
    let p : V := (G.neighborFinset v).min' (Finset.card_pos.mp (by omega))
    let V' := {u : V // u ≠ v}
    let G' : SimpleGraph V' := G.induce {u : V | u ≠ v}
    have hcard' : Fintype.card V' = m + 2 := by
      have h := Fintype.card_subtype_compl (fun u : V => u = v)
      simp only [Fintype.card_unique] at h
      change Fintype.card {u : V // ¬ u = v} = m + 2
      omega
    have hT' : G'.IsTree := isTree_induce_erase_leaf hT hv_leaf
    p :: (pruferList m hcard' G' hT').map Subtype.val

private lemma pruferList_length :
    ∀ (m : ℕ) {V : Type*} [Fintype V] [LinearOrder V]
      (hcard : Fintype.card V = m + 2) (G : SimpleGraph V) (hT : G.IsTree),
      (pruferList m hcard G hT).length = m
  | 0, _, _, _, _, _, _ => rfl
  | m + 1, _, _, _, hcard, G, hT => by
    simp only [pruferList, List.length_cons, List.length_map]
    rw [pruferList_length m]

private lemma mem_pruferList_iff_two_le_deg :
    ∀ (m : ℕ) {V : Type*} [Fintype V] [LinearOrder V]
      (hcard : Fintype.card V = m + 2) (G : SimpleGraph V) (hT : G.IsTree) (u : V),
      u ∈ pruferList m hcard G hT ↔ 2 ≤ (G.neighborFinset u).card
  | 0, V, _, _, hcard, G, hT, u => by
    simp only [pruferList, List.not_mem_nil, false_iff, not_le]
    have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun w hw =>
      Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u w).mp hw).ne.symm, Finset.mem_univ _⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard] at hle
    omega
  | m + 1, V, _, _, hcard, G, hT, u => by
    simp only [pruferList]
    set leaves : Finset V := Finset.univ.filter fun w => (G.neighborFinset w).card = 1
    have hne : leaves.Nonempty := by
      obtain ⟨w, hw⟩ := exists_leaf_of_isTree hT (by omega)
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    set v : V := leaves.min' hne
    have hv_leaf : (G.neighborFinset v).card = 1 := (Finset.mem_filter.mp (leaves.min'_mem hne)).2
    set p : V := (G.neighborFinset v).min' (Finset.card_pos.mp (by omega))
    have hp_mem : p ∈ G.neighborFinset v := Finset.min'_mem _ _
    have hp_adj : G.Adj v p := (G.mem_neighborFinset v p).mp hp_mem
    have hp_uniq : ∀ w, G.Adj v w ↔ w = p := by
      intro w
      have hsing : G.neighborFinset v = {p} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hp_mem, fun x hx => by
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hv_leaf
          rw [hy, Finset.mem_singleton] at hx hp_mem; exact hx.trans hp_mem.symm⟩
      rw [← G.mem_neighborFinset v w, hsing, Finset.mem_singleton]
    let V' := {w : V // w ≠ v}
    let G' : SimpleGraph V' := G.induce {w : V | w ≠ v}
    have hcard' : Fintype.card V' = m + 2 := by
      have h := Fintype.card_subtype_compl (fun w : V => w = v)
      simp only [Fintype.card_unique] at h
      change Fintype.card {w : V // ¬ w = v} = m + 2; omega
    have hT' : G'.IsTree := isTree_induce_erase_leaf hT hv_leaf
    have hih := mem_pruferList_iff_two_le_deg m hcard' G' hT'
    rw [List.mem_cons, List.mem_map]
    by_cases huv : u = v
    · subst huv
      have hpne : v ≠ p := hp_adj.ne
      simp only [hpne, false_or, hv_leaf, Nat.not_ofNat_le_one, iff_false, not_exists, not_and]
      intro ⟨w, hw⟩ _ hwu; exact hw hwu
    · by_cases hup : u = p
      · subst hup
        simp only [true_or, true_iff]
        -- `p` is adjacent to `v` AND to some vertex in `V'` (since `G'` is connected on `m + 2 ≥ 2` vertices!)
        have hex : ∃ w : V', w ≠ ⟨p, huv⟩ := by
          by_contra hall; push Not at hall
          have h1 : Fintype.card V' ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
          omega
        rcases hex with ⟨w, hw⟩
        obtain ⟨walk⟩ := hT'.1 ⟨p, huv⟩ w
        cases walk with
        | nil => exact absurd rfl hw
        | @cons _ z _ hadj _ =>
          have hzv : z.1 ≠ v := z.2
          have hsub : ({v, z.1} : Finset V) ⊆ G.neighborFinset p := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact (G.mem_neighborFinset p v).mpr hp_adj.symm
            · exact (G.mem_neighborFinset p z.1).mpr hadj
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hzv.symm] at hc; exact hc
      · -- `u ≠ v` and `u ≠ p`: `deg_G(u) = deg_{G'}(u)`
        simp only [hup, false_or]
        have hdeg_eq : (G.neighborFinset u).card = (G'.neighborFinset ⟨u, huv⟩).card := by
          refine Finset.card_bij (fun w hw => ⟨w, fun hwv => hup (by
              have hadj : G.Adj u v := hwv ▸ (G.mem_neighborFinset u w).mp hw
              exact (hp_uniq u).mp hadj.symm)⟩) ?_ ?_ ?_
          · intro w hw; exact (G'.mem_neighborFinset ⟨u, huv⟩ _).mpr ((G.mem_neighborFinset u w).mp hw)
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro ⟨w, hwv⟩ hw; exact ⟨w, (G.mem_neighborFinset u w).mpr ((G'.mem_neighborFinset ⟨u, huv⟩ _).mp hw), rfl⟩
        rw [hdeg_eq]
        change (∃ a ∈ pruferList m hcard' G' hT', a.1 = u) ↔ 2 ≤ (G'.neighborFinset ⟨u, huv⟩).card
        have hstep : (∃ a ∈ pruferList m hcard' G' hT', a.1 = u) ↔ ⟨u, huv⟩ ∈ pruferList m hcard' G' hT' := by
          constructor
          · rintro ⟨⟨w, hwv⟩, hw, rfl⟩; exact hw
          · intro hu'; exact ⟨⟨u, huv⟩, hu', rfl⟩
        rw [hstep]
        convert hih ⟨u, huv⟩ using 2
        exact Finset.card_bij (fun a _ => a)
          (fun a ha => by simpa [SimpleGraph.mem_neighborFinset] using ha)
          (fun _ _ _ _ h => h) (fun b hb => ⟨b, by simpa [SimpleGraph.mem_neighborFinset] using hb, rfl⟩)

private lemma pruferList_injective :
    ∀ (m : ℕ) {V : Type*} [Fintype V] [LinearOrder V]
      (hcard : Fintype.card V = m + 2)
      (G₁ G₂ : SimpleGraph V) (hT₁ : G₁.IsTree) (hT₂ : G₂.IsTree),
      pruferList m hcard G₁ hT₁ = pruferList m hcard G₂ hT₂ → G₁ = G₂
  | 0, V, _, _, hcard, G₁, G₂, hT₁, hT₂, _ => by
    -- On 2 vertices, there is a unique connected simple graph (the complete graph `⊤`)!
    ext a b
    have htop : ∀ (G : SimpleGraph V), G.IsTree → (G.Adj a b ↔ a ≠ b) := fun G hT => by
      constructor
      · exact SimpleGraph.Adj.ne
      · intro hab
        obtain ⟨p⟩ := hT.1 a b
        cases p with
        | nil => exact absurd rfl hab
        | @cons _ c _ hadj p' =>
          have hcb : c = b := by
            have h3 : ({a, b} : Finset V) = Finset.univ := by
              apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
              rw [Finset.card_pair hab, Finset.card_univ, hcard]
            have hc : c ∈ ({a, b} : Finset V) := h3 ▸ Finset.mem_univ c
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            exact hc.resolve_left hadj.ne.symm
          exact hcb ▸ hadj
    rw [htop G₁ hT₁, htop G₂ hT₂]
  | m + 1, V, _, _, hcard, G₁, G₂, hT₁, hT₂, heq => by
    -- First, the sets of leaves of `G₁` and `G₂` are identical because `u ∈ pruferList ↔ deg ≥ 2`!
    have hdeg_pos : ∀ (G : SimpleGraph V), G.IsTree → ∀ u : V, 1 ≤ (G.neighborFinset u).card := fun G hT u => by
      have hex : ∃ w : V, w ≠ u := by
        by_contra hall; push Not at hall
        have h1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
        omega
      rcases hex with ⟨w, hw⟩; obtain ⟨p⟩ := hT.1 u w
      cases p with | nil => exact absurd rfl hw | cons hadj _ => exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset u _).mpr hadj⟩
    have hleaves_eq : (Finset.univ.filter fun u : V => (G₁.neighborFinset u).card = 1) =
        (Finset.univ.filter fun u : V => (G₂.neighborFinset u).card = 1) := by
      ext u
      have h1 : (G₁.neighborFinset u).card = 1 ↔ u ∉ pruferList (m + 1) hcard G₁ hT₁ := by
        rw [mem_pruferList_iff_two_le_deg]; have := hdeg_pos G₁ hT₁ u; omega
      have h2 : (G₂.neighborFinset u).card = 1 ↔ u ∉ pruferList (m + 1) hcard G₂ hT₂ := by
        rw [mem_pruferList_iff_two_le_deg]; have := hdeg_pos G₂ hT₂ u; omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1, h2, heq]
    -- Unfold `pruferList` on both sides: same minimum leaf `v`, same neighbor `p`, same tail!
    let L₁ := Finset.univ.filter fun u : V => (G₁.neighborFinset u).card = 1
    let L₂ := Finset.univ.filter fun u : V => (G₂.neighborFinset u).card = 1
    have hL12 : L₁ = L₂ := hleaves_eq
    have hne₁ : L₁.Nonempty := by
      obtain ⟨w, hw⟩ := exists_leaf_of_isTree hT₁ (by omega)
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    have hne₂ : L₂.Nonempty := hL12 ▸ hne₁
    let v : V := L₁.min' hne₁
    have hv_eq : L₂.min' hne₂ = v := by
      simp only [v]
      have hmin : ∀ (A B : Finset V) (hA : A.Nonempty) (hB : B.Nonempty), A = B → A.min' hA = B.min' hB := by
        intro A B hA hB h; subst h; rfl
      exact hmin L₂ L₁ hne₂ hne₁ hL12.symm
    have hv₁ : (G₁.neighborFinset v).card = 1 := (Finset.mem_filter.mp (L₁.min'_mem hne₁)).2
    have hv₂ : (G₂.neighborFinset v).card = 1 := by
      have := (Finset.mem_filter.mp (L₂.min'_mem hne₂)).2; rwa [hv_eq] at this
    let p₁ : V := (G₁.neighborFinset v).min' (Finset.card_pos.mp (by omega))
    let p₂ : V := (G₂.neighborFinset v).min' (Finset.card_pos.mp (by omega))
    simp only [pruferList] at heq
    have hp_eq : p₁ = p₂ := by
      have hhd := congrArg List.head? heq
      simp only [List.head?_cons, Option.some.injEq] at hhd
      have hmin : ∀ (A B : Finset V) (hA : A.Nonempty) (hB : B.Nonempty), A = B → A.min' hA = B.min' hB := by
        intro A B hA hB h; subst h; rfl
      calc p₁ = (G₁.neighborFinset (L₁.min' hne₁)).min' _ := rfl
        _ = (G₂.neighborFinset (L₂.min' hne₂)).min' _ := hhd
        _ = p₂ := hmin _ _ _ _ (congrArg (fun x => G₂.neighborFinset x) hv_eq)
    have hcard_v : Fintype.card {u : V // u ≠ v} = m + 2 := by
      have h := Fintype.card_subtype_compl (fun u : V => u = v)
      simp only [Fintype.card_unique] at h; change Fintype.card {u : V // ¬ u = v} = m + 2; omega
    have htail_eq : pruferList m hcard_v (G₁.induce {u : V | u ≠ v}) (isTree_induce_erase_leaf hT₁ hv₁) =
        pruferList m hcard_v (G₂.induce {u : V | u ≠ v}) (isTree_induce_erase_leaf hT₂ hv₂) := by
      have htl := congrArg List.tail heq
      simp only [List.tail_cons] at htl
      have hmap_cast : ∀ (v₁ v₂ : V) (hv : v₁ = v₂)
          (hc₁ : Fintype.card {u : V // u ≠ v₁} = m + 2) (hc₂ : Fintype.card {u : V // u ≠ v₂} = m + 2)
          (hT₁' : (G₂.induce {u : V | u ≠ v₁}).IsTree) (hT₂' : (G₂.induce {u : V | u ≠ v₂}).IsTree),
          (pruferList m hc₁ (G₂.induce {u : V | u ≠ v₁}) hT₁').map Subtype.val =
          (pruferList m hc₂ (G₂.induce {u : V | u ≠ v₂}) hT₂').map Subtype.val := by
        intro v₁ v₂ hv; subst hv; intro _ _ _ _; rfl
      have hmap : (pruferList m hcard_v (G₁.induce {u : V | u ≠ v}) (isTree_induce_erase_leaf hT₁ hv₁)).map Subtype.val =
          (pruferList m hcard_v (G₂.induce {u : V | u ≠ v}) (isTree_induce_erase_leaf hT₂ hv₂)).map Subtype.val :=
        htl.trans (hmap_cast (L₂.min' hne₂) v hv_eq _ hcard_v _ (isTree_induce_erase_leaf hT₂ hv₂))
      exact List.map_injective_iff.mpr Subtype.val_injective hmap
    have hG'_eq := pruferList_injective m _ _ _ _ _ htail_eq
    -- Reconstruct `G₁ = G₂` from `G₁|_{V \ {v}} = G₂|_{V \ {v}}` and unique neighbor `p₁ = p₂` of `v`!
    have huniq₁ : ∀ w, G₁.Adj v w ↔ w = p₁ := fun w => by
      have hp_mem : p₁ ∈ G₁.neighborFinset v := Finset.min'_mem _ _
      have hsing : G₁.neighborFinset v = {p₁} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hp_mem, fun x hx => by
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hv₁; rw [hy, Finset.mem_singleton] at hx hp_mem; exact hx.trans hp_mem.symm⟩
      rw [← G₁.mem_neighborFinset v w, hsing, Finset.mem_singleton]
    have huniq₂ : ∀ w, G₂.Adj v w ↔ w = p₂ := fun w => by
      have hp_mem : p₂ ∈ G₂.neighborFinset v := Finset.min'_mem _ _
      have hsing : G₂.neighborFinset v = {p₂} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hp_mem, fun x hx => by
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hv₂; rw [hy, Finset.mem_singleton] at hx hp_mem; exact hx.trans hp_mem.symm⟩
      rw [← G₂.mem_neighborFinset v w, hsing, Finset.mem_singleton]
    ext a b
    by_cases hav : a = v
    · subst hav; rw [huniq₁, huniq₂, hp_eq]
    · by_cases hbv : b = v
      · subst hbv; rw [G₁.adj_comm, G₂.adj_comm, huniq₁, huniq₂, hp_eq]
      · exact iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj hG'_eq) ⟨a, hav⟩) ⟨b, hbv⟩)

/-- **Cayley's Labeled Tree Bound**: the number of trees on `Fin m` is at most `m ^ (m - 2)` for `m ≥ 1`. -/
theorem card_labeled_trees_le (m : ℕ) (hm : 1 ≤ m) :
    ((Finset.univ.filter fun G : SimpleGraph (Fin m) => G.IsTree).card : ℝ) ≤ (m : ℝ) ^ (m - 2) := by
  rcases m with _ | m
  · omega
  · rcases m with _ | m
    · -- `m = 1`: unique simple graph on `Fin 1`
      have hle : (Finset.univ.filter fun G : SimpleGraph (Fin 1) => G.IsTree).card ≤ 1 := by
        have h1 : (Finset.univ : Finset (SimpleGraph (Fin 1))).card ≤ 1 := by
          rw [Finset.card_univ, Fintype.card_le_one_iff]
          intro G₁ G₂; ext a b
          have : a = b := Subsingleton.elim a b
          subst this; simp
        exact le_trans (Finset.card_filter_le _ _) h1
      simpa using (show ((Finset.univ.filter fun G : SimpleGraph (Fin 1) => G.IsTree).card : ℝ) ≤ 1 by exact_mod_cast hle)
    · -- `m + 2` vertices: inject into `Fin m → Fin (m + 2)` via `pruferList`!
      let S := Finset.univ.filter fun G : SimpleGraph (Fin (m + 2)) => G.IsTree
      have hcard : Fintype.card (Fin (m + 2)) = m + 2 := Fintype.card_fin (m + 2)
      let f : {G : SimpleGraph (Fin (m + 2)) // G ∈ S} → (Fin m → Fin (m + 2)) := fun ⟨G, hG⟩ i =>
        have hT : G.IsTree := (Finset.mem_filter.mp hG).2
        (pruferList m hcard G hT)[i.1]'(by rw [pruferList_length]; exact i.2)
      have hf_inj : Function.Injective f := by
        intro ⟨G₁, hG₁⟩ ⟨G₂, hG₂⟩ heq
        have hT₁ : G₁.IsTree := (Finset.mem_filter.mp hG₁).2
        have hT₂ : G₂.IsTree := (Finset.mem_filter.mp hG₂).2
        have hlist : pruferList m hcard G₁ hT₁ = pruferList m hcard G₂ hT₂ := by
          apply List.ext_getElem
          · rw [pruferList_length, pruferList_length]
          · intro i hi1 hi2
            rw [pruferList_length] at hi1
            exact congrFun heq ⟨i, hi1⟩
        exact Subtype.ext (pruferList_injective m hcard G₁ G₂ hT₁ hT₂ hlist)
      have hle_nat : S.card ≤ (m + 2) ^ m := by
        have h1 := Fintype.card_le_of_injective f hf_inj
        simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at h1
        exact h1
      have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 1 + 1 := by push_cast; ring
      have hle_r : (S.card : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ m := by exact_mod_cast hle_nat
      simpa [S, hcast] using hle_r

/-- Elementary Stirling upper bound `(m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp m`. -/
lemma pow_div_factorial_le_exp (m : ℕ) :
    (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
  have hsum := Real.summable_pow_div_factorial (m : ℝ)
  have hle := hsum.le_tsum m (fun k _ => div_nonneg (pow_nonneg (Nat.cast_nonneg m) k) (Nat.cast_nonneg _))
  have hexp : ∑' k : ℕ, (m : ℝ) ^ k / (k.factorial : ℝ) = Real.exp (m : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    refine tsum_congr fun k => by rw [smul_eq_mul, div_eq_inv_mul]
  rwa [hexp] at hle

end PerturbedThermalTriviality
