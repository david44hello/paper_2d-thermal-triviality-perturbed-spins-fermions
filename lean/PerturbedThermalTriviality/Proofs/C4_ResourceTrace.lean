-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_CoreGate

/-!
# Removing auxiliary modes of a partition

Trace one whole region at a time. The remaining product is supported
in the complement, even if the Jordan–Wigner order interleaves its
sites with the region being removed.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace ModeLift

open LegProduct

variable {Λ : Finset Site} {k a : ℕ} {α : Type*} [DecidableEq α]

lemma trace_one (Λ : Finset Site) (k a : ℕ) :
    fermPartialTraceAnc (anc := a) (1 : ClOp Λ (k+a)) =
      ((2:ℂ)^(a*Λ.card)) • (1 : ClOp Λ k) := by
  apply trace_ext
  intro A
  rw [← dual,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,smul_eq_mul]
  rw [clOp_monomial_expansion A]
  simp only [map_smul,map_sum,lift_basis,Matrix.trace_smul,Matrix.trace_sum,smul_eq_mul]
  rw [mul_left_comm ((2:ℂ)^(a*Λ.card))]
  apply congrArg (fun t : ℂ => ((2:ℂ)^(k*Λ.card))⁻¹ * t)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have htr {d : ℕ} (I : Finset (MajoranaIdx Λ d)) :
      (majoranaMonomial I).trace = if I = ∅ then (2:ℂ)^(d*Λ.card) else 0 := by
    have hh := majoranaMonomial_trace_ortho ∅ I
    rw [show majoranaMonomial (∅ : Finset (MajoranaIdx Λ d)) = 1 by
      simp [majoranaMonomial,majoranaOrderedList],Matrix.conjTranspose_one,Matrix.one_mul] at hh
    simpa only [eq_comm] using hh
  rw [htr,htr]
  by_cases hi : i = ∅
  · simp [hi,liftAncModes,Nat.add_mul,pow_add];ring
  · simp [hi,liftAncModes]

def PairedOn (S : Finset Site) (X : ClOp Λ (k+k)) (Y : ClOp Λ k) :=
  ∃ (h : S ⊆ Λ) (Q : ClOp S (k+k)), IsParityEven Q ∧
    IsParityEven (fermPartialTraceAnc (anc := k) Q) ∧
    X = embedFerm h Q ∧ Y = embedFerm h (fermPartialTraceAnc Q)

theorem trace_partition (S : α → Finset Site) (l : List α) (hn : l.Nodup)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (hc : l.toFinset.biUnion S = Λ)
    (X : α → ClOp Λ (k+k)) (Y : α → ClOp Λ k) (hh : ∀ i ∈ l, PairedOn (S i) (X i) (Y i)) :
    fermPartialTraceAnc (anc := k) (prod X l) = prod Y l := by
  classical
  induction l generalizing Λ with
  | nil =>
    have h0 : Λ = ∅ := by simpa using hc.symm
    change fermPartialTraceAnc (anc := k) (1 : ClOp Λ (k+k)) = 1
    rw [trace_one,show Λ.card = 0 by simp [h0]]
    simp
  | cons i l ih =>
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp hn
    let D := l.toFinset.biUnion S
    have hD (j) (hj : j ∈ l) : S j ⊆ D :=
      Finset.subset_biUnion_of_mem S (List.mem_toFinset.mpr hj)
    rw [List.toFinset_cons,Finset.biUnion_insert] at hc
    have hs : D ⊆ Λ := hc ▸ Finset.subset_union_right
    have hdis : Disjoint (S i) D := first_disjoint S hd hne
    have hj (j) (hj : j ∈ l) := hh j (List.mem_cons_of_mem _ hj)
    let x := fun j => restrictFermOp hs (X j)
    let y := fun j => restrictFermOp hs (Y j)
    have ht (j) (hl : j ∈ l) : PairedOn (S j) (x j) (y j) ∧
        X j = embedFerm hs (x j) ∧ Y j = embedFerm hs (y j) := by
      obtain ⟨h,Q,hq,hy,he,he'⟩ := hj j hl
      have h₁ : x j = embedFerm (hD j hl) Q := by
        unfold x
        rw [he,← embed_comp (hD j hl) hs,restrictFermOp_embedFerm_ba]
      have h₂ : y j = embedFerm (hD j hl) (fermPartialTraceAnc Q) := by
        unfold y
        rw [he',← embed_comp (hD j hl) hs,restrictFermOp_embedFerm_ba]
      exact ⟨⟨_,Q,hq,hy,h₁,h₂⟩,by rw [h₁,embed_comp,he],by rw [h₂,embed_comp,he']⟩
    have hl := ih hn rfl x y (fun j h => (ht j h).1)
    have hx : prod X l = embedFerm hs (prod x l) := by
      rw [embed_prod];exact foldr_mul_congr_b1 _ _ _ fun j h => (ht j h).2.1
    have hy : prod Y l = embedFerm hs (prod y l) := by
      rw [embed_prod];exact foldr_mul_congr_b1 _ _ _ fun j h => (ht j h).2.2
    obtain ⟨h,Q,hq,hy',he,he'⟩ := hh i List.mem_cons_self
    change fermPartialTraceAnc (anc := k) (X i * prod X l) = Y i * prod Y l
    rw [hx,hy,he,he',trace_pair h hs hdis hc hq hy',hl]

end ModeLift

end PerturbedThermalTriviality
