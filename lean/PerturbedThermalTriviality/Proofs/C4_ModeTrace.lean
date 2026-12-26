-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_ModeLift

/-!
# The trace dual to adjoining modes

Physical observables test the partial trace. Across a bipartition
every Majorana word splits into two embedded operators. Moving a
generator through the first factor conjugates that factor by parity.
This keeps degrees of freedom which are odd on either part.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace ModeLift

variable {Λ B D : Finset Site} {k a : ℕ}

lemma dual_adj (X : ClOp Λ k) (Y : ClOp Λ (k+a)) :
    ((lift a X)ᴴ * Y).trace = (Xᴴ * fermPartialTraceAnc Y).trace := by
  conv_lhs => rw [clOp_monomial_expansion X]
  unfold fermPartialTraceAnc
  simp only [map_smul,map_sum,lift_basis,Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum]
  have hs : star (((2 : ℂ) ^ (k * Λ.card))⁻¹) = ((2 : ℂ) ^ (k * Λ.card))⁻¹ := by simp
  rw [hs]
  congr 1
  apply Finset.sum_congr rfl
  intro I _
  rw [smul_eq_mul,smul_eq_mul,← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,mul_comm]

lemma dual (X : ClOp Λ k) (Y : ClOp Λ (k+a)) :
    (lift a X * Y).trace = (X * fermPartialTraceAnc Y).trace := by
  simpa only [lift_adj,Matrix.conjTranspose_conjTranspose] using dual_adj Xᴴ Y

lemma trace_ext {X Y : ClOp Λ k} (h : ∀ A, (A * X).trace = (A * Y).trace) : X = Y := by
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  change ((X-Y)ᴴ * (X-Y)).trace = 0
  rw [Matrix.mul_sub,Matrix.trace_sub,h,sub_self]

lemma trace_left (X : ClOp Λ k) (Y : ClOp Λ (k+a)) :
    fermPartialTraceAnc (lift a X * Y) = X * fermPartialTraceAnc Y := by
  apply trace_ext
  intro A
  rw [← dual,← Matrix.mul_assoc,← lift_mul,dual,Matrix.mul_assoc]

lemma trace_right (X : ClOp Λ k) (Y : ClOp Λ (k+a)) :
    fermPartialTraceAnc (Y * lift a X) = fermPartialTraceAnc Y * X := by
  apply trace_ext
  intro A
  rw [← dual,← Matrix.mul_assoc,Matrix.trace_mul_comm _ (lift a X),← Matrix.mul_assoc,
    ← lift_mul,dual,Matrix.mul_assoc,Matrix.trace_mul_comm X,Matrix.mul_assoc]

lemma trace_conjugate (X : ClOp Λ k) (Y : ClOp Λ (k+a)) :
    fermPartialTraceAnc (lift a X * Y * (lift a X)ᴴ) =
      X * fermPartialTraceAnc Y * Xᴴ := by
  rw [← lift_adj,trace_right,trace_left]

variable (hB : B ⊆ Λ) (hD : D ⊆ Λ) (hd : Disjoint B D) (ht : B ∪ D = Λ)

include ht in
lemma split_word (l : List (MajoranaIdx Λ k)) :
    ∃ (X : ClOp B k) (Y : ClOp D k),
      l.foldr (fun i Z => majorana i * Z) 1 = embedFerm hB X * embedFerm hD Y := by
  induction l with
  | nil => exact ⟨1,1,by simp [embedFerm_one]⟩
  | cons i l ih =>
    obtain ⟨X,Y,he⟩ := ih
    rw [List.foldr_cons,he,← Matrix.mul_assoc]
    by_cases hi : i.1.1.val ∈ B
    · let j : MajoranaIdx B k := ((⟨_,hi⟩,i.1.2),i.2)
      exact ⟨majorana j * X,Y,by rw [embedFerm_mul,embedFerm_majorana];rfl⟩
    · have hi' : i.1.1.val ∈ D := (Finset.mem_union.mp (ht.symm ▸ i.1.1.property)).resolve_left hi
      let j : MajoranaIdx D k := ((⟨_,hi'⟩,i.1.2),i.2)
      have hn (u : MajoranaIdx B k) : i ≠ liftMode hB u := by
        intro he;subst i;exact hi u.1.1.property
      have ha (u : MajoranaIdx B k) :
          majorana i * majorana (liftMode hB u) = -(majorana (liftMode hB u) * majorana i) :=
        eq_neg_of_add_eq_zero_left (by simpa [hn u] using majorana_anticomm i (liftMode hB u))
      refine ⟨parityOp * X * parityOp,majorana j * Y,?_⟩
      rw [BlockColumns.move hB _ ha X,Matrix.mul_assoc,embedFerm_mul hD,embedFerm_majorana]
      rfl

include ht in
lemma joint_ext {X Y : ClOp Λ k}
    (h : ∀ (A : ClOp B k) (G : ClOp D k),
      (embedFerm hB A * embedFerm hD G * X).trace =
        (embedFerm hB A * embedFerm hD G * Y).trace) : X = Y := by
  apply trace_ext
  intro Z
  rw [clOp_monomial_expansion Z]
  simp only [Matrix.smul_mul,Matrix.trace_smul,Matrix.sum_mul,Matrix.trace_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro I _
  obtain ⟨A,G,he⟩ := split_word hB hD ht (majoranaOrderedList I)
  change majoranaMonomial I = _ at he
  rw [he,h]

include hd ht in
lemma trace_blocks (A : ClOp B k) (G : ClOp D k) :
    (embedFerm hB A * embedFerm hD G).trace = A.trace * G.trace := by
  have hh : (2:ℂ)^(k*B.card) * 2^(k*D.card) = 2^(k*Λ.card) := by
    rw [← pow_add,← Nat.mul_add,← Finset.card_union_of_disjoint hd,ht]
  have hm := trace_mul_of_disjoint_supp hd (embedFerm_isFermSupportedOn hB A)
    (embedFerm_isFermSupportedOn hD G)
  have hv : (2:ℂ)^(k*Λ.card) ≠ 0 := by positivity
  apply mul_left_cancel₀ hv
  apply mul_left_cancel₀ hv
  rw [hm]
  calc
    _ = (2:ℂ)^(k*B.card) * (embedFerm hB A).trace *
        (2^(k*D.card) * (embedFerm hD G).trace) := by rw [← hh]; ring
    _ = _ := by rw [embedFerm_trace,embedFerm_trace]; ring

include hd ht in
lemma block_test (X A : ClOp B k) (Y G : ClOp D k) (hx : IsParityEven X) :
    (embedFerm hB A * embedFerm hD G * (embedFerm hB X * embedFerm hD Y)).trace =
      (A*X).trace * (G*Y).trace := by
  have hc := BlockColumns.even_commutes hD hd (embedFerm_isFermSupportedOn hB X)
    (embedFerm_isParityEven hB hx) G
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (embedFerm hD G),← hc,Matrix.mul_assoc (embedFerm hB X),
    ← Matrix.mul_assoc,← embedFerm_mul,← embedFerm_mul,trace_blocks hB hD hd ht]

include hd ht in
theorem trace_pair {X : ClOp B (k+a)} {Y : ClOp D (k+a)} (hx : IsParityEven X)
    (hx' : IsParityEven (fermPartialTraceAnc (k₀ := k) X)) :
    fermPartialTraceAnc (embedFerm hB X * embedFerm hD Y) =
      embedFerm hB (fermPartialTraceAnc X) * embedFerm hD (fermPartialTraceAnc Y) := by
  apply joint_ext hB hD ht
  intro A G
  rw [← dual,lift_mul,lift_embed,lift_embed,block_test hB hD hd ht X _ Y _ hx,dual,dual,
    block_test hB hD hd ht _ _ _ _ hx']

end ModeLift

end PerturbedThermalTriviality
