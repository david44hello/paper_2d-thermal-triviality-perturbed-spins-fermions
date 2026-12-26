-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_HorizontalLine

/-!
# The incoming frame for each horizontal cut

Order the preceding factors so that the sole possible incident
horizontal factor comes first. On the component of the current cut the
other factors drop out. The two vertical factors then act on a strip
operator, so the same bound works for every position and every word.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace BallCost

lemma lift {Λ : Finset Site} {k : ℕ} (b : BallCost)
    (w : ℝ → ℝ) (hw : ∀ ξ, 0 ≤ w ξ) {U : ClOp Λ k} (h : b.Controls U) :
    (b.step w hw).Controls U := by
  intro c n X hs he
  have hc : b.C ≤ (b.step w hw).C :=
    le_mul_of_one_le_right b.hc (Real.one_le_exp_iff.mpr
      (add_nonneg (mul_nonneg zero_le_two (hw _)) (mul_nonneg zero_le_two (hw _))))
  have hr : b.rate ≤ (b.step w hw).rate :=
    le_add_of_nonneg_left (mul_nonneg zero_le_two (hw _))
  refine (h c n X hs he).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hc (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)))
      (Real.exp_pos _).le (b.step w hw).hc) (norm_nonneg _))

end BallCost

namespace LegProduct

variable {Λ : Finset Site} {k : ℕ} {α : Type*} [DecidableEq α]
    (R : α → Finset Site) (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    {f : α → ClOp Λ k} (hl : Local R f)

include hl hd in
lemma prepend {I : Finset α} {i : α} (hi : i ∉ I) :
    prod f (insert i I).toList = f i * prod f I.toList := by
  refine finset_foldr_insert_b1 f hi ?_
  intro i _ j _
  by_cases h : i = j
  · subst j; rfl
  exact lemma_C_2_part1_disjoint_even_comm _ _ _ _ (hd i j h)
    (hl i).1 (hl i).2 (hl j).1 (hl j).2

include hl hd in
lemma append {I : Finset α} {i : α} (hi : i ∉ I) :
    prod f (insert i I).toList = prod f I.toList * f i := by
  rw [prepend R hd hl hi]
  refine foldr_mul_comm_left_b1 f _ _ ?_
  intro j hj
  exact lemma_C_2_part1_disjoint_even_comm _ _ _ _
    (hd i j (by rintro rfl; exact hi (Finset.mem_toList.mp hj)))
    (hl i).1 (hl i).2 (hl j).1 (hl j).2

include hl in
omit [DecidableEq α] in
lemma away {I : Finset α} {A : Finset Site} {X : ClOp Λ k}
    (h : ∀ i ∈ I, Disjoint (R i) A) (hs : IsFermSupportedOn A X) (he : IsParityEven X) :
    prod f I.toList * X = X * prod f I.toList := by
  symm
  refine foldr_mul_comm_left_b1 f _ _ ?_
  intro i hi
  exact lemma_C_2_part1_disjoint_even_comm _ _ _ _
    (h i (Finset.mem_toList.mp hi)).symm hs he (hl i).1 (hl i).2

end LegProduct

namespace Staggered

open ActiveRegion LegProduct Edge

namespace Scale

noncomputable def horizontalCost (P : Scale) :=
  (VerticalSeam.pairCost P.moment P.nonneg).step P.moment P.nonneg

noncomputable def horizontalStart (P : Scale) (J : ℝ) :=
  StripCuts.paired P.r J P.horizontalCost.C P.horizontalCost.rate * J

end Scale

namespace Schedule

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale} (S : Schedule P J ℓ L H n w m)
  (h : Edge n w → Fin m) (K : LocalEvenFermHam (openSquare L) k P.r J)

noncomputable def rows (z : ℝ) (I : Finset (Edge n w)) :=
  prod (fun e => S.rowFactor h K e z) I.toList

lemma local_rows (z : ℝ) : Local (S.belt h) (fun e => S.rowFactor h K e z) :=
  fun e => ⟨(S.supported h K e z).1,(S.supported h K e z).2.1⟩

lemma add_row (z : ℝ) {I : Finset (Edge n w)} {e : Edge n w} (he : e ∉ I) :
    S.rows h K z (Insert.insert e I) = S.rows h K z I * S.rowFactor h K e z :=
  LegProduct.append _ (S.belts h) (S.local_rows h K z) he

lemma row_product_unit (z : ℝ) (I : Finset (Edge n w)) : IsUnit (S.rows h K z I).det :=
  invertible (fun e => (S.supported h K e z).2.2) _

lemma rows_unitary (I : Finset (Edge n w)) : IsUnitaryMat (S.rows h K 0 I) := by
  unfold rows prod
  induction I.toList with
  | nil => exact isUnitaryMat_one
  | cons i l ih => exact isUnitaryMat_mul (S.row_unitary h K i _) ih

theorem last_row (e : Edge n w) :
    ∃ Q : ClOp (openSquare L) k,
      Agrees (S.above h e) (S.rows h K (1/2) (done n w (index e))) Q ∧
      IsFermSupportedOn (column L H n e.1) Q ∧ IsParityEven Q ∧
      (Q = 1 ∨ ∃ d, Q = S.rowFactor h K d (1/2)) := by
  classical
  let I := done n w (index e)
  by_cases hmeet : ∃ d ∈ I, ¬ Disjoint (S.belt h d) (S.above h e)
  · obtain ⟨d,hd,ht⟩ := hmeet
    obtain ⟨hcol,_⟩ := S.reaches h hd ht
    obtain ⟨hs,he,hu⟩ := S.supported h K d (1/2)
    refine ⟨_,?_,isFermSupportedOn_mono (hcol ▸ S.belt_sub h d) hs,he,Or.inr ⟨d,rfl⟩⟩
    have hsplit : S.rows h K (1/2) I =
        S.rowFactor h K d (1/2) * S.rows h K (1/2) (I.erase d) := by
      conv_lhs => rw [← Finset.insert_erase hd]
      exact prepend _ (S.belts h) (S.local_rows h K _) (Finset.notMem_erase _ _)
    rw [hsplit]
    refine Agrees.drop hu (S.row_product_unit h K _ _) (fun X hx ex =>
      away _ (S.local_rows h K _) ?_ hx ex)
    intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    exact Classical.byContradiction fun hn => hne (S.one_belt h hj hd hn ht)
  · have hfar (i : Edge n w) (hi : i ∈ I) : Disjoint (S.belt h i) (S.above h e) :=
      Classical.byContradiction fun hn => hmeet ⟨i,hi,hn⟩
    refine ⟨1,?_,isFermSupportedOn_one _,isParityEven_one,Or.inl rfl⟩
    have ha := Agrees.drop (A := (1 : ClOp (openSquare L) k)) (R := S.above h e) (by simp)
      (S.row_product_unit h K (1/2) I) (fun X hx ex =>
        away _ (S.local_rows h K _) hfar hx ex)
    rwa [Matrix.one_mul] at ha

variable (s f : Finset (Label n w m))

noncomputable def right (I : Finset (Edge n w)) :=
  S.totalFrame K s f * S.rows h K (1/2) I

theorem horizontal_frame (e : Edge n w) :
    let T := S.right h K s f (done n w (index e))
    Frame (S.above h e) T T⁻¹ P.horizontalCost.C P.horizontalCost.rate := by
  obtain ⟨Q,hq,hs,he,hcase⟩ := S.last_row h K e
  refine ((S.restrict K s f e.1).comp hq (S.above_sub h e) hs he).frame
    (b := P.horizontalCost) ?_
  have hbound := S.incident_bound K s f e.1
  rcases hcase with rfl|⟨d,rfl⟩
  · rw [Matrix.mul_one]
    exact BallCost.lift _ P.moment P.nonneg hbound
  · exact BallCost.truncated _ (S.rowData h K d) (1/2) _ P.nonneg
      ((S.row_moment h K d _).trans S.cost.symm) hbound

end Schedule
end Staggered

end PerturbedThermalTriviality
