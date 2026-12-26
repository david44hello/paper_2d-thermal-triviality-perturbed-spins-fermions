-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_HorizontalRows

/-!
# A horizontal cut in a specified column

Only whole terms inside the chosen strip enter the interpolation.
The Gaussian propagators also have support inside that strip. This
gives disjoint horizontal bands even for neighboring columns.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered.Schedule

open Classical Edge AxisCut ActiveRegion StripCuts

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale} (S : Schedule P J ℓ L H n w m)
  (h : Edge n w → Fin m) (K : LocalEvenFermHam (openSquare L) k P.r J)
  (e : Edge n w)

noncomputable def rowLabels :=
  (labels (S.before h K e) false (S.height h e)).filter fun X => X ⊆ column L H n e.1

lemma row_subset : S.rowLabels h K e ⊆ labels (S.before h K e) false (S.height h e) :=
  Finset.filter_subset _ _

lemma row_nonzero (X : Finset Site) (hx : X ∈ S.rowLabels h K e) :
    (S.before h K e).h X ≠ 0 := AxisCut.nonzero _ _ _ X (S.row_subset h K e hx)

lemma row_inside (X : Finset Site) (hx : X ∈ S.rowLabels h K e) : X ⊆ S.above h e :=
  S.new_inside h K e X (S.row_nonzero h K e X hx)
    ⟨(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp (S.row_subset h K e hx)).2.2⟩

lemma row_sub : S.rowLabels h K e ⊆ (openSquare L).powerset :=
  (S.row_subset h K e).trans (AxisCut.sub _ _ _)

lemma row_center (X : Finset Site) (hx : X ∈ S.rowLabels h K e) : center X ∈ X :=
  centered _ _ _ _ (S.row_subset h K e hx)

lemma row_lines (X : Finset Site) (hx : X ∈ S.rowLabels h K e) :
    ∃ l ∈ lines P.r false (S.height h e), onCutLine l (center X) :=
  on_line _ _ _ X (S.row_subset h K e hx)

noncomputable def rowData :=
  wholeTermCut (S.before h K e) (S.rowLabels h K e) (S.row_sub h K e)
    (S.row_nonzero h K e) center (S.row_center h K e) (lines P.r false (S.height h e))
    (S.row_lines h K e)

lemma row_moment (z : ℝ) : (S.rowData h K e).intervalCost z = costs P.r J z := by
  funext ξ
  change lineMomentBound P.r ξ (2 * ((lines P.r false (S.height h e)).card : ℝ) * J)
    (qbpShellCost P.r J z (lineMomentRate P.r ξ)) = _
  rw [card_lines]
  rfl

lemma row_restore (X : Finset Site) (hx : X ∈ (openSquare L).powerset) :
    (S.cutSystem h K (Insert.insert e (done n w (index e)))).h X =
      restoreTerm (S.before h K e) (S.rowLabels h K e) X 0 := by
  have heq : (S.cutSystem h K (Insert.insert e (done n w (index e)))).h X =
      if S.straddles h e X then 0 else (S.before h K e).h X := by
    rw [S.cut_terms, before, S.cut_terms]
    by_cases hc : S.straddles h e X <;> simp [hc]
  rw [heq]
  by_cases hz : (S.before h K e).h X = 0
  · simp [restoreTerm,hz]
  by_cases hs : X ⊆ column L H n e.1 <;>
    simp [restoreTerm, rowLabels, labels, hx, hz, straddles, hs]

lemma row_H :
    (S.cutSystem h K (Insert.insert e (done n w (index e)))).H =
      ∑ X ∈ (openSquare L).powerset \ S.rowLabels h K e, (S.before h K e).h X := by
  have hh : (S.cutSystem h K (Insert.insert e (done n w (index e)))).H =
      (S.rowData h K e).H 0 := Finset.sum_congr rfl (S.row_restore h K e)
  have he := wholeTermCut_path (S.before h K e) (S.rowLabels h K e) (S.row_sub h K e)
    (S.row_nonzero h K e) center (S.row_center h K e) (lines P.r false (S.height h e))
    (S.row_lines h K e) 0
  rw [qbpPath, Complex.ofReal_zero, zero_smul, add_zero] at he
  exact hh.trans he

noncomputable def rowAt (z : ℝ) (j : ℕ) :=
  timeOrderedExp ((S.rowData h K e).truncated z j) 0 1

lemma row_inst (z : ℝ) (j : ℕ) :
    IsParityEven (S.rowAt h K e z j) ∧ IsUnit (S.rowAt h K e z j).det :=
  ⟨(S.rowData h K e).truncated_evolution_even _ _ _ _,
    timeOrderedExp_isUnit_det ((S.rowData h K e).continuous_truncated z j) 0 1⟩

lemma row_unitary (j : ℕ) : IsUnitaryMat (S.rowAt h K e 0 j) :=
  (S.rowData h K e).truncated_unitary (fun X _ => (S.before h K e).h_herm X) j 0 1

lemma row_support (z : ℝ) (j : ℕ) :
    IsFermSupportedOn (column L H n e.1 ∩
      StripCuts.band (openSquare L) false (S.height h e) P.r j) (S.rowAt h K e z j) := by
  have ha : IsFermSupportedOn (S.above h e) (S.rowAt h K e z j) :=
    truncated_local (S.before h K e) (S.rowLabels h K e) (S.rowData h K e) (fun _ => rfl)
      (S.above_isolated h K e) (fun X hx => isFermSupportedOn_mono
        (S.row_inside h K e X hx) ((S.before h K e).h_supp X)) z j 0 1
  have hc := isFermSupportedOn_mono (S.above_sub h e) ha
  have hb : IsFermSupportedOn (StripCuts.band (openSquare L) false (S.height h e) P.r j)
      (S.rowAt h K e z j) := by
    refine (S.rowData h K e).truncated_evolution_supported z j 0 1 ?_
    intro X hx
    have hr := S.row_subset h K e hx
    have h₁ : (S.height h e - (center X).2).natAbs ≤ P.r :=
      in_band _ _ _ hr (S.row_center h K e X hx)
    intro y hy
    obtain ⟨hy,hd⟩ := Finset.mem_filter.mp hy
    change l1Dist (center X) y ≤ P.r + j * (P.r+1) at hd
    refine Finset.mem_filter.mpr ⟨hy,?_⟩
    unfold l1Dist at hd
    simp only [coord,Bool.false_eq_true,↓reduceIte,VerticalSeam.radius]
    omega
  have he := (S.row_inst h K e z j).1
  have hl := EvenExpectation.localized hb he (column L H n e.1)
  rwa [EvenExpectation.fixed hc he] at hl

noncomputable def rowFactor (z : ℝ) := S.rowAt h K e z ⌈P.cutoff*ℓ⌉₊

lemma supported (z : ℝ) : IsFermSupportedOn (S.belt h e) (S.rowFactor h K e z) ∧
    IsParityEven (S.rowFactor h K e z) ∧ IsUnit (S.rowFactor h K e z).det :=
  ⟨S.row_support h K e z _, S.row_inst h K e z _⟩

theorem row_step {U T : ClOp (openSquare L) k} (hu : IsUnitaryMat U) {b : BallCost}
    (ht : Frame (S.above h e) T T⁻¹ b.C b.rate) :
    let A := S.rowData h K e
    let N := ⌈P.cutoff*ℓ⌉₊
    let X := U * thermal (S.before h K e).H * Tᴴ
    let Y := U * S.rowFactor h K e 0 *
      thermal (S.cutSystem h K (Insert.insert e (done n w (index e)))).H *
      (S.rowFactor h K e (1/2))ᴴ * Tᴴ
    CutAmplitude.hs (Y-X) ≤
      (Real.exp (A.truncCost 0 1 0 1 N + A.truncCost (1/2) b.C b.rate 1 N) - 1) *
        CutAmplitude.hs X := by
  rw [S.row_H]
  obtain ⟨hv,_,_,_,_,hΩ⟩ := wholeTermCut_thermal (S.before h K e) (S.rowLabels h K e)
    (S.row_sub h K e) (S.row_nonzero h K e) center (S.row_center h K e)
    (lines P.r false (S.height h e)) (S.row_lines h K e)
  exact ActiveRegion.amplitude (S.before h K e) (S.rowLabels h K e) (S.rowData h K e)
    (fun _ => rfl) (S.above_isolated h K e) (fun X hx => isFermSupportedOn_mono
      (S.row_inside h K e X hx) ((S.before h K e).h_supp X)) b.hc b.hr zero_le_one _ hu ht hv hΩ

end Staggered.Schedule

end PerturbedThermalTriviality
