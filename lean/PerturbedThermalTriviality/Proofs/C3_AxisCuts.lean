-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_LinearClearance

/-!
# Physical cuts of a finite-range fermionic Hamiltonian

Restore exactly the nonzero whole terms straddling an axis boundary.
Their centers lie on at most 2r+1 specified lines. Using the entire
fixed band makes the interval moments independent of the location,
seam length, and prior cuts.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace AxisCut

open Classical

variable {Λ : Finset Site} {k r : ℕ} {J : ℝ} (K : LocalEvenFermHam Λ k r J)
    (v : Bool) (a : ℤ)

def coord (v : Bool) (x : Site) := if v then x.1 else x.2

def crosses (v : Bool) (a : ℤ) (X : Finset Site) : Prop :=
  (∃ x ∈ X, coord v x ≤ a) ∧ ∃ y ∈ X, a < coord v y

noncomputable def labels := Λ.powerset.filter fun X => K.h X ≠ 0 ∧ crosses v a X

noncomputable def center (X : Finset Site) : Site :=
  if h : X.Nonempty then h.choose else (0,0)

def lines (r : ℕ) (v : Bool) (a : ℤ) : Finset (Bool × ℤ) :=
  (Finset.Icc (a-r) (a+r)).image (fun z => (v,z))

lemma card_lines (r : ℕ) : (lines r v a).card = 2*r+1 := by
  rw [lines, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Int.card_Icc]
  omega

lemma sub : labels K v a ⊆ Λ.powerset := Finset.filter_subset _ _
lemma nonzero (X : Finset Site) (h : X ∈ labels K v a) : K.h X ≠ 0 :=
  (Finset.mem_filter.mp h).2.1

lemma centered (X : Finset Site) (h : X ∈ labels K v a) : center X ∈ X := by
  obtain ⟨x, hx, _⟩ := (Finset.mem_filter.mp h).2.2.1
  have hn : X.Nonempty := ⟨x,hx⟩
  simpa only [center, hn, ↓reduceDIte] using hn.choose_spec

lemma in_band {X : Finset Site} (h : X ∈ labels K v a) {x : Site} (hx : x ∈ X) :
    (a - coord v x).natAbs ≤ r := by
  obtain ⟨⟨y,hy,hle⟩, z, hz, hgt⟩ := (Finset.mem_filter.mp h).2.2
  have h1 := (l1Dist_le_l1Diam hx hy).trans (K.h_diam X (nonzero K v a X h))
  have h2 := (l1Dist_le_l1Diam hx hz).trans (K.h_diam X (nonzero K v a X h))
  unfold l1Dist at h1 h2
  cases v <;> simp [coord] at hle hgt ⊢ <;> omega

lemma on_line (X : Finset Site) (h : X ∈ labels K v a) :
    ∃ l ∈ lines r v a, onCutLine l (center X) := by
  have hh := in_band K v a h (centered K v a X h)
  refine ⟨(v, coord v (center X)), Finset.mem_image.mpr ⟨_, Finset.mem_Icc.mpr ?_, rfl⟩, rfl⟩
  omega

noncomputable def data : GaussianLineData Λ k r J (Finset Site) :=
  wholeTermCut K (labels K v a) (sub K v a) (nonzero K v a) center (centered K v a)
    (lines r v a) (on_line K v a)

noncomputable def cut : LocalEvenFermHam Λ k r J :=
  restoredHam K (labels K v a) 0 ⟨le_rfl,zero_le_one⟩

lemma cut_apply (X : Finset Site) :
    (cut K v a).h X = if crosses v a X then 0 else K.h X := by
  change restoreTerm K (labels K v a) X 0 = _
  by_cases hz : K.h X = 0
  · simp [restoreTerm, hz]
  have hsub := Finset.mem_powerset.mpr (K.h_sub X hz)
  simp [restoreTerm, labels, hz, hsub]

lemma cut_H : (cut K v a).H = ∑ X ∈ Λ.powerset \ labels K v a, K.h X := by
  have h := wholeTermCut_path K (labels K v a) (sub K v a) (nonzero K v a) center
    (centered K v a) (lines r v a) (on_line K v a) 0
  rw [qbpPath, Complex.ofReal_zero, zero_smul, add_zero] at h
  exact h

lemma commute (v' : Bool) (a' : ℤ) (X : Finset Site) :
    (cut (cut K v a) v' a').h X = (cut (cut K v' a') v a).h X := by
  simp only [cut_apply]
  split_ifs <;> rfl

noncomputable def costs (r : ℕ) (J z ξ : ℝ) :=
  lineMomentBound r ξ (2 * ((2*r+1 : ℕ) : ℝ) * J) (qbpShellCost r J z (lineMomentRate r ξ))

lemma uniform_cost (z : ℝ) : (data K v a).intervalCost z = costs r J z := by
  funext ξ
  change lineMomentBound r ξ (2 * ((lines r v a).card : ℝ) * J)
    (qbpShellCost r J z (lineMomentRate r ξ)) = _
  rw [card_lines]
  rfl

lemma vertical_width (X : Finset Site) (h : X ∈ (data K true a).seeds) :
    (a - ((data K true a).center X).1).natAbs ≤ r :=
  in_band K true a h (centered K true a X h)

theorem step {C ξ lam : ℝ} (hC : 0 ≤ C) (hξ : 0 ≤ ξ) (hlam : 0 ≤ lam)
    (N : ℕ) {V B B' : ClOp Λ k} (hv : IsUnitaryMat V)
    (hB : B * B' = 1) (hB' : B' * B = 1)
    (hframe : ∀ c n X, IsFermSupportedOn (l1Ball Λ n c) X → IsParityEven X →
      ‖Bᴴ * X * B'ᴴ‖ ≤ C * Real.exp (ξ * n) * ‖X‖) :
    let A := data K v a
    let U := timeOrderedExp (A.truncated 0 N) 0 1
    let P := timeOrderedExp (A.truncated (1 / 2) N) 0 1
    let Ω := fun X : ClOp Λ k => matExp ((-(1 / 2 : ℝ) : ℂ) • X)
    let cost := A.truncCost 0 1 0 lam N + A.truncCost (1 / 2) C ξ lam N
    IsUnitaryMat U ∧ IsParityEven U ∧ IsParityEven P ∧ IsUnit P.det ∧
      CutAmplitude.hs (V * U * Ω (cut K v a).H * Pᴴ * B - V * Ω K.H * B) ≤
        (Real.exp cost - 1) * CutAmplitude.hs (V * Ω K.H * B) := by
  rw [cut_H]
  exact parallel_whole_term_cut K (labels K v a) (sub K v a) (nonzero K v a) center
    (centered K v a) (lines r v a) (on_line K v a) hC hξ hlam N hv hB hB' hframe

end AxisCut

end PerturbedThermalTriviality
