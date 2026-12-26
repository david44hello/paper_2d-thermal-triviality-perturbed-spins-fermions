-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_Percolation

/-!
# Assembling retained word probabilities

The leaves are unnormalized positive matrices. Select them before dividing
by the surviving trace. A zero leaf contributes an empty sum and requires
no choice of an ancillary space or a word.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality
namespace DefectTree

variable {ι : Type} [Fintype ι] {β : Type*}

def Mixture (f : β → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) : Prop :=
  ∃ (n : ℕ) (v : Fin n → β) (w : Fin n → ℝ),
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = X.trace.re ∧
      X = ∑ j, (w j : ℂ) • f (v j)

lemma Mixture.zero (f : β → Matrix ι ι ℂ) : Mixture f 0 := by
  refine ⟨0, Fin.elim0, fun _ => 0, ?_, ?_, ?_⟩ <;> simp

lemma Mixture.single {f : β → Matrix ι ι ℂ} {X : Matrix ι ι ℂ}
    (h : 0 ≤ X.trace.re) (u : β) (he : X = (X.trace.re : ℂ) • f u) : Mixture f X := by
  exact ⟨1, fun _ => u, fun _ => X.trace.re, fun _ => h, by simp, by simpa using he⟩

lemma Mixture.add {f : β → Matrix ι ι ℂ} {X Y : Matrix ι ι ℂ}
    (hx : Mixture f X) (hy : Mixture f Y) : Mixture f (X + Y) := by
  obtain ⟨m, v, p, hp, hpm, he⟩ := hx
  obtain ⟨n, w, q, hq, hqn, he'⟩ := hy
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  let g := Sum.elim v w
  let a := Sum.elim p q
  refine ⟨m + n, g ∘ e.symm, a ∘ e.symm, ?_, ?_, ?_⟩
  · intro j
    change 0 ≤ a (e.symm j)
    cases e.symm j with
    | inl i => exact hp i
    | inr i => exact hq i
  · rw [← e.sum_comp, Fintype.sum_sum_type, Matrix.trace_add, Complex.add_re]
    simpa only [Function.comp_apply, e.symm_apply_apply, a, Sum.elim_inl, Sum.elim_inr] using
      congrArg₂ (· + ·) hpm hqn
  · rw [← e.sum_comp, Fintype.sum_sum_type]
    simp only [Function.comp_apply, e.symm_apply_apply, a, g, Sum.elim_inl, Sum.elim_inr]
    exact congrArg₂ (· + ·) he he'

/-- Every nonzero selected leaf has a normalized representation in f. -/
def Covered (f : β → Matrix ι ι ℂ) :
    DefectTree (Matrix ι ι ℂ) → (Finset Site → Prop) → Prop
  | .leaf X _, E => E ∅ → 0 < X.trace.re → ∃ v, X = (X.trace.re : ℂ) • f v
  | .mix a b, E => Covered f a E ∧ Covered f b E
  | .trial x a b, E => Covered f a E ∧ Covered f b (fun S => E (insert x S))

variable {p : ℝ} {t : DefectTree (Matrix ι ι ℂ)} {X : Matrix ι ι ℂ}

lemma Resolves.output_mixture [DecidableEq ι] (h : Resolves p t X) {f : β → Matrix ι ι ℂ}
    {E : Finset Site → Prop} (hc : Covered f t E) : Mixture f (t.output E) := by
  classical
  induction h generalizing E with
  | @leaf Y hy =>
    by_cases he : E ∅
    · have hy' := posSemidef_trace_re_nonneg hy
      have hmix : Mixture f Y := by
        rcases eq_or_lt_of_le hy' with hzero | hpos
        · rw [posSemidef_eq_zero_of_trace_re_eq_zero hy hzero.symm]; exact Mixture.zero f
        obtain ⟨u, hu⟩ := hc he hpos
        exact Mixture.single hy' u hu
      simpa [output, he] using hmix
    · simpa [output, he] using Mixture.zero f
  | mix ha hb ia ib => exact (ia hc.1).add (ib hc.2)
  | test x _ ha hb ia ib => exact (ia hc.1).add (ib hc.2)

lemma Mixture.normalize {f : β → Matrix ι ι ℂ} (hx : X.PosSemidef)
    (ht : 0 < X.trace.re) (h : Mixture f X) :
    ∃ (n : ℕ) (v : Fin n → β) (w : Fin n → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      X.trace⁻¹ • X = ∑ j, (w j : ℂ) • f (v j) := by
  classical
  obtain ⟨n, v, a, ha, hsum, he⟩ := h
  refine ⟨n, v, fun j => X.trace.re⁻¹ * a j,
    fun j => mul_nonneg (inv_nonneg.mpr ht.le) (ha j), ?_, ?_⟩
  · rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ ht.ne']
  · calc
      _ = ((X.trace.re⁻¹ : ℝ) : ℂ) • (∑ j, (a j : ℂ) • f (v j)) := by
        rw [← he, Complex.ofReal_inv, ← posSemidef_trace_eq_ofReal hx]
      _ = _ := by simp only [Finset.smul_sum, smul_smul, Complex.ofReal_mul]

theorem Resolves.selected_ensemble [DecidableEq ι] (h : Resolves p t X) (hp : 0 ≤ p)
    (ht : 0 < X.trace.re) (Λ : Finset Site) {R m n : ℕ} (hR : 1 ≤ R) (hn : 1 ≤ n)
    (hcard : Λ.card ≤ n) (hm : ∀ x ∈ Λ, t.attempts x ≤ m)
    (hsmall : (branching R : ℝ) * ((m : ℝ) * p) ≤ 1 / 2)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) {f : β → Matrix ι ι ℂ}
    (hc : Covered f t (fun U => ¬ largeCluster Λ R (cutoff n ε) U))
    (ρ : Matrix ι ι ℂ) (hstart : traceNorm (ρ - X.trace⁻¹ • X) ≤ 12 * ε / 25) :
    ∃ (k : ℕ) (v : Fin k → β) (w : Fin k → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      traceNorm (ρ - ∑ j, (w j : ℂ) • f (v j)) ≤ ε / 2 := by
  let E := largeCluster Λ R (cutoff n ε)
  let Y := t.output (fun U => ¬ E U)
  obtain ⟨hpos, hdist⟩ := h.normalized_cutoff hp ht Λ hR hn hcard hm hsmall hε hε'
  have hY : Y.PosSemidef := (h.output_split E).2.1
  obtain ⟨k, v, w, hw, hsum, he⟩ := Mixture.normalize hY hpos (h.output_mixture hc)
  refine ⟨k, v, w, hw, hsum, ?_⟩
  rw [← he]
  have hback : traceNorm (X.trace⁻¹ • X - Y.trace⁻¹ • Y) ≤ ε / 50 := by
    rw [← CutAmplitude.traceNorm_neg, neg_sub]; exact hdist
  have h1 := traceNorm_add_le (ρ - X.trace⁻¹ • X) (X.trace⁻¹ • X - Y.trace⁻¹ • Y)
  rw [sub_add_sub_cancel] at h1
  exact h1.trans ((add_le_add hstart hback).trans_eq (by ring))

end DefectTree
/-- The initial vector has norm one, and the small-filter condition makes
the similarity invertible. The filtered vector therefore cannot vanish. -/
theorem word_filtered_trace_pos {Λ : Finset Site} {k₀ : ℕ}
    (word : RetainedPercolationWord Λ k₀)
    (hsmall : (word.maxDeg : ℝ) ^ 3 * word.epsLoc ≤ (1 : ℝ) / 100) :
    0 < ((parentPathSim word 1 * wordInitPureState word * (parentPathSim word 1)ᴴ).trace).re := by
  let S := parentPathSim word 1
  have hu : IsUnit S.det :=
    (lemma_C_5_parent_path_gap_proof word (fun _ => 1) hsmall
      (fun i => ⟨isParityEven_one, isFermSupportedOn_one _, Matrix.isHermitian_one, Matrix.one_mul _⟩)
      1 zero_le_one le_rfl).1
  obtain ⟨v, hv, hket, _⟩ := wordInitPureState_eq_ketBra word
  have hn : S *ᵥ v ≠ 0 := by
    intro h
    have hh := congrArg (fun w => S⁻¹ *ᵥ w) h
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hu, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hh
    simp [hh, vecNorm] at hv
  have hp := Matrix.dotProduct_star_self_pos_iff.mpr hn
  rw [hket, mat_mul_ketBra_mul_conj, trace_ketBra]
  exact (Complex.pos_iff.mp hp).1

/-- One retained word and its post-processing circuit at the common range bound. -/
structure WordBranch (Λ : Finset Site) (k₀ : ℕ) (bound : ℝ) where
  anc : ℕ
  word : RetainedPercolationWord Λ (k₀ + anc)
  post : List (FermCircuitLayer Λ (k₀ + anc))
  small : (word.maxDeg : ℝ) ^ 3 * word.epsLoc ≤ (1 : ℝ) / 100
  diam : (word.diamBound : ℝ) ≤ bound
  postRange : (fermCircuitRange post : ℝ) ≤ bound

noncomputable def WordBranch.target {Λ : Finset Site} {k₀ : ℕ} {bound : ℝ}
    (v : WordBranch Λ k₀ bound) : ClOp Λ k₀ :=
  wordPostTarget v.word v.post

/-- The output form needed for the graded reduction. All error before the
component cutoff is charged to the initial trace comparison. The geometric
construction must supply the tree and a word for every surviving positive leaf. -/
theorem retained_word_ensemble {Λ : Finset Site} {k₀ : ℕ} {p bound ε : ℝ}
    {t : DefectTree (ClOp Λ k₀)} {X : ClOp Λ k₀}
    (h : DefectTree.Resolves p t X) (hp : 0 ≤ p) (ht : 0 < X.trace.re)
    (tiles : Finset Site) {R m : ℕ} (hR : 1 ≤ R) (hn : 1 ≤ Λ.card) (hcard : tiles.card ≤ Λ.card)
    (hm : ∀ x ∈ tiles, t.attempts x ≤ m)
    (hsmall : (DefectTree.branching R : ℝ) * ((m : ℝ) * p) ≤ 1 / 2)
    (hε : 0 < ε) (hε' : ε ≤ 1)
    (hc : DefectTree.Covered (WordBranch.target (bound := bound)) t
      (fun U => ¬ DefectTree.largeCluster tiles R (DefectTree.cutoff Λ.card ε) U))
    (ρ : ClOp Λ k₀) (hstart : traceNorm (ρ - X.trace⁻¹ • X) ≤ 12 * ε / 25) :
    ∃ (k : ℕ) (wProb : Fin k → ℝ) (anc : Fin k → ℕ)
      (words : (α : Fin k) → RetainedPercolationWord Λ (k₀ + anc α))
      (postLayers : (α : Fin k) → List (FermCircuitLayer Λ (k₀ + anc α))),
      (∀ α, 0 ≤ wProb α) ∧ (∑ α, wProb α = 1) ∧
      (∀ α, ((words α).maxDeg : ℝ) ^ 3 * (words α).epsLoc ≤ (1 : ℝ) / 100) ∧
      (∀ α, ((words α).diamBound : ℝ) ≤ bound) ∧
      (∀ α, (fermCircuitRange (postLayers α) : ℝ) ≤ bound) ∧
      (∀ α, 0 < ((parentPathSim (words α) 1 * wordInitPureState (words α) *
        (parentPathSim (words α) 1)ᴴ).trace).re) ∧
      traceNorm (ρ - ∑ α, (wProb α : ℂ) • wordPostTarget (words α) (postLayers α)) ≤ ε / 2 := by
  obtain ⟨k, v, w, hw, hsum, he⟩ := h.selected_ensemble hp ht tiles hR hn hcard hm hsmall
    hε hε' hc ρ hstart
  exact ⟨k, w, fun j => (v j).anc, fun j => (v j).word, fun j => (v j).post,
    hw, hsum, fun j => (v j).small, fun j => (v j).diam, fun j => (v j).postRange,
    fun j => word_filtered_trace_pos _ (v j).small, he⟩

end PerturbedThermalTriviality
