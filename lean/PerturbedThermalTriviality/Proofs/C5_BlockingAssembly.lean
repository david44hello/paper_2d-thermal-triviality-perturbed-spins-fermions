-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.MatrixBasics
public import PerturbedThermalTriviality.Proofs.MajoranaCAR
public import PerturbedThermalTriviality.Proofs.C_FilterAndPurify
public import PerturbedThermalTriviality.Proofs.C_GradedEngine
public import PerturbedThermalTriviality.Proofs.C_MatrixODE
public import PerturbedThermalTriviality.Proofs.C2_TimeDepLR
public import PerturbedThermalTriviality.Proofs.C5_SpectralFlow
public import PerturbedThermalTriviality.Proofs.C5_WordFlow
public import PerturbedThermalTriviality.Proofs.B2_Lemma63

/-!
# Appendix C, Lemma C.5(3): 4-Layer CAR Blocking, Parity-Even Init, and `GoIProp317SpectralFlowBlocking`

Completes the proof of `[GoI, Proposition 3.17]` / Appendix C Lemma C.5(2)–(3) inside `Cl⁺(Λ)`,
eliminating the `hFlow : GoIProp317SpectralFlowBlocking` hypothesis completely:

1. **Partial-trace contraction, trace-norm unitary helpers, and `FermCircuitLayer` algebra:**
   - `fermPartialTraceAnc_eq_matPartialTrace`, `fermPartialTraceAnc_sub`,
     `traceNorm_fermPartialTraceAnc_le`.
   - `traceNorm_unitary_conj`, `traceNorm_unitary_ketBra_sub_le`.
   - `FermCircuitLayer.unitary_isUnitary`, `FermCircuitLayer.unitary_isParityEven`,
     `fermCircuitUnitary_isUnitary`, `fermCircuitUnitary_isParityEven`,
     `fermCircuitUnitary_append`, `fermCircuitRange_append`.
2. **General 1D strip-and-collar CAR blocking and 2D 4-layer circuit blocking:**
   - `timeOrderedExp_add_of_commute` and `block_gen_to_circuit_layer` give one
     layer on a nonempty lattice when every active even term lies in a
     single fiber and those fibers obey the stated diameter bound.
   - `car_blocking_1d`: splits a time-dependent generator respecting a transverse block partition
     `blk : Site → ℤ` into strip-interior and CAR-localized collar generators along any
     1-Lipschitz axis `coord : Site → ℤ`, with exact interaction-picture error
     `≤ 2 * M * exp (2 * e * χ - l_cut)`.
   - `car_blocking_2d_four_layers`: applies `car_blocking_1d` vertically (`Prod.fst`) and then
     horizontally (`Prod.snd`) to both vertical strips and vertical collars to compile
     `timeOrderedExp (fun s => I • G.K s) 0 1` into four even layers with disjoint gate supports within each layer.
3. **1-layer parity-even preparation of `wordInitPureState word`:**
   - Restricts each rank-1 parity-even projector `word.resProj e` onto `word.resRegion e`,
     extracts a definite-parity unit vector `ψ_e`, picks any nonzero Fock coordinate `σ_e`
     (which automatically has the same parity as `ψ_e`), and builds a parity-even complex
     Householder reflection `U_e` mapping `|σ_e⟩ ↦ |ψ_e⟩`.
   - Identifies `prodFermSiteState loc` with `∏_e |σ_e⟩⟨σ_e|` via diagonal Majorana projectors,
     yielding a single `FermCircuitLayer` of diameter `≤ word.diamBound` preparing
     `wordInitPureState word` from a product of single-site parity-even density matrices.
4. **Assembly (`goI_prop317_spectral_flow_blocking_proof`):**
   - Combines `word_localized_spectral_flow_approx`, `car_blocking_2d_four_layers`,
     `wordInitPureState_circuit_prep`, and `postLayers` with explicit polylogarithmic parameters
     in `L_log = log(|openSquare L| / ε)` to prove `GoIProp317SpectralFlowBlocking`.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

attribute [local instance] Classical.propDecidable

namespace PerturbedThermalTriviality

/-! ## 1. Partial-trace contraction, trace-norm helpers, and circuit-layer algebra -/

private lemma jwAncDecoupleMat_isHermitian (Λ : Finset Site) (k₀ anc : ℕ) :
    (jwAncDecoupleMat Λ k₀ anc).IsHermitian := by
  ext ω₁ ω₂
  simp only [jwAncDecoupleMat, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : ω₁ = ω₂
  · subst h; simp [jwAncDecoupleSign_conj]
  · simp [h, Ne.symm h]

private lemma jwAncDecoupleMat_sq (Λ : Finset Site) (k₀ anc : ℕ) :
    jwAncDecoupleMat Λ k₀ anc * jwAncDecoupleMat Λ k₀ anc = 1 := by
  ext ω₁ ω₂
  simp only [jwAncDecoupleMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply, jwAncDecoupleSign_sq]

private lemma jwAncDecoupleMat_isUnitary (Λ : Finset Site) (k₀ anc : ℕ) :
    IsUnitaryMat (jwAncDecoupleMat Λ k₀ anc) := by
  unfold IsUnitaryMat
  rw [(jwAncDecoupleMat_isHermitian Λ k₀ anc).eq, jwAncDecoupleMat_sq]

/-- Raw block partial trace over the ancilla Fock basis `FockBasis Λ anc`. -/
private def rawPartialTraceAnc {Λ : Finset Site} {k₀ anc : ℕ}
    (Y : ClOp Λ (k₀ + anc)) : ClOp Λ k₀ :=
  fun σ₁ σ₂ =>
    ∑ τ : FockBasis Λ anc,
      Y ((fockAncEquiv Λ k₀ anc).symm (σ₁, τ))
        ((fockAncEquiv Λ k₀ anc).symm (σ₂, τ))

/-- Block partial trace of `D * X * D` over the ancilla Fock basis `FockBasis Λ anc`. -/
private def matPartialTraceAnc {Λ : Finset Site} {k₀ anc : ℕ}
    (X : ClOp Λ (k₀ + anc)) : ClOp Λ k₀ :=
  rawPartialTraceAnc (jwAncDecoupleMat Λ k₀ anc * X * jwAncDecoupleMat Λ k₀ anc)

/-- Embed a physical operator `A : ClOp Λ k₀` as `A ⊗ I_anc` in the decoupled basis. -/
private def tensorAncOne {Λ : Finset Site} {k₀ anc : ℕ}
    (A : ClOp Λ k₀) : ClOp Λ (k₀ + anc) :=
  fun ω₁ ω₂ =>
    if splitFockAnc ω₁ = splitFockAnc ω₂ then
      A (splitFockSys ω₁) (splitFockSys ω₂)
    else 0

private lemma trace_tensorAncOne_mul {Λ : Finset Site} {k₀ anc : ℕ}
    (A : ClOp Λ k₀) (Y : ClOp Λ (k₀ + anc)) :
    (A * rawPartialTraceAnc Y).trace =
      (tensorAncOne (anc := anc) A * Y).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rawPartialTraceAnc]
  rw [← (fockAncEquiv Λ k₀ anc).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro σ₁ _
  have hinner : ∀ τ : FockBasis Λ anc,
      ∑ ω : FockBasis Λ (k₀ + anc),
        tensorAncOne (anc := anc) A ((fockAncEquiv Λ k₀ anc).symm (σ₁, τ)) ω *
          Y ω ((fockAncEquiv Λ k₀ anc).symm (σ₁, τ)) =
      ∑ σ₂ : FockBasis Λ k₀,
        A σ₁ σ₂ * Y ((fockAncEquiv Λ k₀ anc).symm (σ₂, τ))
          ((fockAncEquiv Λ k₀ anc).symm (σ₁, τ)) := by
    intro τ
    rw [← (fockAncEquiv Λ k₀ anc).symm.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro σ₂ _
    rw [Finset.sum_eq_single τ]
    · simp [tensorAncOne]
    · intro τ' _ hne
      simp [tensorAncOne, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma trace_decouple_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    (D A X : Matrix ι ι ℂ) (hD : D.IsHermitian) (hDD : D * D = 1) :
    ((D * A * D)ᴴ * (D * X * D)).trace = (Aᴴ * X).trace := by
  simp only [Matrix.conjTranspose_mul, hD.eq, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D D, hDD, Matrix.one_mul, Matrix.trace_mul_comm D,
    Matrix.mul_assoc, Matrix.mul_assoc, hDD, Matrix.mul_one]

/-- `fermPartialTraceAnc X` equals the block partial trace of `D * X * D`. -/
private lemma fermPartialTraceAnc_eq_matPartialTrace {Λ : Finset Site} {k₀ anc : ℕ}
    (X : ClOp Λ (k₀ + anc)) :
    fermPartialTraceAnc X = matPartialTraceAnc X := by
  refine Eq.trans ?_ (clOp_monomial_expansion (matPartialTraceAnc X)).symm
  unfold fermPartialTraceAnc
  refine congrArg (fun Y : ClOp Λ k₀ => ((2 : ℂ) ^ (k₀ * Λ.card))⁻¹ • Y) ?_
  apply Finset.sum_congr rfl; intro I _
  refine congrArg (fun z : ℂ => z • majoranaMonomial I) ?_
  symm
  have hD_herm := jwAncDecoupleMat_isHermitian Λ k₀ anc
  have hD_sq := jwAncDecoupleMat_sq Λ k₀ anc
  have hconj :
      jwAncDecoupleMat Λ k₀ anc * majoranaMonomial (liftAncModes (anc := anc) I) *
        jwAncDecoupleMat Λ k₀ anc =
      tensorAncOne (anc := anc) (majoranaMonomial I) := by
    ext ω₁ ω₂; exact jwAncDecoupleMat_conj_monomial I ω₁ ω₂
  have hconj_adj :
      tensorAncOne (anc := anc) (majoranaMonomial I)ᴴ =
      (jwAncDecoupleMat Λ k₀ anc * majoranaMonomial (liftAncModes (anc := anc) I) *
        jwAncDecoupleMat Λ k₀ anc)ᴴ := by
    rw [hconj]
    ext ω₁ ω₂
    simp only [tensorAncOne, Matrix.conjTranspose_apply]
    by_cases h : splitFockAnc ω₁ = splitFockAnc ω₂
    · simp only [h, ↓reduceIte]
    · have h' : splitFockAnc ω₂ ≠ splitFockAnc ω₁ := Ne.symm h
      simp only [h, h', ↓reduceIte, star_zero]
  unfold matPartialTraceAnc
  rw [trace_tensorAncOne_mul, hconj_adj]
  exact trace_decouple_mul _ _ _ hD_herm hD_sq

lemma fermPartialTraceAnc_sub {Λ : Finset Site} {k₀ anc : ℕ}
    (X Y : ClOp Λ (k₀ + anc)) :
    fermPartialTraceAnc (X - Y) = fermPartialTraceAnc X - fermPartialTraceAnc Y := by
  unfold fermPartialTraceAnc
  simp only [Matrix.mul_sub, Matrix.trace_sub, sub_smul, Finset.sum_sub_distrib, smul_sub]

/-- `fermPartialTraceAnc` is a trace-norm contraction:
`traceNorm (fermPartialTraceAnc X) ≤ traceNorm X`. -/
theorem traceNorm_fermPartialTraceAnc_le {Λ : Finset Site} {k₀ anc : ℕ}
    (X : ClOp Λ (k₀ + anc)) :
    traceNorm (fermPartialTraceAnc X) ≤ traceNorm X := by
  obtain ⟨U, hU, htr⟩ := exists_unitary_trace_eq_traceNorm (fermPartialTraceAnc X)
  let D := jwAncDecoupleMat Λ k₀ anc
  let U_ten : ClOp Λ (k₀ + anc) := tensorAncOne (anc := anc) U
  let U_lift : ClOp Λ (k₀ + anc) := D * U_ten * D
  have hUten : IsUnitaryMat U_ten := by
    unfold IsUnitaryMat
    ext ω₁ ω₂
    rw [Matrix.mul_apply, Matrix.one_apply, ← (fockAncEquiv Λ k₀ anc).symm.sum_comp,
      Fintype.sum_prod_type]
    have hinner : ∀ σ : FockBasis Λ k₀,
        ∑ τ : FockBasis Λ anc,
          U_tenᴴ ω₁ ((fockAncEquiv Λ k₀ anc).symm (σ, τ)) *
            U_ten ((fockAncEquiv Λ k₀ anc).symm (σ, τ)) ω₂ =
        if splitFockAnc ω₁ = splitFockAnc ω₂ then
          Uᴴ (splitFockSys ω₁) σ * U σ (splitFockSys ω₂)
        else 0 := by
      intro σ
      by_cases hanc : splitFockAnc ω₁ = splitFockAnc ω₂
      · rw [Finset.sum_eq_single (splitFockAnc ω₁)]
        · simp [U_ten, tensorAncOne, Matrix.conjTranspose_apply, hanc]
        · intro τ _ hne
          simp [U_ten, tensorAncOne, Matrix.conjTranspose_apply, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hanc, ↓reduceIte]
        apply Finset.sum_eq_zero; intro τ _
        simp only [U_ten, tensorAncOne, Matrix.conjTranspose_apply, splitFockAnc_fockAncEquiv_symm]
        split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) hanc
        · simp
        · simp
        · simp
    simp_rw [hinner]
    by_cases hanc : splitFockAnc ω₁ = splitFockAnc ω₂
    · simp only [hanc, ↓reduceIte]
      have hU_entry := congrFun (congrFun hU (splitFockSys ω₁)) (splitFockSys ω₂)
      simp only [Matrix.mul_apply, Matrix.one_apply] at hU_entry
      rw [hU_entry]
      by_cases hsys : splitFockSys ω₁ = splitFockSys ω₂
      · have heq : ω₁ = ω₂ := (fockAncEquiv Λ k₀ anc).injective (Prod.ext hsys hanc)
        simp [heq]
      · have hne : ω₁ ≠ ω₂ := fun h => hsys (congrArg splitFockSys h)
        simp [hsys, hne]
    · have hne : ω₁ ≠ ω₂ := fun h => hanc (congrArg splitFockAnc h)
      simp [hanc, hne]
  have hD_herm : Dᴴ = D := (jwAncDecoupleMat_isHermitian Λ k₀ anc).eq
  have hD_sq : D * D = 1 := jwAncDecoupleMat_sq Λ k₀ anc
  have hUlift : IsUnitaryMat U_lift := by
    unfold IsUnitaryMat U_lift
    simp only [Matrix.conjTranspose_mul, hD_herm, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D D, hD_sq, Matrix.one_mul,
      ← Matrix.mul_assoc U_tenᴴ U_ten, hUten, Matrix.one_mul, hD_sq]
  have htr_eq : (U * fermPartialTraceAnc X).trace = (U_lift * X).trace := by
    rw [fermPartialTraceAnc_eq_matPartialTrace,
      show matPartialTraceAnc X = rawPartialTraceAnc (D * X * D) from rfl,
      trace_tensorAncOne_mul (anc := anc) U (D * X * D)]
    calc (U_ten * (D * X * D)).trace
        = (D * (U_ten * (D * X))).trace := by
          rw [← Matrix.mul_assoc U_ten (D * X) D, Matrix.trace_mul_comm]
      _ = (U_lift * X).trace := by
          congr 1; simp only [U_lift, Matrix.mul_assoc]
  rw [← htr, htr_eq]
  exact re_trace_unitary_mul_le_traceNorm U_lift X hUlift

lemma isUnitaryMat_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U V : Matrix ι ι ℂ} (hU : IsUnitaryMat U) (hV : IsUnitaryMat V) :
    IsUnitaryMat (U * V) := by
  unfold IsUnitaryMat
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU,
    Matrix.one_mul, hV]

lemma isUnitaryMat_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsUnitaryMat (1 : Matrix ι ι ℂ) := by
  simp [IsUnitaryMat]

lemma traceNorm_unitary_conj_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitaryMat U) (A : Matrix ι ι ℂ) :
    traceNorm (U * A * Uᴴ) ≤ traceNorm A := by
  obtain ⟨W, hW, htr⟩ := exists_unitary_trace_eq_traceNorm (U * A * Uᴴ)
  have hW' : IsUnitaryMat (Uᴴ * W * U) :=
    isUnitaryMat_mul (isUnitaryMat_mul (isUnitaryMat_conjTranspose hU) hW) hU
  have htr_eq : (W * (U * A * Uᴴ)).trace = ((Uᴴ * W * U) * A).trace := by
    calc (W * (U * A * Uᴴ)).trace
        = ((W * U * A) * Uᴴ).trace := by congr 1; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (W * U * A)).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * W * U) * A).trace := by congr 1; simp only [Matrix.mul_assoc]
  rw [← htr, htr_eq]
  exact re_trace_unitary_mul_le_traceNorm _ A hW'

lemma traceNorm_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitaryMat U) (A : Matrix ι ι ℂ) :
    traceNorm (U * A * Uᴴ) = traceNorm A := by
  apply le_antisymm (traceNorm_unitary_conj_le hU A)
  have h := traceNorm_unitary_conj_le (isUnitaryMat_conjTranspose hU) (U * A * Uᴴ)
  have heq : Uᴴ * (U * A * Uᴴ) * Uᴴᴴ = A := by
    rw [Matrix.conjTranspose_conjTranspose]
    calc Uᴴ * (U * A * Uᴴ) * U
        = (Uᴴ * U) * A * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  rwa [heq] at h

lemma traceNorm_unitary_ketBra_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U V : Matrix ι ι ℂ} (hU : IsUnitaryMat U) (hV : IsUnitaryMat V)
    {u : ι → ℂ} (hu : vecNorm u = 1) :
    traceNorm (U * ketBra u u * Uᴴ - V * ketBra u u * Vᴴ) ≤ 2 * opNorm (U - V) := by
  rw [mat_mul_ketBra_mul_conj, mat_mul_ketBra_mul_conj]
  have huU : vecNorm (U *ᵥ u) = 1 := by rw [vecNorm_unitary_mulVec hU, hu]
  have huV : vecNorm (V *ᵥ u) = 1 := by rw [vecNorm_unitary_mulVec hV, hu]
  calc traceNorm (ketBra (U *ᵥ u) (U *ᵥ u) - ketBra (V *ᵥ u) (V *ᵥ u))
      ≤ 2 * vecNorm (U *ᵥ u - V *ᵥ u) := traceNorm_ketBra_sub_le huU huV
    _ = 2 * vecNorm ((U - V) *ᵥ u) := by rw [Matrix.sub_mulVec]
    _ ≤ 2 * (opNorm (U - V) * vecNorm u) :=
        mul_le_mul_of_nonneg_left (vecNorm_mulVec_le _ _) zero_le_two
    _ = 2 * opNorm (U - V) := by rw [hu, mul_one]

lemma FermCircuitLayer.unitary_isUnitary {Λ : Finset Site} {k₀ : ℕ}
    (layer : FermCircuitLayer Λ k₀) : IsUnitaryMat layer.unitary := by
  unfold FermCircuitLayer.unitary
  have h : ∀ l : List (Finset Site × ClOp Λ k₀), (∀ g ∈ l, IsUnitaryMat g.2) →
      IsUnitaryMat (l.foldr (fun g acc => g.2 * acc) 1) := by
    intro l hl
    induction l with
    | nil => exact isUnitaryMat_one
    | cons a tl ih =>
      exact isUnitaryMat_mul (hl a List.mem_cons_self)
        (ih fun g hg => hl g (List.mem_cons_of_mem _ hg))
  exact h layer.gates layer.hUnit

lemma FermCircuitLayer.unitary_isParityEven {Λ : Finset Site} {k₀ : ℕ}
    (layer : FermCircuitLayer Λ k₀) : IsParityEven layer.unitary := by
  unfold FermCircuitLayer.unitary
  have h : ∀ l : List (Finset Site × ClOp Λ k₀), (∀ g ∈ l, IsParityEven g.2) →
      IsParityEven (l.foldr (fun g acc => g.2 * acc) 1) := by
    intro l hl
    induction l with
    | nil => exact isParityEven_one
    | cons a tl ih =>
      exact isParityEven_mul (hl a List.mem_cons_self)
        (ih fun g hg => hl g (List.mem_cons_of_mem _ hg))
  exact h layer.gates layer.hEven

lemma fermCircuitUnitary_isUnitary {Λ : Finset Site} {k₀ : ℕ}
    (layers : List (FermCircuitLayer Λ k₀)) : IsUnitaryMat (fermCircuitUnitary layers) := by
  induction layers with
  | nil => exact isUnitaryMat_one
  | cons a tl ih => exact isUnitaryMat_mul a.unitary_isUnitary ih

lemma fermCircuitUnitary_isParityEven {Λ : Finset Site} {k₀ : ℕ}
    (layers : List (FermCircuitLayer Λ k₀)) : IsParityEven (fermCircuitUnitary layers) := by
  induction layers with
  | nil => exact isParityEven_one
  | cons a tl ih => exact isParityEven_mul a.unitary_isParityEven ih

lemma fermCircuitUnitary_append {Λ : Finset Site} {k₀ : ℕ}
    (L₁ L₂ : List (FermCircuitLayer Λ k₀)) :
    fermCircuitUnitary (L₁ ++ L₂) = fermCircuitUnitary L₁ * fermCircuitUnitary L₂ := by
  induction L₁ with
  | nil => simp [fermCircuitUnitary]
  | cons a tl ih =>
    simp only [List.cons_append, fermCircuitUnitary, List.foldr_cons]
    change a.unitary * fermCircuitUnitary (tl ++ L₂) =
      a.unitary * fermCircuitUnitary tl * fermCircuitUnitary L₂
    rw [ih, Matrix.mul_assoc]

lemma fermCircuitRange_append {Λ : Finset Site} {k₀ : ℕ}
    (L₁ L₂ : List (FermCircuitLayer Λ k₀)) :
    fermCircuitRange (L₁ ++ L₂) = fermCircuitRange L₁ + fermCircuitRange L₂ := by
  simp [fermCircuitRange, List.map_append, List.sum_append]

/-! ## 2. 1D Strip-and-Collar CAR Blocking and 2D 4-Layer Circuit Blocking -/

/-- Commuting generators split multiplicatively under `timeOrderedExp`. -/
lemma timeOrderedExp_add_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ℝ → Matrix ι ι ℂ} (hA : Continuous A) (hB : Continuous B)
    (hcomm : ∀ u v : ℝ, A u * B v = B v * A u) (s₀ t : ℝ) :
    timeOrderedExp (fun u => A u + B u) s₀ t =
      timeOrderedExp A s₀ t * timeOrderedExp B s₀ t := by
  rw [timeOrderedExp_add_interaction hA hB s₀ t]
  congr 1; congr 1; funext u
  have hBc : B u * timeOrderedExp A s₀ u = timeOrderedExp A s₀ u * B u :=
    commute_timeOrderedExp hA (fun v => (hcomm v u).symm) s₀ u
  rw [Matrix.mul_assoc, hBc, ← Matrix.mul_assoc, timeOrderedExp_inv_mul hA s₀ u, Matrix.one_mul]

/-- Fold of commuting generators under `timeOrderedExp`. -/
lemma timeOrderedExp_list_sum_of_commute {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (l : List α) (hnd : l.Nodup) (D : α → ℝ → Matrix ι ι ℂ)
    (hcont : ∀ a ∈ l, Continuous (D a))
    (hcomm : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ u v : ℝ, D a u * D b v = D b v * D a u)
    (s₀ t : ℝ) :
    timeOrderedExp (fun u => (l.map (fun a => D a u)).sum) s₀ t =
      l.foldr (fun a acc => timeOrderedExp (D a) s₀ t * acc) 1 := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.foldr_nil]
    rw [timeOrderedExp_const]
    simp [matExp]
  | cons a tl ih =>
    obtain ⟨ha_tl, hnd_tl⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    have hcont_a : Continuous (D a) := hcont a List.mem_cons_self
    have hcont_tl : Continuous (fun u => (tl.map (fun b => D b u)).sum) := by
      have haux : ∀ m : List α, (∀ b ∈ m, Continuous (D b)) →
          Continuous (fun u => (m.map (fun b => D b u)).sum) := by
        intro m hm
        induction m with
        | nil => simpa using continuous_const
        | cons x xs ihx =>
          simp only [List.map_cons, List.sum_cons]
          exact (hm x List.mem_cons_self).add
            (ihx fun b hb => hm b (List.mem_cons_of_mem _ hb))
      exact haux tl fun b hb => hcont b (List.mem_cons_of_mem _ hb)
    have hcomm_a_tl : ∀ u v,
        D a u * (tl.map (fun b => D b v)).sum = (tl.map (fun b => D b v)).sum * D a u := by
      intro u v
      have haux : ∀ m : List α, (∀ b ∈ m, D a u * D b v = D b v * D a u) →
          D a u * (m.map (fun b => D b v)).sum = (m.map (fun b => D b v)).sum * D a u := by
        intro m hm
        induction m with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.add_mul]
          rw [hm x List.mem_cons_self, ihx fun b hb => hm b (List.mem_cons_of_mem _ hb)]
      exact haux tl fun b hb => hcomm a List.mem_cons_self b (List.mem_cons_of_mem _ hb)
        (fun heq => ha_tl (heq ▸ hb)) u v
    rw [timeOrderedExp_add_of_commute hcont_a hcont_tl hcomm_a_tl s₀ t,
      ih hnd_tl (fun b hb => hcont b (List.mem_cons_of_mem _ hb))
        (fun x hx y hy hxy => hcomm x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)]

/-- On a nonempty lattice, when each active term lies in a fiber of
`cell` and each fiber has Manhattan diameter at most `D_box`, the even
evolution is a single circuit layer on disjoint fibers. -/
lemma block_gen_to_circuit_layer {Λ : Finset Site} {k₀ D_box : ℕ}
    (hΛ_ne : Λ.Nonempty)
    (G : TimeDepEvenFermGen Λ k₀) (cell : Site → ℤ × ℤ)
    (hcell : ∀ X, G.h_active X → ∃ c : ℤ × ℤ, ∀ x ∈ X, cell x = c)
    (hdiam : ∀ c : ℤ × ℤ, l1Diam (Λ.filter fun x => cell x = c) ≤ D_box) :
    ∃ layer : FermCircuitLayer Λ k₀,
      layer.diamBound = D_box ∧
      layer.unitary = timeOrderedExp (fun u => Complex.I • G.K u) 0 1 := by
  let cells : Finset (ℤ × ℤ) := Λ.image cell
  have hcells_ne : cells.Nonempty := hΛ_ne.image cell
  let c₀ : ℤ × ℤ := hcells_ne.choose
  have hc₀_mem : c₀ ∈ cells := hcells_ne.choose_spec
  let box : ℤ × ℤ → Finset Site := fun c => Λ.filter fun x => cell x = c
  -- Assign every active subset X ⊆ Λ a unique cell in `cells`
  let assign : Finset Site → ℤ × ℤ := fun X =>
    if hne : X.Nonempty then cell hne.choose else c₀
  have hassign_mem : ∀ X, G.h_active X → assign X ∈ cells := by
    intro X hact
    by_cases hne : X.Nonempty
    · simp only [assign, hne, ↓reduceDIte]
      exact Finset.mem_image.mpr ⟨hne.choose, G.h_sub X hact hne.choose_spec, rfl⟩
    · simp only [assign, hne, ↓reduceDIte]; exact hc₀_mem
  have hassign_sub : ∀ X, G.h_active X → X ⊆ box (assign X) := by
    intro X hact x hx
    have hxΛ : x ∈ Λ := G.h_sub X hact hx
    obtain ⟨c, hc⟩ := hcell X hact
    have hne : X.Nonempty := ⟨x, hx⟩
    simp only [assign, hne, ↓reduceDIte, box, Finset.mem_filter]
    refine ⟨hxΛ, ?_⟩
    rw [hc x hx, hc hne.choose hne.choose_spec]
  let fiber : ℤ × ℤ → Finset (Finset Site) := fun c =>
    Λ.powerset.filter fun X => G.h_active X ∧ assign X = c
  let K_c : ℤ × ℤ → ℝ → ClOp Λ k₀ := fun c u => ∑ X ∈ fiber c, G.h X u
  have hKc_cont : ∀ c, Continuous (K_c c) := fun c =>
    my_continuous_finset_sum _ _ fun X _ => G.h_cont X
  have hKc_herm : ∀ c u, (K_c c u).IsHermitian := fun c u => by
    simp only [K_c, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun X _ => (G.h_herm X u).eq
  have hKc_even : ∀ c u, IsParityEven (K_c c u) := fun c u =>
    isParityEven_sum _ _ fun X _ => G.h_even X u
  have hKc_supp : ∀ c u, IsFermSupportedOn (box c) (K_c c u) := fun c u =>
    Submodule.sum_mem _ fun X hX => by
      have hmem := (Finset.mem_filter.mp hX).2
      have hsub : X ⊆ box c := by rw [← hmem.2]; exact hassign_sub X hmem.1
      exact isFermSupportedOn_mono_cg hsub (G.h_supp X u)
  let U_c : ℤ × ℤ → ClOp Λ k₀ := fun c => timeOrderedExp (fun u => Complex.I • K_c c u) 0 1
  have hUc_unit : ∀ c, IsUnitaryMat (U_c c) := fun c =>
    timeOrderedExp_isUnitary (hKc_cont c) (hKc_herm c) 0 1
  have hUc_even : ∀ c, IsParityEven (U_c c) := fun c =>
    timeOrderedExp_isParityEven ((hKc_cont c).const_smul Complex.I)
      (fun u => isParityEven_smul _ (hKc_even c u)) 0 1
  have hUc_supp : ∀ c, IsFermSupportedOn (box c) (U_c c) := fun c =>
    timeOrderedExp_isFermSupportedOn ((hKc_cont c).const_smul Complex.I)
      (fun u => Submodule.smul_mem _ _ (hKc_supp c u))
      (fun u => isParityEven_smul _ (hKc_even c u)) 0 1
  have hbox_disj : ∀ c₁ c₂ : ℤ × ℤ, c₁ ≠ c₂ → Disjoint (box c₁) (box c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  let layer : FermCircuitLayer Λ k₀ :=
    { diamBound := D_box
      gates := cells.toList.map fun c => (box c, U_c c)
      hDisj := by
        rw [List.pairwise_map]
        exact (Finset.nodup_toList cells).imp fun {c₁ c₂} hne => hbox_disj c₁ c₂ hne
      hSub := by
        intro g hg
        rcases List.mem_map.mp hg with ⟨c, _, rfl⟩
        exact Finset.filter_subset _ _
      hDiam := by
        intro g hg
        rcases List.mem_map.mp hg with ⟨c, _, rfl⟩
        exact hdiam c
      hSupp := by
        intro g hg
        rcases List.mem_map.mp hg with ⟨c, _, rfl⟩
        exact hUc_supp c
      hEven := by
        intro g hg
        rcases List.mem_map.mp hg with ⟨c, _, rfl⟩
        exact hUc_even c
      hUnit := by
        intro g hg
        rcases List.mem_map.mp hg with ⟨c, _, rfl⟩
        exact hUc_unit c }
  refine ⟨layer, rfl, ?_⟩
  -- Show layer.unitary = timeOrderedExp (fun u => I • G.K u) 0 1
  have hK_sum : ∀ u : ℝ, Complex.I • G.K u =
      (cells.toList.map fun c => Complex.I • K_c c u).sum := by
    intro u
    have hsum_list : (cells.toList.map fun c => Complex.I • K_c c u).sum =
        ∑ c ∈ cells, Complex.I • K_c c u := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [hsum_list, ← Finset.smul_sum]
    congr 1
    unfold TimeDepEvenFermGen.K
    rw [← Finset.sum_biUnion]
    · symm
      refine Finset.sum_subset ?_ ?_
      · exact Finset.biUnion_subset.mpr fun c _ => Finset.filter_subset _ _
      · intro X hXpow hnot
        by_cases hact : G.h_active X
        · exfalso
          exact hnot (Finset.mem_biUnion.mpr ⟨assign X, hassign_mem X hact,
            Finset.mem_filter.mpr ⟨hXpow, hact, rfl⟩⟩)
        · exact G.h_inactive X hact u
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro X h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
  have hfold_eq : layer.unitary =
      cells.toList.foldr (fun c acc => U_c c * acc) 1 := by
    simp only [FermCircuitLayer.unitary, layer, List.foldr_map]
  rw [hfold_eq]
  have hfun : (fun u => Complex.I • G.K u) =
      fun u => (cells.toList.map fun c => Complex.I • K_c c u).sum := funext hK_sum
  rw [hfun]
  symm
  refine timeOrderedExp_list_sum_of_commute cells.toList (Finset.nodup_toList cells)
    (fun c u => Complex.I • K_c c u)
    (fun c _ => (hKc_cont c).const_smul Complex.I) ?_ 0 1
  intro c₁ _ c₂ _ hne u v
  exact lemma_C_2_part1_disjoint_even_comm (box c₁) (box c₂) _ _
    (hbox_disj c₁ c₂ hne)
    (Submodule.smul_mem _ _ (hKc_supp c₁ u)) (isParityEven_smul _ (hKc_even c₁ u))
    (Submodule.smul_mem _ _ (hKc_supp c₂ v)) (isParityEven_smul _ (hKc_even c₂ v))

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg fun b (_ : b ∈ t a ∩ s.biUnion t) => hf b]
    linarith

/-- Overlap bound from site-incidence weight bound `J_site` and active diameter `r`. -/
lemma overlap_bound_of_site_weight {Λ Y : Finset Site} {r : ℕ} {J_site : ℝ}
    (w : Finset Site → ℝ) (hw0 : ∀ X, 0 ≤ w X) (hJ : 0 ≤ J_site)
    (hY : l1Diam Y ≤ r)
    (hsite : ∀ x ∈ Λ, ∑ X ∈ Λ.powerset.filter (fun X => x ∈ X), w X ≤ J_site) :
    ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y), w X ≤
      (((2 * r + 1) ^ 2 : ℕ) : ℝ) * J_site := by
  have hsub : Λ.powerset.filter (fun X => ¬ Disjoint X Y) ⊆
      (Y ∩ Λ).biUnion (fun x => Λ.powerset.filter (fun X => x ∈ X)) := by
    intro X hX
    obtain ⟨hXpow, hnd⟩ := Finset.mem_filter.mp hX
    obtain ⟨x, hxX, hxY⟩ := Finset.not_disjoint_iff.mp hnd
    have hxΛ : x ∈ Λ := Finset.mem_powerset.mp hXpow hxX
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_inter.mpr ⟨hxY, hxΛ⟩,
      Finset.mem_filter.mpr ⟨hXpow, hxX⟩⟩
  calc ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y), w X
      ≤ ∑ X ∈ (Y ∩ Λ).biUnion (fun x => Λ.powerset.filter (fun X => x ∈ X)), w X :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun X _ _ => hw0 X
    _ ≤ ∑ x ∈ Y ∩ Λ, ∑ X ∈ Λ.powerset.filter (fun X => x ∈ X), w X :=
        sum_biUnion_le_of_nonneg _ _ w hw0
    _ ≤ ∑ _ ∈ Y ∩ Λ, J_site :=
        Finset.sum_le_sum fun x hx => hsite x (Finset.mem_inter.mp hx).2
    _ = ((Y ∩ Λ).card : ℝ) * J_site := by simp
    _ ≤ (Y.card : ℝ) * J_site :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) hJ
    _ ≤ (((2 * r + 1) ^ 2 : ℕ) : ℝ) * J_site :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_of_l1Diam hY) hJ

set_option maxHeartbeats 400000 in
/-- **General 1D Strip-and-Collar CAR Blocking Lemma:**
Given a continuous time-dependent parity-even generator `G` on `Λ` whose active terms have
diameter `≤ r`, site-incidence weight `≤ J_site`, total weight `≤ M`, and each lie inside a
single fiber of a transverse partition `blk : Site → ℤ`, and given any 1-Lipschitz coordinate
`coord : Site → ℤ` and cut-localization depth `l_cut ≥ 1`:
sets `C := l_cut * r`, `W := r + C + 1`, `P := 4 * W`,
`stripIdx x := coord x / P`, `collarIdx x := (coord x + 2 * W) / P`,
and produces two time-dependent parity-even generators `(G_int, w)` and `(G_bdy, w_bdy)` such that:
1. Every active term of `G_int` stays inside a single `(blk, stripIdx)` cell, with diameter `≤ r`,
   site weight `≤ J_site`, total weight `≤ M`.
2. Every active term of `G_bdy` stays inside a single `(blk, collarIdx)` cell, with diameter
   `≤ r + 2 * C`, site weight `≤ (2 * C + 1)^2 * J_site`, total weight `≤ M`.
3. `opNorm (U_G - U_int * U_bdy) ≤ 2 * M * exp (2 * e * ((2*r + 1)^2 * J_site) - l_cut)`. -/
theorem car_blocking_1d {Λ : Finset Site} {k₀ r l_cut : ℕ} {J_site M : ℝ}
    (G : TimeDepEvenFermGen Λ k₀) (w : Finset Site → ℝ)
    (coord blk : Site → ℤ)
    (hcoord : ∀ x y : Site, (coord x - coord y).natAbs ≤ l1Dist x y)
    (hJ : 0 ≤ J_site) (_hM : 0 ≤ M) (hl : 1 ≤ l_cut)
    (hdiam : ∀ X, G.h_active X → l1Diam X ≤ r)
    (hblk : ∀ X, G.h_active X → ∃ b : ℤ, ∀ x ∈ X, blk x = b)
    (hw0 : ∀ X, 0 ≤ w X)
    (hw : ∀ X ∈ Λ.powerset, ∀ u ∈ Set.uIcc (0 : ℝ) 1, opNorm (G.h X u) ≤ w X)
    (hsite : ∀ x ∈ Λ, ∑ X ∈ Λ.powerset.filter (fun X => x ∈ X), w X ≤ J_site)
    (htot : ∑ X ∈ Λ.powerset, w X ≤ M) :
    let C : ℕ := l_cut * r
    let W : ℕ := r + C + 1
    let P : ℕ := 4 * W
    let stripIdx : Site → ℤ := fun x => coord x / (P : ℤ)
    let collarIdx : Site → ℤ := fun x => (coord x + 2 * (W : ℤ)) / (P : ℤ)
    ∃ (G_int G_bdy : TimeDepEvenFermGen Λ k₀) (w_bdy : Finset Site → ℝ),
      -- Properties of G_int
      (∀ X, G_int.h_active X → l1Diam X ≤ r) ∧
      (∀ X, G_int.h_active X → ∃ b q : ℤ, ∀ x ∈ X, blk x = b ∧ stripIdx x = q) ∧
      (∀ X ∈ Λ.powerset, ∀ u ∈ Set.uIcc (0 : ℝ) 1, opNorm (G_int.h X u) ≤ w X) ∧
      -- Properties of G_bdy
      (∀ X, G_bdy.h_active X → l1Diam X ≤ r + 2 * C) ∧
      (∀ X, G_bdy.h_active X → ∃ b q : ℤ, ∀ x ∈ X, blk x = b ∧ collarIdx x = q) ∧
      (∀ X, 0 ≤ w_bdy X) ∧
      (∀ X ∈ Λ.powerset, ∀ u ∈ Set.uIcc (0 : ℝ) 1, opNorm (G_bdy.h X u) ≤ w_bdy X) ∧
      (∀ x ∈ Λ, ∑ X ∈ Λ.powerset.filter (fun X => x ∈ X), w_bdy X ≤
        (((2 * C + 1) ^ 2 : ℕ) : ℝ) * J_site) ∧
      (∑ X ∈ Λ.powerset, w_bdy X ≤ M) ∧
      -- Operator-norm approximation error
      opNorm (timeOrderedExp (fun u => Complex.I • G.K u) 0 1 -
          timeOrderedExp (fun u => Complex.I • G_int.K u) 0 1 *
          timeOrderedExp (fun u => Complex.I • G_bdy.K u) 0 1) ≤
        2 * M * Real.exp (2 * Real.exp 1 * ((((2 * r + 1) ^ 2 : ℕ) : ℝ) * J_site) - (l_cut : ℝ)) := by
  intro C W P stripIdx collarIdx
  have hW_pos : 0 < (W : ℤ) := by positivity
  have hP_pos : 0 < (P : ℤ) := by positivity
  let isInt : Finset Site → Prop := fun X => ∀ x ∈ X, ∀ y ∈ X, stripIdx x = stripIdx y
  let G_int : TimeDepEvenFermGen Λ k₀ :=
    { h := fun X u => if isInt X then G.h X u else 0
      h_cont := fun X => by by_cases hi : isInt X <;> simp [hi, G.h_cont X, continuous_const]
      h_supp := fun X u => by
        by_cases hi : isInt X
        · simp [hi, G.h_supp X u]
        · simp [hi]; exact Submodule.zero_mem _
      h_herm := fun X u => by
        by_cases hi : isInt X
        · simp [hi, G.h_herm X u]
        · simp [hi]
      h_even := fun X u => by
        by_cases hi : isInt X
        · simp [hi, G.h_even X u]
        · simp [hi, IsParityEven]
      h_active := fun X => G.h_active X ∧ isInt X
      h_inactive := fun X hna u => by
        by_cases hi : isInt X
        · simp only [hi, ↓reduceIte]
          exact G.h_inactive X (fun ha => hna ⟨ha, hi⟩) u
        · simp [hi]
      h_sub := fun X hact => G.h_sub X hact.1 }
  let U_int : ℝ → ClOp Λ k₀ := timeOrderedExp (fun u => Complex.I • G_int.K u) 0
  have hUint_cont : Continuous U_int := continuous_timeOrderedExp (G_int.K_cont.const_smul Complex.I) 0
  have hUint_unit : ∀ u, IsUnitaryMat (U_int u) := fun u =>
    timeOrderedExp_isUnitary G_int.K_cont G_int.K_herm 0 u
  have hUint_even : ∀ u, IsParityEven (U_int u) := fun u =>
    timeOrderedExp_isParityEven (G_int.K_cont.const_smul Complex.I)
      (fun v => isParityEven_smul _ (G_int.K_even v)) 0 u
  -- Active boundary terms
  let activeBdy : Finset (Finset Site) :=
    Λ.powerset.filter fun X => G.h_active X ∧ ¬ isInt X
  -- For any active boundary term X, its blk-value and C-neighborhood inside its blk-fiber
  let bOf : Finset Site → ℤ := fun X =>
    if h : G.h_active X then (hblk X h).choose else 0
  have hbOf_spec : ∀ X, G.h_active X → ∀ x ∈ X, blk x = bOf X := by
    intro X hact; simp only [bOf, hact, ↓reduceDIte]; exact (hblk X hact).choose_spec
  let ballX : Finset Site → Finset Site := fun X =>
    Λ.filter fun z => blk z = bOf X ∧ ∃ a ∈ X, l1Dist z a ≤ C
  have hballX_sub : ∀ X, ballX X ⊆ Λ := fun X => Finset.filter_subset _ _
  have hballX_diam : ∀ X ∈ activeBdy, l1Diam (ballX X) ≤ r + 2 * C := by
    intro X hX
    have hact : G.h_active X := (Finset.mem_filter.mp hX).2.1
    rw [l1Diam_le_iff]; intro z₁ hz₁ z₂ hz₂
    obtain ⟨a₁, ha₁, hd₁⟩ := (Finset.mem_filter.mp hz₁).2.2
    obtain ⟨a₂, ha₂, hd₂⟩ := (Finset.mem_filter.mp hz₂).2.2
    have hd12 : l1Dist a₁ a₂ ≤ r := le_trans (l1Dist_le_l1Diam ha₁ ha₂) (hdiam X hact)
    have htri := le_trans (l1Dist_triangle z₁ a₁ z₂)
      (Nat.add_le_add_left (l1Dist_triangle a₁ a₂ z₂) _)
    rw [l1Dist_symm a₂ z₂] at htri
    omega
  -- Key geometric lemma: every z ∈ ballX X for X ∈ activeBdy shares the same (blk, collarIdx)
  have hballX_cell : ∀ X ∈ activeBdy, ∃ b q : ℤ, ∀ z ∈ ballX X, blk z = b ∧ collarIdx z = q := by
    intro X hX
    obtain ⟨_, hact, hnotInt⟩ := Finset.mem_filter.mp hX
    -- Extract two points x₁, x₂ ∈ X in different strips with stripIdx x₁ < stripIdx x₂
    have hex_pair : ∃ x₁ ∈ X, ∃ x₂ ∈ X, stripIdx x₁ < stripIdx x₂ := by
      unfold isInt at hnotInt
      push Not at hnotInt
      rcases hnotInt with ⟨a, ha, b, hb, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨a, ha, b, hb, hlt⟩
      · exact ⟨b, hb, a, ha, hgt⟩
    obtain ⟨x₁, hx₁, x₂, hx₂, hlt⟩ := hex_pair
    let q : ℤ := stripIdx x₂
    refine ⟨bOf X, q, fun z hz => ?_⟩
    obtain ⟨_, hblk_z, a, ha, hza⟩ := Finset.mem_filter.mp hz
    refine ⟨hblk_z, ?_⟩
    -- Prove stripIdx x₂ = stripIdx x₁ + 1 using l1Dist x₁ x₂ ≤ r < P
    have hd12 : (coord x₂ - coord x₁).natAbs ≤ r :=
      le_trans (hcoord x₂ x₁) (le_trans (l1Dist_le_l1Diam hx₂ hx₁) (hdiam X hact))
    have hdiv1 : stripIdx x₁ * (P : ℤ) ≤ coord x₁ ∧ coord x₁ < (stripIdx x₁ + 1) * (P : ℤ) := by
      refine ⟨by linarith [Int.mul_ediv_self_le (x := coord x₁) (ne_of_gt hP_pos)], ?_⟩
      have hrem := Int.emod_lt_of_pos (coord x₁) hP_pos
      have heq := Int.mul_ediv_add_emod (coord x₁) (P : ℤ)
      nlinarith
    have hdiv2 : q * (P : ℤ) ≤ coord x₂ ∧ coord x₂ < (q + 1) * (P : ℤ) := by
      refine ⟨by linarith [Int.mul_ediv_self_le (x := coord x₂) (ne_of_gt hP_pos)], ?_⟩
      have hrem := Int.emod_lt_of_pos (coord x₂) hP_pos
      have heq := Int.mul_ediv_add_emod (coord x₂) (P : ℤ)
      nlinarith
    have hq_eq : q = stripIdx x₁ + 1 := by
      have hdiff : coord x₂ - coord x₁ ≤ (r : ℤ) := by omega
      have hrP : (r : ℤ) < (P : ℤ) := by omega
      nlinarith
    have hx1_lt : coord x₁ < q * (P : ℤ) := by rw [hq_eq]; exact hdiv1.2
    have hda1 : (coord a - coord x₁).natAbs ≤ r :=
      le_trans (hcoord a x₁) (le_trans (l1Dist_le_l1Diam ha hx₁) (hdiam X hact))
    have hda2 : (coord x₂ - coord a).natAbs ≤ r :=
      le_trans (hcoord x₂ a) (le_trans (l1Dist_le_l1Diam hx₂ ha) (hdiam X hact))
    have hdz : (coord z - coord a).natAbs ≤ C := le_trans (hcoord z a) hza
    have ha_close : q * (P : ℤ) - (r : ℤ) ≤ coord a ∧ coord a ≤ q * (P : ℤ) + (r : ℤ) := by
      omega
    have hdz_lin : -(C : ℤ) ≤ coord z - coord a ∧ coord z - coord a ≤ (C : ℤ) := by omega
    have hz_band : q * (P : ℤ) ≤ coord z + 2 * (W : ℤ) ∧
        coord z + 2 * (W : ℤ) < (q + 1) * (P : ℤ) := by
      have hP4 : (P : ℤ) = 4 * (W : ℤ) := by omega
      have hW_eq : (W : ℤ) = (r : ℤ) + (C : ℤ) + 1 := by omega
      have hq1 : (q + 1) * (P : ℤ) = q * (P : ℤ) + (P : ℤ) := by ring
      constructor <;> linarith
    -- Hence (coord z + 2*W) / P = q
    show (coord z + 2 * (W : ℤ)) / (P : ℤ) = q
    have h1 : q ≤ (coord z + 2 * (W : ℤ)) / (P : ℤ) := by
      rw [Int.le_ediv_iff_mul_le hP_pos]
      linarith [hz_band.1]
    have h2 : (coord z + 2 * (W : ℤ)) / (P : ℤ) < q + 1 := by
      rw [Int.ediv_lt_iff_lt_mul hP_pos]
      linarith [hz_band.2]
    omega
  -- Localized interaction-picture terms for X ∈ activeBdy
  let O_int : Finset Site → ℝ → ClOp Λ k₀ := fun X u =>
    (U_int u)ᴴ * G.h X u * U_int u
  let O_loc : Finset Site → ℝ → ClOp Λ k₀ := fun X u =>
    carCondExp (ballX X) (O_int X u)
  have hOint_cont : ∀ X, Continuous (O_int X) := fun X =>
    ((continuous_star.comp hUint_cont).mul (G.h_cont X)).mul hUint_cont
  have hOloc_cont : ∀ X, Continuous (O_loc X) := fun X =>
    (carCondExpCLM Λ k₀ (ballX X)).continuous.comp (hOint_cont X)
  have hOint_props : ∀ X u,
      IsParityEven (O_int X u) ∧ (O_int X u).IsHermitian ∧ opNorm (O_int X u) = opNorm (G.h X u) := by
    intro X u
    refine ⟨isParityEven_mul (isParityEven_mul (isParityEven_conjTranspose (hUint_even u))
        (G.h_even X u)) (hUint_even u), ?_, ?_⟩
    · simp only [O_int, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (G.h_herm X u).eq, Matrix.mul_assoc]
    · rw [opNorm_mul_unitary _ (hUint_unit u), opNorm_unitary_mul (isUnitaryMat_conjTranspose (hUint_unit u))]
  have hOloc_props : ∀ X u,
      IsParityEven (O_loc X u) ∧ IsFermSupportedOn (ballX X) (O_loc X u) ∧
      (O_loc X u).IsHermitian ∧ opNorm (O_loc X u) ≤ opNorm (G.h X u) := by
    intro X u
    have hce := lemma_C_2_part2_carCondExp (ballX X) (ballX X) (ballX X) (O_int X u) (hOint_props X u).1
    refine ⟨hce.2.1, hce.2.2.1, hce.2.2.2.1 (hOint_props X u).2.1, ?_⟩
    rw [← (hOint_props X u).2.2]
    exact hce.2.2.2.2.1
  -- Group localized boundary terms by their support S = ballX X
  let fiber : Finset Site → Finset (Finset Site) := fun S =>
    activeBdy.filter fun X => ballX X = S
  let G_bdy : TimeDepEvenFermGen Λ k₀ :=
    { h := fun S u => ∑ X ∈ fiber S, O_loc X u
      h_cont := fun S => my_continuous_finset_sum _ _ fun X _ => hOloc_cont X
      h_supp := fun S u => Submodule.sum_mem _ fun X hX => by
        rw [← (Finset.mem_filter.mp hX).2]; exact (hOloc_props X u).2.1
      h_herm := fun S u => by
        simp only [Matrix.IsHermitian, Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun X _ => (hOloc_props X u).2.2.1.eq
      h_even := fun S u => isParityEven_sum _ _ fun X _ => (hOloc_props X u).1
      h_active := fun S => (fiber S).Nonempty
      h_inactive := fun S hna u => by
        rw [Finset.not_nonempty_iff_eq_empty.mp hna, Finset.sum_empty]
      h_sub := fun S hna => by
        obtain ⟨X, hX⟩ := hna
        rw [← (Finset.mem_filter.mp hX).2]
        exact hballX_sub X }
  let w_bdy : Finset Site → ℝ := fun S => ∑ X ∈ fiber S, w X
  have hbi_fiber : Λ.powerset.biUnion fiber = activeBdy := by
    ext X; simp only [Finset.mem_biUnion, Finset.mem_powerset, fiber, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hX, _⟩; exact hX
    · intro hX; exact ⟨ballX X, hballX_sub X, hX, rfl⟩
  have hdisj_fiber : Set.PairwiseDisjoint (Λ.powerset : Set (Finset Site)) fiber := by
    intro S₁ _ S₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro X h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hGbdy_K : ∀ u : ℝ, G_bdy.K u = ∑ X ∈ activeBdy, O_loc X u := by
    intro u
    unfold TimeDepEvenFermGen.K
    dsimp only [G_bdy]
    rw [← Finset.sum_biUnion hdisj_fiber, hbi_fiber]
  -- Reachability bound for G_int starting from X ∈ activeBdy
  have hreach_Gint : ∀ X ∈ activeBdy, ∀ k z,
      G_int.Reachable X k z → blk z = bOf X ∧ ∃ a ∈ X, l1Dist z a ≤ k * r := by
    intro X hX k z hr
    have hactX : G.h_active X := (Finset.mem_filter.mp hX).2.1
    induction hr with
    | base hx => exact ⟨hbOf_spec X hactX _ hx, _, hx, by simp [l1Dist_self]⟩
    | @step m x y Y _ hYact hxY hyY ih =>
      obtain ⟨hblk_x, a, ha, hxa⟩ := ih
      obtain ⟨bY, hbY⟩ := hblk Y hYact.1
      have hblk_y : blk y = bOf X := by
        rw [hbY y hyY, ← hbY x hxY, hblk_x]
      have hdxy : l1Dist y x ≤ r := le_trans (l1Dist_le_l1Diam hyY hxY) (hdiam Y hYact.1)
      have hdya : l1Dist y a ≤ (m + 1) * r := by
        have htri := l1Dist_triangle y x a
        nlinarith
      exact ⟨hblk_y, a, ha, hdya⟩
  have hDist_Gint : ∀ X ∈ activeBdy, ∀ k < l_cut, ∀ z ∈ Λ \ ballX X,
      ¬ G_int.Reachable X k z := by
    intro X hX k hk z hz hr
    obtain ⟨hblk_z, a, ha, hza⟩ := hreach_Gint X hX k z hr
    have hzΛ : z ∈ Λ := (Finset.mem_sdiff.mp hz).1
    have hzn : z ∉ ballX X := (Finset.mem_sdiff.mp hz).2
    have hleC : l1Dist z a ≤ C := le_trans hza (Nat.mul_le_mul_right r (le_of_lt hk))
    exact hzn (Finset.mem_filter.mpr ⟨hzΛ, hblk_z, a, ha, hleC⟩)
  -- Per-term LR bound via lemma_C_2_timedep_even_lr_ce (lam = 1)
  let χ : ℝ := (((2 * r + 1) ^ 2 : ℕ) : ℝ) * J_site
  have hχ0 : 0 ≤ χ := by positivity
  have hGint_w : ∀ Y ∈ Λ.powerset, ∀ u ∈ Set.uIcc (0 : ℝ) 1, opNorm (G_int.h Y u) ≤ w Y := by
    intro Y hY u hu
    dsimp only [G_int]
    split_ifs
    · exact hw Y hY u hu
    · simp only [opNorm, norm_zero]; exact hw0 Y
  have hLR_X : ∀ X ∈ activeBdy, ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      opNorm (O_int X u - O_loc X u) ≤
        2 * w X * Real.exp (2 * Real.exp 1 * χ - (l_cut : ℝ)) := by
    intro X hX u hu
    have hXpow : X ∈ Λ.powerset := (Finset.mem_filter.mp hX).1
    have hXact : G.h_active X := (Finset.mem_filter.mp hX).2.1
    have hsub_uIcc : Set.uIcc (0 : ℝ) u ⊆ Set.uIcc (0 : ℝ) 1 :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc hu
    have hce := lemma_C_2_timedep_even_lr_ce (s₀ := 0) (t := u) G_int w (G.h X u)
      hχ0 hw0 (fun Y hY v hv => hGint_w Y hY v (hsub_uIcc hv))
      (G.h_supp X u) (G.h_even X u)
      (overlap_bound_of_site_weight w hw0 hJ (hdiam X hXact) hsite)
      (fun Y _ hYact => overlap_bound_of_site_weight w hw0 hJ (hdiam Y hYact.1) hsite)
      (hDist_Gint X hX) 1
    have hu01 : 0 ≤ u ∧ u ≤ 1 := by rwa [Set.uIcc_of_le zero_le_one] at hu
    have habs : |u - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hu01.1]; exact hu01.2
    have hexp_le : Real.exp (2 * Real.exp 1 * χ * |u - 0| - 1 * (l_cut : ℝ)) ≤
        Real.exp (2 * Real.exp 1 * χ - (l_cut : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hpos : 0 ≤ 2 * Real.exp 1 * χ := by positivity
      nlinarith
    have hwX : opNorm (G.h X u) ≤ w X := hw X hXpow u hu
    calc opNorm (O_int X u - O_loc X u)
        ≤ 2 * opNorm (G.h X u) * Real.exp (2 * Real.exp 1 * χ * |u - 0| - 1 * (l_cut : ℝ)) := hce
      _ ≤ 2 * w X * Real.exp (2 * Real.exp 1 * χ - (l_cut : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hwX zero_le_two) hexp_le
            (le_of_lt (Real.exp_pos _)) (mul_nonneg zero_le_two (hw0 X))
  -- Package all assertions
  refine ⟨G_int, G_bdy, w_bdy, ?_, ?_, hGint_w, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hact; exact hdiam X hact.1
  · intro X hact
    obtain ⟨b, hb⟩ := hblk X hact.1
    by_cases hne : X.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      exact ⟨b, stripIdx x₀, fun x hx => ⟨hb x hx, hact.2 x hx x₀ hx₀⟩⟩
    · exact ⟨b, 0, fun x hx => absurd ⟨x, hx⟩ hne⟩
  · intro S hact
    obtain ⟨X, hX⟩ := hact
    have hmem := Finset.mem_filter.mp hX
    rw [← hmem.2]
    exact hballX_diam X hmem.1
  · intro S hact
    obtain ⟨X, hX⟩ := hact
    have hmem := Finset.mem_filter.mp hX
    rw [← hmem.2]
    exact hballX_cell X hmem.1
  · intro S; exact Finset.sum_nonneg fun X _ => hw0 X
  · intro S _ u hu
    calc opNorm (G_bdy.h S u)
        ≤ ∑ X ∈ fiber S, opNorm (O_loc X u) := norm_sum_le _ _
      _ ≤ ∑ X ∈ fiber S, w X := Finset.sum_le_sum fun X hX =>
          le_trans (hOloc_props X u).2.2.2 (hw X (Finset.mem_filter.mp (Finset.mem_filter.mp hX).1).1 u hu)
  · intro z hz
    -- Site-incidence bound for w_bdy at z ∈ Λ
    have hsum_eq : ∑ S ∈ Λ.powerset.filter (fun S => z ∈ S), w_bdy S =
        ∑ X ∈ activeBdy.filter (fun X => z ∈ ballX X), w X := by
      unfold w_bdy
      have hdisj_sub : Set.PairwiseDisjoint (↑(Λ.powerset.filter fun S => z ∈ S) : Set (Finset Site)) fiber :=
        hdisj_fiber.subset fun S hS => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hS)).1
      rw [← Finset.sum_biUnion hdisj_sub]
      congr 1
      ext X
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, fiber]
      constructor
      · rintro ⟨S, ⟨_, hzS⟩, hX, rfl⟩; exact ⟨hX, hzS⟩
      · rintro ⟨hX, hzX⟩; exact ⟨ballX X, ⟨hballX_sub X, hzX⟩, hX, rfl⟩
    rw [hsum_eq]
    have hsub : activeBdy.filter (fun X => z ∈ ballX X) ⊆
        (l1Ball Λ C z).biUnion (fun a => Λ.powerset.filter (fun X => a ∈ X)) := by
      intro X hX
      obtain ⟨hXbdy, hzb⟩ := Finset.mem_filter.mp hX
      have hXpow : X ∈ Λ.powerset := (Finset.mem_filter.mp hXbdy).1
      obtain ⟨_, _, a, haX, hza⟩ := Finset.mem_filter.mp hzb
      have haΛ : a ∈ Λ := Finset.mem_powerset.mp hXpow haX
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨haΛ, hza⟩,
        Finset.mem_filter.mpr ⟨hXpow, haX⟩⟩
    calc ∑ X ∈ activeBdy.filter (fun X => z ∈ ballX X), w X
        ≤ ∑ X ∈ (l1Ball Λ C z).biUnion (fun a => Λ.powerset.filter (fun X => a ∈ X)), w X :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun X _ _ => hw0 X
      _ ≤ ∑ a ∈ l1Ball Λ C z, ∑ X ∈ Λ.powerset.filter (fun X => a ∈ X), w X :=
          sum_biUnion_le_of_nonneg _ _ w hw0
      _ ≤ ∑ _ ∈ l1Ball Λ C z, J_site :=
          Finset.sum_le_sum fun a ha => hsite a (Finset.mem_filter.mp ha).1
      _ = ((l1Ball Λ C z).card : ℝ) * J_site := by simp
      _ ≤ (((2 * C + 1) ^ 2 : ℕ) : ℝ) * J_site :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_l1Ball_le Λ C z) hJ
  · unfold w_bdy
    rw [← Finset.sum_biUnion hdisj_fiber, hbi_fiber]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun X _ _ => hw0 X) htot
  · -- Operator-norm approximation error via interaction picture + Duhamel
    let K_bdy_raw : ℝ → ClOp Λ k₀ := fun u => ∑ X ∈ activeBdy, G.h X u
    have hKbdy_cont : Continuous K_bdy_raw :=
      my_continuous_finset_sum _ _ fun X _ => G.h_cont X
    have hK_split : ∀ u : ℝ, Complex.I • G.K u = Complex.I • G_int.K u + Complex.I • K_bdy_raw u := by
      intro u
      rw [← smul_add]; congr 1
      unfold TimeDepEvenFermGen.K K_bdy_raw
      dsimp only [G_int]
      have h1 := Finset.sum_filter_add_sum_filter_not Λ.powerset isInt (fun X => G.h X u)
      rw [← h1]
      congr 1
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      · symm
        refine Finset.sum_subset ?_ ?_
        · intro X hX; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hX).1, (Finset.mem_filter.mp hX).2.2⟩
        · intro X hX hnot
          have hmem := Finset.mem_filter.mp hX
          have hna : ¬ G.h_active X := fun ha =>
            hnot (Finset.mem_filter.mpr ⟨hmem.1, ha, hmem.2⟩)
          exact G.h_inactive X hna u
    let D_exact : ℝ → ClOp Λ k₀ := fun u =>
      timeOrderedExp (fun v => Complex.I • G_int.K v) u 0 * (Complex.I • K_bdy_raw u) * U_int u
    have hIGint_cont : Continuous (fun v : ℝ => Complex.I • G_int.K v) :=
      G_int.K_cont.const_smul Complex.I
    have hIGbdy_cont : Continuous (fun v : ℝ => Complex.I • G_bdy.K v) :=
      G_bdy.K_cont.const_smul Complex.I
    have hD_exact_eq : ∀ u : ℝ, D_exact u = Complex.I • ∑ X ∈ activeBdy, O_int X u := by
      intro u
      have hinv : timeOrderedExp (fun v => Complex.I • G_int.K v) u 0 = (U_int u)ᴴ := by
        have h1 : U_int u * timeOrderedExp (fun v => Complex.I • G_int.K v) u 0 = 1 :=
          timeOrderedExp_mul_inv hIGint_cont 0 u
        have h2 := hUint_unit u
        calc timeOrderedExp (fun v => Complex.I • G_int.K v) u 0
            = ((U_int u)ᴴ * U_int u) * timeOrderedExp (fun v => Complex.I • G_int.K v) u 0 := by
              rw [h2, Matrix.one_mul]
          _ = (U_int u)ᴴ * (U_int u * timeOrderedExp (fun v => Complex.I • G_int.K v) u 0) :=
              Matrix.mul_assoc _ _ _
          _ = (U_int u)ᴴ := by rw [h1, Matrix.mul_one]
      change timeOrderedExp (fun v => Complex.I • G_int.K v) u 0 * (Complex.I • K_bdy_raw u) * U_int u = _
      rw [hinv, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      dsimp only [K_bdy_raw, O_int]
      rw [Matrix.mul_sum, Matrix.sum_mul]
    have hD_exact_cont : Continuous D_exact := by
      rw [show D_exact = fun u => Complex.I • ∑ X ∈ activeBdy, O_int X u from funext hD_exact_eq]
      exact (my_continuous_finset_sum _ _ fun X _ => hOint_cont X).const_smul Complex.I
    have hD_exact_unit : ∀ s₁ s₂, IsUnitaryMat (timeOrderedExp D_exact s₁ s₂) := by
      intro s₁ s₂
      have hherm : ∀ u, (∑ X ∈ activeBdy, O_int X u).IsHermitian := fun u => by
        simp only [Matrix.IsHermitian, Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun X _ => (hOint_props X u).2.1.eq
      have hfun : D_exact = fun u => Complex.I • ∑ X ∈ activeBdy, O_int X u := funext hD_exact_eq
      rw [hfun]
      exact timeOrderedExp_isUnitary
        (my_continuous_finset_sum _ _ fun X _ => hOint_cont X) hherm s₁ s₂
    have hGbdy_unit : ∀ s₁ s₂, IsUnitaryMat (timeOrderedExp (fun u => Complex.I • G_bdy.K u) s₁ s₂) :=
      fun s₁ s₂ => timeOrderedExp_isUnitary G_bdy.K_cont G_bdy.K_herm s₁ s₂
    have hinter : timeOrderedExp (fun u => Complex.I • G.K u) 0 1 =
        U_int 1 * timeOrderedExp D_exact 0 1 := by
      have hfun : (fun u => Complex.I • G.K u) =
          fun u => Complex.I • G_int.K u + Complex.I • K_bdy_raw u := funext hK_split
      rw [hfun]
      exact timeOrderedExp_add_interaction hIGint_cont (hKbdy_cont.const_smul Complex.I) 0 1
    rw [hinter, ← Matrix.mul_sub, opNorm_unitary_mul (hUint_unit 1),
      timeOrderedExp_sub_duhamel hD_exact_cont hIGbdy_cont 0 1]
    have hbd_pt : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        opNorm (timeOrderedExp D_exact u 1 * (D_exact u - Complex.I • G_bdy.K u) *
          timeOrderedExp (fun v => Complex.I • G_bdy.K v) 0 u) ≤
        2 * M * Real.exp (2 * Real.exp 1 * χ - (l_cut : ℝ)) := by
      intro u hu
      rw [opNorm_mul_unitary _ (hGbdy_unit 0 u), opNorm_unitary_mul (hD_exact_unit u 1),
        hD_exact_eq u, hGbdy_K u, ← smul_sub]
      have hI : opNorm (Complex.I • (∑ X ∈ activeBdy, O_int X u - ∑ X ∈ activeBdy, O_loc X u)) =
          opNorm (∑ X ∈ activeBdy, (O_int X u - O_loc X u)) := by
        rw [← Finset.sum_sub_distrib]
        change ‖Complex.I • _‖ = ‖_‖
        rw [norm_smul, Complex.norm_I, one_mul]
      rw [hI]
      calc opNorm (∑ X ∈ activeBdy, (O_int X u - O_loc X u))
          ≤ ∑ X ∈ activeBdy, opNorm (O_int X u - O_loc X u) := norm_sum_le _ _
        _ ≤ ∑ X ∈ activeBdy, 2 * w X * Real.exp (2 * Real.exp 1 * χ - (l_cut : ℝ)) :=
            Finset.sum_le_sum fun X hX => hLR_X X hX u hu
        _ = 2 * (∑ X ∈ activeBdy, w X) * Real.exp (2 * Real.exp 1 * χ - (l_cut : ℝ)) := by
            rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ 2 * (∑ X ∈ Λ.powerset, w X) * Real.exp (2 * Real.exp 1 * χ - (l_cut : ℝ)) := by
            have hsub : activeBdy ⊆ Λ.powerset := Finset.filter_subset _ _
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun X _ _ => hw0 X))
              zero_le_two) (Real.exp_pos _).le
        _ ≤ 2 * M * Real.exp (2 * Real.exp 1 * χ - (l_cut : ℝ)) := by gcongr
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := 2 * M * Real.exp (2 * Real.exp 1 * χ - (l_cut : ℝ)))
      fun u hu => hbd_pt u (Set.uIoc_subset_uIcc hu)
    simpa only [opNorm, χ, sub_zero, abs_one, mul_one] using hnorm

/-- **2D 4-Layer CAR Blocking Theorem:**
Applies `car_blocking_1d` first vertically (`Prod.fst`) and then horizontally (`Prod.snd`) to
both the vertical-strip and vertical-collar generators, compiling
`timeOrderedExp (fun s => I • G.K s) 0 1` into 4 `FermCircuitLayer`s of disjoint parity-even
gates with explicit range and operator-norm error bounds. -/
theorem car_blocking_2d_four_layers {Λ : Finset Site} {k₀ r l₁ l₂a l₂b : ℕ} {J_site M : ℝ}
    (hΛ_ne : Λ.Nonempty)
    (G : TimeDepEvenFermGen Λ k₀) (w : Finset Site → ℝ)
    (hJ : 0 ≤ J_site) (hM : 0 ≤ M) (hl₁ : 1 ≤ l₁) (hl₂a : 1 ≤ l₂a) (hl₂b : 1 ≤ l₂b)
    (hdiam : ∀ X, G.h_active X → l1Diam X ≤ r)
    (hw0 : ∀ X, 0 ≤ w X)
    (hw : ∀ X ∈ Λ.powerset, ∀ u ∈ Set.uIcc (0 : ℝ) 1, opNorm (G.h X u) ≤ w X)
    (hsite : ∀ x ∈ Λ, ∑ X ∈ Λ.powerset.filter (fun X => x ∈ X), w X ≤ J_site)
    (htot : ∑ X ∈ Λ.powerset, w X ≤ M) :
    let C₁ : ℕ := l₁ * r
    let P₁ : ℕ := 4 * (r + C₁ + 1)
    let r₂ : ℕ := r + 2 * C₁
    let J₂ : ℝ := (((2 * C₁ + 1) ^ 2 : ℕ) : ℝ) * J_site
    let P₂a : ℕ := 4 * (r + l₂a * r + 1)
    let P₂b : ℕ := 4 * (r₂ + l₂b * r₂ + 1)
    let χ₁ : ℝ := (((2 * r + 1) ^ 2 : ℕ) : ℝ) * J_site
    let χ₂ : ℝ := (((2 * r₂ + 1) ^ 2 : ℕ) : ℝ) * J₂
    ∃ layers : List (FermCircuitLayer Λ k₀),
      fermCircuitRange layers = 2 * (P₁ + P₂a) + 2 * (P₁ + P₂b) ∧
      opNorm (timeOrderedExp (fun u => Complex.I • G.K u) 0 1 - fermCircuitUnitary layers) ≤
        2 * M * (Real.exp (2 * Real.exp 1 * χ₁ - (l₁ : ℝ)) +
                 Real.exp (2 * Real.exp 1 * χ₁ - (l₂a : ℝ)) +
                 Real.exp (2 * Real.exp 1 * χ₂ - (l₂b : ℝ))) := by
  intro C₁ P₁ r₂ J₂ P₂a P₂b χ₁ χ₂
  have hfst_lip : ∀ x y : Site, (x.1 - y.1).natAbs ≤ l1Dist x y := fun x y => by
    unfold l1Dist; omega
  have hsnd_lip : ∀ x y : Site, (x.2 - y.2).natAbs ≤ l1Dist x y := fun x y => by
    unfold l1Dist; omega
  -- Helper: two points with identical ediv by P > 0 satisfy |a - b| ≤ P
  have hed_spread : ∀ (a b : ℤ) (P : ℕ), 0 < P → a / (P : ℤ) = b / (P : ℤ) →
      (a - b).natAbs ≤ P := by
    intro a b P hP hdiv
    have hP' : (0 : ℤ) < (P : ℤ) := by exact_mod_cast hP
    have ha1 : a / (P : ℤ) * (P : ℤ) ≤ a := by
      linarith [Int.mul_ediv_self_le (x := a) (ne_of_gt hP')]
    have ha2 : a < (a / (P : ℤ) + 1) * (P : ℤ) := by
      have := Int.emod_lt_of_pos a hP'; have := Int.mul_ediv_add_emod a (P : ℤ); nlinarith
    have hb1 : b / (P : ℤ) * (P : ℤ) ≤ b := by
      linarith [Int.mul_ediv_self_le (x := b) (ne_of_gt hP')]
    have hb2 : b < (b / (P : ℤ) + 1) * (P : ℤ) := by
      have := Int.emod_lt_of_pos b hP'; have := Int.mul_ediv_add_emod b (P : ℤ); nlinarith
    rw [hdiv] at ha1 ha2
    have hlin : -(P : ℤ) ≤ a - b ∧ a - b ≤ (P : ℤ) := by
      have hq1 : (b / (P : ℤ) + 1) * (P : ℤ) = b / (P : ℤ) * (P : ℤ) + (P : ℤ) := by ring
      constructor <;> linarith
    omega
  -- Pass 1: Vertical cuts along Prod.fst
  obtain ⟨G_vs, G_vc, w_vc, hvs_diam, hvs_blk, hvs_w, hvc_diam, hvc_blk, hvc_w0, hvc_w,
      hvc_site, hvc_tot, herr1⟩ :=
    car_blocking_1d G w Prod.fst (fun _ => 0) hfst_lip hJ hM hl₁ hdiam
      (fun _ _ => ⟨0, fun _ _ => rfl⟩) hw0 hw hsite htot
  let vStrip : Site → ℤ := fun x => x.1 / (P₁ : ℤ)
  let vCollar : Site → ℤ := fun x => (x.1 + 2 * ((r + C₁ + 1 : ℕ) : ℤ)) / (P₁ : ℤ)
  -- Pass 2a: Horizontal cuts along Prod.snd on G_vs (respecting vStrip)
  obtain ⟨G_vshs, G_vshc, _, _, hvshs_cell, _, _, hvshc_cell, _, _, _, _, herr2a⟩ :=
    car_blocking_1d G_vs w Prod.snd vStrip hsnd_lip hJ hM hl₂a hvs_diam
      (fun X hX => by obtain ⟨_, q, hq⟩ := hvs_blk X hX; exact ⟨q, fun x hx => (hq x hx).2⟩)
      hw0 hvs_w hsite htot
  -- Pass 2b: Horizontal cuts along Prod.snd on G_vc (respecting vCollar)
  have hJ₂ : 0 ≤ J₂ := by positivity
  obtain ⟨G_vchs, G_vchc, _, _, hvchs_cell, _, _, hvchc_cell, _, _, _, _, herr2b⟩ :=
    car_blocking_1d G_vc w_vc Prod.snd vCollar hsnd_lip hJ₂ hM hl₂b hvc_diam
      (fun X hX => by obtain ⟨_, q, hq⟩ := hvc_blk X hX; exact ⟨q, fun x hx => (hq x hx).2⟩)
      hvc_w0 hvc_w hvc_site hvc_tot
  -- Compile each of the 4 decoupled generators into a single FermCircuitLayer
  have hP₁_pos : 0 < P₁ := by omega
  have hP₂a_pos : 0 < P₂a := by omega
  have hP₂b_pos : 0 < P₂b := by omega
  let hStripA : Site → ℤ := fun x => x.2 / (P₂a : ℤ)
  let hCollarA : Site → ℤ := fun x => (x.2 + 2 * ((r + l₂a * r + 1 : ℕ) : ℤ)) / (P₂a : ℤ)
  let hStripB : Site → ℤ := fun x => x.2 / (P₂b : ℤ)
  let hCollarB : Site → ℤ := fun x => (x.2 + 2 * ((r₂ + l₂b * r₂ + 1 : ℕ) : ℤ)) / (P₂b : ℤ)
  have hcell_diam : ∀ (f₁ f₂ : Site → ℤ) (s₁ s₂ : ℤ) (Q₁ Q₂ : ℕ),
      0 < Q₁ → 0 < Q₂ →
      (∀ x, f₁ x = (x.1 + s₁) / (Q₁ : ℤ)) →
      (∀ x, f₂ x = (x.2 + s₂) / (Q₂ : ℤ)) →
      ∀ c : ℤ × ℤ, l1Diam (Λ.filter fun x => (f₁ x, f₂ x) = c) ≤ Q₁ + Q₂ := by
    intro f₁ f₂ s₁ s₂ Q₁ Q₂ hQ₁ hQ₂ hf₁ hf₂ c
    rw [l1Diam_le_iff]; intro x hx y hy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have h1 : (x.1 + s₁) / (Q₁ : ℤ) = (y.1 + s₁) / (Q₁ : ℤ) := by
      rw [← hf₁ x, ← hf₁ y, (Prod.mk.inj (hx'.trans hy'.symm)).1]
    have h2 : (x.2 + s₂) / (Q₂ : ℤ) = (y.2 + s₂) / (Q₂ : ℤ) := by
      rw [← hf₂ x, ← hf₂ y, (Prod.mk.inj (hx'.trans hy'.symm)).2]
    have d1 : (x.1 - y.1).natAbs ≤ Q₁ := by
      simpa [sub_eq_add_neg] using hed_spread (x.1 + s₁) (y.1 + s₁) Q₁ hQ₁ h1
    have d2 : (x.2 - y.2).natAbs ≤ Q₂ := by
      simpa [sub_eq_add_neg] using hed_spread (x.2 + s₂) (y.2 + s₂) Q₂ hQ₂ h2
    unfold l1Dist; omega
  obtain ⟨L1, hL1_d, hL1_u⟩ := block_gen_to_circuit_layer hΛ_ne G_vshs (fun x => (vStrip x, hStripA x))
    (fun X hX => by obtain ⟨b, q, hbq⟩ := hvshs_cell X hX; exact ⟨(b, q), fun x hx => Prod.ext (hbq x hx).1 (hbq x hx).2⟩)
    (hcell_diam vStrip hStripA 0 0 P₁ P₂a hP₁_pos hP₂a_pos (fun _ => by simp [vStrip]) (fun _ => by simp [hStripA]))
  obtain ⟨L2, hL2_d, hL2_u⟩ := block_gen_to_circuit_layer hΛ_ne G_vshc (fun x => (vStrip x, hCollarA x))
    (fun X hX => by obtain ⟨b, q, hbq⟩ := hvshc_cell X hX; exact ⟨(b, q), fun x hx => Prod.ext (hbq x hx).1 (hbq x hx).2⟩)
    (hcell_diam vStrip hCollarA 0 _ P₁ P₂a hP₁_pos hP₂a_pos (fun _ => by simp [vStrip]) (fun _ => rfl))
  obtain ⟨L3, hL3_d, hL3_u⟩ := block_gen_to_circuit_layer hΛ_ne G_vchs (fun x => (vCollar x, hStripB x))
    (fun X hX => by obtain ⟨b, q, hbq⟩ := hvchs_cell X hX; exact ⟨(b, q), fun x hx => Prod.ext (hbq x hx).1 (hbq x hx).2⟩)
    (hcell_diam vCollar hStripB _ 0 P₁ P₂b hP₁_pos hP₂b_pos (fun _ => rfl) (fun _ => by simp [hStripB]))
  obtain ⟨L4, hL4_d, hL4_u⟩ := block_gen_to_circuit_layer hΛ_ne G_vchc (fun x => (vCollar x, hCollarB x))
    (fun X hX => by obtain ⟨b, q, hbq⟩ := hvchc_cell X hX; exact ⟨(b, q), fun x hx => Prod.ext (hbq x hx).1 (hbq x hx).2⟩)
    (hcell_diam vCollar hCollarB _ _ P₁ P₂b hP₁_pos hP₂b_pos (fun _ => rfl) (fun _ => rfl))
  refine ⟨[L1, L2, L3, L4], ?_, ?_⟩
  · simp only [fermCircuitRange, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hL1_d, hL2_d, hL3_d, hL4_d]
    omega
  · let U := timeOrderedExp (fun u => Complex.I • G.K u) 0 1
    let U_vs := timeOrderedExp (fun u => Complex.I • G_vs.K u) 0 1
    let U_vc := timeOrderedExp (fun u => Complex.I • G_vc.K u) 0 1
    let U_2a := L1.unitary * L2.unitary
    let U_2b := L3.unitary * L4.unitary
    have hUvc_unit : IsUnitaryMat U_vc := timeOrderedExp_isUnitary G_vc.K_cont G_vc.K_herm 0 1
    have hU2a_unit : IsUnitaryMat U_2a := isUnitaryMat_mul L1.unitary_isUnitary L2.unitary_isUnitary
    have hcirc : fermCircuitUnitary [L1, L2, L3, L4] = U_2a * U_2b := by
      simp only [fermCircuitUnitary, List.foldr_cons, List.foldr_nil, Matrix.mul_one, U_2a, U_2b,
        Matrix.mul_assoc]
    rw [hcirc]
    have hsplit : U - U_2a * U_2b =
        (U - U_vs * U_vc) + ((U_vs - U_2a) * U_vc + U_2a * (U_vc - U_2b)) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    have he1 : opNorm (U - U_vs * U_vc) ≤ 2 * M * Real.exp (2 * Real.exp 1 * χ₁ - (l₁ : ℝ)) := herr1
    have he2 : opNorm ((U_vs - U_2a) * U_vc) ≤ 2 * M * Real.exp (2 * Real.exp 1 * χ₁ - (l₂a : ℝ)) := by
      rw [opNorm_mul_unitary _ hUvc_unit]
      change opNorm (U_vs - L1.unitary * L2.unitary) ≤ _
      rw [hL1_u, hL2_u]; exact herr2a
    have he3 : opNorm (U_2a * (U_vc - U_2b)) ≤ 2 * M * Real.exp (2 * Real.exp 1 * χ₂ - (l₂b : ℝ)) := by
      rw [opNorm_unitary_mul hU2a_unit]
      change opNorm (U_vc - L3.unitary * L4.unitary) ≤ _
      rw [hL3_u, hL4_u]; exact herr2b
    have htri : opNorm (U - U_2a * U_2b) ≤
        opNorm (U - U_vs * U_vc) + opNorm ((U_vs - U_2a) * U_vc) + opNorm (U_2a * (U_vc - U_2b)) := by
      rw [hsplit]
      have h1 := norm_add_le (U - U_vs * U_vc) ((U_vs - U_2a) * U_vc + U_2a * (U_vc - U_2b))
      have h2 := norm_add_le ((U_vs - U_2a) * U_vc) (U_2a * (U_vc - U_2b))
      change opNorm _ ≤ opNorm _ + opNorm _ at h1
      change opNorm _ ≤ opNorm _ + opNorm _ at h2
      linarith
    linarith

/-! ## 3. 1-Layer Parity-Even Householder Preparation of `wordInitPureState word` -/

private lemma liftMode_inj_ba {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) :
    Function.Injective (liftMode (k₀ := k₀) hS) := by
  intro a b h
  rcases a with ⟨⟨⟨ax, hax⟩, ai⟩, ab⟩; rcases b with ⟨⟨⟨bx, hbx⟩, bi⟩, bb⟩
  simp only [liftMode, Prod.mk.injEq, Subtype.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl

private lemma liftModes_inj_ba {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) :
    Function.Injective (liftModes (k₀ := k₀) hS) :=
  Finset.image_injective (liftMode_inj_ba hS)

lemma restrictFermOp_embedFerm_ba {Λ S : Finset Site} {k₀ : ℕ}
    (hS : S ⊆ Λ) (A : ClOp S k₀) :
    restrictFermOp hS (embedFerm hS A) = A := by
  conv_rhs => rw [clOp_monomial_expansion A]
  unfold restrictFermOp
  rw [show ((2 : ℂ) ^ (k₀ * Λ.card))⁻¹ •
      ∑ I ∈ (Finset.univ : Finset (MajoranaIdx S k₀)).powerset,
        ((majoranaMonomial (liftModes hS I))ᴴ * embedFerm hS A).trace • majoranaMonomial I =
      ((2 : ℂ) ^ (k₀ * S.card))⁻¹ •
      ∑ I ∈ (Finset.univ : Finset (MajoranaIdx S k₀)).powerset,
        ((majoranaMonomial I)ᴴ * A).trace • majoranaMonomial I from by
    rw [Finset.smul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro I _
    rw [smul_smul, smul_smul]
    congr 1
    have htr : ((majoranaMonomial (liftModes hS I))ᴴ * embedFerm hS A).trace =
        (2 : ℂ) ^ (k₀ * Λ.card) * ((2 : ℂ) ^ (k₀ * S.card))⁻¹ * ((majoranaMonomial I)ᴴ * A).trace := by
      unfold embedFerm
      rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum]
      simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      rw [Finset.sum_eq_single I]
      · rw [majoranaMonomial_trace_ortho]; simp only [↓reduceIte]; ring
      · intro J _ hJI
        have hne : liftModes hS I ≠ liftModes hS J := fun h => hJI (liftModes_inj_ba hS h).symm
        rw [majoranaMonomial_trace_ortho]; simp [hne]
      · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ I)) h
    rw [htr]
    have hne : (2 : ℂ) ^ (k₀ * Λ.card) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp]

lemma embedFerm_restrictFermOp_ba {Λ S : Finset Site} {k₀ : ℕ}
    (hS : S ⊆ Λ) {X : ClOp Λ k₀} (hSupp : IsFermSupportedOn S X) :
    embedFerm hS (restrictFermOp hS X) = X := by
  have htr_zero_out : ∀ J : Finset (MajoranaIdx Λ k₀), ¬ J ⊆ modesOf Λ k₀ S →
      ((majoranaMonomial J)ᴴ * X).trace = 0 := by
    intro J hJ
    induction hSupp using Submodule.span_induction with
    | mem Y hY =>
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hY) with ⟨I, hI, rfl⟩
      rw [majoranaMonomial_trace_ortho]
      have hne : J ≠ I := fun heq => hJ (heq ▸ Finset.mem_powerset.mp hI)
      simp [hne]
    | zero => simp
    | add A B _ _ ih1 ih2 => rw [Matrix.mul_add, Matrix.trace_add, ih1, ih2, add_zero]
    | smul c A _ ih => rw [Matrix.mul_smul, Matrix.trace_smul, ih, smul_zero]
  conv_rhs => rw [clOp_monomial_expansion X]
  unfold embedFerm restrictFermOp
  rw [Finset.smul_sum]
  have hcoef : ∀ I ∈ (Finset.univ : Finset (MajoranaIdx S k₀)).powerset,
      ((majoranaMonomial I)ᴴ *
        (((2 : ℂ) ^ (k₀ * Λ.card))⁻¹ •
          ∑ J ∈ (Finset.univ : Finset (MajoranaIdx S k₀)).powerset,
            ((majoranaMonomial (liftModes hS J))ᴴ * X).trace • majoranaMonomial J)).trace =
      ((2 : ℂ) ^ (k₀ * Λ.card))⁻¹ * (2 : ℂ) ^ (k₀ * S.card) *
        ((majoranaMonomial (liftModes hS I))ᴴ * X).trace := by
    intro I _
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum]
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [Finset.sum_eq_single I]
    · rw [majoranaMonomial_trace_ortho]; simp only [↓reduceIte]; ring
    · intro J _ hJI
      rw [majoranaMonomial_trace_ortho]; simp [hJI.symm]
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ I)) h
  have h1 : ((2 : ℂ) ^ (k₀ * S.card))⁻¹ •
      ∑ I ∈ (Finset.univ : Finset (MajoranaIdx S k₀)).powerset,
        ((majoranaMonomial I)ᴴ *
          (((2 : ℂ) ^ (k₀ * Λ.card))⁻¹ •
            ∑ J ∈ (Finset.univ : Finset (MajoranaIdx S k₀)).powerset,
              ((majoranaMonomial (liftModes hS J))ᴴ * X).trace • majoranaMonomial J)).trace •
          majoranaMonomial (liftModes hS I) =
      ∑ I ∈ (Finset.univ : Finset (MajoranaIdx S k₀)).powerset,
        (((2 : ℂ) ^ (k₀ * Λ.card))⁻¹ * ((majoranaMonomial (liftModes hS I))ᴴ * X).trace) •
          majoranaMonomial (liftModes hS I) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro I hI
    rw [hcoef I hI, smul_smul]
    congr 1
    have hne : (2 : ℂ) ^ (k₀ * S.card) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  rw [← Finset.smul_sum, h1, Finset.smul_sum]
  simp_rw [smul_smul]
  rw [show ∑ I ∈ (Finset.univ : Finset (MajoranaIdx Λ k₀)).powerset,
        (((2 : ℂ) ^ (k₀ * Λ.card))⁻¹ * ((majoranaMonomial I)ᴴ * X).trace) • majoranaMonomial I =
      ∑ I ∈ (modesOf Λ k₀ S).powerset,
        (((2 : ℂ) ^ (k₀ * Λ.card))⁻¹ * ((majoranaMonomial I)ᴴ * X).trace) • majoranaMonomial I from by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro I _; exact Finset.mem_powerset.mpr (Finset.subset_univ I)
    · intro I _ hnot
      have hns : ¬ I ⊆ modesOf Λ k₀ S := fun h => hnot (Finset.mem_powerset.mpr h)
      simp [htr_zero_out I hns]]
  -- Reindex via liftModes hS : powerset univ ≃ powerset (modesOf Λ k₀ S)
  refine Finset.sum_bij (fun I _ => liftModes hS I) ?_ ?_ ?_ ?_
  · intro I _
    rw [Finset.mem_powerset]
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨b, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.1.1.2⟩
  · intro I₁ _ I₂ _ h; exact liftModes_inj_ba hS h
  · intro J hJ
    have hJsub : J ⊆ modesOf Λ k₀ S := Finset.mem_powerset.mp hJ
    let I : Finset (MajoranaIdx S k₀) :=
      Finset.univ.filter fun b => liftMode hS b ∈ J
    refine ⟨I, Finset.mem_powerset.mpr (Finset.subset_univ I), ?_⟩
    ext a
    simp only [liftModes, Finset.mem_image, I, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact hb
    · intro haJ
      have haS : (a.1.1 : Site) ∈ S := (Finset.mem_filter.mp (hJsub haJ)).2
      exact ⟨((⟨a.1.1.1, haS⟩, a.1.2), a.2), haJ, rfl⟩
  · intro I _; rfl

lemma embedFerm_conjTranspose_ba {Λ S : Finset Site} {k₀ : ℕ}
    (hS : S ⊆ Λ) (A : ClOp S k₀) :
    embedFerm hS Aᴴ = (embedFerm hS A)ᴴ := by
  have hlist : ∀ l : List (MajoranaIdx S k₀),
      embedFerm hS (l.foldr (fun a acc => majorana a * acc) 1)ᴴ =
        (embedFerm hS (l.foldr (fun a acc => majorana a * acc) 1))ᴴ := by
    intro l
    induction l with
    | nil =>
      simp only [List.foldr_nil, Matrix.conjTranspose_one, embedFerm_one]
    | cons a tl ih =>
      simp only [List.foldr_cons, Matrix.conjTranspose_mul, (majorana_isHermitian a).eq]
      rw [embedFerm_mul, embedFerm_mul, Matrix.conjTranspose_mul, ih,
        embedFerm_majorana, (majorana_isHermitian _).eq]
  have hmono : ∀ I : Finset (MajoranaIdx S k₀),
      embedFerm hS (majoranaMonomial I)ᴴ = (embedFerm hS (majoranaMonomial I))ᴴ :=
    fun I => hlist (majoranaOrderedList I)
  let f : Finset (MajoranaIdx S k₀) → ClOp S k₀ := fun I =>
    ((majoranaMonomial I)ᴴ * A).trace • majoranaMonomial I
  have hf : ∀ I, embedFerm hS (f I)ᴴ = (embedFerm hS (f I))ᴴ := fun I => by
    dsimp only [f]
    rw [Matrix.conjTranspose_smul, embedFerm_smul, embedFerm_smul, Matrix.conjTranspose_smul,
      hmono I]
  have hsum : ∀ s : Finset (Finset (MajoranaIdx S k₀)),
      embedFerm hS (∑ I ∈ s, f I)ᴴ = (embedFerm hS (∑ I ∈ s, f I))ᴴ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Matrix.conjTranspose_zero]
      have h0 : embedFerm hS (0 : ClOp S k₀) = 0 := by simp [embedFerm]
      rw [h0, Matrix.conjTranspose_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Matrix.conjTranspose_add, embedFerm_add, embedFerm_add,
        Matrix.conjTranspose_add, hf a, ih]
  have hA : A = ((2 : ℂ) ^ (k₀ * S.card))⁻¹ • ∑ I ∈ Finset.univ.powerset, f I :=
    clOp_monomial_expansion A
  have hstar_pow : star (((2 : ℂ) ^ (k₀ * S.card))⁻¹) = ((2 : ℂ) ^ (k₀ * S.card))⁻¹ := by simp
  conv_lhs => rw [hA]
  conv_rhs => rw [hA]
  rw [Matrix.conjTranspose_smul, hstar_pow, embedFerm_smul, embedFerm_smul,
    Matrix.conjTranspose_smul, hstar_pow, hsum]

private lemma restrictFermOp_isParityEven_ba {Λ S : Finset Site} {k₀ : ℕ}
    (hS : S ⊆ Λ) {X : ClOp Λ k₀} (_hSupp : IsFermSupportedOn S X) (hEven : IsParityEven X) :
    IsParityEven (restrictFermOp hS X) := by
  have hP2_Λ : (parityOp (Λ := Λ) (k₀ := k₀)) * parityOp = 1 := by
    ext σ τ; simp only [Matrix.mul_apply, parityOp, Matrix.one_apply]
    rw [Finset.sum_eq_single σ]
    · by_cases h : σ = τ
      · subst h; simp only [↓reduceIte, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun p _ => by cases σ p <;> norm_num
      · simp [h]
    · intro ρ _ hρ; simp [Ne.symm hρ]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPherm_Λ : (parityOp (Λ := Λ) (k₀ := k₀))ᴴ = parityOp := by
    ext σ τ; simp only [parityOp, Matrix.conjTranspose_apply]
    by_cases h : σ = τ
    · subst h; simp only [↓reduceIte, star_prod]
      exact Finset.prod_congr rfl fun p _ => by cases σ p <;> simp
    · simp [h, Ne.symm h]
  have hP2_S : (parityOp (Λ := S) (k₀ := k₀)) * parityOp = 1 := by
    ext σ τ; simp only [Matrix.mul_apply, parityOp, Matrix.one_apply]
    rw [Finset.sum_eq_single σ]
    · by_cases h : σ = τ
      · subst h; simp only [↓reduceIte, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun p _ => by cases σ p <;> norm_num
      · simp [h]
    · intro ρ _ hρ; simp [Ne.symm hρ]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold IsParityEven restrictFermOp
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  apply Finset.sum_congr rfl; intro I _
  by_cases hI : Even I.card
  · congr 1
    have hconj := parityOp_conj_monomial I
    rw [hI.neg_one_pow, one_smul] at hconj
    calc parityOp * majoranaMonomial I
        = (parityOp * majoranaMonomial I * parityOp) * parityOp := by
          rw [Matrix.mul_assoc, hP2_S, Matrix.mul_one]
      _ = majoranaMonomial I * parityOp := by rw [hconj]
  · have hodd : Odd I.card := Nat.not_even_iff_odd.mp hI
    have hodd' : Odd (liftModes hS I).card := by
      rwa [liftModes, Finset.card_image_of_injective I (liftMode_inj_ba hS)]
    have htr0 : ((majoranaMonomial (liftModes hS I))ᴴ * X).trace = 0 := by
      have h1 : ((majoranaMonomial (liftModes hS I))ᴴ * X).trace =
          -((majoranaMonomial (liftModes hS I))ᴴ * X).trace := by
        calc ((majoranaMonomial (liftModes hS I))ᴴ * X).trace
            = ((parityOp * parityOp) * ((majoranaMonomial (liftModes hS I))ᴴ * X)).trace := by
              rw [hP2_Λ, Matrix.one_mul]
          _ = (parityOp * ((majoranaMonomial (liftModes hS I))ᴴ * X) * parityOp).trace := by
              rw [Matrix.mul_assoc parityOp parityOp, Matrix.trace_mul_comm parityOp]
          _ = ((parityOp * majoranaMonomial (liftModes hS I) * parityOp)ᴴ *
                (parityOp * X * parityOp)).trace := by
              simp only [Matrix.conjTranspose_mul, hPherm_Λ, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc parityOp parityOp, hP2_Λ, Matrix.one_mul]
          _ = ((((-1 : ℂ) ^ (liftModes hS I).card) • majoranaMonomial (liftModes hS I))ᴴ * X).trace := by
              rw [parityOp_conj_monomial, hEven, Matrix.mul_assoc, hP2_Λ, Matrix.mul_one]
          _ = -((majoranaMonomial (liftModes hS I))ᴴ * X).trace := by
              rw [hodd'.neg_one_pow, neg_one_smul, Matrix.conjTranspose_neg, Matrix.neg_mul,
                Matrix.trace_neg]
      have h2 : (2 : ℂ) * ((majoranaMonomial (liftModes hS I))ᴴ * X).trace = 0 := by
        linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    simp [htr0]

/-- Diagonal single-mode projector `P_{p, b} = (1 + (±1) i γ_{p,0} γ_{p,1}) / 2`. -/
private noncomputable def fockDiagProj {Λ : Finset Site} {k₀ : ℕ}
    (p : FermPairIdx Λ k₀) (b : Bool) : ClOp Λ k₀ :=
  ((2 : ℂ)⁻¹) • (1 + (if b then (1 : ℂ) else -1) • (Complex.I • (majorana (p, 0) * majorana (p, 1))))

private lemma jwSign_update_self {Λ : Finset Site} {k₀ : ℕ}
    (p : FermPairIdx Λ k₀) (σ : FockBasis Λ k₀) (b : Bool) :
    jwSign p (Function.update σ p b) = jwSign p σ := by
  unfold jwSign
  apply Finset.prod_congr rfl; intro q hq
  have hlt : fermPairLt q p := (Finset.mem_filter.mp hq).2
  have hne : q ≠ p := by
    intro heq; subst heq
    rcases hlt with h | ⟨_, h⟩
    · rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
    · exact lt_irrefl _ h
  simp [Function.update_of_ne hne]

private lemma jwSign_sq {Λ : Finset Site} {k₀ : ℕ}
    (p : FermPairIdx Λ k₀) (σ : FockBasis Λ k₀) :
    jwSign p σ * jwSign p σ = 1 := by
  unfold jwSign
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun q _ => by cases σ q <;> norm_num

private lemma fockDiagProj_apply {Λ : Finset Site} {k₀ : ℕ}
    (p : FermPairIdx Λ k₀) (b : Bool) (σ τ : FockBasis Λ k₀) :
    fockDiagProj p b σ τ = if σ = τ ∧ σ p = b then 1 else 0 := by
  have hZ : (Complex.I • (majorana (p, 0) * majorana (p, 1))) σ τ =
      if σ = τ then (if σ p then 1 else -1) else 0 := by
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    let σ' : FockBasis Λ k₀ := Function.update σ p (!σ p)
    have hm0 : ∀ ρ : FockBasis Λ k₀, majorana (p, 0) σ ρ = if ρ = σ' then jwSign p σ else 0 := by
      intro ρ; simp only [majorana, ↓reduceIte, σ']
    have hm1 : majorana (p, 1) σ' τ =
        if τ = σ then jwSign p σ * (if !σ p then Complex.I else -Complex.I) else 0 := by
      have hupd : Function.update σ' p (!σ' p) = σ := by
        ext q; by_cases hq : q = p
        · subst hq; simp [σ']
        · simp [σ', hq]
      have hsp : σ' p = !σ p := by simp [σ']
      have h10 : ((1 : Fin 2) ≠ 0) := by decide
      have hjw : jwSign p σ' = jwSign p σ := jwSign_update_self p σ (!σ p)
      unfold majorana
      rw [hupd, hjw, hsp]
      simp only [h10, ↓reduceIte]
    simp_rw [hm0]
    rw [Finset.sum_eq_single σ']
    · simp only [↓reduceIte, hm1]
      by_cases hστ : σ = τ
      · subst hστ
        simp only [↓reduceIte]
        have hsq := jwSign_sq p σ
        cases σ p <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
        · calc Complex.I * (jwSign p σ * (jwSign p σ * Complex.I))
              = (Complex.I * Complex.I) * (jwSign p σ * jwSign p σ) := by ring
            _ = (-1 : ℂ) * 1 := by rw [Complex.I_mul_I, hsq]
            _ = -1 := by ring
        · calc Complex.I * (jwSign p σ * (jwSign p σ * -Complex.I))
              = -(Complex.I * Complex.I) * (jwSign p σ * jwSign p σ) := by ring
            _ = -(-1 : ℂ) * 1 := by rw [Complex.I_mul_I, hsq]
            _ = 1 := by ring
      · have hτσ : τ ≠ σ := Ne.symm hστ
        simp only [hστ, hτσ, ↓reduceIte, mul_zero]
    · intro ρ _ hρ; simp [hρ]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [fockDiagProj, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, hZ]
  by_cases hστ : σ = τ
  · subst hστ
    simp only [↓reduceIte, true_and]
    cases σ p <;> cases b <;> norm_num
  · simp [hστ]

private lemma indicator_mul_and (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ∧ Q)] :
    (if P then (1 : ℂ) else 0) * (if Q then 1 else 0) =
      if P ∧ Q then 1 else 0 := by
  by_cases hp : P <;> simp [hp]

private lemma ketBra_single_eq_listProd {S : Finset Site} {k₀ : ℕ}
    (σ : FockBasis S k₀) :
    ketBra (Pi.single σ 1) (Pi.single σ 1) =
      (Finset.univ : Finset (FermPairIdx S k₀)).toList.foldr
        (fun p acc => fockDiagProj p (σ p) * acc) 1 := by
  have hfold : ∀ (l : List (FermPairIdx S k₀)) (τ₁ τ₂ : FockBasis S k₀),
      (l.foldr (fun p acc => fockDiagProj p (σ p) * acc) 1) τ₁ τ₂ =
        if τ₁ = τ₂ ∧ ∀ p ∈ l, τ₁ p = σ p then 1 else 0 := by
    intro l
    induction l with
    | nil =>
      intro τ₁ τ₂; simp [Matrix.one_apply]
    | cons a tl ih =>
      intro τ₁ τ₂
      simp only [List.foldr_cons, Matrix.mul_apply, fockDiagProj_apply, ih]
      rw [Finset.sum_eq_single τ₁]
      · by_cases h1 : τ₁ = τ₂
        · subst h1
          simp only [List.mem_cons, forall_eq_or_imp, true_and]
          exact indicator_mul_and _ _
        · simp [h1]
      · intro ρ _ hρ; simp [Ne.symm hρ]
      · intro h; exact absurd (Finset.mem_univ _) h
  ext τ₁ τ₂
  rw [hfold]
  simp only [ketBra, Pi.single_apply, Finset.mem_toList, Finset.mem_univ, forall_true_left]
  by_cases h1 : τ₁ = τ₂
  · subst h1
    by_cases h2 : τ₁ = σ
    · subst h2; simp
    · have hne : ¬ (∀ p, τ₁ p = σ p) := fun h => h2 (funext h)
      simp only [h2, hne, true_and, ↓reduceIte, star_zero, mul_zero]
  · by_cases h2 : τ₁ = σ
    · subst h2
      have h3 : τ₂ ≠ τ₁ := Ne.symm h1
      simp only [h1, h3, false_and, ↓reduceIte, star_zero, mul_zero]
    · simp only [h1, h2, false_and, ↓reduceIte, zero_mul]

private lemma embedFerm_fockDiagProj {Λ S : Finset Site} {k₀ : ℕ}
    (hS : S ⊆ Λ) (p : FermPairIdx S k₀) (b : Bool) :
    embedFerm hS (fockDiagProj p b) = fockDiagProj (⟨p.1.1, hS p.1.2⟩, p.2) b := by
  unfold fockDiagProj
  rw [embedFerm_smul, embedFerm_add, embedFerm_one, embedFerm_smul, embedFerm_smul,
    embedFerm_mul, embedFerm_majorana, embedFerm_majorana]
  rfl

lemma embedFerm_ketBra_single_apply {Λ S : Finset Site} {k₀ : ℕ}
    (hS : S ⊆ Λ) (σ : FockBasis S k₀) (τ₁ τ₂ : FockBasis Λ k₀) :
    embedFerm hS (ketBra (Pi.single σ 1) (Pi.single σ 1)) τ₁ τ₂ =
      if τ₁ = τ₂ ∧ ∀ p : FermPairIdx S k₀, τ₁ (⟨p.1.1, hS p.1.2⟩, p.2) = σ p then 1 else 0 := by
  rw [ketBra_single_eq_listProd]
  have hfold : ∀ (l : List (FermPairIdx S k₀)),
      embedFerm hS (l.foldr (fun p acc => fockDiagProj p (σ p) * acc) 1) =
        l.foldr (fun p acc => fockDiagProj (⟨p.1.1, hS p.1.2⟩, p.2) (σ p) * acc) 1 := by
    intro l
    induction l with
    | nil => exact embedFerm_one hS
    | cons a tl ih =>
      simp only [List.foldr_cons]
      rw [embedFerm_mul, embedFerm_fockDiagProj, ih]
  rw [hfold]
  have heval : ∀ (l : List (FermPairIdx S k₀)) (τ₁ τ₂ : FockBasis Λ k₀),
      (l.foldr (fun p acc => fockDiagProj (⟨p.1.1, hS p.1.2⟩, p.2) (σ p) * acc) 1) τ₁ τ₂ =
        if τ₁ = τ₂ ∧ ∀ p ∈ l, τ₁ (⟨p.1.1, hS p.1.2⟩, p.2) = σ p then 1 else 0 := by
    intro l
    induction l with
    | nil => intro τ₁ τ₂; simp [Matrix.one_apply]
    | cons a tl ih =>
      intro τ₁ τ₂
      simp only [List.foldr_cons, Matrix.mul_apply, fockDiagProj_apply, ih]
      rw [Finset.sum_eq_single τ₁]
      · by_cases h1 : τ₁ = τ₂
        · subst h1
          simp only [List.mem_cons, forall_eq_or_imp, true_and]
          exact indicator_mul_and _ _
        · simp [h1]
      · intro ρ _ hρ; simp [Ne.symm hρ]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [heval]
  simp only [Finset.mem_toList, Finset.mem_univ, forall_true_left]

/-- **Complex Householder Parity-Even State Preparation on a Single Region `R`:**
For any rank-1 parity-even Hermitian idempotent `ρ : ClOp R k₀` (`ρ.trace = 1`),
there exist a Fock basis state `σ : FockBasis R k₀` and a parity-even unitary `U : ClOp R k₀`
such that `U * ketBra (Pi.single σ 1) (Pi.single σ 1) * Uᴴ = ρ`. -/
lemma exists_even_unitary_prep_rank1 {R : Finset Site} {k₀ : ℕ}
    {ρ : ClOp R k₀} (hHerm : ρ.IsHermitian) (hIdem : ρ * ρ = ρ)
    (hTr : ρ.trace = 1) (hEven : IsParityEven ρ) :
    ∃ (σ : FockBasis R k₀) (U : ClOp R k₀),
      IsUnitaryMat U ∧ IsParityEven U ∧
      U * ketBra (Pi.single σ 1) (Pi.single σ 1) * Uᴴ = ρ := by
  obtain ⟨ψ, hψ_norm, hρ_ket⟩ := exists_unitVec_ketBra_of_rank1 hHerm hIdem hTr
  -- Pick any Fock basis state σ with ψ σ ≠ 0
  have hex_σ : ∃ σ : FockBasis R k₀, ψ σ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : vecNorm ψ = 0 := by simp [vecNorm, hall]
    linarith
  obtain ⟨σ, hψσ⟩ := hex_σ
  let fpar : FockBasis R k₀ → ℂ := fun τ =>
    ∏ p : FermPairIdx R k₀, if τ p then (-1 : ℂ) else 1
  have hfpar_star : ∀ τ, star (fpar τ) = fpar τ := fun τ => by
    simp only [fpar, star_prod]
    exact Finset.prod_congr rfl fun p _ => by cases τ p <;> simp
  have hP_mulVec : ∀ v : FockBasis R k₀ → ℂ, ∀ τ, (parityOp *ᵥ v) τ = fpar τ * v τ := by
    intro v τ
    simp only [Matrix.mulVec, dotProduct, parityOp, fpar]
    rw [Finset.sum_eq_single τ]
    · simp
    · intro ρ' _ hρ'; simp [Ne.symm hρ']
    · intro h; exact absurd (Finset.mem_univ _) h
  -- ψ is a parity eigenstate with eigenvalue s := fpar σ
  let s : ℂ := fpar σ
  have hψ_par : ∀ τ, fpar τ * ψ τ = s * ψ τ := by
    intro τ
    have hcomm := congrFun (congrFun hEven τ) σ
    simp only [hρ_ket, Matrix.mul_apply, parityOp, ketBra] at hcomm
    rw [Finset.sum_eq_single τ, Finset.sum_eq_single σ] at hcomm
    · simp only [↓reduceIte] at hcomm
      have hne : star (ψ σ) ≠ 0 := star_ne_zero.mpr hψσ
      have h1 : (fpar τ * ψ τ) * star (ψ σ) = (s * ψ τ) * star (ψ σ) := by
        simpa [fpar, s, mul_assoc, mul_comm, mul_left_comm] using hcomm
      exact mul_right_cancel₀ hne h1
    · intro ρ' _ hρ'; simp [hρ']
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro ρ' _ hρ'; simp [Ne.symm hρ']
    · intro h; exact absurd (Finset.mem_univ _) h
  let e_σ : FockBasis R k₀ → ℂ := Pi.single σ 1
  have he_par : ∀ τ, fpar τ * e_σ τ = s * e_σ τ := by
    intro τ
    by_cases h : τ = σ
    · subst h; simp [e_σ, s]
    · simp [e_σ, h]
  -- Phase alignment c = ψ σ / ‖ψ σ‖
  let z : ℂ := ψ σ
  have hznorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hψσ
  have hznorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hznorm_pos)
  let c : ℂ := z / (‖z‖ : ℂ)
  have hc_unit : star c * c = 1 := by
    simp only [c, star_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_div_comm, Complex.conj_mul']
    field_simp
  have hc_mul_star : c * star c = 1 := by rw [mul_comm]; exact hc_unit
  let φ : FockBasis R k₀ → ℂ := star c • ψ
  have hφ_σ : φ σ = (‖z‖ : ℂ) := by
    simp only [φ, Pi.smul_apply, smul_eq_mul, c, star_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_eq_mul_div, Complex.conj_mul']
    field_simp
  have hdot_ψ : star ψ ⬝ᵥ ψ = 1 := by
    have hre : (star ψ ⬝ᵥ ψ).re = 1 := by
      rw [re_star_dotProduct_self, ← vecNorm_sq, hψ_norm]; norm_num
    have him : (star ψ ⬝ᵥ ψ).im = 0 := by
      have h : star ψ ⬝ᵥ ψ = ∑ τ, ((‖ψ τ‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def]
        exact Finset.sum_congr rfl fun τ _ => by rw [Complex.conj_mul']; push_cast; rfl
      rw [h, Complex.im_sum]; exact Finset.sum_eq_zero fun τ _ => Complex.ofReal_im _
    exact Complex.ext hre him
  have hdot_φ : star φ ⬝ᵥ φ = 1 := by
    simp only [φ, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, star_star, hdot_ψ,
      mul_one]
    exact hc_unit
  have hdot_e : star e_σ ⬝ᵥ e_σ = 1 := by
    simp [e_σ, dotProduct, Pi.single_apply]
  have hdot_eφ : star e_σ ⬝ᵥ φ = (‖z‖ : ℂ) := by
    simp [e_σ, dotProduct, Pi.single_apply, hφ_σ]
  have hdot_φe : star φ ⬝ᵥ e_σ = (‖z‖ : ℂ) := by
    simp only [e_σ, dotProduct, Pi.star_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hφ_σ, RCLike.star_def, Complex.conj_ofReal]
  let d : FockBasis R k₀ → ℂ := e_σ - φ
  by_cases hd0 : d = 0
  · -- ψ = c • e_σ: take U = c • 1
    refine ⟨σ, c • (1 : ClOp R k₀), ?_, ?_, ?_⟩
    · unfold IsUnitaryMat
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, smul_smul, hc_unit, one_smul]
    · exact isParityEven_smul c isParityEven_one
    · have hφe : φ = e_σ := (sub_eq_zero.mp hd0).symm
      have hψc : ψ = c • e_σ := by
        ext τ; have h := congrFun hφe τ
        simp only [φ, Pi.smul_apply, smul_eq_mul] at h
        calc ψ τ = (c * star c) * ψ τ := by rw [hc_mul_star, one_mul]
          _ = c * (star c * ψ τ) := mul_assoc _ _ _
          _ = c * e_σ τ := by rw [h]
      rw [hρ_ket, hψc, mat_mul_ketBra_mul_conj]
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, e_σ]
  · -- Complex Householder reflection U = c • (1 - 2 • ketBra w w)
    have hdd_eq : star d ⬝ᵥ d = 2 * (1 - (‖z‖ : ℂ)) := by
      have h1 : star d ⬝ᵥ d = star e_σ ⬝ᵥ e_σ - star e_σ ⬝ᵥ φ - star φ ⬝ᵥ e_σ + star φ ⬝ᵥ φ := by
        simp only [d, star_sub, sub_dotProduct, dotProduct_sub]; ring
      rw [h1, hdot_e, hdot_φ, hdot_eφ, hdot_φe]; ring
    have hd_norm_pos : 0 < vecNorm d := by
      by_contra hle
      push Not at hle
      have h0 : vecNorm d = 0 := le_antisymm hle (vecNorm_nonneg d)
      have hsq : ∑ τ, ‖d τ‖ ^ 2 = 0 := by rw [← vecNorm_sq, h0]; norm_num
      have hall : ∀ τ, d τ = 0 := fun τ => by
        have hle0 : ‖d τ‖ ^ 2 ≤ 0 := by
          have := Finset.single_le_sum (f := fun i => ‖d i‖ ^ 2) (fun i _ => sq_nonneg _)
            (Finset.mem_univ τ)
          linarith
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _)))
      exact hd0 (funext hall)
    have hdd_real : star d ⬝ᵥ d = ((vecNorm d ^ 2 : ℝ) : ℂ) := by
      have h : star d ⬝ᵥ d = ∑ τ, ((‖d τ‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def]
        exact Finset.sum_congr rfl fun τ _ => by rw [Complex.conj_mul']; push_cast; rfl
      rw [h, ← Complex.ofReal_sum, ← vecNorm_sq]
    have hnd_ne : (vecNorm d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hd_norm_pos)
    let w : FockBasis R k₀ → ℂ := ((vecNorm d : ℂ)⁻¹) • d
    have hww : star w ⬝ᵥ w = 1 := by
      simp only [w, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        RCLike.star_def, map_inv₀, Complex.conj_ofReal, hdd_real]
      push_cast; field_simp
    have hw_par : ∀ τ, fpar τ * w τ = s * w τ := by
      intro τ
      simp only [w, d, φ, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have h1 := he_par τ
      have h2 := hψ_par τ
      linear_combination ((vecNorm d : ℂ)⁻¹) * h1 - ((vecNorm d : ℂ)⁻¹ * star c) * h2
    let H : ClOp R k₀ := 1 - (2 : ℂ) • ketBra w w
    have hH_herm : Hᴴ = H := by
      have hkb : (ketBra w w)ᴴ = ketBra w w := by
        ext τ₁ τ₂; simp [ketBra, Matrix.conjTranspose_apply, mul_comm]
      simp only [H, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        hkb, RCLike.star_def, map_ofNat]
    have hH_sq : H * H = 1 := by
      have hkb2 : ketBra w w * ketBra w w = ketBra w w := by
        ext τ₁ τ₂
        simp only [Matrix.mul_apply, ketBra]
        calc ∑ ρ, w τ₁ * star (w ρ) * (w ρ * star (w τ₂))
            = w τ₁ * (star w ⬝ᵥ w) * star (w τ₂) := by
              simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun ρ _ => by ring
          _ = w τ₁ * star (w τ₂) := by rw [hww, mul_one]
      simp only [H, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, hkb2]
      ext τ₁ τ₂; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hH_even : IsParityEven H := by
      have hkb_even : IsParityEven (ketBra w w) := by
        unfold IsParityEven
        ext τ₁ τ₂
        simp only [Matrix.mul_apply, parityOp, ketBra]
        rw [Finset.sum_eq_single τ₁, Finset.sum_eq_single τ₂]
        · simp only [↓reduceIte]
          have h1 := hw_par τ₁
          have h2 := congrArg star (hw_par τ₂)
          rw [star_mul, star_mul, hfpar_star τ₂, hfpar_star σ] at h2
          calc fpar τ₁ * (w τ₁ * star (w τ₂))
              = (fpar τ₁ * w τ₁) * star (w τ₂) := by ring
            _ = (s * w τ₁) * star (w τ₂) := by rw [h1]
            _ = w τ₁ * (star (w τ₂) * s) := by ring
            _ = w τ₁ * (star (w τ₂) * fpar τ₂) := by rw [← h2]
            _ = w τ₁ * star (w τ₂) * fpar τ₂ := by ring
        · intro ρ _ hρ; simp [hρ]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro ρ _ hρ; simp [Ne.symm hρ]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact isParityEven_sub isParityEven_one (isParityEven_smul _ hkb_even)
    let U : ClOp R k₀ := c • H
    have hU_unit : IsUnitaryMat U := by
      unfold IsUnitaryMat U
      rw [Matrix.conjTranspose_smul, hH_herm, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hc_unit, one_smul, hH_sq]
    have hU_even : IsParityEven U := isParityEven_smul c hH_even
    have hHe : H *ᵥ e_σ = φ := by
      simp only [H, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ketBra_mulVec]
      have hwe : star w ⬝ᵥ e_σ = ((vecNorm d : ℂ)⁻¹) * (1 - (‖z‖ : ℂ)) := by
        simp only [w, d, star_smul, star_sub, smul_dotProduct, sub_dotProduct, smul_eq_mul,
          hdot_e, hdot_φe, RCLike.star_def, map_inv₀, Complex.conj_ofReal]
      have hscale : (2 : ℂ) * (star w ⬝ᵥ e_σ) * ((vecNorm d : ℂ)⁻¹) = 1 := by
        rw [hwe]
        have h2 : (2 : ℂ) * (1 - (‖z‖ : ℂ)) = (vecNorm d : ℂ) ^ 2 := by
          rw [← hdd_eq, hdd_real, Complex.ofReal_pow]
        calc (2 : ℂ) * (((vecNorm d : ℂ)⁻¹) * (1 - (‖z‖ : ℂ))) * ((vecNorm d : ℂ)⁻¹)
            = ((2 : ℂ) * (1 - (‖z‖ : ℂ))) * ((vecNorm d : ℂ)⁻¹ * (vecNorm d : ℂ)⁻¹) := by ring
          _ = (vecNorm d : ℂ) ^ 2 * ((vecNorm d : ℂ)⁻¹ * (vecNorm d : ℂ)⁻¹) := by rw [h2]
          _ = 1 := by field_simp
      ext τ
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w]
      have h := congrArg (· * d τ) hscale
      simp only [one_mul] at h
      calc e_σ τ - 2 * ((star w ⬝ᵥ e_σ) * (((vecNorm d : ℂ)⁻¹) * d τ))
          = e_σ τ - ((2 : ℂ) * (star w ⬝ᵥ e_σ) * ((vecNorm d : ℂ)⁻¹)) * d τ := by ring
        _ = e_σ τ - d τ := by rw [hscale, one_mul]
        _ = φ τ := by simp [d]
    have hUe : U *ᵥ e_σ = ψ := by
      simp only [U, Matrix.smul_mulVec, hHe, φ, smul_smul, hc_mul_star, one_smul]
    refine ⟨σ, U, hU_unit, hU_even, ?_⟩
    rw [mat_mul_ketBra_mul_conj, hUe, hρ_ket]

/-- **1-Layer Parity-Even Circuit Preparation of `wordInitPureState word`:**
Produces single-site parity-even pure density matrices `loc` and a single `FermCircuitLayer`
`initLayer` of `diamBound = word.diamBound` such that
`initLayer.unitary * prodFermSiteState loc * initLayer.unitaryᴴ = wordInitPureState word`. -/
theorem wordInitPureState_circuit_prep {Λ : Finset Site} {k₀ : ℕ}
    (word : RetainedPercolationWord Λ k₀) :
    ∃ (loc : (x : Λ) → ClOp ({x.1} : Finset Site) k₀)
      (initLayer : FermCircuitLayer Λ k₀),
      (∀ x : Λ, IsDensityMat (loc x) ∧ IsParityEven (loc x)) ∧
      initLayer.diamBound = word.diamBound ∧
      initLayer.unitary * prodFermSiteState loc * initLayer.unitaryᴴ = wordInitPureState word := by
  -- For each resource e, restrict word.resProj e onto word.resRegion e and get (σ_e, U_e)
  have hprep_e : ∀ e : Fin word.numResources,
      ∃ (σ : FockBasis (word.resRegion e) k₀) (U : ClOp (word.resRegion e) k₀),
        IsUnitaryMat U ∧ IsParityEven U ∧
        U * ketBra (Pi.single σ 1) (Pi.single σ 1) * Uᴴ =
          restrictFermOp (word.hResSub e) (word.resProj e) := by
    intro e
    let hR := word.hResSub e
    let ρ := restrictFermOp hR (word.resProj e)
    have hemb : embedFerm hR ρ = word.resProj e :=
      embedFerm_restrictFermOp_ba hR (word.hResSupp e)
    have hHerm : ρ.IsHermitian := by
      have h1 : embedFerm hR ρᴴ = embedFerm hR ρ := by
        rw [embedFerm_conjTranspose_ba, hemb, (word.hResHerm e).eq]
      have h2 := congrArg (restrictFermOp hR) h1
      rwa [restrictFermOp_embedFerm_ba, restrictFermOp_embedFerm_ba] at h2
    have hIdem : ρ * ρ = ρ := by
      have h1 : embedFerm hR (ρ * ρ) = embedFerm hR ρ := by
        rw [embedFerm_mul, hemb, word.hResIdem e]
      have h2 := congrArg (restrictFermOp hR) h1
      rwa [restrictFermOp_embedFerm_ba, restrictFermOp_embedFerm_ba] at h2
    have hTr : ρ.trace = 1 := by
      have ht := embedFerm_trace hR ρ
      rw [hemb, word.hResRankOne e] at ht
      have hcard : (word.resRegion e).card + (Λ \ word.resRegion e).card = Λ.card := by
        rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card (word.hResSub e)
      have hpow : (2 : ℂ) ^ (k₀ * (word.resRegion e).card) *
          (2 : ℂ) ^ (k₀ * (Λ \ word.resRegion e).card) = (2 : ℂ) ^ (k₀ * Λ.card) := by
        rw [← pow_add, ← mul_add, hcard]
      rw [hpow] at ht
      have hne : (2 : ℂ) ^ (k₀ * Λ.card) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact mul_left_cancel₀ hne (by simpa [mul_one] using ht.symm)
    have hEven : IsParityEven ρ :=
      restrictFermOp_isParityEven_ba hR (word.hResSupp e) (word.hResEven e)
    exact exists_even_unitary_prep_rank1 hHerm hIdem hTr hEven
  choose σ_e U_e hUe_unit hUe_even hUe_prep using hprep_e
  -- Map each site x ∈ Λ to its unique resource e(x)
  have hex_res : ∀ x : Λ, ∃ e : Fin word.numResources, x.1 ∈ word.resRegion e := by
    intro x
    have hx : x.1 ∈ Finset.univ.biUnion word.resRegion := by rw [word.hResCover]; exact x.2
    obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hx
    exact ⟨e, he⟩
  let resOf : Λ → Fin word.numResources := fun x => (hex_res x).choose
  have hresOf_mem : ∀ x : Λ, x.1 ∈ word.resRegion (resOf x) := fun x => (hex_res x).choose_spec
  have hresOf_uniq : ∀ (x : Λ) (e : Fin word.numResources),
      x.1 ∈ word.resRegion e → e = resOf x := by
    intro x e hx
    by_contra hne
    exact Finset.disjoint_left.mp (word.hResDisj e (resOf x) hne) hx (hresOf_mem x)
  -- Global basis state σ_glob : FockBasis Λ k₀ matching every σ_e
  let σ_glob : FockBasis Λ k₀ := fun p =>
    σ_e (resOf p.1) (⟨p.1.1, hresOf_mem p.1⟩, p.2)
  have hσ_glob_eq : ∀ (e : Fin word.numResources) (p : FermPairIdx (word.resRegion e) k₀),
      σ_glob (⟨p.1.1, word.hResSub e p.1.2⟩, p.2) = σ_e e p := by
    intro e p
    have he : resOf ⟨p.1.1, word.hResSub e p.1.2⟩ = e := (hresOf_uniq _ e p.1.2).symm
    have hcongr : ∀ (e₁ e₂ : Fin word.numResources), e₁ = e₂ →
        ∀ (x : Site) (hx1 : x ∈ word.resRegion e₁) (hx2 : x ∈ word.resRegion e₂) (j : Fin k₀),
          σ_e e₁ (⟨x, hx1⟩, j) = σ_e e₂ (⟨x, hx2⟩, j) := by
      rintro e₁ _ rfl x _ _ j; rfl
    exact hcongr (resOf ⟨p.1.1, word.hResSub e p.1.2⟩) e he p.1.1 _ p.1.2 p.2
  -- Single-site basis states and pure diagonal density matrices
  let σ_site : (x : Λ) → FockBasis ({x.1} : Finset Site) k₀ := fun x p =>
    σ_glob (x, p.2)
  let loc : (x : Λ) → ClOp ({x.1} : Finset Site) k₀ := fun x =>
    ketBra (Pi.single (σ_site x) 1) (Pi.single (σ_site x) 1)
  -- Embedded resource unitaries and basis projectors
  let V_e : Fin word.numResources → ClOp Λ k₀ := fun e => embedFerm (word.hResSub e) (U_e e)
  let P_e : Fin word.numResources → ClOp Λ k₀ := fun e =>
    embedFerm (word.hResSub e) (ketBra (Pi.single (σ_e e) 1) (Pi.single (σ_e e) 1))
  have hVe_unit : ∀ e, IsUnitaryMat (V_e e) := fun e => by
    unfold IsUnitaryMat V_e
    rw [← embedFerm_conjTranspose_ba, ← embedFerm_mul, hUe_unit e, embedFerm_one]
  have hVe_even : ∀ e, IsParityEven (V_e e) := fun e => embedFerm_isParityEven _ (hUe_even e)
  have hVe_supp : ∀ e, IsFermSupportedOn (word.resRegion e) (V_e e) :=
    fun e => embedFerm_isFermSupportedOn _ _
  have hPe_even : ∀ e, IsParityEven (P_e e) := fun e => by
    refine embedFerm_isParityEven _ ?_
    unfold IsParityEven
    ext τ₁ τ₂
    simp only [Matrix.mul_apply, parityOp, ketBra, Pi.single_apply]
    rw [Finset.sum_eq_single τ₁, Finset.sum_eq_single τ₂]
    · by_cases h1 : τ₁ = σ_e e <;> by_cases h2 : τ₂ = σ_e e <;> simp [h1, h2]
    · intro ρ _ hρ; simp [hρ]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro ρ _ hρ; simp [Ne.symm hρ]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPe_supp : ∀ e, IsFermSupportedOn (word.resRegion e) (P_e e) :=
    fun e => embedFerm_isFermSupportedOn _ _
  have hVe_conj : ∀ e, V_e e * P_e e * (V_e e)ᴴ = word.resProj e := fun e => by
    simp only [V_e, P_e]
    rw [← embedFerm_conjTranspose_ba, ← embedFerm_mul, ← embedFerm_mul, hUe_prep e,
      embedFerm_restrictFermOp_ba _ (word.hResSupp e)]
  -- Show prodFermSiteState loc = ∏_e P_e (both equal ketBra (Pi.single σ_glob 1) (Pi.single σ_glob 1))
  have hprod_loc : prodFermSiteState loc = ketBra (Pi.single σ_glob 1) (Pi.single σ_glob 1) := by
    have hfold : ∀ (l : List Λ) (τ₁ τ₂ : FockBasis Λ k₀),
        (l.foldr (fun x acc => embedFerm (Finset.singleton_subset_iff.mpr x.2) (loc x) * acc) 1) τ₁ τ₂ =
          if τ₁ = τ₂ ∧ ∀ x ∈ l, ∀ j : Fin k₀, τ₁ (x, j) = σ_glob (x, j) then 1 else 0 := by
      intro l
      induction l with
      | nil => intro τ₁ τ₂; simp [Matrix.one_apply]
      | cons x tl ih =>
        intro τ₁ τ₂
        simp only [List.foldr_cons, Matrix.mul_apply, loc, embedFerm_ketBra_single_apply, ih]
        rw [Finset.sum_eq_single τ₁]
        · by_cases h1 : τ₁ = τ₂
          · subst h1
            have hx_iff : (∀ p : FermPairIdx ({x.1} : Finset Site) k₀,
                τ₁ (⟨p.1.1, Finset.singleton_subset_iff.mpr x.2 p.1.2⟩, p.2) = σ_site x p) ↔
                ∀ j : Fin k₀, τ₁ (x, j) = σ_glob (x, j) := by
              constructor
              · intro h j; exact h (⟨x.1, Finset.mem_singleton_self x.1⟩, j)
              · intro h ⟨⟨y, hy⟩, j⟩
                have hyx : y = x.1 := Finset.mem_singleton.mp hy
                subst hyx; exact h j
            simp only [hx_iff, List.mem_cons, forall_eq_or_imp, true_and]
            exact indicator_mul_and _ _
          · simp [h1]
        · intro ρ _ hρ; simp [Ne.symm hρ]
        · intro h; exact absurd (Finset.mem_univ _) h
    ext τ₁ τ₂
    rw [prodFermSiteState, hfold]
    simp only [ketBra, Pi.single_apply, Finset.mem_toList, Finset.mem_attach, forall_true_left]
    by_cases h1 : τ₁ = τ₂
    · subst h1
      by_cases h2 : τ₁ = σ_glob
      · subst h2; simp
      · have hne : ¬ (∀ x : Λ, ∀ j : Fin k₀, τ₁ (x, j) = σ_glob (x, j)) :=
          fun h => h2 (funext fun ⟨x, j⟩ => h x j)
        simp only [h2, hne, true_and, ↓reduceIte, star_zero, mul_zero]
    · by_cases h2 : τ₁ = σ_glob
      · subst h2
        have h3 : τ₂ ≠ σ_glob := Ne.symm h1
        simp only [h1, h3, false_and, ↓reduceIte, star_zero, mul_zero]
      · simp only [h1, h2, false_and, ↓reduceIte, zero_mul]
  have hprod_Pe :
      (List.finRange word.numResources).foldr (fun e acc => P_e e * acc) 1 =
      ketBra (Pi.single σ_glob 1) (Pi.single σ_glob 1) := by
    have hfold : ∀ (l : List (Fin word.numResources)) (τ₁ τ₂ : FockBasis Λ k₀),
        (l.foldr (fun e acc => P_e e * acc) 1) τ₁ τ₂ =
          if τ₁ = τ₂ ∧ ∀ e ∈ l, ∀ p : FermPairIdx (word.resRegion e) k₀,
            τ₁ (⟨p.1.1, word.hResSub e p.1.2⟩, p.2) = σ_e e p then 1 else 0 := by
      intro l
      induction l with
      | nil => intro τ₁ τ₂; simp [Matrix.one_apply]
      | cons e tl ih =>
        intro τ₁ τ₂
        simp only [List.foldr_cons, Matrix.mul_apply, P_e, embedFerm_ketBra_single_apply, ih]
        rw [Finset.sum_eq_single τ₁]
        · by_cases h1 : τ₁ = τ₂
          · subst h1
            simp only [List.mem_cons, forall_eq_or_imp, true_and]
            exact indicator_mul_and _ _
          · simp [h1]
        · intro ρ _ hρ; simp [Ne.symm hρ]
        · intro h; exact absurd (Finset.mem_univ _) h
    ext τ₁ τ₂
    rw [hfold]
    simp only [ketBra, Pi.single_apply, List.mem_finRange, forall_true_left]
    by_cases h1 : τ₁ = τ₂
    · subst h1
      have hall_iff : (∀ e : Fin word.numResources, ∀ p : FermPairIdx (word.resRegion e) k₀,
          τ₁ (⟨p.1.1, word.hResSub e p.1.2⟩, p.2) = σ_e e p) ↔ τ₁ = σ_glob := by
        constructor
        · intro h
          funext ⟨x, j⟩
          have hx := h (resOf x) (⟨x.1, hresOf_mem x⟩, j)
          rw [← hσ_glob_eq (resOf x) (⟨x.1, hresOf_mem x⟩, j)] at hx
          exact hx
        · rintro rfl e p; exact hσ_glob_eq e p
      simp only [true_and, hall_iff]
      by_cases h2 : τ₁ = σ_glob
      · simp only [h2, ↓reduceIte, star_one, mul_one]
      · simp only [h2, ↓reduceIte, star_zero, mul_zero]
    · by_cases h2 : τ₁ = σ_glob
      · subst h2
        have h3 : τ₂ ≠ σ_glob := Ne.symm h1
        simp only [h1, h3, false_and, ↓reduceIte, star_zero, mul_zero]
      · simp only [h1, h2, false_and, ↓reduceIte, zero_mul]
  -- Build initLayer
  let initLayer : FermCircuitLayer Λ k₀ :=
    { diamBound := word.diamBound
      gates := (List.finRange word.numResources).map fun e => (word.resRegion e, V_e e)
      hDisj := by
        rw [List.pairwise_map]
        exact (List.nodup_finRange word.numResources).imp fun {e₁ e₂} hne => word.hResDisj e₁ e₂ hne
      hSub := by
        intro g hg; rcases List.mem_map.mp hg with ⟨e, _, rfl⟩; exact word.hResSub e
      hDiam := by
        intro g hg; rcases List.mem_map.mp hg with ⟨e, _, rfl⟩; exact word.hResDiam e
      hSupp := by
        intro g hg; rcases List.mem_map.mp hg with ⟨e, _, rfl⟩; exact hVe_supp e
      hEven := by
        intro g hg; rcases List.mem_map.mp hg with ⟨e, _, rfl⟩; exact hVe_even e
      hUnit := by
        intro g hg; rcases List.mem_map.mp hg with ⟨e, _, rfl⟩; exact hVe_unit e }
  refine ⟨loc, initLayer, ?_, rfl, ?_⟩
  · intro x
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext a b
        by_cases h1 : a = σ_site x <;> by_cases h2 : b = σ_site x <;>
          simp [loc, ketBra, Matrix.conjTranspose_apply, h1, h2]
      · have hq : star v ⬝ᵥ (loc x *ᵥ v) = star (v (σ_site x)) * v (σ_site x) := by
          simp only [loc, ketBra_mulVec, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply, star_ite, star_one, star_zero, ite_mul, one_mul, zero_mul,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hq, RCLike.star_def, Complex.conj_mul', Complex.nonneg_iff]
        exact ⟨by rw [← Complex.ofReal_pow, Complex.ofReal_re]; exact sq_nonneg _,
               by rw [← Complex.ofReal_pow, Complex.ofReal_im]⟩
    · rw [trace_ketBra]; simp [dotProduct, Pi.single_apply]
    · unfold IsParityEven
      ext a b
      simp only [Matrix.mul_apply, parityOp, loc, ketBra, Pi.single_apply]
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
      · by_cases h1 : a = σ_site x <;> by_cases h2 : b = σ_site x <;> simp [h1, h2]
      · intro ρ _ hρ; simp [hρ]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro ρ _ hρ; simp [Ne.symm hρ]
      · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hprod_loc, ← hprod_Pe]
    have hinit_u : initLayer.unitary =
        (List.finRange word.numResources).foldr (fun e acc => V_e e * acc) 1 := by
      simp only [FermCircuitLayer.unitary, initLayer, List.foldr_map]
    rw [hinit_u]
    unfold wordInitPureState
    -- Disjointness induction on any Nodup list of resources
    have hfold_conj : ∀ l : List (Fin word.numResources), l.Nodup →
        l.foldr (fun e acc => V_e e * acc) 1 *
          l.foldr (fun e acc => P_e e * acc) 1 *
          (l.foldr (fun e acc => V_e e * acc) 1)ᴴ =
        l.foldr (fun e acc => word.resProj e * acc) 1 := by
      intro l hnd
      induction l with
      | nil => simp
      | cons e tl ih =>
        obtain ⟨he_tl, hnd_tl⟩ := List.nodup_cons.mp hnd
        simp only [List.foldr_cons, Matrix.conjTranspose_mul]
        let Vt := tl.foldr (fun i acc => V_e i * acc) 1
        let Pt := tl.foldr (fun i acc => P_e i * acc) 1
        have hVt_supp : IsFermSupportedOn (tl.toFinset.biUnion word.resRegion) Vt := by
          have haux : ∀ m : List (Fin word.numResources),
              IsFermSupportedOn (m.toFinset.biUnion word.resRegion)
                (m.foldr (fun i acc => V_e i * acc) 1) := fun m => by
            induction m with
            | nil => simpa using isFermSupportedOn_one ∅
            | cons a ms ihm =>
              simp only [List.foldr_cons, List.toFinset_cons, Finset.biUnion_insert]
              exact isFermSupportedOn_mul_cg
                (isFermSupportedOn_mono_cg Finset.subset_union_left (hVe_supp a))
                (isFermSupportedOn_mono_cg Finset.subset_union_right ihm)
          exact haux tl
        have hVt_even : IsParityEven Vt := by
          have haux : ∀ m : List (Fin word.numResources),
              IsParityEven (m.foldr (fun i acc => V_e i * acc) 1) := fun m => by
            induction m with
            | nil => exact isParityEven_one
            | cons a ms ihm => exact isParityEven_mul (hVe_even a) ihm
          exact haux tl
        have hPt_supp : IsFermSupportedOn (tl.toFinset.biUnion word.resRegion) Pt := by
          have haux : ∀ m : List (Fin word.numResources),
              IsFermSupportedOn (m.toFinset.biUnion word.resRegion)
                (m.foldr (fun i acc => P_e i * acc) 1) := fun m => by
            induction m with
            | nil => simpa using isFermSupportedOn_one ∅
            | cons a ms ihm =>
              simp only [List.foldr_cons, List.toFinset_cons, Finset.biUnion_insert]
              exact isFermSupportedOn_mul_cg
                (isFermSupportedOn_mono_cg Finset.subset_union_left (hPe_supp a))
                (isFermSupportedOn_mono_cg Finset.subset_union_right ihm)
          exact haux tl
        have hPt_even : IsParityEven Pt := by
          have haux : ∀ m : List (Fin word.numResources),
              IsParityEven (m.foldr (fun i acc => P_e i * acc) 1) := fun m => by
            induction m with
            | nil => exact isParityEven_one
            | cons a ms ihm => exact isParityEven_mul (hPe_even a) ihm
          exact haux tl
        have hdisj : Disjoint (word.resRegion e) (tl.toFinset.biUnion word.resRegion) := by
          rw [Finset.disjoint_biUnion_right]
          intro i hi
          exact word.hResDisj e i (fun h => he_tl (h ▸ List.mem_toFinset.mp hi))
        have hcomm_Vt_Pe : Vt * P_e e = P_e e * Vt :=
          lemma_C_2_part1_disjoint_even_comm _ _ _ _ hdisj.symm hVt_supp hVt_even (hPe_supp e) (hPe_even e)
        have hcomm_Ve_Pt : V_e e * Pt = Pt * V_e e :=
          lemma_C_2_part1_disjoint_even_comm _ _ _ _ hdisj (hVe_supp e) (hVe_even e) hPt_supp hPt_even
        have hcomm_VeH_VtPtVtH : (V_e e)ᴴ * (Vt * Pt * Vtᴴ) = (Vt * Pt * Vtᴴ) * (V_e e)ᴴ := by
          have hVtPtVtH_supp : IsFermSupportedOn (tl.toFinset.biUnion word.resRegion) (Vt * Pt * Vtᴴ) :=
            isFermSupportedOn_mul_cg (isFermSupportedOn_mul_cg hVt_supp hPt_supp)
              (isFermSupportedOn_conjTranspose hVt_supp)
          have hVtPtVtH_even : IsParityEven (Vt * Pt * Vtᴴ) :=
            isParityEven_mul (isParityEven_mul hVt_even hPt_even) (isParityEven_conjTranspose hVt_even)
          exact lemma_C_2_part1_disjoint_even_comm _ _ _ _ hdisj
            (isFermSupportedOn_conjTranspose (hVe_supp e)) (isParityEven_conjTranspose (hVe_even e))
            hVtPtVtH_supp hVtPtVtH_even
        calc (V_e e * Vt) * (P_e e * Pt) * (Vtᴴ * (V_e e)ᴴ)
            = V_e e * (Vt * P_e e) * Pt * Vtᴴ * (V_e e)ᴴ := by simp only [Matrix.mul_assoc]
          _ = V_e e * (P_e e * Vt) * Pt * Vtᴴ * (V_e e)ᴴ := by rw [hcomm_Vt_Pe]
          _ = (V_e e * P_e e) * (Vt * Pt * Vtᴴ) * (V_e e)ᴴ := by simp only [Matrix.mul_assoc]
          _ = (V_e e * P_e e) * ((Vt * Pt * Vtᴴ) * (V_e e)ᴴ) := by simp only [Matrix.mul_assoc]
          _ = (V_e e * P_e e) * ((V_e e)ᴴ * (Vt * Pt * Vtᴴ)) := by rw [← hcomm_VeH_VtPtVtH]
          _ = (V_e e * P_e e * (V_e e)ᴴ) * (Vt * Pt * Vtᴴ) := by simp only [Matrix.mul_assoc]
          _ = word.resProj e * tl.foldr (fun i acc => word.resProj i * acc) 1 := by
              rw [hVe_conj e, ih hnd_tl]
    exact hfold_conj (List.finRange word.numResources) (List.nodup_finRange word.numResources)

/-! ## 4. Main Theorem: Proof of `GoIProp317SpectralFlowBlocking` -/

private lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le zero_lt_two]
  have h1 : Real.exp ((1 : ℝ) / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_natCast_mul 2]; norm_num
  have h2 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith [Real.exp_pos ((1 : ℝ) / 2)]

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma pow_le_pow_of_one_le {x : ℝ} (hx : 1 ≤ x) {a b : ℕ} (hab : a ≤ b) :
    x ^ a ≤ x ^ b :=
  pow_le_pow_right₀ hx hab

/-- Standalone opaque polynomial range bound (avoids `whnf` unfolding of `let`-chains). -/
private lemma goI_range_poly_bound
    {X L_log d post T ovl l_loc r₁ J₁ χ₁ l₁ C₁ r₂ J₂ χ₂ l₂b : ℝ}
    (hX1 : 1 ≤ X) (hL_nn : 0 ≤ L_log) (hd_nn : 0 ≤ d)
    (hT_nn : 0 ≤ T) (hovl_nn : 0 ≤ ovl) (hlloc_nn : 0 ≤ l_loc)
    (hr₁_nn : 0 ≤ r₁) (hJ₁_nn : 0 ≤ J₁)
    (hC₁_nn : 0 ≤ C₁) (hr₂_nn : 0 ≤ r₂) (hJ₂_nn : 0 ≤ J₂)
    (hL_le : L_log ≤ X) (hd_le : d ≤ X) (hpost_le : post ≤ X)
    (hT_eq : T = 320 * L_log ^ 2)
    (hovl_eq : ovl = (6 * d + 1) ^ 2 * (4 * (1 + (2 * d + 1) ^ 2)))
    (hlloc_le : l_loc ≤ 6 * ovl * T + 41 * L_log + 2)
    (hr₁_eq : r₁ = (2 * l_loc + 1) * (3 * d))
    (hJ₁_eq : J₁ = 16 * T * ((2 * (l_loc * (3 * d)) + 1) ^ 2 * (1 + (2 * d + 1) ^ 2)))
    (hχ₁_eq : χ₁ = (2 * r₁ + 1) ^ 2 * J₁)
    (hl₁_le : l₁ ≤ 6 * χ₁ + 41 * L_log + 2)
    (hC₁_eq : C₁ = l₁ * r₁)
    (hr₂_eq : r₂ = r₁ + 2 * C₁)
    (hJ₂_eq : J₂ = (2 * C₁ + 1) ^ 2 * J₁)
    (hχ₂_eq : χ₂ = (2 * r₂ + 1) ^ 2 * J₂)
    (hl₂b_le : l₂b ≤ 6 * χ₂ + 41 * L_log + 2) :
    post + 6 * (4 * (r₁ + C₁ + 1)) + 2 * (4 * (r₂ + l₂b * r₂ + 1)) + d ≤ (1000 * X) ^ 285 := by
  let Y : ℝ := 1000 * X
  have hY_ge : (1000 : ℝ) ≤ Y := by dsimp only [Y]; linarith
  have hY1 : (1 : ℝ) ≤ Y := by linarith
  have hY_pos : 0 < Y := by linarith
  have hX_le_Y : X ≤ Y := by dsimp only [Y]; linarith
  have hY_pow : ∀ a b : ℕ, a ≤ b → Y ^ a ≤ Y ^ b := fun a b hab => pow_le_pow_of_one_le hY1 hab
  have hY_step : ∀ (k : ℕ) (c : ℝ), c ≤ 1000 → c * Y ^ k ≤ Y ^ (k + 1) := fun k c hc => by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (le_trans hc hY_ge) (pow_nonneg (le_of_lt hY_pos) k)
  have hT_le : T ≤ Y ^ 2 := by
    have h2 : L_log ^ 2 ≤ X ^ 2 := by gcongr
    have h3 : 320 * X ^ 2 ≤ (1000 * X) ^ 2 := by nlinarith [sq_nonneg X]
    linarith
  have hovl_le : ovl ≤ Y ^ 4 := by
    have h1 : 6 * d + 1 ≤ 7 * X := by linarith
    have h2 : 2 * d + 1 ≤ 3 * X := by linarith
    have h3 : 1 + (2 * d + 1) ^ 2 ≤ 10 * X ^ 2 := by
      have hsq : (2 * d + 1) ^ 2 ≤ (3 * X) ^ 2 := by gcongr
      have hx2 : 1 ≤ X ^ 2 := by nlinarith
      nlinarith
    have h4 : (6 * d + 1) ^ 2 ≤ (7 * X) ^ 2 := by gcongr
    have h5 : ovl ≤ (7 * X) ^ 2 * (4 * (10 * X ^ 2)) := by rw [hovl_eq]; gcongr
    have h6 : (7 * X) ^ 2 * (4 * (10 * X ^ 2)) = 1960 * X ^ 4 := by ring
    have h7 : 1960 * X ^ 4 ≤ (1000 * X) ^ 4 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hlloc_Y : l_loc ≤ Y ^ 7 := by
    have hprod : ovl * T ≤ Y ^ 6 := by
      calc ovl * T ≤ Y ^ 4 * Y ^ 2 := mul_le_mul hovl_le hT_le hT_nn (by positivity)
        _ = Y ^ 6 := by rw [← pow_add]
    have hL6 : L_log ≤ Y ^ 6 := le_trans (le_trans hL_le hX_le_Y) (by simpa using hY_pow 1 6 (by decide))
    have h16 : 1 ≤ Y ^ 6 := by simpa using hY_pow 0 6 (by decide)
    exact le_trans (by linarith : l_loc ≤ 49 * Y ^ 6) (hY_step 6 49 (by norm_num))
  have hr₁_Y : r₁ ≤ Y ^ 9 := by
    have h1 : 2 * l_loc + 1 ≤ 3 * Y ^ 7 := by
      have h17 : 1 ≤ Y ^ 7 := by simpa using hY_pow 0 7 (by decide)
      linarith
    have h2 : 3 * d ≤ 3 * Y := by linarith
    have h3 : r₁ ≤ 9 * Y ^ 8 := by
      calc r₁ = (2 * l_loc + 1) * (3 * d) := hr₁_eq
        _ ≤ (3 * Y ^ 7) * (3 * Y) := by gcongr
        _ = 9 * Y ^ 8 := by rw [show Y ^ 8 = Y ^ 7 * Y from pow_succ Y 7]; ring
    exact le_trans h3 (hY_step 8 9 (by norm_num))
  have hJ₁_Y : J₁ ≤ Y ^ 22 := by
    have h1 : 2 * (l_loc * (3 * d)) + 1 ≤ 7 * Y ^ 8 := by
      have hm : l_loc * (3 * d) ≤ Y ^ 7 * (3 * Y) :=
        mul_le_mul hlloc_Y (by linarith) (by positivity) (by positivity)
      have h8 : Y ^ 7 * (3 * Y) = 3 * Y ^ 8 := by rw [pow_succ Y 7]; ring
      have h18 : 1 ≤ Y ^ 8 := by simpa using hY_pow 0 8 (by decide)
      linarith
    have h2 : 1 + (2 * d + 1) ^ 2 ≤ 10 * Y ^ 2 := by
      have hsq : (2 * d + 1) ^ 2 ≤ (3 * Y) ^ 2 := by gcongr; linarith
      have hy2 : 1 ≤ Y ^ 2 := by simpa using hY_pow 0 2 (by decide)
      nlinarith
    have h4 : J₁ ≤ 16 * Y ^ 2 * ((7 * Y ^ 8) ^ 2 * (10 * Y ^ 2)) := by rw [hJ₁_eq]; gcongr
    have h5 : 16 * Y ^ 2 * ((7 * Y ^ 8) ^ 2 * (10 * Y ^ 2)) = 7840 * Y ^ 20 := by
      have halg : ∀ y : ℝ, 16 * y ^ 2 * ((7 * y ^ 8) ^ 2 * (10 * y ^ 2)) = 7840 * y ^ 20 :=
        fun y => by ring
      exact halg Y
    have h6 : 7840 * Y ^ 20 ≤ Y ^ 22 := by
      calc 7840 * Y ^ 20 ≤ 8 * (1000 * Y ^ 20) := by
            have : 0 ≤ Y ^ 20 := by positivity
            linarith
        _ ≤ 8 * Y ^ 21 := mul_le_mul_of_nonneg_left (hY_step 20 1000 le_rfl) (by norm_num)
        _ ≤ Y ^ 22 := hY_step 21 8 (by norm_num)
    linarith
  have hχ₁_Y : χ₁ ≤ Y ^ 41 := by
    have h1 : 2 * r₁ + 1 ≤ 3 * Y ^ 9 := by
      have h19 : 1 ≤ Y ^ 9 := by simpa using hY_pow 0 9 (by decide)
      linarith
    have h2 : χ₁ ≤ (3 * Y ^ 9) ^ 2 * Y ^ 22 := by rw [hχ₁_eq]; gcongr
    have h3 : (3 * Y ^ 9) ^ 2 * Y ^ 22 = 9 * Y ^ 40 := by
      rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]; ring
    exact le_trans h2 (by rw [h3]; exact hY_step 40 9 (by norm_num))
  have hl₁_Y : l₁ ≤ Y ^ 42 := by
    have hL41 : L_log ≤ Y ^ 41 := le_trans (le_trans hL_le hX_le_Y) (by simpa using hY_pow 1 41 (by decide))
    have h141 : 1 ≤ Y ^ 41 := by simpa using hY_pow 0 41 (by decide)
    exact le_trans (by linarith : l₁ ≤ 49 * Y ^ 41) (hY_step 41 49 (by norm_num))
  have hC₁_Y : C₁ ≤ Y ^ 51 := by
    calc C₁ = l₁ * r₁ := hC₁_eq
      _ ≤ Y ^ 42 * Y ^ 9 := by gcongr
      _ = Y ^ 51 := by rw [← pow_add]
  have hP₁_Y : 4 * (r₁ + C₁ + 1) ≤ Y ^ 52 := by
    have h9 : r₁ ≤ Y ^ 51 := le_trans hr₁_Y (hY_pow 9 51 (by decide))
    have h0 : 1 ≤ Y ^ 51 := by simpa using hY_pow 0 51 (by decide)
    exact le_trans (by linarith : 4 * (r₁ + C₁ + 1) ≤ 12 * Y ^ 51) (hY_step 51 12 (by norm_num))
  have hr₂_Y : r₂ ≤ Y ^ 52 := by
    have h9 : r₁ ≤ Y ^ 51 := le_trans hr₁_Y (hY_pow 9 51 (by decide))
    exact le_trans (by linarith : r₂ ≤ 3 * Y ^ 51) (hY_step 51 3 (by norm_num))
  have hJ₂_Y : J₂ ≤ Y ^ 125 := by
    have h1 : 2 * C₁ + 1 ≤ 3 * Y ^ 51 := by
      have h0 : 1 ≤ Y ^ 51 := by simpa using hY_pow 0 51 (by decide)
      linarith
    have h2 : J₂ ≤ (3 * Y ^ 51) ^ 2 * Y ^ 22 := by rw [hJ₂_eq]; gcongr
    have h3 : (3 * Y ^ 51) ^ 2 * Y ^ 22 = 9 * Y ^ 124 := by
      rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]; ring
    exact le_trans h2 (by rw [h3]; exact hY_step 124 9 (by norm_num))
  have hχ₂_Y : χ₂ ≤ Y ^ 230 := by
    have h1 : 2 * r₂ + 1 ≤ 3 * Y ^ 52 := by
      have h0 : 1 ≤ Y ^ 52 := by simpa using hY_pow 0 52 (by decide)
      linarith
    have h2 : χ₂ ≤ (3 * Y ^ 52) ^ 2 * Y ^ 125 := by rw [hχ₂_eq]; gcongr
    have h3 : (3 * Y ^ 52) ^ 2 * Y ^ 125 = 9 * Y ^ 229 := by
      rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]; ring
    exact le_trans h2 (by rw [h3]; exact hY_step 229 9 (by norm_num))
  have hl₂b_Y : l₂b ≤ Y ^ 231 := by
    have hL : L_log ≤ Y ^ 230 := le_trans (le_trans hL_le hX_le_Y) (by simpa using hY_pow 1 230 (by decide))
    have h0 : 1 ≤ Y ^ 230 := by simpa using hY_pow 0 230 (by decide)
    exact le_trans (by linarith : l₂b ≤ 49 * Y ^ 230) (hY_step 230 49 (by norm_num))
  have hP₂b_Y : 4 * (r₂ + l₂b * r₂ + 1) ≤ Y ^ 284 := by
    have hprod : l₂b * r₂ ≤ Y ^ 283 := by
      calc l₂b * r₂ ≤ Y ^ 231 * Y ^ 52 := by gcongr
        _ = Y ^ 283 := by rw [← pow_add]
    have hr2' : r₂ ≤ Y ^ 283 := le_trans hr₂_Y (hY_pow 52 283 (by decide))
    have h0 : 1 ≤ Y ^ 283 := one_le_pow₀ hY1
    have hsum : ∀ a b c : ℝ, a ≤ c → b ≤ c → 1 ≤ c → 4 * (a + b + 1) ≤ 12 * c := by
      intro a b c ha hb hc; linarith only [ha, hb, hc]
    exact le_trans (hsum _ _ _ hr2' hprod h0) (hY_step 283 12 (by norm_num))
  have hpost' : post ≤ Y ^ 284 := le_trans (le_trans hpost_le hX_le_Y) (by simpa using hY_pow 1 284 (by decide))
  have hd' : d ≤ Y ^ 284 := le_trans (le_trans hd_le hX_le_Y) (by simpa using hY_pow 1 284 (by decide))
  have hP1' : 4 * (r₁ + C₁ + 1) ≤ Y ^ 284 := le_trans hP₁_Y (hY_pow 52 284 (by decide))
  have hsum : ∀ a b c d z : ℝ, a ≤ z → b ≤ z → c ≤ z → d ≤ z →
      a + 6 * b + 2 * c + d ≤ 10 * z := by
    intro a b c d z ha hb hc hd; linarith only [ha, hb, hc, hd]
  exact le_trans (hsum _ _ _ _ _ hpost' hP1' hP₂b_Y hd') (hY_step 284 10 (by norm_num))

set_option maxHeartbeats 400000 in
/-- **Proof of `[GoI, Proposition 3.17]` / Appendix C Lemma C.5(2)–(3) (`GoIProp317SpectralFlowBlocking`):**
Unconditionally eliminates the `hFlow` hypothesis by combining:
- `word_localized_spectral_flow_approx` (`C5_WordFlow.lean`),
- `car_blocking_2d_four_layers` (Section 2),
- `wordInitPureState_circuit_prep` (Section 3),
- `traceNorm_fermPartialTraceAnc_le` and `traceNorm_unitary_conj` (Section 1). -/
theorem goI_prop317_spectral_flow_blocking_proof : GoIProp317SpectralFlowBlocking := by
  intro k₀ C_diam deg_diam hk₀ hC_diam
  let C_poly : ℝ := (1000 * (C_diam + 1) * (2 : ℝ) ^ (deg_diam + 1)) ^ 285
  let deg : ℕ := 285 * (deg_diam + 1)
  refine ⟨C_poly, deg, by positivity, ?_⟩
  intro L anc ε word postLayers hL hε0 hεhalf hSmall hDiam hPost _ _ _
  let Λ : Finset Site := openSquare L
  have hΛ_ne : Λ.Nonempty := by
    refine ⟨(1, 1), ?_⟩
    simp only [Λ, openSquare, openRect, Finset.mem_product, Finset.mem_Icc]
    have hL1 : (1 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
    exact ⟨⟨le_rfl, hL1⟩, ⟨le_rfl, hL1⟩⟩
  have hΛ_card_ge1 : (1 : ℝ) ≤ (Λ.card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr hΛ_ne
  let n : ℝ := (Λ.card : ℝ)
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hΛ_card_ge1
  let L_log : ℝ := Real.log (n / ε)
  have hne_gt2 : 2 < n / ε := by
    rw [lt_div_iff₀ hε0]; linarith
  have hLlog_ge : (1 : ℝ) / 2 ≤ L_log :=
    le_trans half_le_log_two (Real.log_le_log zero_lt_two (le_of_lt hne_gt2))
  have hLlog_pos : 0 < L_log := by linarith
  have hexp_Llog : Real.exp L_log = n / ε := Real.exp_log (by positivity)
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := two_le_exp_one
  -- Unified upper-bound variable X = (C_diam + 1) * (2 * L_log)^(deg_diam + 1) ≥ 1
  let X : ℝ := (C_diam + 1) * (2 * L_log) ^ (deg_diam + 1)
  have h2L_ge1 : 1 ≤ 2 * L_log := by linarith
  have hX_ge1 : 1 ≤ X := by
    have h1 : 1 ≤ (2 * L_log) ^ (deg_diam + 1) := one_le_pow₀ h2L_ge1
    nlinarith
  have hLlog_le_X : L_log ≤ X := by
    have h1 : 2 * L_log ≤ (2 * L_log) ^ (deg_diam + 1) := by
      calc 2 * L_log = (2 * L_log) ^ 1 := (pow_one _).symm
        _ ≤ (2 * L_log) ^ (deg_diam + 1) := pow_le_pow_of_one_le h2L_ge1 (Nat.succ_le_succ (Nat.zero_le _))
    nlinarith
  have hB_le_X : C_diam * L_log ^ deg_diam ≤ X := by
    have h1 : L_log ^ deg_diam ≤ (2 * L_log) ^ deg_diam := by gcongr; linarith
    have h2 : (2 * L_log) ^ deg_diam ≤ (2 * L_log) ^ (deg_diam + 1) :=
      pow_le_pow_of_one_le h2L_ge1 (Nat.le_succ _)
    have h3 : 0 ≤ (2 * L_log) ^ (deg_diam + 1) := by positivity
    nlinarith
  have hd_le_X : (word.diamBound : ℝ) ≤ X := le_trans hDiam hB_le_X
  have hpost_le_X : (fermCircuitRange postLayers : ℝ) ≤ X := le_trans hPost hB_le_X
  -- Step 1: Spectral-flow parameters (σ, T, l_loc)
  let σ : ℝ := 20 * L_log
  let T : ℝ := 320 * L_log ^ 2
  have hσ_pos : 0 < σ := by positivity
  have hT_nonneg : 0 ≤ T := by positivity
  let l_loc : ℕ := Nat.ceil (6 * wordHamOverlap word * T + 41 * L_log) + 1
  have hk₀_anc : 1 ≤ k₀ + anc := le_trans hk₀ (Nat.le_add_right k₀ anc)
  -- Run word_localized_spectral_flow_approx
  obtain ⟨G_loc, w_loc, hGloc_diam, hwloc_0, hwloc_bd, hwloc_site, hwloc_tot,
      hUloc_unit, _, hUloc_err⟩ :=
    word_localized_spectral_flow_approx hk₀_anc word hSmall hσ_pos hT_nonneg l_loc
  let U_loc := timeOrderedExp (fun s => Complex.I • G_loc.K s) 0 1
  -- Error bound 1: 32 * n * (...) ≤ 3 * ε / 16
  have hpow2_exp : ∀ k : ℕ, (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := fun k => by
    calc (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := by gcongr
      _ = Real.exp ((k : ℝ) * 1) := (Real.exp_natCast_mul k 1).symm
      _ = Real.exp (k : ℝ) := by rw [mul_one]
  have hLlog_le_exp : L_log ≤ Real.exp L_log := by
    linarith [Real.add_one_le_exp L_log]
  have hpref_41 : 1024 * (n / ε) * T ≤ Real.exp (41 * L_log) := by
    have hT_exp : T ≤ 320 * Real.exp (2 * L_log) := by
      have hsq : L_log ^ 2 ≤ Real.exp (2 * L_log) := by
        calc L_log ^ 2 ≤ (Real.exp L_log) ^ 2 := by gcongr
          _ = Real.exp (((2 : ℕ) : ℝ) * L_log) := (Real.exp_natCast_mul 2 L_log).symm
          _ = Real.exp (2 * L_log) := by norm_num
      show 320 * L_log ^ 2 ≤ 320 * Real.exp (2 * L_log); gcongr
    have hc_exp : (1024 : ℝ) * 320 ≤ Real.exp (38 * L_log) := by
      calc (1024 : ℝ) * 320 ≤ (2 : ℝ) ^ 19 := by norm_num
        _ ≤ Real.exp (19 : ℝ) := hpow2_exp 19
        _ ≤ Real.exp (38 * L_log) := Real.exp_le_exp.mpr (by linarith)
    calc 1024 * (n / ε) * T
        ≤ 1024 * Real.exp L_log * (320 * Real.exp (2 * L_log)) := by
          rw [hexp_Llog]; gcongr
      _ = ((1024 : ℝ) * 320) * Real.exp (3 * L_log) := by
          have hadd : Real.exp L_log * Real.exp (2 * L_log) = Real.exp (3 * L_log) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [← hadd]; ring
      _ ≤ Real.exp (38 * L_log) * Real.exp (3 * L_log) :=
          mul_le_mul_of_nonneg_right hc_exp (le_of_lt (Real.exp_pos _))
      _ = Real.exp (41 * L_log) := by rw [← Real.exp_add]; congr 1; ring
  have herr_sf1 : 32 * n * (2 * Real.exp (-(σ ^ 2 / 8))) ≤ ε / 16 := by
    have h1024 : (1024 : ℝ) ≤ Real.exp (20 * L_log) := by
      calc (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
        _ ≤ Real.exp (10 : ℝ) := hpow2_exp 10
        _ ≤ Real.exp (20 * L_log) := Real.exp_le_exp.mpr (by linarith)
    have hexp_neg : Real.exp (-(σ ^ 2 / 8)) ≤ Real.exp (-(21 * L_log)) := by
      apply Real.exp_le_exp.mpr
      show -( (20 * L_log) ^ 2 / 8 ) ≤ -(21 * L_log)
      nlinarith
    have hmul : 1024 * (n / ε) * Real.exp (-(σ ^ 2 / 8)) ≤ 1 := by
      calc 1024 * (n / ε) * Real.exp (-(σ ^ 2 / 8))
          ≤ Real.exp (20 * L_log) * Real.exp L_log * Real.exp (-(21 * L_log)) := by
            rw [hexp_Llog]; gcongr
        _ = Real.exp (20 * L_log + L_log + -(21 * L_log)) := by rw [← Real.exp_add, ← Real.exp_add]
        _ = 1 := by ring_nf; simp
    have : 32 * n * (2 * Real.exp (-(σ ^ 2 / 8))) =
        (ε / 16) * (1024 * (n / ε) * Real.exp (-(σ ^ 2 / 8))) := by field_simp; ring
    rw [this]; nlinarith
  have herr_sf2 : 32 * n * (σ * Real.sqrt (2 / Real.pi) * Real.exp (-(T ^ 2 / (2 * σ ^ 2)))) ≤ ε / 16 := by
    have hsqrt_le1 : Real.sqrt (2 / Real.pi) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one Real.pi_pos]
      linarith [Real.two_le_pi]
    have h10240 : (512 : ℝ) * 20 ≤ Real.exp (28 * L_log) := by
      calc (512 : ℝ) * 20 ≤ (2 : ℝ) ^ 14 := by norm_num
        _ ≤ Real.exp (14 : ℝ) := hpow2_exp 14
        _ ≤ Real.exp (28 * L_log) := Real.exp_le_exp.mpr (by linarith)
    have hexp_neg : Real.exp (-(T ^ 2 / (2 * σ ^ 2))) ≤ Real.exp (-(30 * L_log)) := by
      apply Real.exp_le_exp.mpr
      have hratio : T ^ 2 / (2 * σ ^ 2) = 128 * L_log ^ 2 := by
        simp only [T, σ]; field_simp; ring
      rw [hratio]; nlinarith
    have hσ_le : σ ≤ 20 * Real.exp L_log := by
      show 20 * L_log ≤ 20 * Real.exp L_log; linarith
    have hmul : 512 * (n / ε) * (σ * Real.sqrt (2 / Real.pi) * Real.exp (-(T ^ 2 / (2 * σ ^ 2)))) ≤ 1 := by
      have hmid : σ * Real.sqrt (2 / Real.pi) * Real.exp (-(T ^ 2 / (2 * σ ^ 2))) ≤
          20 * Real.exp L_log * 1 * Real.exp (-(30 * L_log)) :=
        mul_le_mul (mul_le_mul hσ_le hsqrt_le1 (Real.sqrt_nonneg _) (by positivity))
          hexp_neg (le_of_lt (Real.exp_pos _)) (by positivity)
      calc 512 * (n / ε) * (σ * Real.sqrt (2 / Real.pi) * Real.exp (-(T ^ 2 / (2 * σ ^ 2))))
          ≤ 512 * (n / ε) * (20 * Real.exp L_log * 1 * Real.exp (-(30 * L_log))) :=
            mul_le_mul_of_nonneg_left hmid (by positivity)
        _ = ((512 : ℝ) * 20) * Real.exp (2 * L_log) * Real.exp (-(30 * L_log)) := by
            have hadd : Real.exp L_log * Real.exp L_log = Real.exp (2 * L_log) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [← hexp_Llog, ← hadd]; ring
        _ ≤ Real.exp (28 * L_log) * Real.exp (2 * L_log) * Real.exp (-(30 * L_log)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h10240 (le_of_lt (Real.exp_pos _)))
              (le_of_lt (Real.exp_pos _))
        _ = Real.exp (28 * L_log + 2 * L_log + -(30 * L_log)) := by rw [← Real.exp_add, ← Real.exp_add]
        _ = 1 := by ring_nf; simp
    have : 32 * n * (σ * Real.sqrt (2 / Real.pi) * Real.exp (-(T ^ 2 / (2 * σ ^ 2)))) =
        (ε / 16) * (512 * (n / ε) * (σ * Real.sqrt (2 / Real.pi) * Real.exp (-(T ^ 2 / (2 * σ ^ 2))))) := by
      field_simp; ring
    rw [this]; nlinarith
  have herr_sf3 : 32 * n * (2 * T * Real.exp (2 * Real.exp 1 * wordHamOverlap word * T - (l_loc : ℝ))) ≤ ε / 16 := by
    have hovl_nn : 0 ≤ wordHamOverlap word := by unfold wordHamOverlap; positivity
    have hmul_e : 2 * Real.exp 1 * wordHamOverlap word * T ≤ 6 * wordHamOverlap word * T := by
      have h0 : 0 ≤ wordHamOverlap word * T := mul_nonneg hovl_nn hT_nonneg
      nlinarith [he3]
    have hl_ge : 2 * Real.exp 1 * wordHamOverlap word * T + 41 * L_log ≤ (l_loc : ℝ) := by
      have hceil : 6 * wordHamOverlap word * T + 41 * L_log ≤ (l_loc : ℝ) := by
        have := Nat.le_ceil (6 * wordHamOverlap word * T + 41 * L_log)
        push_cast [l_loc]; linarith
      linarith
    have hexp_neg : Real.exp (2 * Real.exp 1 * wordHamOverlap word * T - (l_loc : ℝ)) ≤
        Real.exp (-(41 * L_log)) := Real.exp_le_exp.mpr (by linarith)
    have hmul : 1024 * (n / ε) * T *
        Real.exp (2 * Real.exp 1 * wordHamOverlap word * T - (l_loc : ℝ)) ≤ 1 := by
      calc 1024 * (n / ε) * T * Real.exp (2 * Real.exp 1 * wordHamOverlap word * T - (l_loc : ℝ))
          ≤ Real.exp (41 * L_log) * Real.exp (-(41 * L_log)) := by gcongr
        _ = 1 := by rw [← Real.exp_add]; simp
    have : 32 * n * (2 * T * Real.exp (2 * Real.exp 1 * wordHamOverlap word * T - (l_loc : ℝ))) =
        (ε / 16) * (1024 * (n / ε) * T *
          Real.exp (2 * Real.exp 1 * wordHamOverlap word * T - (l_loc : ℝ))) := by
      field_simp; ring
    rw [this]; nlinarith
  have herr_sf_tot : traceNorm (U_loc * wordInitPureState word * U_locᴴ - wordFilteredState word) ≤ 3 * ε / 16 := by
    calc traceNorm (U_loc * wordInitPureState word * U_locᴴ - wordFilteredState word)
        ≤ 32 * n * (2 * Real.exp (-(σ ^ 2 / 8)) +
            σ * Real.sqrt (2 / Real.pi) * Real.exp (-(T ^ 2 / (2 * σ ^ 2))) +
            2 * T * Real.exp (2 * Real.exp 1 * wordHamOverlap word * T - (l_loc : ℝ))) := hUloc_err
      _ = 32 * n * (2 * Real.exp (-(σ ^ 2 / 8))) +
          32 * n * (σ * Real.sqrt (2 / Real.pi) * Real.exp (-(T ^ 2 / (2 * σ ^ 2)))) +
          32 * n * (2 * T * Real.exp (2 * Real.exp 1 * wordHamOverlap word * T - (l_loc : ℝ))) := by ring
      _ ≤ ε / 16 + ε / 16 + ε / 16 := by linarith
      _ = 3 * ε / 16 := by ring
  -- Step 2: 2D 4-layer CAR blocking parameters
  let r₁ : ℕ := (2 * l_loc + 1) * (3 * word.diamBound)
  let J₁ : ℝ := 16 * T * (((2 * (l_loc * (3 * word.diamBound)) + 1) ^ 2 *
    (1 + (2 * word.diamBound + 1) ^ 2) : ℕ) : ℝ)
  let M : ℝ := 16 * T * n
  let χ₁ : ℝ := (((2 * r₁ + 1) ^ 2 : ℕ) : ℝ) * J₁
  let l₁ : ℕ := Nat.ceil (6 * χ₁ + 41 * L_log) + 1
  let C₁ : ℕ := l₁ * r₁
  let r₂ : ℕ := r₁ + 2 * C₁
  let J₂ : ℝ := (((2 * C₁ + 1) ^ 2 : ℕ) : ℝ) * J₁
  let χ₂ : ℝ := (((2 * r₂ + 1) ^ 2 : ℕ) : ℝ) * J₂
  let l₂b : ℕ := Nat.ceil (6 * χ₂ + 41 * L_log) + 1
  have hJ₁_nn : 0 ≤ J₁ := by positivity
  have hM_nn : 0 ≤ M := by positivity
  have hl₁_ge1 : 1 ≤ l₁ := Nat.le_add_left 1 _
  have hl₂b_ge1 : 1 ≤ l₂b := Nat.le_add_left 1 _
  obtain ⟨blockLayers, hblock_range, hblock_err⟩ :=
    car_blocking_2d_four_layers hΛ_ne G_loc w_loc hJ₁_nn hM_nn hl₁_ge1 hl₁_ge1 hl₂b_ge1
      (fun X hX => (hGloc_diam X hX).2) hwloc_0 (fun X hX u _ => hwloc_bd X hX u)
      hwloc_site hwloc_tot
  -- Error bound 2: opNorm (U_loc - U_block) ≤ 3 * ε / 32
  have hblock_err_eps : opNorm (U_loc - fermCircuitUnitary blockLayers) ≤ 3 * ε / 32 := by
    have h1_bound : ∀ (χ_v : ℝ) (l_v : ℕ), 0 ≤ χ_v →
        6 * χ_v + 41 * L_log ≤ (l_v : ℝ) →
        2 * M * Real.exp (2 * Real.exp 1 * χ_v - (l_v : ℝ)) ≤ ε / 32 := by
      intro χ_v l_v hχv hlv
      have hexp_le : Real.exp (2 * Real.exp 1 * χ_v - (l_v : ℝ)) ≤ Real.exp (-(41 * L_log)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hmul : 1024 * (n / ε) * T * Real.exp (2 * Real.exp 1 * χ_v - (l_v : ℝ)) ≤ 1 := by
        calc 1024 * (n / ε) * T * Real.exp (2 * Real.exp 1 * χ_v - (l_v : ℝ))
            ≤ Real.exp (41 * L_log) * Real.exp (-(41 * L_log)) := by gcongr
          _ = 1 := by rw [← Real.exp_add]; simp
      have heq : 2 * M * Real.exp (2 * Real.exp 1 * χ_v - (l_v : ℝ)) =
          (ε / 32) * (1024 * (n / ε) * T * Real.exp (2 * Real.exp 1 * χ_v - (l_v : ℝ))) := by
        simp only [M]; field_simp; ring
      rw [heq]; nlinarith
    have hl₁_real : 6 * χ₁ + 41 * L_log ≤ (l₁ : ℝ) := by
      have := Nat.le_ceil (6 * χ₁ + 41 * L_log); push_cast [l₁]; linarith
    have hl₂b_real : 6 * χ₂ + 41 * L_log ≤ (l₂b : ℝ) := by
      have := Nat.le_ceil (6 * χ₂ + 41 * L_log); push_cast [l₂b]; linarith
    have he1 := h1_bound χ₁ l₁ (by positivity) hl₁_real
    have he2 := h1_bound χ₂ l₂b (by positivity) hl₂b_real
    have hsplit : 2 * M * (Real.exp (2 * Real.exp 1 * χ₁ - (l₁ : ℝ)) +
        Real.exp (2 * Real.exp 1 * χ₁ - (l₁ : ℝ)) +
        Real.exp (2 * Real.exp 1 * χ₂ - (l₂b : ℝ))) =
        2 * M * Real.exp (2 * Real.exp 1 * χ₁ - (l₁ : ℝ)) +
        2 * M * Real.exp (2 * Real.exp 1 * χ₁ - (l₁ : ℝ)) +
        2 * M * Real.exp (2 * Real.exp 1 * χ₂ - (l₂b : ℝ)) := by ring
    linarith
  -- Step 3: 1-layer parity-even preparation of wordInitPureState word
  obtain ⟨loc, initLayer, hloc_props, hinit_diam, hinit_eq⟩ :=
    wordInitPureState_circuit_prep word
  let allLayers : List (FermCircuitLayer Λ (k₀ + anc)) :=
    postLayers ++ blockLayers ++ [initLayer]
  -- Step 4: Clean polynomial range bound via standalone lemma goI_range_poly_bound
  have hrange_bound : (fermCircuitRange allLayers : ℝ) ≤ C_poly * L_log ^ deg := by
    have hall_range_nat : fermCircuitRange allLayers =
        fermCircuitRange postLayers +
          (2 * (4 * (r₁ + C₁ + 1) + 4 * (r₁ + l₁ * r₁ + 1)) +
           2 * (4 * (r₁ + C₁ + 1) + 4 * (r₂ + l₂b * r₂ + 1))) +
          word.diamBound := by
      have hinit_r : fermCircuitRange [initLayer] = word.diamBound := by
        simp [fermCircuitRange, hinit_diam]
      simp only [allLayers, fermCircuitRange_append, hblock_range, hinit_r]
      rfl
    have hall_range_real : (fermCircuitRange allLayers : ℝ) =
        (fermCircuitRange postLayers : ℝ) +
          6 * (4 * ((r₁ : ℝ) + (C₁ : ℝ) + 1)) +
          2 * (4 * ((r₂ : ℝ) + (l₂b : ℝ) * (r₂ : ℝ) + 1)) +
          (word.diamBound : ℝ) := by
      rw [hall_range_nat]; push_cast [C₁]; ring
    rw [hall_range_real]
    have hlloc_ub : (l_loc : ℝ) ≤ 6 * wordHamOverlap word * T + 41 * L_log + 2 := by
      have := Nat.ceil_lt_add_one (a := 6 * wordHamOverlap word * T + 41 * L_log)
        (by unfold wordHamOverlap; positivity)
      push_cast [l_loc]; linarith
    have hl₁_ub : (l₁ : ℝ) ≤ 6 * χ₁ + 41 * L_log + 2 := by
      have := Nat.ceil_lt_add_one (a := 6 * χ₁ + 41 * L_log) (by positivity)
      push_cast [l₁]; linarith
    have hl₂b_ub : (l₂b : ℝ) ≤ 6 * χ₂ + 41 * L_log + 2 := by
      have := Nat.ceil_lt_add_one (a := 6 * χ₂ + 41 * L_log) (by positivity)
      push_cast [l₂b]; linarith
    have hbound := goI_range_poly_bound
      (X := X) (L_log := L_log) (d := (word.diamBound : ℝ)) (post := (fermCircuitRange postLayers : ℝ))
      (T := T) (ovl := wordHamOverlap word) (l_loc := (l_loc : ℝ))
      (r₁ := (r₁ : ℝ)) (J₁ := J₁) (χ₁ := χ₁) (l₁ := (l₁ : ℝ)) (C₁ := (C₁ : ℝ))
      (r₂ := (r₂ : ℝ)) (J₂ := J₂) (χ₂ := χ₂) (l₂b := (l₂b : ℝ))
      hX_ge1 (le_of_lt hLlog_pos) (Nat.cast_nonneg _)
      hT_nonneg (by unfold wordHamOverlap; positivity) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) hJ₁_nn (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
      hLlog_le_X hd_le_X hpost_le_X rfl rfl hlloc_ub
      (by simp only [r₁]; push_cast; ring)
      (by simp only [J₁]; push_cast; ring)
      (by simp only [χ₁]; push_cast; ring)
      hl₁_ub
      (by simp only [C₁]; push_cast; ring)
      (by simp only [r₂]; push_cast; ring)
      (by simp only [J₂]; push_cast; ring)
      (by simp only [χ₂]; push_cast; ring)
      hl₂b_ub
    have hCpoly_eq : (1000 * X) ^ 285 = C_poly * L_log ^ deg := by
      dsimp only [X, C_poly, deg]
      rw [mul_pow (2 : ℝ) L_log, ← mul_assoc, ← mul_assoc, mul_pow _ (L_log ^ _),
        ← pow_mul, Nat.mul_comm (deg_diam + 1)]
    rwa [hCpoly_eq] at hbound
  -- Step 5: Assemble IsFermThermallyTrivial with m = 1, p 0 = 1
  refine ⟨1, fun _ => 1, fun _ => anc, fun _ => loc, fun _ => allLayers,
    fun _ => zero_le_one, by simp, fun _ => hloc_props, fun _ => hrange_bound, ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Complex.ofReal_one,
    one_smul]
  -- Trace-norm error ≤ ε / 2
  unfold wordPostTarget
  rw [← fermPartialTraceAnc_sub]
  let U_post := fermCircuitUnitary postLayers
  let U_block := fermCircuitUnitary blockLayers
  have hUpost_unit : IsUnitaryMat U_post := fermCircuitUnitary_isUnitary postLayers
  have hUblock_unit : IsUnitaryMat U_block := fermCircuitUnitary_isUnitary blockLayers
  have hall_u : fermCircuitUnitary allLayers = U_post * U_block * initLayer.unitary := by
    have hinit_u : fermCircuitUnitary [initLayer] = initLayer.unitary := by
      simp [fermCircuitUnitary]
    simp only [allLayers, fermCircuitUnitary_append, hinit_u, U_post, U_block]
  have hstate_eq :
      fermCircuitUnitary allLayers * prodFermSiteState loc * (fermCircuitUnitary allLayers)ᴴ =
      U_post * (U_block * wordInitPureState word * U_blockᴴ) * U_postᴴ := by
    rw [hall_u, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc U_post * U_block * initLayer.unitary * prodFermSiteState loc *
            (initLayer.unitaryᴴ * (U_blockᴴ * U_postᴴ))
        = U_post * (U_block * (initLayer.unitary * prodFermSiteState loc * initLayer.unitaryᴴ) *
            U_blockᴴ) * U_postᴴ := by simp only [Matrix.mul_assoc]
      _ = U_post * (U_block * wordInitPureState word * U_blockᴴ) * U_postᴴ := by rw [hinit_eq]
  rw [hstate_eq]
  have hdiff_conj :
      U_post * wordFilteredState word * U_postᴴ -
        U_post * (U_block * wordInitPureState word * U_blockᴴ) * U_postᴴ =
      U_post * (wordFilteredState word - U_block * wordInitPureState word * U_blockᴴ) * U_postᴴ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff_conj]
  obtain ⟨Φ₀, hΦ₀_norm, hΦ₀_ket, _⟩ := wordInitPureState_eq_ketBra word
  have hneg_tn : ∀ A : ClOp Λ (k₀ + anc), traceNorm (-A) = traceNorm A := fun A => by
    unfold traceNorm; simp
  have hsplit_tn :
      traceNorm (wordFilteredState word - U_block * wordInitPureState word * U_blockᴴ) ≤
      traceNorm (U_loc * wordInitPureState word * U_locᴴ - wordFilteredState word) +
      traceNorm (U_loc * wordInitPureState word * U_locᴴ - U_block * wordInitPureState word * U_blockᴴ) := by
    have heq : wordFilteredState word - U_block * wordInitPureState word * U_blockᴴ =
        -(U_loc * wordInitPureState word * U_locᴴ - wordFilteredState word) +
        (U_loc * wordInitPureState word * U_locᴴ - U_block * wordInitPureState word * U_blockᴴ) := by
      abel
    rw [heq]
    calc traceNorm (-(U_loc * wordInitPureState word * U_locᴴ - wordFilteredState word) +
            (U_loc * wordInitPureState word * U_locᴴ - U_block * wordInitPureState word * U_blockᴴ))
        ≤ traceNorm (-(U_loc * wordInitPureState word * U_locᴴ - wordFilteredState word)) +
          traceNorm (U_loc * wordInitPureState word * U_locᴴ - U_block * wordInitPureState word * U_blockᴴ) :=
          traceNorm_add_le _ _
      _ = _ := by rw [hneg_tn]
  have hblock_tn :
      traceNorm (U_loc * wordInitPureState word * U_locᴴ - U_block * wordInitPureState word * U_blockᴴ) ≤
        2 * opNorm (U_loc - U_block) := by
    rw [hΦ₀_ket]
    exact traceNorm_unitary_ketBra_sub_le hUloc_unit hUblock_unit hΦ₀_norm
  calc traceNorm (fermPartialTraceAnc
          (U_post * (wordFilteredState word - U_block * wordInitPureState word * U_blockᴴ) * U_postᴴ))
      ≤ traceNorm (U_post * (wordFilteredState word - U_block * wordInitPureState word * U_blockᴴ) * U_postᴴ) :=
        traceNorm_fermPartialTraceAnc_le _
    _ = traceNorm (wordFilteredState word - U_block * wordInitPureState word * U_blockᴴ) :=
        traceNorm_unitary_conj hUpost_unit _
    _ ≤ traceNorm (U_loc * wordInitPureState word * U_locᴴ - wordFilteredState word) +
        traceNorm (U_loc * wordInitPureState word * U_locᴴ - U_block * wordInitPureState word * U_blockᴴ) :=
        hsplit_tn
    _ ≤ 3 * ε / 16 + 2 * (3 * ε / 32) :=
      add_le_add herr_sf_tot (hblock_tn.trans (mul_le_mul_of_nonneg_left hblock_err_eps zero_le_two))
    _ ≤ ε / 2 := by linarith only [hε0]

end PerturbedThermalTriviality
