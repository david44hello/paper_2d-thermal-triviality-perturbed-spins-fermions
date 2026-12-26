-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.MatrixBasics
public import PerturbedThermalTriviality.Proofs.MajoranaCAR
public import PerturbedThermalTriviality.Proofs.C_FilterAndPurify

/-!
# Appendix C: Graded 2D Reduction Engine (`C_GradedEngine.lean`)

Imports the whitening (`G₀.PosDef`) and parity-even purification helpers from
`C_FilterAndPurify.lean`, and proves:
1. Lemma C.2(3) (time-independent parity-even generator): Even Lieb--Robinson commutator bound
   against exterior Majorana monomials and CAR conditional expectation localization
   (`lemma_C_2_part3_even_lr`).
2. Lemma C.5(1) applied to `parentPathHam`: given a `RetainedPercolationWord` carrying graded
   resource and filter properties with `maxDeg³ * epsLoc ≤ 1/100` and orthogonal parity-even
   resource projectors `Q`, proves invertibility of `parentPathSim`, parity-evenness,
   positive semidefiniteness, and uniform spectral gap `ℋ(s)² ≥ ℋ(s)/2`
   (`lemma_C_5_parent_path_gap_proof`).
3. Theorem C.1 (conditional assembly): combines `GoISection3CutsAndPercolation`,
   `GoIProp317SpectralFlowBlocking`, Lemma C.3, and Lemma C.5(1) applied to the actual
   resource projectors `wordResourceProj` (`theorem_C1_proof`).
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-! ## Lemma C.2, Part (3): Even Lieb--Robinson bound via `V(s) = exp(i s K_rest)` -/

/-- A parity-even operator supported on `Y` commutes with any single Majorana `γ_a` outside `Y`. -/
lemma even_supp_comm_majorana {Λ : Finset Site} {k₀ : ℕ}
    {Y : Finset Site} {A : ClOp Λ k₀} (hAY : IsFermSupportedOn Y A) (hEA : IsParityEven A)
    {a : MajoranaIdx Λ k₀} (ha : (a.1.1 : Site) ∉ Y) :
    A * majorana a = majorana a * A := by
  -- Use monomial expansion: every monomial I in A has |I| even and I ⊆ modesOf Y, so a ∉ I
  have hmem : A ∈ Submodule.span ℂ ((modesOf Λ k₀ Y).powerset.image majoranaMonomial : Set (ClOp Λ k₀)) := hAY
  -- Project onto even part: A = (A + P * A * P) / 2
  have hPsq : parityOp (Λ := Λ) (k₀ := k₀) * parityOp = 1 := (parityOp_props a).2.1
  have hPAP : parityOp * A * parityOp = A := by
    rw [hEA, Matrix.mul_assoc, hPsq, Matrix.mul_one]
  have hA_eq : A = ((2 : ℂ)⁻¹) • (A + parityOp * A * parityOp) := by
    rw [hPAP, ← two_smul ℂ A, smul_smul]; norm_num
  rw [hA_eq]
  -- Prove for every generator γ_I (I ⊆ modesOf Y) that (γ_I + P γ_I P) commutes with γ_a
  have hgen : ∀ I ∈ (modesOf Λ k₀ Y).powerset,
      (majoranaMonomial I + parityOp * majoranaMonomial I * parityOp) * majorana a =
      majorana a * (majoranaMonomial I + parityOp * majoranaMonomial I * parityOp) := by
    intro I hI
    rw [parityOp_conj_monomial]
    by_cases heven : Even I.card
    · rcases heven with ⟨m, hm⟩
      have hsign : (-1 : ℂ) ^ I.card = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
      rw [hsign, one_smul]
      -- γ_I is a product of 2m Majoranas distinct from a, so γ_I * γ_a = (-1)^{2m} γ_a * γ_I = γ_a * γ_I
      have haI : a ∉ I := by
        intro hmemI
        have := Finset.mem_powerset.mp hI hmemI
        simp only [modesOf, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact ha this
      have hcomm_list : ∀ l : List (MajoranaIdx Λ k₀), (∀ b ∈ l, b ≠ a) →
          l.foldr (fun b acc => majorana b * acc) 1 * majorana a =
          ((-1 : ℂ) ^ l.length) • (majorana a * l.foldr (fun b acc => majorana b * acc) 1) := by
        intro l hl
        induction l with
        | nil => simp
        | cons b tl ih =>
          simp only [List.foldr_cons, List.length_cons, pow_succ']
          have hba : b ≠ a := hl b List.mem_cons_self
          have hanti : majorana b * majorana a = -(majorana a * majorana b) := by
            have h := majorana_anticomm b a
            simp only [hba, ↓reduceIte] at h
            exact eq_neg_of_add_eq_zero_left h
          rw [Matrix.mul_assoc, ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)),
            Matrix.mul_smul, ← Matrix.mul_assoc, hanti, Matrix.neg_mul,
            smul_neg, ← neg_one_smul ℂ, smul_smul, Matrix.mul_assoc]
      have hlen : (majoranaOrderedList I).length = I.card := by
        unfold majoranaOrderedList
        rw [List.length_mergeSort, Finset.length_toList]
      have hmem_ord : ∀ b ∈ majoranaOrderedList I, b ≠ a := by
        intro b hb heq
        subst heq
        unfold majoranaOrderedList at hb
        have := (List.mergeSort_perm I.toList _).mem_iff.mp hb
        exact haI (Finset.mem_toList.mp this)
      have hcommI : majoranaMonomial I * majorana a = majorana a * majoranaMonomial I := by
        unfold majoranaMonomial
        rw [hcomm_list _ hmem_ord, hlen, hsign, one_smul]
      rw [Matrix.add_mul, Matrix.mul_add, hcommI]
    · have hodd : Odd I.card := Nat.not_even_iff_odd.mp heven
      rcases hodd with ⟨m, hm⟩
      have hsign : (-1 : ℂ) ^ I.card = -1 := by rw [hm, pow_succ, pow_mul]; norm_num
      rw [hsign, neg_one_smul, add_neg_cancel, Matrix.zero_mul, Matrix.mul_zero]
  -- Induct on Submodule.span membership
  suffices h : ∀ X ∈ Submodule.span ℂ ((modesOf Λ k₀ Y).powerset.image majoranaMonomial : Set (ClOp Λ k₀)),
      (X + parityOp * X * parityOp) * majorana a =
      majorana a * (X + parityOp * X * parityOp) by
    rw [Matrix.smul_mul, Matrix.mul_smul, h A hmem]
  intro X hX
  induction hX using Submodule.span_induction with
  | mem x hx =>
    rw [Finset.mem_coe, Finset.mem_image] at hx
    rcases hx with ⟨I, hI, rfl⟩
    exact hgen I hI
  | zero => simp
  | add x y _ _ ihx ihy =>
    have h1 : (x + y) + parityOp * (x + y) * parityOp =
        (x + parityOp * x * parityOp) + (y + parityOp * y * parityOp) := by
      simp only [Matrix.mul_add, Matrix.add_mul]; abel
    rw [h1, Matrix.add_mul, Matrix.mul_add, ihx, ihy]
  | smul c x _ ihx =>
    have h1 : c • x + parityOp * (c • x) * parityOp =
        c • (x + parityOp * x * parityOp) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add]
    rw [h1, Matrix.smul_mul, Matrix.mul_smul, ihx]

/-- A parity-even operator supported on `Y` commutes with any Majorana monomial `γ_I`
supported completely outside `Y` (regardless of the parity of `I`). -/
lemma even_supp_comm_monomial {Λ : Finset Site} {k₀ : ℕ}
    {Y : Finset Site} {A : ClOp Λ k₀} (hAY : IsFermSupportedOn Y A) (hEA : IsParityEven A)
    {I : Finset (MajoranaIdx Λ k₀)} (hI : ∀ a ∈ I, (a.1.1 : Site) ∉ Y) :
    A * majoranaMonomial I = majoranaMonomial I * A := by
  unfold majoranaMonomial
  have hmem_ord : ∀ a ∈ majoranaOrderedList I, (a.1.1 : Site) ∉ Y := by
    intro a ha
    unfold majoranaOrderedList at ha
    exact hI a (Finset.mem_toList.mp ((List.mergeSort_perm I.toList _).mem_iff.mp ha))
  generalize majoranaOrderedList I = l at hmem_ord
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldr_cons]
    have ha := hmem_ord a List.mem_cons_self
    have htl := ih (fun b hb => hmem_ord b (List.mem_cons_of_mem _ hb))
    calc A * (majorana a * tl.foldr (fun x acc => majorana x * acc) 1)
        = (A * majorana a) * tl.foldr (fun x acc => majorana x * acc) 1 := (Matrix.mul_assoc _ _ _).symm
      _ = (majorana a * A) * tl.foldr (fun x acc => majorana x * acc) 1 := by
          rw [even_supp_comm_majorana hAY hEA ha]
      _ = majorana a * (A * tl.foldr (fun x acc => majorana x * acc) 1) := Matrix.mul_assoc _ _ _
      _ = majorana a * (tl.foldr (fun x acc => majorana x * acc) 1 * A) := by rw [htl]
      _ = (majorana a * tl.foldr (fun x acc => majorana x * acc) 1) * A := (Matrix.mul_assoc _ _ _).symm

/-- Commutation with `A` passes to `matExp B`. -/
lemma commute_matExp_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hAB : A * B = B * A) :
    A * matExp B = matExp B * A := by
  unfold matExp
  exact Commute.exp_right hAB

/-- Noncommutative product rule for `HasDerivAt` of matrix-valued functions. -/
lemma hasDerivAt_mul_mat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : ℝ → Matrix ι ι ℂ} {f' g' : Matrix ι ι ℂ} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t => f t * g t) (f' * g s + f s * g') s := by
  have hgc : ContinuousAt g s := hg.continuousAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf hg ⊢
  have hg_cont : Filter.Tendsto (fun t : ℝ => g (s + t)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (g s)) := by
    have h1 : Filter.Tendsto (fun t : ℝ => s + t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds s) := by
      have : Filter.Tendsto (fun t : ℝ => s + t) (nhds 0) (nhds (s + 0)) :=
        (continuous_const.add continuous_id).continuousAt
      simpa using this.mono_left nhdsWithin_le_nhds
    exact hgc.tendsto.comp h1
  have hlim := (hf.mul hg_cont).add ((tendsto_const_nhds (x := f s)).mul hg)
  refine hlim.congr fun t => ?_
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_add]
  congr 1
  simp only [Matrix.sub_mul, Matrix.mul_sub]
  abel

/-- Matrix exponential of `i * s • H` for Hermitian `H` is unitary. -/
lemma matExp_i_smul_hermitian_isUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (s : ℝ) :
    IsUnitaryMat (matExp ((Complex.I * (s : ℂ)) • H)) := by
  unfold IsUnitaryMat matExp
  let A : Matrix ι ι ℂ := (Complex.I * (s : ℂ)) • H
  have hstar : (NormedSpace.exp A)ᴴ = NormedSpace.exp (-A) := by
    change star (NormedSpace.exp A) = _
    rw [NormedSpace.star_exp]
    congr 1
    simp only [A]
    rw [star_smul, show star H = H from hH.eq, star_mul', Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, neg_mul, neg_smul, mul_comm]
  change (NormedSpace.exp A)ᴴ * NormedSpace.exp A = 1
  rw [hstar]
  have hcomm : Commute (-A) A := Commute.neg_left (Commute.refl A)
  rw [← Matrix.exp_add_of_commute (-A) A hcomm, neg_add_cancel, NormedSpace.exp_zero]

/-- Derivative of `s ↦ matExp ((I * s) • H)`. -/
lemma hasDerivAt_matExp_i_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => matExp ((Complex.I * (t : ℂ)) • H))
      ((Complex.I • H) * matExp ((Complex.I * (s : ℂ)) • H)) s := by
  have h1 : ∀ t : ℝ, matExp ((Complex.I * (t : ℂ)) • H) =
      NormedSpace.exp (t • (Complex.I • H)) := by
    intro t
    unfold matExp
    congr 1
    rw [← Complex.coe_smul, smul_smul, mul_comm]
  simp_rw [h1]
  convert hasDerivAt_exp_smul_const (Complex.I • H) s using 1
  have hcomm : Commute (Complex.I • H) (s • (Complex.I • H)) :=
    (mul_smul_comm s (Complex.I • H) (Complex.I • H)).trans
      (smul_mul_assoc s (Complex.I • H) (Complex.I • H)).symm
  exact Commute.exp_right hcomm

/-- Continuity of `s ↦ matExp ((I * s) • H)`. -/
lemma continuous_matExp_i_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) :
    Continuous (fun t : ℝ => matExp ((Complex.I * (t : ℂ)) • H)) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_matExp_i_smul H s).continuousAt

/-- Derivative of `s ↦ (matExp ((I * s) • H))ᴴ` for Hermitian `H`. -/
lemma hasDerivAt_matExp_i_smul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (matExp ((Complex.I * (t : ℂ)) • H))ᴴ)
      ((-(Complex.I • H)) * (matExp ((Complex.I * (s : ℂ)) • H))ᴴ) s := by
  have hstar : ∀ t : ℝ, (matExp ((Complex.I * (t : ℂ)) • H))ᴴ =
      NormedSpace.exp (t • (-(Complex.I • H))) := by
    intro t
    unfold matExp
    change star (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) = _
    rw [NormedSpace.star_exp]
    congr 1
    rw [star_smul, show star H = H from hH.eq, star_mul', Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, ← Complex.coe_smul, smul_neg, smul_smul, ← neg_smul]
    congr 1; ring
  simp_rw [hstar]
  convert hasDerivAt_exp_smul_const (-(Complex.I • H)) s using 1
  have hcomm : Commute (-(Complex.I • H)) (s • (-(Complex.I • H))) :=
    (mul_smul_comm s (-(Complex.I • H)) (-(Complex.I • H))).trans
      (smul_mul_assoc s (-(Complex.I • H)) (-(Complex.I • H))).symm
  exact Commute.exp_right hcomm

/-- Monotonicity of `|∫_0^t f|` for nonnegative functions on either side of `0`. -/
lemma abs_integral_le_abs_integral_of_nonneg {f g : ℝ → ℝ} {t : ℝ}
    (hf0 : ∀ s, 0 ≤ f s) (hfg : ∀ s, f s ≤ g s)
    (hf : IntervalIntegrable f MeasureTheory.volume 0 t)
    (hg : IntervalIntegrable g MeasureTheory.volume 0 t) :
    |∫ s in (0 : ℝ)..t, f s| ≤ |∫ s in (0 : ℝ)..t, g s| := by
  by_cases ht : 0 ≤ t
  · have h1 : 0 ≤ ∫ s in (0 : ℝ)..t, f s := intervalIntegral.integral_nonneg ht fun s _ => hf0 s
    have h2 : 0 ≤ ∫ s in (0 : ℝ)..t, g s :=
      intervalIntegral.integral_nonneg ht fun s _ => le_trans (hf0 s) (hfg s)
    rw [abs_of_nonneg h1, abs_of_nonneg h2]
    exact intervalIntegral.integral_mono_on ht hf hg fun s _ => hfg s
  · push Not at ht
    rw [intervalIntegral.integral_symm t 0, intervalIntegral.integral_symm t 0, abs_neg, abs_neg]
    have hle : t ≤ 0 := le_of_lt ht
    have h1 : 0 ≤ ∫ s in t..(0 : ℝ), f s := intervalIntegral.integral_nonneg hle fun s _ => hf0 s
    have h2 : 0 ≤ ∫ s in t..(0 : ℝ), g s :=
      intervalIntegral.integral_nonneg hle fun s _ => le_trans (hf0 s) (hfg s)
    rw [abs_of_nonneg h1, abs_of_nonneg h2]
    exact intervalIntegral.integral_mono_on hle hf.symm hg.symm fun s _ => hfg s

/-- Generic Lieb--Robinson differential step on `Matrix ι ι ℂ`. -/
private lemma lr_comm_diff_step_generic {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (H H_rest A M : Matrix ι ι ℂ) (terms : Finset α) (h : α → Matrix ι ι ℂ) (t : ℝ)
    (hH : H.IsHermitian) (hHrest : H_rest.IsHermitian)
    (hsplit : H - H_rest = ∑ x ∈ terms, h x)
    (hcomm_rest : A * H_rest = H_rest * A)
    (hcomm_M : A * M = M * A) :
    let Ut := matExp ((Complex.I * (t : ℂ)) • H)
    opNorm (Utᴴ * A * Ut * M - M * (Utᴴ * A * Ut)) ≤
      2 * opNorm A * ∑ x ∈ terms,
        |∫ s in (0 : ℝ)..t,
          let Us := matExp ((Complex.I * (s : ℂ)) • H)
          opNorm (Usᴴ * h x * Us * M - M * (Usᴴ * h x * Us))| := by
  let H_touch : Matrix ι ι ℂ := ∑ x ∈ terms, h x
  let Ufn : ℝ → Matrix ι ι ℂ := fun s => matExp ((Complex.I * (s : ℂ)) • H)
  let Vfn : ℝ → Matrix ι ι ℂ := fun s => matExp ((Complex.I * (s : ℂ)) • H_rest)
  have hV_comm_A : ∀ s : ℝ, A * Vfn s = Vfn s * A := fun s =>
    commute_matExp_of_commute (by rw [Matrix.mul_smul, Matrix.smul_mul, hcomm_rest])
  have hVadj_comm_A : ∀ s : ℝ, A * (Vfn s)ᴴ = (Vfn s)ᴴ * A := by
    intro s
    have hVunit := matExp_i_smul_hermitian_isUnitary hHrest s
    have hVunit' : Vfn s * (Vfn s)ᴴ = 1 := unitary_mul_conjTranspose hVunit
    calc A * (Vfn s)ᴴ = ((Vfn s)ᴴ * Vfn s) * A * (Vfn s)ᴴ := by rw [hVunit, Matrix.one_mul]
      _ = (Vfn s)ᴴ * (Vfn s * A) * (Vfn s)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (Vfn s)ᴴ * (A * Vfn s) * (Vfn s)ᴴ := by rw [← hV_comm_A s]
      _ = (Vfn s)ᴴ * A * (Vfn s * (Vfn s)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = (Vfn s)ᴴ * A := by rw [hVunit', Matrix.mul_one]
  let φ : ℝ → Matrix ι ι ℂ := fun s => (Vfn s)ᴴ * (Ufn s * M * (Ufn s)ᴴ) * Vfn s
  let g : ℝ → Matrix ι ι ℂ := fun s => A * φ s - φ s * A
  let g' : ℝ → Matrix ι ι ℂ := fun s =>
    (Vfn s)ᴴ * (Complex.I • (A * (H_touch * (Ufn s * M * (Ufn s)ᴴ) -
        (Ufn s * M * (Ufn s)ᴴ) * H_touch) -
      (H_touch * (Ufn s * M * (Ufn s)ᴴ) -
        (Ufn s * M * (Ufn s)ᴴ) * H_touch) * A)) * Vfn s
  have hderiv_φ : ∀ s : ℝ, HasDerivAt φ
      ((Vfn s)ᴴ * (Complex.I • (H_touch * (Ufn s * M * (Ufn s)ᴴ) -
        (Ufn s * M * (Ufn s)ᴴ) * H_touch)) * Vfn s) s := by
    intro s
    have hU := hasDerivAt_matExp_i_smul H s
    have hU' := hasDerivAt_matExp_i_smul_conjTranspose hH s
    have hV := hasDerivAt_matExp_i_smul H_rest s
    have hV' := hasDerivAt_matExp_i_smul_conjTranspose hHrest s
    have hUM : HasDerivAt (fun r => Ufn r * M) ((Complex.I • H) * Ufn s * M) s := by
      simpa [Matrix.mul_zero, add_zero] using hasDerivAt_mul_mat hU (hasDerivAt_const s M)
    have hMid : HasDerivAt (fun r => Ufn r * M * (Ufn r)ᴴ)
        (((Complex.I • H) * Ufn s * M) * (Ufn s)ᴴ +
          (Ufn s * M) * ((-(Complex.I • H)) * (Ufn s)ᴴ)) s :=
      hasDerivAt_mul_mat hUM hU'
    have hAll := hasDerivAt_mul_mat (hasDerivAt_mul_mat hV' hMid) hV
    convert hAll using 1
    have hK_comm_U : (Complex.I • H) * Ufn s = Ufn s * (Complex.I • H) := by
      refine (commute_matExp_of_commute (A := Complex.I • H) (B := (Complex.I * (s : ℂ)) • H) ?_)
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        smul_smul, mul_comm]
    have hK_comm_U' : (Complex.I • H) * (Ufn s)ᴴ = (Ufn s)ᴴ * (Complex.I • H) := by
      have hUunit := matExp_i_smul_hermitian_isUnitary hH s
      have hUunit' : Ufn s * (Ufn s)ᴴ = 1 := unitary_mul_conjTranspose hUunit
      calc (Complex.I • H) * (Ufn s)ᴴ
          = ((Ufn s)ᴴ * Ufn s) * (Complex.I • H) * (Ufn s)ᴴ := by rw [hUunit, Matrix.one_mul]
        _ = (Ufn s)ᴴ * (Ufn s * (Complex.I • H)) * (Ufn s)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (Ufn s)ᴴ * ((Complex.I • H) * Ufn s) * (Ufn s)ᴴ := by rw [← hK_comm_U]
        _ = (Ufn s)ᴴ * (Complex.I • H) * (Ufn s * (Ufn s)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = (Ufn s)ᴴ * (Complex.I • H) := by rw [hUunit', Matrix.mul_one]
    have hKr_comm_V : (Complex.I • H_rest) * Vfn s = Vfn s * (Complex.I • H_rest) := by
      refine (commute_matExp_of_commute (A := Complex.I • H_rest)
        (B := (Complex.I * (s : ℂ)) • H_rest) ?_)
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        smul_smul, mul_comm]
    have hKr_comm_V' : (Complex.I • H_rest) * (Vfn s)ᴴ = (Vfn s)ᴴ * (Complex.I • H_rest) := by
      have hVunit := matExp_i_smul_hermitian_isUnitary hHrest s
      have hVunit' : Vfn s * (Vfn s)ᴴ = 1 := unitary_mul_conjTranspose hVunit
      calc (Complex.I • H_rest) * (Vfn s)ᴴ
          = ((Vfn s)ᴴ * Vfn s) * (Complex.I • H_rest) * (Vfn s)ᴴ := by rw [hVunit, Matrix.one_mul]
        _ = (Vfn s)ᴴ * (Vfn s * (Complex.I • H_rest)) * (Vfn s)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (Vfn s)ᴴ * ((Complex.I • H_rest) * Vfn s) * (Vfn s)ᴴ := by rw [← hKr_comm_V]
        _ = (Vfn s)ᴴ * (Complex.I • H_rest) * (Vfn s * (Vfn s)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = (Vfn s)ᴴ * (Complex.I • H_rest) := by rw [hVunit', Matrix.mul_one]
    have hstep1 : -(Complex.I • H_rest) * (Vfn s)ᴴ = (Vfn s)ᴴ * (-(Complex.I • H_rest)) := by
      rw [Matrix.neg_mul, Matrix.mul_neg, hKr_comm_V']
    have hstep2 : -(Complex.I • H) * (Ufn s)ᴴ = (Ufn s)ᴴ * (-(Complex.I • H)) := by
      rw [Matrix.neg_mul, Matrix.mul_neg, hK_comm_U']
    have hHtouch : H_touch = H - H_rest := hsplit.symm
    change (Vfn s)ᴴ * (Complex.I • (H_touch * (Ufn s * M * (Ufn s)ᴴ) -
        (Ufn s * M * (Ufn s)ᴴ) * H_touch)) * Vfn s =
      ((-(Complex.I • H_rest) * (Vfn s)ᴴ * (Ufn s * M * (Ufn s)ᴴ) +
        (Vfn s)ᴴ * ((Complex.I • H) * Ufn s * M * (Ufn s)ᴴ +
          Ufn s * M * (-(Complex.I • H) * (Ufn s)ᴴ))) * Vfn s +
        (Vfn s)ᴴ * (Ufn s * M * (Ufn s)ᴴ) * ((Complex.I • H_rest) * Vfn s))
    rw [hHtouch, hstep1, hstep2]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_sub, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc]
    abel
  have hderiv_g : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have h1 := (hasDerivAt_mul_mat (hasDerivAt_const s A) (hderiv_φ s)).sub
      (hasDerivAt_mul_mat (hderiv_φ s) (hasDerivAt_const s A))
    convert h1 using 1
    simp only [g', zero_mul, zero_add, mul_zero, add_zero]
    let X := H_touch * (Ufn s * M * (Ufn s)ᴴ) - (Ufn s * M * (Ufn s)ᴴ) * H_touch
    let C := Complex.I • X
    have hL : (Vfn s)ᴴ * (Complex.I • (A * X - X * A)) * Vfn s =
        (Vfn s)ᴴ * (A * C - C * A) * Vfn s := by
      rw [smul_sub, ← Matrix.mul_smul, ← Matrix.smul_mul]
    change (Vfn s)ᴴ * (Complex.I • (A * X - X * A)) * Vfn s =
      A * ((Vfn s)ᴴ * C * Vfn s) - (Vfn s)ᴴ * C * Vfn s * A
    rw [hL, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · calc (Vfn s)ᴴ * (A * C) * Vfn s = ((Vfn s)ᴴ * A) * C * Vfn s := by simp only [Matrix.mul_assoc]
        _ = (A * (Vfn s)ᴴ) * C * Vfn s := by rw [← hVadj_comm_A s]
        _ = A * ((Vfn s)ᴴ * C * Vfn s) := by simp only [Matrix.mul_assoc]
    · calc (Vfn s)ᴴ * (C * A) * Vfn s = (Vfn s)ᴴ * C * (A * Vfn s) := by simp only [Matrix.mul_assoc]
        _ = (Vfn s)ᴴ * C * (Vfn s * A) := by rw [hV_comm_A s]
        _ = (Vfn s)ᴴ * C * Vfn s * A := by simp only [Matrix.mul_assoc]
  have hg0 : g 0 = 0 := by
    have hU0 : Ufn 0 = 1 := by simp [Ufn, matExp]
    have hV0 : Vfn 0 = 1 := by simp [Vfn, matExp]
    simp only [g, φ, hU0, hV0, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact sub_eq_zero.mpr hcomm_M
  have hUcont : Continuous Ufn := continuous_matExp_i_smul H
  have hVcont : Continuous Vfn := continuous_matExp_i_smul H_rest
  have hcont_g' : Continuous g' := by
    have hUadj : Continuous (fun s => (Ufn s)ᴴ) := continuous_star.comp hUcont
    have hVadj : Continuous (fun s => (Vfn s)ᴴ) := continuous_star.comp hVcont
    fun_prop
  have hftc : g t = ∫ s in (0 : ℝ)..t, g' s := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hderiv_g s) (hcont_g'.intervalIntegrable 0 t)
    rw [hg0, sub_zero] at h
    exact h.symm
  have hnorm_eq : opNorm ((Ufn t)ᴴ * A * Ufn t * M - M * ((Ufn t)ᴴ * A * Ufn t)) = opNorm (g t) := by
    have hUt_unit := matExp_i_smul_hermitian_isUnitary hH t
    have hUt_unit' : IsUnitaryMat (Ufn t)ᴴ := isUnitaryMat_conjTranspose hUt_unit
    have hVt_unit := matExp_i_smul_hermitian_isUnitary hHrest t
    have hVt_unit' : IsUnitaryMat (Vfn t)ᴴ := isUnitaryMat_conjTranspose hVt_unit
    let Mt := Ufn t * M * (Ufn t)ᴴ
    have h1 : g t = (Vfn t)ᴴ * (A * Mt - Mt * A) * Vfn t := by
      change A * ((Vfn t)ᴴ * Mt * Vfn t) - (Vfn t)ᴴ * Mt * Vfn t * A = _
      rw [Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      · calc A * ((Vfn t)ᴴ * Mt * Vfn t) = (A * (Vfn t)ᴴ) * Mt * Vfn t := by simp only [Matrix.mul_assoc]
          _ = ((Vfn t)ᴴ * A) * Mt * Vfn t := by rw [hVadj_comm_A t]
          _ = (Vfn t)ᴴ * (A * Mt) * Vfn t := by simp only [Matrix.mul_assoc]
      · calc (Vfn t)ᴴ * Mt * Vfn t * A = (Vfn t)ᴴ * Mt * (Vfn t * A) := by simp only [Matrix.mul_assoc]
          _ = (Vfn t)ᴴ * Mt * (A * Vfn t) := by rw [← hV_comm_A t]
          _ = (Vfn t)ᴴ * (Mt * A) * Vfn t := by simp only [Matrix.mul_assoc]
    have h2 : A * Mt - Mt * A =
        Ufn t * ((Ufn t)ᴴ * A * Ufn t * M - M * ((Ufn t)ᴴ * A * Ufn t)) * (Ufn t)ᴴ := by
      have hUU' : Ufn t * (Ufn t)ᴴ = 1 := unitary_mul_conjTranspose hUt_unit
      simp only [Mt, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Ufn t) (Ufn t)ᴴ, hUU', Matrix.one_mul, Matrix.mul_one]
    rw [h1, opNorm_mul_unitary _ hVt_unit, opNorm_unitary_mul hVt_unit', h2,
      opNorm_mul_unitary _ hUt_unit', opNorm_unitary_mul hUt_unit]
  have hbd_g' : ∀ s : ℝ, opNorm (g' s) ≤
      2 * opNorm A * ∑ x ∈ terms,
        opNorm ((Ufn s)ᴴ * h x * Ufn s * M - M * ((Ufn s)ᴴ * h x * Ufn s)) := by
    intro s
    have hVs_unit := matExp_i_smul_hermitian_isUnitary hHrest s
    have hVs_unit' : IsUnitaryMat (Vfn s)ᴴ := isUnitaryMat_conjTranspose hVs_unit
    have hUs_unit := matExp_i_smul_hermitian_isUnitary hH s
    have hUs_unit' : IsUnitaryMat (Ufn s)ᴴ := isUnitaryMat_conjTranspose hUs_unit
    let C_s := H_touch * (Ufn s * M * (Ufn s)ᴴ) - (Ufn s * M * (Ufn s)ᴴ) * H_touch
    have h1 : opNorm (g' s) = opNorm (A * C_s - C_s * A) := by
      change opNorm ((Vfn s)ᴴ * (Complex.I • (A * C_s - C_s * A)) * Vfn s) = _
      rw [opNorm_mul_unitary _ hVs_unit, opNorm_unitary_mul hVs_unit']
      change ‖Complex.I • (A * C_s - C_s * A)‖ = ‖A * C_s - C_s * A‖
      rw [norm_smul, Complex.norm_I, one_mul]
    have h2 : opNorm (A * C_s - C_s * A) ≤ 2 * opNorm A * opNorm C_s := by
      calc opNorm (A * C_s - C_s * A)
          ≤ opNorm (A * C_s) + opNorm (C_s * A) := norm_sub_le _ _
        _ ≤ opNorm A * opNorm C_s + opNorm C_s * opNorm A :=
            add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
        _ = 2 * opNorm A * opNorm C_s := by ring
    have h3 : opNorm C_s ≤ ∑ x ∈ terms,
        opNorm ((Ufn s)ᴴ * h x * Ufn s * M - M * ((Ufn s)ᴴ * h x * Ufn s)) := by
      have hCeq : C_s = ∑ x ∈ terms,
          (h x * (Ufn s * M * (Ufn s)ᴴ) - (Ufn s * M * (Ufn s)ᴴ) * h x) := by
        simp only [C_s, H_touch, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
      rw [hCeq]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun x _ => ?_)
      have hUU' : Ufn s * (Ufn s)ᴴ = 1 := unitary_mul_conjTranspose hUs_unit
      have hconj : h x * (Ufn s * M * (Ufn s)ᴴ) - (Ufn s * M * (Ufn s)ᴴ) * h x =
          Ufn s * ((Ufn s)ᴴ * h x * Ufn s * M - M * ((Ufn s)ᴴ * h x * Ufn s)) * (Ufn s)ᴴ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Ufn s) (Ufn s)ᴴ, hUU', Matrix.one_mul, Matrix.mul_one]
      change opNorm _ ≤ _
      rw [hconj, opNorm_mul_unitary _ hUs_unit', opNorm_unitary_mul hUs_unit]
    rw [h1]
    exact le_trans h2 (mul_le_mul_of_nonneg_left h3 (mul_nonneg zero_le_two (opNorm_nonneg A)))
  have hcont_term : ∀ x : α, Continuous (fun s : ℝ =>
      opNorm ((Ufn s)ᴴ * h x * Ufn s * M - M * ((Ufn s)ᴴ * h x * Ufn s))) := by
    intro x
    have hUadj : Continuous (fun s => (Ufn s)ᴴ) := continuous_star.comp hUcont
    unfold opNorm
    fun_prop
  have hcont_sum : ∀ S : Finset α, Continuous (fun s : ℝ => ∑ x ∈ S,
      opNorm ((Ufn s)ᴴ * h x * Ufn s * M - M * ((Ufn s)ᴴ * h x * Ufn s))) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hcont_term a).add ih
  have hint_sum : ∀ S : Finset α,
      ∫ s in (0 : ℝ)..t, ∑ x ∈ S,
        opNorm ((Ufn s)ᴴ * h x * Ufn s * M - M * ((Ufn s)ᴴ * h x * Ufn s)) =
      ∑ x ∈ S, ∫ s in (0 : ℝ)..t,
        opNorm ((Ufn s)ᴴ * h x * Ufn s * M - M * ((Ufn s)ᴴ * h x * Ufn s)) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [intervalIntegral.integral_add ((hcont_term a).intervalIntegrable 0 t)
        ((hcont_sum s).intervalIntegrable 0 t), ih]
  change opNorm ((Ufn t)ᴴ * A * Ufn t * M - M * ((Ufn t)ᴴ * A * Ufn t)) ≤ _
  rw [hnorm_eq, hftc]
  have hint1 : ‖∫ s in (0 : ℝ)..t, g' s‖ ≤ |∫ s in (0 : ℝ)..t, opNorm (g' s)| :=
    intervalIntegral.norm_integral_le_abs_integral_norm
  have hint2 : |∫ s in (0 : ℝ)..t, opNorm (g' s)| ≤
      |∫ s in (0 : ℝ)..t, 2 * opNorm A *
        ∑ x ∈ terms, opNorm ((Ufn s)ᴴ * h x * Ufn s * M - M * ((Ufn s)ᴴ * h x * Ufn s))| :=
    abs_integral_le_abs_integral_of_nonneg
      (fun s => opNorm_nonneg _) hbd_g'
      ((continuous_norm.comp hcont_g').intervalIntegrable 0 t)
      ((continuous_const.mul (hcont_sum terms)).intervalIntegrable 0 t)
  have hint3 :
      |∫ s in (0 : ℝ)..t, 2 * opNorm A *
        ∑ x ∈ terms, opNorm ((Ufn s)ᴴ * h x * Ufn s * M - M * ((Ufn s)ᴴ * h x * Ufn s))| =
      2 * opNorm A * ∑ x ∈ terms,
        |∫ s in (0 : ℝ)..t,
          opNorm ((Ufn s)ᴴ * h x * Ufn s * M - M * ((Ufn s)ᴴ * h x * Ufn s))| := by
    rw [intervalIntegral.integral_const_mul, abs_mul,
      abs_of_nonneg (mul_nonneg zero_le_two (opNorm_nonneg A)), hint_sum terms]
    congr 1
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg (Finset.sum_nonneg fun x _ =>
          intervalIntegral.integral_nonneg ht fun s _ => opNorm_nonneg _)]
      apply Finset.sum_congr rfl; intro x _
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg ht fun s _ => opNorm_nonneg _)]
    · push Not at ht
      have hneg : ∀ x, ∫ s in (0 : ℝ)..t,
          opNorm ((Ufn s)ᴴ * h x * Ufn s * M - M * ((Ufn s)ᴴ * h x * Ufn s)) ≤ 0 := by
        intro x
        rw [intervalIntegral.integral_symm]
        linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (le_of_lt ht) (f := fun s =>
          opNorm ((Ufn s)ᴴ * h x * Ufn s * M - M * ((Ufn s)ᴴ * h x * Ufn s)))
          (fun s _ => opNorm_nonneg _)]
      rw [abs_of_nonpos (Finset.sum_nonpos fun x _ => hneg x), ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro x _
      rw [abs_of_nonpos (hneg x)]
  exact le_trans hint1 (le_trans hint2 (le_of_eq hint3))

/-- **Lemma C.2, Part (3)**: Even Lieb--Robinson bound on `Cl⁺(Λ)` with exact interaction-graph
distance `d_int(S₀, Λ \ S) ≥ l_S`. -/
theorem lemma_C_2_part3_even_lr
    {Λ : Finset Site} {k₀ r : ℕ} {J χ u : ℝ} {S₀ S : Finset Site} {l_S : ℕ}
    (K : LocalEvenFermHam Λ k₀ r J) (O : ClOp Λ k₀)
    (hχ : 0 ≤ χ) (hOsupp : IsFermSupportedOn S₀ O) (hOeven : IsParityEven O)
    (hOvl0 : ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X S₀), opNorm (K.h X) ≤ χ)
    (hOvl : ∀ Y ∈ Λ.powerset, K.h Y ≠ 0 →
      ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y), opNorm (K.h X) ≤ χ)
    (hDist : ∀ k < l_S, ∀ x ∈ Λ \ S, ¬ K.InteractReachable S₀ k x) :
    let U : ClOp Λ k₀ := matExp ((Complex.I * (u : ℂ)) • K.H)
    let Ou : ClOp Λ k₀ := Uᴴ * O * U
    opNorm (Ou - carCondExp S Ou) ≤
      2 * opNorm O * Real.exp (2 * Real.exp 1 * χ * |u| - (l_S : ℝ)) := by
  intro U Ou
  have hKH_herm : K.H.IsHermitian := by
    simp only [LocalEvenFermHam.H, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun X _ => (K.h_herm X).eq
  have hKH_even : IsParityEven K.H :=
    isParityEven_sum _ _ fun X _ => K.h_even X
  have hU_unit : IsUnitaryMat U := matExp_i_smul_hermitian_isUnitary hKH_herm u
  have hU_even : IsParityEven U :=
    commute_matExp_of_commute (isParityEven_smul _ hKH_even)
  have hOu_even : IsParityEven Ou :=
    isParityEven_mul (isParityEven_mul (isParityEven_conjTranspose hU_even) hOeven) hU_even
  obtain ⟨_, _, _, _, _, _, I, hI, hce_bd⟩ := lemma_C_2_part2_carCondExp S S S Ou hOu_even
  have hI_out : ∀ a ∈ I, (a.1.1 : Site) ∈ Λ \ S := by
    intro a ha
    have := Finset.mem_powerset.mp hI ha
    simp only [modesOf, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  let M : ClOp Λ k₀ := majoranaMonomial I
  have hM_unit : IsUnitaryMat M := majoranaMonomial_isUnitary I
  have hM_norm : opNorm M ≤ 1 := by
    have h1 := opNorm_unitary_mul hM_unit (1 : ClOp Λ k₀)
    rw [Matrix.mul_one] at h1
    rw [h1]
    exact opNorm_one_le
  have hdiff_step : ∀ (Y : Finset Site) (A : ClOp Λ k₀) (t : ℝ),
      IsFermSupportedOn Y A → IsParityEven A →
      (∀ a ∈ I, (a.1.1 : Site) ∉ Y) →
      let Ut := matExp ((Complex.I * (t : ℂ)) • K.H)
      opNorm (Utᴴ * A * Ut * M - M * (Utᴴ * A * Ut)) ≤
        2 * opNorm A * ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y),
          |∫ s in (0 : ℝ)..t,
            let Us := matExp ((Complex.I * (s : ℂ)) • K.H)
            opNorm (Usᴴ * K.h X * Us * M - M * (Usᴴ * K.h X * Us))| := by
    intro Y A t hAY hEA hYdisj
    let K_rest : ClOp Λ k₀ := ∑ X ∈ Λ.powerset.filter (fun X => Disjoint X Y), K.h X
    have hK_split : K.H - K_rest = ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y), K.h X := by
      have h := Finset.sum_filter_add_sum_filter_not Λ.powerset (fun X => Disjoint X Y) K.h
      change (∑ X ∈ Λ.powerset, K.h X) - K_rest = _
      rw [← h]; abel
    have hKrest_herm : K_rest.IsHermitian := by
      simp only [K_rest, Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun X _ => (K.h_herm X).eq
    have hKrest_comm_A : A * K_rest = K_rest * A := by
      simp only [K_rest, Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl; intro X hX
      have hdisj : Disjoint Y X := (Finset.mem_filter.mp hX).2.symm
      exact lemma_C_2_part1_disjoint_even_comm Y X A (K.h X) hdisj hAY hEA (K.h_supp X) (K.h_even X)
    exact lr_comm_diff_step_generic K.H K_rest A M
      (Λ.powerset.filter fun X => ¬ Disjoint X Y) K.h t
      hKH_herm hKrest_herm hK_split hKrest_comm_A (even_supp_comm_monomial hAY hEA hYdisj)
  -- Now prove by induction on n : ∀ Y A t, ..., opNorm [A(t), M] ≤ 2 * opNorm A * (2 * χ * |t|)^n / n!
  have hind : ∀ (n : ℕ) (Y : Finset Site) (A : ClOp Λ k₀) (t : ℝ),
      IsFermSupportedOn Y A → IsParityEven A →
      (∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y), opNorm (K.h X) ≤ χ) →
      (∀ k < n, ∀ x ∈ Λ \ S, ¬ K.InteractReachable Y k x) →
      let Ut := matExp ((Complex.I * (t : ℂ)) • K.H)
      opNorm (Utᴴ * A * Ut * M - M * (Utᴴ * A * Ut)) ≤
        2 * opNorm A * ((2 * χ * |t|) ^ n / (Nat.factorial n : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro Y A t _ _ _ _
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      let Ut := matExp ((Complex.I * (t : ℂ)) • K.H)
      have hUt := matExp_i_smul_hermitian_isUnitary hKH_herm t
      have hUt' : IsUnitaryMat Utᴴ := isUnitaryMat_conjTranspose hUt
      have hAnorm : opNorm (Utᴴ * A * Ut) = opNorm A := by
        rw [opNorm_mul_unitary _ hUt, opNorm_unitary_mul hUt']
      calc opNorm (Utᴴ * A * Ut * M - M * (Utᴴ * A * Ut))
          ≤ opNorm (Utᴴ * A * Ut * M) + opNorm (M * (Utᴴ * A * Ut)) := norm_sub_le _ _
        _ ≤ opNorm (Utᴴ * A * Ut) * opNorm M + opNorm M * opNorm (Utᴴ * A * Ut) :=
            add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
        _ ≤ opNorm A * 1 + 1 * opNorm A := by
            rw [hAnorm]
            exact add_le_add
              (mul_le_mul_of_nonneg_left hM_norm (opNorm_nonneg A))
              (mul_le_mul_of_nonneg_right hM_norm (opNorm_nonneg A))
        _ = 2 * opNorm A := by ring
    | succ n ih =>
      intro Y A t hAY hEA hYovl hYdist
      have hYdisj : ∀ a ∈ I, (a.1.1 : Site) ∉ Y := by
        intro a ha hmemY
        exact hYdist 0 (Nat.zero_lt_succ n) a.1.1.1 (hI_out a ha)
          (LocalEvenFermHam.InteractReachable.base hmemY)
      have hstep := hdiff_step Y A t hAY hEA hYdisj
      -- Bound each term X in the sum using IH at level n
      have hterm_bd : ∀ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y),
          |∫ s in (0 : ℝ)..t,
            let Us := matExp ((Complex.I * (s : ℂ)) • K.H)
            opNorm (Usᴴ * K.h X * Us * M - M * (Usᴴ * K.h X * Us))| ≤
          2 * opNorm (K.h X) * ((2 * χ) ^ n / (Nat.factorial n : ℝ)) *
            (|t| ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
        intro X hX
        by_cases hX0 : K.h X = 0
        · simp [hX0, opNorm]
        · have hXpow : X ∈ Λ.powerset := (Finset.mem_filter.mp hX).1
          have hXnd : ¬ Disjoint X Y := (Finset.mem_filter.mp hX).2
          obtain ⟨z, hzX, hzY⟩ := Finset.not_disjoint_iff.mp hXnd
          have hXdist : ∀ k < n, ∀ x ∈ Λ \ S, ¬ K.InteractReachable X k x := by
            intro k hk x hx hreach
            -- Prepend step from Y (via z ∈ X ∩ Y) to reach x in k+1 < n+1 steps
            have hshift : ∀ m y, K.InteractReachable X m y → K.InteractReachable Y (m + 1) y := by
              intro m y hr
              induction hr with
              | base hy =>
                exact LocalEvenFermHam.InteractReachable.step
                  (LocalEvenFermHam.InteractReachable.base hzY) hX0 hzX hy
              | step _ hZ ha hb ih_r =>
                exact LocalEvenFermHam.InteractReachable.step ih_r hZ ha hb
            exact hYdist (k + 1) (Nat.succ_lt_succ hk) x hx (hshift k x hreach)
          have hXovl : ∑ Z ∈ Λ.powerset.filter (fun Z => ¬ Disjoint Z X), opNorm (K.h Z) ≤ χ :=
            hOvl X hXpow hX0
          have hpt : ∀ s : ℝ,
              opNorm ((matExp ((Complex.I * (s : ℂ)) • K.H))ᴴ * K.h X *
                  matExp ((Complex.I * (s : ℂ)) • K.H) * M -
                M * ((matExp ((Complex.I * (s : ℂ)) • K.H))ᴴ * K.h X *
                  matExp ((Complex.I * (s : ℂ)) • K.H))) ≤
              2 * opNorm (K.h X) * ((2 * χ) ^ n / (Nat.factorial n : ℝ)) * |s| ^ n := by
            intro s
            have h := ih X (K.h X) s (K.h_supp X) (K.h_even X) hXovl hXdist
            calc _ ≤ 2 * opNorm (K.h X) * ((2 * χ * |s|) ^ n / (Nat.factorial n : ℝ)) := h
              _ = 2 * opNorm (K.h X) * ((2 * χ) ^ n / (Nat.factorial n : ℝ)) * |s| ^ n := by
                  rw [mul_pow]; ring
          have hcont_l : Continuous (fun s : ℝ =>
              opNorm ((matExp ((Complex.I * (s : ℂ)) • K.H))ᴴ * K.h X *
                  matExp ((Complex.I * (s : ℂ)) • K.H) * M -
                M * ((matExp ((Complex.I * (s : ℂ)) • K.H))ᴴ * K.h X *
                  matExp ((Complex.I * (s : ℂ)) • K.H)))) := by
            have hUcont : Continuous (fun s : ℝ => matExp ((Complex.I * (s : ℂ)) • K.H)) :=
              continuous_matExp_i_smul K.H
            have hUadj : Continuous (fun s : ℝ => (matExp ((Complex.I * (s : ℂ)) • K.H))ᴴ) :=
              continuous_star.comp hUcont
            unfold opNorm; fun_prop
          have hcont_r : Continuous (fun s : ℝ =>
              2 * opNorm (K.h X) * ((2 * χ) ^ n / (Nat.factorial n : ℝ)) * |s| ^ n) := by
            fun_prop
          have hmono := abs_integral_le_abs_integral_of_nonneg
            (fun s => opNorm_nonneg _) hpt
            (hcont_l.intervalIntegrable 0 t) (hcont_r.intervalIntegrable 0 t)
          -- Compute |∫_0^t |s|^n ds| = |t|^{n+1} / (n+1)
          have hderiv_pow : ∀ (m : ℕ) (x : ℝ),
              HasDerivAt (fun s : ℝ => s ^ m) ((m : ℝ) * x ^ (m - 1)) x := by
            intro m x
            induction m with
            | zero => simpa using hasDerivAt_const x (1 : ℝ)
            | succ m ih =>
              have hmul : HasDerivAt (fun s : ℝ => s * s ^ m)
                  (1 * x ^ m + x * ((m : ℝ) * x ^ (m - 1))) x := by
                have hid : HasDerivAt (fun s : ℝ => s) 1 x := hasDerivAt_id x
                have hgc : ContinuousAt (fun s : ℝ => s ^ m) x := (continuous_pow m).continuousAt
                rw [hasDerivAt_iff_tendsto_slope_zero] at hid ih ⊢
                have hg_cont : Filter.Tendsto (fun t : ℝ => (x + t) ^ m)
                    (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (x ^ m)) :=
                  hgc.tendsto.comp (by
                    have h0 : Filter.Tendsto (fun t : ℝ => x + t) (nhds 0) (nhds (x + 0)) :=
                      (continuous_const.add continuous_id).continuousAt
                    simpa using h0.mono_left nhdsWithin_le_nhds)
                have hlim := (hid.mul hg_cont).add ((tendsto_const_nhds (x := x)).mul ih)
                refine hlim.congr fun t => ?_
                simp only [smul_eq_mul]; ring
              convert hmul using 1
              · funext s; rw [pow_succ']
              · cases m with
                | zero => simp
                | succ m' => simp only [Nat.add_sub_cancel, Nat.cast_succ, pow_succ']; ring
          have hint_pow0 : ∀ b : ℝ, ∫ s in (0 : ℝ)..b, s ^ n = b ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
            intro b
            have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) b,
                HasDerivAt (fun s : ℝ => s ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (x ^ n) x := by
              intro x _
              have h1 := hderiv_pow (n + 1) x
              rw [hasDerivAt_iff_tendsto_slope_zero] at h1 ⊢
              have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
              have h2 := (tendsto_const_nhds (x := ((n + 1 : ℕ) : ℝ)⁻¹)).mul h1
              have hval : ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * x ^ (n + 1 - 1)) = x ^ n := by
                simp only [Nat.add_sub_cancel]; field_simp [hne]
              rw [hval] at h2
              refine h2.congr fun t => ?_
              simp only [smul_eq_mul]; ring
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
              ((continuous_pow n).intervalIntegrable 0 b)
            rw [hftc, zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero]
          have hint_pow : |∫ s in (0 : ℝ)..t, |s| ^ n| = |t| ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
            by_cases ht : 0 ≤ t
            · have heq : ∫ s in (0 : ℝ)..t, |s| ^ n = ∫ s in (0 : ℝ)..t, s ^ n := by
                apply intervalIntegral.integral_congr
                intro s hs
                rw [Set.uIcc_of_le ht] at hs
                dsimp only
                rw [abs_of_nonneg hs.1]
              rw [heq, hint_pow0 t, abs_of_nonneg ht, abs_of_nonneg (by positivity)]
            · push Not at ht
              have hnt : 0 ≤ -t := by linarith
              have heq : ∫ s in (0 : ℝ)..t, |s| ^ n = -(∫ s in (0 : ℝ)..(-t), s ^ n) := by
                rw [intervalIntegral.integral_symm]
                congr 1
                have hsub := intervalIntegral.integral_comp_neg (f := fun s : ℝ => |s| ^ n) (a := t) (b := 0)
                simp only [neg_zero, abs_neg] at hsub
                rw [hsub]
                apply intervalIntegral.integral_congr
                intro s hs
                rw [Set.uIcc_of_le hnt] at hs
                dsimp only
                rw [abs_of_nonneg hs.1]
              rw [heq, abs_neg, hint_pow0 (-t), abs_of_neg ht, abs_of_nonneg (by positivity)]
          refine le_trans hmono ?_
          have hKX0 : 0 ≤ opNorm (K.h X) := opNorm_nonneg _
          rw [intervalIntegral.integral_const_mul, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ 2 * opNorm (K.h X) * ((2 * χ) ^ n / (Nat.factorial n : ℝ))),
            hint_pow]
      refine le_trans hstep ?_
      have hA0 : 0 ≤ opNorm A := opNorm_nonneg A
      calc 2 * opNorm A * ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y),
            |∫ s in (0 : ℝ)..t,
              let Us := matExp ((Complex.I * (s : ℂ)) • K.H)
              opNorm (Usᴴ * K.h X * Us * M - M * (Usᴴ * K.h X * Us))|
          ≤ 2 * opNorm A * ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y),
              (2 * opNorm (K.h X) * ((2 * χ) ^ n / (Nat.factorial n : ℝ)) *
                (|t| ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_bd) (by positivity)
        _ = 2 * opNorm A * (2 * (∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y), opNorm (K.h X)) *
              ((2 * χ) ^ n / (Nat.factorial n : ℝ)) * (|t| ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) := by
            congr 1
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        _ ≤ 2 * opNorm A * (2 * χ * ((2 * χ) ^ n / (Nat.factorial n : ℝ)) *
              (|t| ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) := by
            gcongr
        _ = 2 * opNorm A * ((2 * χ * |t|) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) := by
            rw [Nat.factorial_succ, Nat.cast_mul, mul_pow (2 * χ) |t| (n + 1), pow_succ' (2 * χ) n]
            ring
  -- Apply hind at n = l_S, Y = S₀, A = O, t = u, then bound x^l / l! ≤ exp(e * x - l)
  have hcomm_bd := hind l_S S₀ O u hOsupp hOeven hOvl0 hDist
  have hexp_bd : (2 * χ * |u|) ^ l_S / (Nat.factorial l_S : ℝ) ≤
      Real.exp (2 * Real.exp 1 * χ * |u| - (l_S : ℝ)) := by
    have h1 : (Real.exp 1 * (2 * χ * |u|)) ^ l_S / (Nat.factorial l_S : ℝ) ≤
        Real.exp (Real.exp 1 * (2 * χ * |u|)) :=
      Real.pow_div_factorial_le_exp (Real.exp 1 * (2 * χ * |u|)) (by positivity) l_S
    rw [mul_pow, ← Real.exp_natCast_mul, mul_one] at h1
    rw [Real.exp_sub, show 2 * Real.exp 1 * χ * |u| = Real.exp 1 * (2 * χ * |u|) by ring,
      le_div_iff₀ (Real.exp_pos _)]
    have h2 : (2 * χ * |u|) ^ l_S / (Nat.factorial l_S : ℝ) * Real.exp (l_S : ℝ) =
        Real.exp (l_S : ℝ) * (2 * χ * |u|) ^ l_S / (Nat.factorial l_S : ℝ) := by ring
    rw [h2]
    exact h1
  exact le_trans hce_bd (le_trans hcomm_bd
    (mul_le_mul_of_nonneg_left hexp_bd (mul_nonneg zero_le_two (opNorm_nonneg O))))

/-! ## Lemma C.5(1) applied to `parentPathHam` -/

/-- Support closure under multiplication, addition, scalar multiplication, and adjoint. -/
lemma isFermSupportedOn_one {Λ : Finset Site} {k₀ : ℕ} (S : Finset Site) :
    IsFermSupportedOn S (1 : ClOp Λ k₀) := by
  unfold IsFermSupportedOn
  have h1 : (1 : ClOp Λ k₀) = majoranaMonomial ∅ := by
    simp [majoranaMonomial, majoranaOrderedList]
  rw [h1]
  exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset _, rfl⟩))

lemma isFermSupportedOn_mono_cg {Λ : Finset Site} {k₀ : ℕ} {S₁ S₂ : Finset Site}
    (hsub : S₁ ⊆ S₂) {X : ClOp Λ k₀} (hX : IsFermSupportedOn S₁ X) :
    IsFermSupportedOn S₂ X := by
  unfold IsFermSupportedOn at *
  refine Submodule.span_mono ?_ hX
  intro x hx
  rw [Finset.mem_coe, Finset.mem_image] at hx ⊢
  rcases hx with ⟨I, hI, rfl⟩
  refine ⟨I, Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp hI) ?_), rfl⟩
  intro a ha
  simp only [modesOf, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact hsub ha

lemma isFermSupportedOn_add {Λ : Finset Site} {k₀ : ℕ} {S : Finset Site}
    {X Y : ClOp Λ k₀} (hX : IsFermSupportedOn S X) (hY : IsFermSupportedOn S Y) :
    IsFermSupportedOn S (X + Y) :=
  Submodule.add_mem _ hX hY

lemma isFermSupportedOn_sub {Λ : Finset Site} {k₀ : ℕ} {S : Finset Site}
    {X Y : ClOp Λ k₀} (hX : IsFermSupportedOn S X) (hY : IsFermSupportedOn S Y) :
    IsFermSupportedOn S (X - Y) :=
  Submodule.sub_mem _ hX hY

lemma isFermSupportedOn_smul {Λ : Finset Site} {k₀ : ℕ} {S : Finset Site}
    (c : ℂ) {X : ClOp Λ k₀} (hX : IsFermSupportedOn S X) :
    IsFermSupportedOn S (c • X) :=
  Submodule.smul_mem _ c hX

lemma isFermSupportedOn_mul_cg {Λ : Finset Site} {k₀ : ℕ} {S : Finset Site}
    {X Y : ClOp Λ k₀} (hX : IsFermSupportedOn S X) (hY : IsFermSupportedOn S Y) :
    IsFermSupportedOn S (X * Y) := by
  -- Use carCondExp S characterization or show γ_a * γ_I ∈ span(modesOf S)
  -- Easier: X * Y = ∑_I c_I γ_I; if a ∉ S, check directly via span induction using γ_I * γ_J = ± γ_{I Δ J}!
  -- Actually, even simpler: carCondExp S fixes X iff X is supported on S (for parity-even); for general X,
  -- prove γ_a * span(S) ⊆ span(S) for a ∈ modesOf S!
  have hmul_gen : ∀ a ∈ modesOf Λ k₀ S, ∀ Z : ClOp Λ k₀, IsFermSupportedOn S Z →
      IsFermSupportedOn S (majorana a * Z) := by
    intro a ha Z hZ
    -- Show γ_a * γ_I = ± γ_{symmDiff {a} I} for every I ⊆ modesOf S!
    -- Even easier: use clOp_monomial_expansion + trace orthogonality!
    -- For any J ⊈ modesOf S, pick b ∈ J \ modesOf S. Then b ∉ {a} ∪ I, so Tr(γ_J† γ_a γ_I) = 0!
    rw [clOp_monomial_expansion (majorana a * Z)]
    apply Submodule.smul_mem
    apply Submodule.sum_mem; intro J _
    by_cases hJ : J ⊆ modesOf Λ k₀ S
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨J, Finset.mem_powerset.mpr hJ, rfl⟩)))
    · -- Show Tr(γ_J† * γ_a * Z) = 0 by induction on Z ∈ span(modesOf S)
      have htr0 : ((majoranaMonomial J)ᴴ * (majorana a * Z)).trace = 0 := by
        induction hZ using Submodule.span_induction with
        | mem z hz =>
          rw [Finset.mem_coe, Finset.mem_image] at hz
          rcases hz with ⟨I, hI, rfl⟩
          -- Pick b ∈ J \ modesOf S; b ≠ a and b ∉ I.
          obtain ⟨b, hbJ, hbS⟩ := Finset.not_subset.mp hJ
          have hba : b ≠ a := fun h => hbS (h ▸ ha)
          have hbI : b ∉ I := fun h => hbS (Finset.mem_powerset.mp hI h)
          -- Use γ_b * (γ_J† * γ_a * γ_I) * γ_b = - (γ_J† * γ_a * γ_I) if |J| + 1 + |I| is ...
          -- Wait: if |J| is even, γ_b anticommutes with (|J|-1) elements of J and commutes with b ⇒ γ_b γ_J γ_b = -γ_J!
          -- Wait: what if |J| is odd? Then γ_b γ_J γ_b = +γ_J, and γ_b (γ_a γ_I) γ_b = (-1)^{1+|I|} γ_a γ_I!
          -- Better: γ_a * γ_I = ± γ_{symmDiff {a} I}, and symmDiff {a} I ⊆ modesOf S, so symmDiff {a} I ≠ J!
          -- Then trace orthogonality gives Tr(γ_J† * (± γ_{symmDiff {a} I})) = 0 immediately!
          have hprod : ∃ c : ℂ, majorana a * majoranaMonomial I =
              c • majoranaMonomial (symmDiff {a} I) := by
            -- Prove by list-induction on majoranaOrderedList I: inserting/canceling a in a product of γ_x
            -- produces ± majoranaMonomial (symmDiff {a} I).
            -- Actually, let's prove a clean helper for any list l with Nodup:
            -- l.foldr (γ · * ·) 1 = ± majoranaMonomial l.toFinset!
            have hfold_perm : ∀ l₁ l₂ : List (MajoranaIdx Λ k₀),
                l₁.Perm l₂ → l₁.Nodup →
                ∃ s : ℂ, l₁.foldr (fun x acc => majorana x * acc) 1 =
                  s • l₂.foldr (fun x acc => majorana x * acc) 1 := by
              intro l₁ l₂ hp hnd
              induction hp with
              | nil => exact ⟨1, by simp⟩
              | cons x _ ih =>
                obtain ⟨s, hs⟩ := ih (List.nodup_cons.mp hnd).2
                exact ⟨s, by simp [hs]⟩
              | swap x y l =>
                have hxy : y ≠ x := by
                  have h1 := List.nodup_cons.mp hnd
                  exact fun h => h1.1 (by rw [h]; exact List.mem_cons_self)
                have hanti : majorana y * majorana x = -(majorana x * majorana y) := by
                  have h := majorana_anticomm y x
                  simp only [hxy, ↓reduceIte] at h
                  exact eq_neg_of_add_eq_zero_left h
                exact ⟨-1, by
                  simp only [List.foldr_cons, ← Matrix.mul_assoc, hanti, Matrix.neg_mul,
                    neg_one_smul]⟩
              | trans hp1 hp2 ih1 ih2 =>
                obtain ⟨s1, hs1⟩ := ih1 hnd
                obtain ⟨s2, hs2⟩ := ih2 (hp1.nodup_iff.mp hnd)
                exact ⟨s1 * s2, by rw [hs1, hs2, smul_smul]⟩
            by_cases haI : a ∈ I
            · have hperm : (majoranaOrderedList I).Perm (a :: (majoranaOrderedList (I.erase a))) := by
                have h1 := List.mergeSort_perm I.toList (fun x y => decide (majoranaLe x y))
                have h2 := List.mergeSort_perm (I.erase a).toList (fun x y => decide (majoranaLe x y))
                have hnd1 : (I.toList).Nodup := Finset.nodup_toList I
                have hnd2 : (a :: (I.erase a).toList).Nodup := by
                  rw [List.nodup_cons]
                  exact ⟨by simp, Finset.nodup_toList _⟩
                have h3 : I.toList.Perm (a :: (I.erase a).toList) := by
                  rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
                  intro x; simp only [Finset.mem_toList, List.mem_cons, Finset.mem_erase]
                  by_cases hxa : x = a <;> simp [hxa, haI]
                exact h1.trans (h3.trans (h2.symm.cons a))
              have hndI : (majoranaOrderedList I).Nodup :=
                ((List.mergeSort_perm I.toList _).nodup_iff).mpr (Finset.nodup_toList I)
              obtain ⟨s, hs⟩ := hfold_perm _ _ hperm hndI
              have hsd : symmDiff {a} I = I.erase a := by
                ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
                by_cases hxa : x = a <;> simp [hxa, haI]
              rw [hsd]
              refine ⟨s, ?_⟩
              unfold majoranaMonomial
              rw [hs, Matrix.mul_smul, List.foldr_cons, ← Matrix.mul_assoc, majorana_sq,
                Matrix.one_mul]
            · have hsd : symmDiff {a} I = insert a I := by
                ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
                by_cases hxa : x = a <;> simp [hxa, haI]
              rw [hsd]
              have hperm : (a :: majoranaOrderedList I).Perm (majoranaOrderedList (insert a I)) := by
                have h1 := List.mergeSort_perm I.toList (fun x y => decide (majoranaLe x y))
                have h2 := List.mergeSort_perm (insert a I).toList (fun x y => decide (majoranaLe x y))
                have hnd1 : (a :: I.toList).Nodup := by
                  rw [List.nodup_cons]; exact ⟨by simp [haI], Finset.nodup_toList I⟩
                have hnd2 : ((insert a I).toList).Nodup := Finset.nodup_toList _
                have h3 : (a :: I.toList).Perm (insert a I).toList := by
                  rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
                  intro x; simp
                exact (h1.cons a).trans (h3.trans h2.symm)
              have hndA : (a :: majoranaOrderedList I).Nodup := by
                rw [List.nodup_cons]
                refine ⟨?_, ((List.mergeSort_perm I.toList _).nodup_iff).mpr (Finset.nodup_toList I)⟩
                intro hmem
                exact haI (Finset.mem_toList.mp ((List.mergeSort_perm I.toList _).mem_iff.mp hmem))
              obtain ⟨s, hs⟩ := hfold_perm _ _ hperm hndA
              exact ⟨s, by unfold majoranaMonomial; simpa [List.foldr_cons] using hs⟩
          obtain ⟨c, hc⟩ := hprod
          rw [hc, Matrix.mul_smul, Matrix.trace_smul, majoranaMonomial_trace_ortho]
          have hne : J ≠ symmDiff {a} I := by
            intro heq
            have hsub : symmDiff {a} I ⊆ modesOf Λ k₀ S := by
              intro x hx
              rw [Finset.mem_symmDiff] at hx
              rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
              · rw [Finset.mem_singleton.mp h1]; exact ha
              · exact Finset.mem_powerset.mp hI h1
            exact hJ (heq ▸ hsub)
          simp [hne]
        | zero => simp
        | add x y _ _ ihx ihy =>
          rw [Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, ihx, ihy, add_zero]
        | smul c x _ ihx =>
          rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, ihx, smul_zero]
      rw [htr0, zero_smul]
      exact Submodule.zero_mem _
  -- Now prove by span induction on X that X * Y ∈ span(modesOf S)
  induction hX using Submodule.span_induction with
  | mem x hx =>
    rw [Finset.mem_coe, Finset.mem_image] at hx
    rcases hx with ⟨I, hI, rfl⟩
    unfold majoranaMonomial
    have hmem_ord : ∀ a ∈ majoranaOrderedList I, a ∈ modesOf Λ k₀ S := by
      intro a ha
      unfold majoranaOrderedList at ha
      exact Finset.mem_powerset.mp hI
        (Finset.mem_toList.mp ((List.mergeSort_perm I.toList _).mem_iff.mp ha))
    generalize majoranaOrderedList I = l at hmem_ord
    induction l with
    | nil => simpa using hY
    | cons a tl ih =>
      simp only [List.foldr_cons, Matrix.mul_assoc]
      exact hmul_gen a (hmem_ord a (List.mem_cons_self)) _
        (ih (fun b hb => hmem_ord b (List.mem_cons_of_mem _ hb)))
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add x₁ x₂ _ _ ih1 ih2 =>
    rw [Matrix.add_mul]; exact Submodule.add_mem _ ih1 ih2
  | smul c x _ ih =>
    rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c ih

lemma isFermSupportedOn_conjTranspose {Λ : Finset Site} {k₀ : ℕ} {S : Finset Site}
    {X : ClOp Λ k₀} (hX : IsFermSupportedOn S X) :
    IsFermSupportedOn S Xᴴ := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    rw [Finset.mem_coe, Finset.mem_image] at hx
    rcases hx with ⟨I, hI, rfl⟩
    unfold majoranaMonomial
    have hmem_ord : ∀ a ∈ majoranaOrderedList I, a ∈ modesOf Λ k₀ S := by
      intro a ha
      unfold majoranaOrderedList at ha
      exact Finset.mem_powerset.mp hI
        (Finset.mem_toList.mp ((List.mergeSort_perm I.toList _).mem_iff.mp ha))
    generalize majoranaOrderedList I = l at hmem_ord
    induction l with
    | nil => simpa using isFermSupportedOn_one S
    | cons a tl ih =>
      simp only [List.foldr_cons, Matrix.conjTranspose_mul, (majorana_isHermitian a).eq]
      have ha_supp : IsFermSupportedOn S (majorana a) := by
        have h1 : majorana a = majoranaMonomial {a} := by
          simp [majoranaMonomial, majoranaOrderedList]
        rw [h1]
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨{a}, Finset.mem_powerset.mpr
            (Finset.singleton_subset_iff.mpr (hmem_ord a List.mem_cons_self)), rfl⟩))
      exact isFermSupportedOn_mul_cg (ih (fun b hb => hmem_ord b (List.mem_cons_of_mem _ hb))) ha_supp
  | zero => rw [Matrix.conjTranspose_zero]; exact Submodule.zero_mem _
  | add x₁ x₂ _ _ ih1 ih2 =>
    rw [Matrix.conjTranspose_add]; exact Submodule.add_mem _ ih1 ih2
  | smul c x _ ih =>
    rw [Matrix.conjTranspose_smul]; exact Submodule.smul_mem _ _ ih

/-- Invertibility and Neumann series inverse norm bound when `opNorm (1 - A) < 1`. -/
lemma isUnit_and_inv_sub_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℂ} (hE : opNorm E < 1) :
    IsUnit (1 + E).det ∧ opNorm ((1 + E)⁻¹ - 1) ≤ opNorm E / (1 - opNorm E) := by
  have hneg : ‖(-E)‖ < 1 := by simpa [opNorm] using hE
  have hu : IsUnit (1 - (-E)) := isUnit_one_sub_of_norm_lt_one hneg
  rw [sub_neg_eq_add] at hu
  have hdet : IsUnit (1 + E).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  refine ⟨hdet, ?_⟩
  have hmul : (1 + E)⁻¹ * (1 + E) = 1 := Matrix.nonsing_inv_mul (1 + E) hdet
  have hid : (1 + E)⁻¹ - 1 = -((1 + E)⁻¹ * E) := by
    have : (1 + E)⁻¹ + (1 + E)⁻¹ * E = 1 := by
      simpa [Matrix.mul_add, Matrix.mul_one] using hmul
    calc (1 + E)⁻¹ - 1 = (1 + E)⁻¹ - ((1 + E)⁻¹ + (1 + E)⁻¹ * E) := by rw [this]
      _ = -((1 + E)⁻¹ * E) := by abel
  have hnorm_inv : opNorm (1 + E)⁻¹ ≤ 1 / (1 - opNorm E) := by
    have htri : opNorm (1 + E)⁻¹ ≤ 1 + opNorm (1 + E)⁻¹ * opNorm E := by
      have heq : (1 + E)⁻¹ = 1 - (1 + E)⁻¹ * E := by
        have := congrArg (· + 1) hid
        simpa [sub_eq_add_neg, add_comm] using this
      calc opNorm (1 + E)⁻¹ = opNorm (1 - (1 + E)⁻¹ * E) := by conv_lhs => rw [heq]
        _ ≤ opNorm (1 : Matrix ι ι ℂ) + opNorm ((1 + E)⁻¹ * E) := norm_sub_le _ _
        _ ≤ 1 + opNorm (1 + E)⁻¹ * opNorm E :=
            add_le_add opNorm_one_le (opNorm_mul_le _ _)
    have hpos : 0 < 1 - opNorm E := by linarith
    rw [le_div_iff₀ hpos]
    nlinarith
  calc opNorm ((1 + E)⁻¹ - 1) = opNorm (-((1 + E)⁻¹ * E)) := by rw [hid]
    _ = opNorm ((1 + E)⁻¹ * E) := norm_neg _
    _ ≤ opNorm (1 + E)⁻¹ * opNorm E := opNorm_mul_le _ _
    _ ≤ (1 / (1 - opNorm E)) * opNorm E := mul_le_mul_of_nonneg_right hnorm_inv (opNorm_nonneg E)
    _ = opNorm E / (1 - opNorm E) := by ring

/-- Inverse of `1 + E` (`opNorm E < 1`) preserves support `IsFermSupportedOn S`. -/
lemma isFermSupportedOn_inv_one_add {Λ : Finset Site} {k₀ : ℕ} {S : Finset Site}
    {E : ClOp Λ k₀} (hS : IsFermSupportedOn S E) (hE : opNorm E < 1) :
    IsFermSupportedOn S (1 + E)⁻¹ := by
  have hclosed : IsClosed (Submodule.span ℂ
      ((modesOf Λ k₀ S).powerset.image majoranaMonomial : Set (ClOp Λ k₀)) : Set (ClOp Λ k₀)) :=
    Submodule.isClosed_of_finiteDimensional _
  have hpow : ∀ k : ℕ, IsFermSupportedOn S ((-E) ^ k) := by
    intro k
    induction k with
    | zero => simpa using isFermSupportedOn_one S
    | succ k ih =>
      rw [pow_succ]
      exact isFermSupportedOn_mul_cg ih (Submodule.neg_mem _ hS)
  have hdet := (isUnit_and_inv_sub_one_le hE).1
  have htele : ∀ N : ℕ, (∑ k ∈ Finset.range N, (-E) ^ k) * (1 + E) = 1 - (-E) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Matrix.add_mul, ih]
      have h1 : (-E) ^ N * (1 + E) = (-E) ^ N - (-E) ^ (N + 1) := by
        rw [Matrix.mul_add, Matrix.mul_one, pow_succ, Matrix.mul_neg]
        abel
      rw [h1]; abel
  have hdiff : ∀ N : ℕ, (∑ k ∈ Finset.range N, (-E) ^ k) - (1 + E)⁻¹ =
      -((-E) ^ N * (1 + E)⁻¹) := by
    intro N
    have hmul : ((∑ k ∈ Finset.range N, (-E) ^ k) * (1 + E)) * (1 + E)⁻¹ =
        (1 - (-E) ^ N) * (1 + E)⁻¹ := congrArg (· * (1 + E)⁻¹) (htele N)
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv (1 + E) hdet, Matrix.mul_one,
      Matrix.sub_mul, Matrix.one_mul] at hmul
    rw [hmul]; abel
  have htend : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (-E) ^ k)
      Filter.atTop (nhds (1 + E)⁻¹) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow_zero : Filter.Tendsto (fun N : ℕ => (opNorm E) ^ N * opNorm (1 + E)⁻¹)
        Filter.atTop (nhds 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (opNorm_nonneg E) hE
      simpa using h0.mul_const (opNorm (1 + E)⁻¹)
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hpow_zero
    rw [hdiff N, norm_neg]
    change opNorm ((-E) ^ N * (1 + E)⁻¹) ≤ (opNorm E) ^ N * opNorm (1 + E)⁻¹
    calc opNorm ((-E) ^ N * (1 + E)⁻¹)
        ≤ opNorm ((-E) ^ N) * opNorm (1 + E)⁻¹ := opNorm_mul_le _ _
      _ ≤ (opNorm E) ^ N * opNorm (1 + E)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (opNorm_nonneg _)
          clear hdiff htele
          induction N with
          | zero => simpa using opNorm_one_le
          | succ N ih =>
            rw [pow_succ, pow_succ]
            calc opNorm ((-E) ^ N * (-E))
                ≤ opNorm ((-E) ^ N) * opNorm (-E) := opNorm_mul_le _ _
              _ = opNorm ((-E) ^ N) * opNorm E := by
                  congr 1; exact norm_neg E
              _ ≤ (opNorm E) ^ N * opNorm E := mul_le_mul_of_nonneg_right ih (opNorm_nonneg E)
  have hpartial : ∀ N : ℕ, (∑ k ∈ Finset.range N, (-E) ^ k) ∈
      (Submodule.span ℂ ((modesOf Λ k₀ S).powerset.image majoranaMonomial : Set (ClOp Λ k₀)) : Set (ClOp Λ k₀)) :=
    fun N => Submodule.sum_mem _ fun k _ => hpow k
  exact hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hpartial)

/-- Product of commuting matrices `∏ (1 + E_i)` minus `1` bound:
`opNorm (∏ (1 + E_i) - 1) ≤ (1 + δ)^n - 1` when each `opNorm E_i ≤ δ`. -/
lemma foldr_one_add_sub_one_norm_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (l : List α) (E : α → Matrix ι ι ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hE : ∀ a ∈ l, opNorm (E a) ≤ δ) :
    opNorm (l.foldr (fun a acc => (1 + E a) * acc) 1 - 1) ≤ (1 + δ) ^ l.length - 1 := by
  induction l with
  | nil => simp [opNorm]
  | cons a tl ih =>
    simp only [List.foldr_cons, List.length_cons, pow_succ']
    let P := tl.foldr (fun x acc => (1 + E x) * acc) 1
    have htl : opNorm (P - 1) ≤ (1 + δ) ^ tl.length - 1 :=
      ih (fun b hb => hE b (List.mem_cons_of_mem _ hb))
    have ha : opNorm (E a) ≤ δ := hE a (List.mem_cons_self)
    have hP : opNorm P ≤ (1 + δ) ^ tl.length := by
      have : P = 1 + (P - 1) := by abel
      calc opNorm P = opNorm (1 + (P - 1)) := by conv_lhs => rw [this]
        _ ≤ opNorm (1 : Matrix ι ι ℂ) + opNorm (P - 1) := norm_add_le _ _
        _ ≤ 1 + ((1 + δ) ^ tl.length - 1) := add_le_add opNorm_one_le htl
        _ = (1 + δ) ^ tl.length := by ring
    have hid : (1 + E a) * P - 1 = (P - 1) + E a * P := by
      rw [Matrix.add_mul, Matrix.one_mul]; abel
    have hP0 : 0 ≤ opNorm P := opNorm_nonneg P
    calc opNorm ((1 + E a) * P - 1) = opNorm ((P - 1) + E a * P) := by rw [hid]
      _ ≤ opNorm (P - 1) + opNorm (E a * P) := norm_add_le _ _
      _ ≤ ((1 + δ) ^ tl.length - 1) + opNorm (E a) * opNorm P :=
          add_le_add htl (opNorm_mul_le _ _)
      _ ≤ ((1 + δ) ^ tl.length - 1) + δ * (1 + δ) ^ tl.length := by
          gcongr
      _ = (1 + δ) * (1 + δ) ^ tl.length - 1 := by ring

/-- **Lemma C.5(1) applied to `parentPathHam`**: Under `maxDeg^3 * epsLoc ≤ 1/100`,
for any orthogonal parity-even resource projectors `Q`, `parentPathSim word s` is invertible
and `parentPathHam word Q s` is parity-even, PSD, and satisfies `ℋ(s)² ≥ ℋ(s)/2`. -/
theorem lemma_C_5_parent_path_gap_proof
    {Λ : Finset Site} {k₀ : ℕ}
    (word : RetainedPercolationWord Λ k₀)
    (Q : Fin word.numResources → ClOp Λ k₀)
    (hSmall : (word.maxDeg : ℝ) ^ 3 * word.epsLoc ≤ (1 : ℝ) / 100)
    (hQ : ∀ i : Fin word.numResources,
      IsParityEven (Q i) ∧ IsFermSupportedOn (word.resRegion i) (Q i) ∧
      (Q i).IsHermitian ∧ Q i * Q i = Q i)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsUnit (parentPathSim word s).det ∧
    IsParityEven (parentPathHam word Q s) ∧
    (parentPathHam word Q s).PosSemidef ∧
    loewnerLe (((1 : ℝ) / 2 : ℂ) • parentPathHam word Q s)
      (parentPathHam word Q s * parentPathHam word Q s) := by
  let Sv : Fin word.numTiles → ClOp Λ k₀ := fun v => 1 + (s : ℂ) • (word.tileFilter v - 1)
  have hSv_even : ∀ v, IsParityEven (Sv v) := fun v =>
    isParityEven_add isParityEven_one
      (isParityEven_smul _ (isParityEven_sub (word.hTileEven v) isParityEven_one))
  have hSv_supp : ∀ v, IsFermSupportedOn (word.tileRegion v) (Sv v) := fun v =>
    isFermSupportedOn_add (isFermSupportedOn_one _)
      (isFermSupportedOn_smul _ (isFermSupportedOn_sub (word.hTileSupp v) (isFermSupportedOn_one _)))
  have hEv_norm : ∀ v, opNorm ((s : ℂ) • (word.tileFilter v - 1)) ≤ word.epsLoc := by
    intro v
    change ‖(s : ℂ) • (word.tileFilter v - 1)‖ ≤ word.epsLoc
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    calc s * opNorm (word.tileFilter v - 1)
        ≤ 1 * word.epsLoc := mul_le_mul hs1 (word.hTileClose v) (opNorm_nonneg _) zero_le_one
      _ = word.epsLoc := one_mul _
  have hSv_unit : ∀ v, IsUnit (Sv v).det := fun v =>
    (isUnit_and_inv_sub_one_le (lt_of_le_of_lt (hEv_norm v) word.hEpsLoc_lt_one)).1
  have hSv_comm : ∀ v₁ v₂ : Fin word.numTiles, Sv v₁ * Sv v₂ = Sv v₂ * Sv v₁ := by
    intro v₁ v₂
    by_cases h : v₁ = v₂
    · subst h; rfl
    · exact lemma_C_2_part1_disjoint_even_comm _ _ _ _
        (word.hTileDisj v₁ v₂ h) (hSv_supp v₁) (hSv_even v₁) (hSv_supp v₂) (hSv_even v₂)
  -- Invertibility of parentPathSim word s
  have hfold_unit : ∀ l : List (Fin word.numTiles),
      IsUnit (l.foldr (fun v acc => Sv v * acc) 1).det := by
    intro l
    induction l with
    | nil => simp
    | cons v tl ih =>
      simp only [List.foldr_cons, Matrix.det_mul]
      exact (hSv_unit v).mul ih
  have hS_unit : IsUnit (parentPathSim word s).det := hfold_unit (List.finRange word.numTiles)
  -- Helper: foldr of commuting factors splits along a predicate p
  have hfold_split : ∀ (p : Fin word.numTiles → Bool) (l : List (Fin word.numTiles)),
      l.foldr (fun v acc => Sv v * acc) 1 =
      (l.filter p).foldr (fun v acc => Sv v * acc) 1 *
      (l.filter (fun v => !p v)).foldr (fun v acc => Sv v * acc) 1 := by
    intro p l
    induction l with
    | nil => simp
    | cons v tl ih =>
      simp only [List.foldr_cons, List.filter_cons]
      cases hp : p v
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.foldr_cons]
        rw [ih]
        -- Commute Sv v past (tl.filter p).foldr
        have hcomm_p : ∀ m : List (Fin word.numTiles),
            Sv v * m.foldr (fun w acc => Sv w * acc) 1 =
            m.foldr (fun w acc => Sv w * acc) 1 * Sv v := by
          intro m
          induction m with
          | nil => simp
          | cons w ms ihm =>
            simp only [List.foldr_cons, ← Matrix.mul_assoc, hSv_comm v w]
            rw [Matrix.mul_assoc, ihm, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc, hcomm_p, Matrix.mul_assoc]
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.foldr_cons, ih, Matrix.mul_assoc]
  -- Parity-evenness of parentPathSim and its inverse
  have hfold_even : ∀ l : List (Fin word.numTiles),
      IsParityEven (l.foldr (fun v acc => Sv v * acc) 1) := by
    intro l
    induction l with
    | nil => exact isParityEven_one
    | cons v tl ih => exact isParityEven_mul (hSv_even v) ih
  have hS_even : IsParityEven (parentPathSim word s) := hfold_even _
  have hSinv_even : IsParityEven (parentPathSim word s)⁻¹ := isParityEven_inv hS_even hS_unit
  let S := parentPathSim word s
  let D : Fin word.numResources → ClOp Λ k₀ := fun i => S * Q i * S⁻¹
  have hD_even : ∀ i, IsParityEven (D i) := fun i =>
    isParityEven_mul (isParityEven_mul hS_even (hQ i).1) hSinv_even
  have hH_even : IsParityEven (parentPathHam word Q s) :=
    isParityEven_sum _ _ fun i _ => isParityEven_mul (isParityEven_conjTranspose (hD_even i)) (hD_even i)
  have hH_psd : (parentPathHam word Q s).PosSemidef := by
    unfold parentPathHam
    exact Finset.sum_induction (fun i => (D i)ᴴ * D i) Matrix.PosSemidef
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
      (fun i _ => Matrix.posSemidef_conjTranspose_mul_self (D i))
  refine ⟨hS_unit, hH_even, hH_psd, ?_⟩
  -- Apply Lemma C.5(1) to D i = S * Q i * S⁻¹!
  have hD_idem : ∀ i, D i * D i = D i := by
    intro i
    simp only [D]
    calc S * Q i * S⁻¹ * (S * Q i * S⁻¹)
        = S * Q i * (S⁻¹ * S) * Q i * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S * (Q i * Q i) * S⁻¹ := by
          rw [Matrix.nonsing_inv_mul S hS_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = S * Q i * S⁻¹ := by rw [(hQ i).2.2.2]
  have hQ_comm : ∀ i j, Q i * Q j = Q j * Q i := by
    intro i j
    by_cases h : i = j
    · subst h; rfl
    · exact lemma_C_2_part1_disjoint_even_comm _ _ _ _
        (word.hResDisj i j h) (hQ i).2.1 (hQ i).1 (hQ j).2.1 (hQ j).1
  have hD_comm : ∀ i j, D i * D j = D j * D i := by
    intro i j
    simp only [D]
    calc S * Q i * S⁻¹ * (S * Q j * S⁻¹)
        = S * Q i * (S⁻¹ * S) * Q j * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S * (Q i * Q j) * S⁻¹ := by
          rw [Matrix.nonsing_inv_mul S hS_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = S * (Q j * Q i) * S⁻¹ := by rw [hQ_comm i j]
      _ = S * Q j * (S⁻¹ * S) * Q i * S⁻¹ := by
          rw [Matrix.nonsing_inv_mul S hS_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = S * Q j * S⁻¹ * (S * Q i * S⁻¹) := by simp only [Matrix.mul_assoc]
  apply (lemma_C_5_commuting_idempotents_gap_proof D hD_idem hD_comm).2
  -- Prove the row-sum bound ∀ i, ∑ j, opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i) ≤ 1/2
  intro i
  -- Localize D k = S_k * Q k * S_k⁻¹ where S_k = ∏_{v touching resRegion k} Sv v
  let nbrTiles : Fin word.numResources → List (Fin word.numTiles) := fun k =>
    (List.finRange word.numTiles).filter fun v => decide (¬ Disjoint (word.resRegion k) (word.tileRegion v))
  let Si : Fin word.numResources → ClOp Λ k₀ := fun k =>
    (nbrTiles k).foldr (fun v acc => Sv v * acc) 1
  have hD_loc : ∀ k, D k = Si k * Q k * (Si k)⁻¹ := by
    intro k
    let p : Fin word.numTiles → Bool := fun v => decide (¬ Disjoint (word.resRegion k) (word.tileRegion v))
    have hsplit := hfold_split p (List.finRange word.numTiles)
    let Sout := ((List.finRange word.numTiles).filter fun v => !p v).foldr (fun v acc => Sv v * acc) 1
    have hSout_unit : IsUnit Sout.det := hfold_unit _
    have hSi_unit : IsUnit (Si k).det := hfold_unit _
    have hSout_comm_Q : Sout * Q k = Q k * Sout := by
      have hcomm_list : ∀ l : List (Fin word.numTiles),
          (∀ v ∈ l, Disjoint (word.resRegion k) (word.tileRegion v)) →
          l.foldr (fun v acc => Sv v * acc) 1 * Q k = Q k * l.foldr (fun v acc => Sv v * acc) 1 := by
        intro l hl
        induction l with
        | nil => simp
        | cons v tl ih =>
          simp only [List.foldr_cons]
          have hv := hl v (List.mem_cons_self)
          have htl := ih (fun w hw => hl w (List.mem_cons_of_mem _ hw))
          have hvQ : Sv v * Q k = Q k * Sv v :=
            lemma_C_2_part1_disjoint_even_comm _ _ _ _ hv.symm
              (hSv_supp v) (hSv_even v) (hQ k).2.1 (hQ k).1
          rw [Matrix.mul_assoc, htl, ← Matrix.mul_assoc, hvQ, Matrix.mul_assoc]
      apply hcomm_list
      intro v hv
      have hnv := (List.mem_filter.mp hv).2
      simp only [p, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hnv
      exact hnv
    have hS_eq : S = Si k * Sout := hsplit
    have hSinv_eq : S⁻¹ = Sout⁻¹ * (Si k)⁻¹ := by
      rw [hS_eq]
      have hmul : (Sout⁻¹ * (Si k)⁻¹) * (Si k * Sout) = 1 := by
        calc Sout⁻¹ * (Si k)⁻¹ * (Si k * Sout)
            = Sout⁻¹ * ((Si k)⁻¹ * Si k) * Sout := by simp only [Matrix.mul_assoc]
          _ = Sout⁻¹ * Sout := by rw [Matrix.nonsing_inv_mul _ hSi_unit, Matrix.mul_one]
          _ = 1 := Matrix.nonsing_inv_mul _ hSout_unit
      exact Matrix.inv_eq_left_inv hmul
    calc D k = (Si k * Sout) * Q k * (Sout⁻¹ * (Si k)⁻¹) := by rw [← hS_eq, ← hSinv_eq]
      _ = Si k * (Sout * Q k) * Sout⁻¹ * (Si k)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Si k * (Q k * Sout) * Sout⁻¹ * (Si k)⁻¹ := by rw [hSout_comm_Q]
      _ = Si k * Q k * (Sout * Sout⁻¹) * (Si k)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Si k * Q k * (Si k)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hSout_unit, Matrix.mul_one]
  -- Support of D k lies in resRegion k ∪ ⋃_{v ∈ nbrTiles k} tileRegion v
  let suppD : Fin word.numResources → Finset Site := fun k =>
    word.resRegion k ∪ (Finset.univ.filter fun v : Fin word.numTiles =>
      ¬ Disjoint (word.resRegion k) (word.tileRegion v)).biUnion word.tileRegion
  have hD_supp : ∀ k, IsFermSupportedOn (suppD k) (D k) := by
    intro k
    rw [hD_loc k]
    have hSi_supp : IsFermSupportedOn (suppD k) (Si k) := by
      have hfold_s : ∀ l : List (Fin word.numTiles),
          (∀ v ∈ l, word.tileRegion v ⊆ suppD k) →
          IsFermSupportedOn (suppD k) (l.foldr (fun v acc => Sv v * acc) 1) := by
        intro l hl
        induction l with
        | nil => exact isFermSupportedOn_one _
        | cons v tl ih =>
          exact isFermSupportedOn_mul_cg
            (isFermSupportedOn_mono_cg (hl v (List.mem_cons_self)) (hSv_supp v))
            (ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)))
      apply hfold_s
      intro v hv
      have hnd : ¬ Disjoint (word.resRegion k) (word.tileRegion v) :=
        of_decide_eq_true (List.mem_filter.mp hv).2
      intro x hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩, hx⟩)
    have hSi_inv_supp : IsFermSupportedOn (suppD k) (Si k)⁻¹ := by
      -- (∏ Sv)⁻¹ = ∏ (Sv⁻¹) in reverse order, and each Sv⁻¹ is supported on tileRegion v ⊆ suppD k
      have hfold_inv : ∀ l : List (Fin word.numTiles),
          (∀ v ∈ l, word.tileRegion v ⊆ suppD k) →
          IsFermSupportedOn (suppD k) (l.foldr (fun v acc => Sv v * acc) 1)⁻¹ := by
        intro l hl
        induction l with
        | nil =>
          simpa using isFermSupportedOn_one (suppD k)
        | cons v tl ih =>
          simp only [List.foldr_cons]
          have hvu := hSv_unit v
          have htlu := hfold_unit tl
          have hinv : (Sv v * tl.foldr (fun w acc => Sv w * acc) 1)⁻¹ =
              (tl.foldr (fun w acc => Sv w * acc) 1)⁻¹ * (Sv v)⁻¹ := by
            apply Matrix.inv_eq_left_inv
            calc (tl.foldr (fun w acc => Sv w * acc) 1)⁻¹ * (Sv v)⁻¹ *
                  (Sv v * tl.foldr (fun w acc => Sv w * acc) 1)
                = (tl.foldr (fun w acc => Sv w * acc) 1)⁻¹ * ((Sv v)⁻¹ * Sv v) *
                  tl.foldr (fun w acc => Sv w * acc) 1 := by simp only [Matrix.mul_assoc]
              _ = 1 := by
                  rw [Matrix.nonsing_inv_mul _ hvu, Matrix.mul_one, Matrix.nonsing_inv_mul _ htlu]
          rw [hinv]
          refine isFermSupportedOn_mul_cg (ih (fun w hw => hl w (List.mem_cons_of_mem _ hw))) ?_
          exact isFermSupportedOn_mono_cg (hl v (List.mem_cons_self))
            (isFermSupportedOn_inv_one_add
              (isFermSupportedOn_smul _ (isFermSupportedOn_sub (word.hTileSupp v) (isFermSupportedOn_one _)))
              (lt_of_le_of_lt (hEv_norm v) word.hEpsLoc_lt_one))
      apply hfold_inv
      intro v hv
      have hnd : ¬ Disjoint (word.resRegion k) (word.tileRegion v) :=
        of_decide_eq_true (List.mem_filter.mp hv).2
      intro x hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩, hx⟩)
    exact isFermSupportedOn_mul_cg (isFermSupportedOn_mul_cg hSi_supp
      (isFermSupportedOn_mono_cg Finset.subset_union_left (hQ k).2.1)) hSi_inv_supp
  -- Case split on whether nbrTiles i is empty
  by_cases hnbr_empty : nbrTiles i = []
  · -- Then D i = Q i is Hermitian and supported on resRegion i (disjoint from all tiles and all resRegion j, j ≠ i)
    have hDi : D i = Q i := by
      rw [hD_loc i]
      simp [Si, hnbr_empty]
    have hzero : ∀ j : Fin word.numResources, D i * (D j)ᴴ - (D j)ᴴ * D i = 0 := by
      intro j
      by_cases hij : i = j
      · subst hij; rw [hDi, (hQ i).2.2.1.eq, sub_self]
      · -- Show Disjoint (word.resRegion i) (suppD j)
        have hdisj : Disjoint (word.resRegion i) (suppD j) := by
          rw [Finset.disjoint_union_right]
          refine ⟨word.hResDisj i j hij, ?_⟩
          rw [Finset.disjoint_biUnion_right]
          intro v _
          by_contra hnd
          have hmem : v ∈ nbrTiles i :=
            List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hnd⟩
          rw [hnbr_empty] at hmem
          exact List.not_mem_nil hmem
        rw [hDi]
        exact sub_eq_zero.mpr (lemma_C_2_part1_disjoint_even_comm _ _ _ _ hdisj
          (hQ i).2.1 (hQ i).1 (isFermSupportedOn_conjTranspose (hD_supp j))
          (isParityEven_conjTranspose (hD_even j)))
    simp [hzero, opNorm]
  · -- nbrTiles i is nonempty ⇒ word.maxDeg ≥ 1
    have hdeg_pos : 1 ≤ word.maxDeg := by
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hnbr_empty
      have hnd : ¬ Disjoint (word.resRegion i) (word.tileRegion v) :=
        of_decide_eq_true (List.mem_filter.mp hv).2
      have hmem : v ∈ Finset.univ.filter (fun w : Fin word.numTiles =>
          ¬ Disjoint (word.resRegion i) (word.tileRegion w)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩
      exact le_trans (Finset.card_pos.mpr ⟨v, hmem⟩) (word.hIncidence i)
    have hmax_pos : (1 : ℝ) ≤ (word.maxDeg : ℝ) := by exact_mod_cast hdeg_pos
    have hlen_le : ∀ k, (nbrTiles k).length ≤ word.maxDeg := by
      intro k
      have hnd : (nbrTiles k).Nodup := (List.nodup_finRange _).filter _
      have hcard : (nbrTiles k).length = (Finset.univ.filter fun v : Fin word.numTiles =>
          ¬ Disjoint (word.resRegion k) (word.tileRegion v)).card := by
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1; ext v
        simp [nbrTiles]
      rw [hcard]
      exact word.hIncidence k
    -- Bound ε ≤ 1/100 and h * ε ≤ 1/100
    have hε_nonneg : 0 ≤ word.epsLoc := word.hEpsLoc_nonneg
    have h_he : (word.maxDeg : ℝ) * word.epsLoc ≤ (1 : ℝ) / 100 := by
      have hsq : (1 : ℝ) ≤ (word.maxDeg : ℝ) ^ 2 := by nlinarith
      have h1 : (word.maxDeg : ℝ) ≤ (word.maxDeg : ℝ) ^ 3 := by nlinarith
      nlinarith
    have hε_small : word.epsLoc ≤ (1 : ℝ) / 100 := by nlinarith
    -- Bound opNorm (Q k) ≤ 1 (orthogonal projector: Qᴴ = Q, Q² = Q)
    have hQ_norm : ∀ k, opNorm (Q k) ≤ 1 := by
      intro k
      have hQ_psd : (Q k).PosSemidef := by
        have : Q k = (Q k)ᴴ * Q k := by rw [(hQ k).2.2.1.eq, (hQ k).2.2.2]
        rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self (Q k)
      have h1sub : ((1 : ClOp Λ k₀) - Q k).PosSemidef := by
        have h : (1 - Q k)ᴴ * (1 - Q k) = 1 - Q k := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (hQ k).2.2.1.eq,
            Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, (hQ k).2.2.2]
          abel
        rw [← h]; exact Matrix.posSemidef_conjTranspose_mul_self _
      apply opNorm_le_of_hermitian_loewner (hQ k).2.2.1 zero_le_one
      · unfold loewnerLe
        have heq : Q k - ((-1 : ℝ) : ℂ) • (1 : ClOp Λ k₀) = Q k + 1 := by
          simp [sub_eq_add_neg]
        rw [heq]; exact hQ_psd.add Matrix.PosSemidef.one
      · unfold loewnerLe
        simpa using h1sub
    -- Bound opNorm (D k - Q k) ≤ 6 * maxDeg * epsLoc
    have hDQ_bd : ∀ k, opNorm (D k - Q k) ≤ 6 * (word.maxDeg : ℝ) * word.epsLoc := by
      intro k
      have hSi_sub : opNorm (Si k - 1) ≤ (1 + word.epsLoc) ^ (nbrTiles k).length - 1 :=
        foldr_one_add_sub_one_norm_le (nbrTiles k)
          (fun v => (s : ℂ) • (word.tileFilter v - 1)) word.epsLoc hε_nonneg
          (fun v _ => hEv_norm v)
      -- Elementary inequality: (1 + x)^m - 1 ≤ 2 * m * x when 0 ≤ x and m * x ≤ 1/10
      have hpow_le : ∀ (m : ℕ) (x : ℝ), 0 ≤ x → (m : ℝ) * x ≤ (1 : ℝ) / 10 →
          (1 + x) ^ m - 1 ≤ 2 * (m : ℝ) * x := by
        intro m x hx hmx
        have h1 : (1 + x) ^ m ≤ Real.exp ((m : ℝ) * x) := by
          calc (1 + x) ^ m ≤ (Real.exp x) ^ m := by
                gcongr; linarith [Real.add_one_le_exp x]
            _ = Real.exp ((m : ℝ) * x) := by rw [← Real.exp_natCast_mul]
        have h2 : Real.exp ((m : ℝ) * x) - 1 ≤ 2 * ((m : ℝ) * x) := by
          have h3 := Real.exp_bound (x := (m : ℝ) * x) (n := 2) (by rw [abs_of_nonneg (by positivity)]; linarith) (by omega)
          simp [Finset.sum_range_succ, Nat.factorial] at h3
          have h4 := (abs_le.mp h3).2
          rw [abs_of_nonneg hx] at h4
          have hmx0 : 0 ≤ (m : ℝ) * x := by positivity
          nlinarith
        linarith
      have hSi_sub' : opNorm (Si k - 1) ≤ 2 * (word.maxDeg : ℝ) * word.epsLoc := by
        have hmx : ((nbrTiles k).length : ℝ) * word.epsLoc ≤ (1 : ℝ) / 10 := by
          have : ((nbrTiles k).length : ℝ) ≤ (word.maxDeg : ℝ) := by exact_mod_cast hlen_le k
          nlinarith
        have h1 := le_trans hSi_sub (hpow_le _ _ hε_nonneg hmx)
        have h2 : ((nbrTiles k).length : ℝ) ≤ (word.maxDeg : ℝ) := by exact_mod_cast hlen_le k
        nlinarith
      -- Bound opNorm ((Si k)⁻¹ - 1) ≤ 3 * maxDeg * epsLoc using (∏ Sv)⁻¹ = ∏ (Sv⁻¹)
      have hSi_inv_eq : (Si k)⁻¹ =
          ((nbrTiles k).reverse).foldr (fun v acc => (Sv v)⁻¹ * acc) 1 := by
        have hrev : ∀ l : List (Fin word.numTiles),
            (l.foldr (fun v acc => Sv v * acc) 1)⁻¹ =
            (l.reverse).foldr (fun v acc => (Sv v)⁻¹ * acc) 1 := by
          intro l
          induction l with
          | nil => simp
          | cons v tl ih =>
            simp only [List.foldr_cons, List.reverse_cons, List.foldr_append, List.foldr_nil]
            have hvu := hSv_unit v
            have htlu := hfold_unit tl
            have hinv : (Sv v * tl.foldr (fun w acc => Sv w * acc) 1)⁻¹ =
                (tl.foldr (fun w acc => Sv w * acc) 1)⁻¹ * (Sv v)⁻¹ := by
              apply Matrix.inv_eq_left_inv
              calc (tl.foldr (fun w acc => Sv w * acc) 1)⁻¹ * (Sv v)⁻¹ *
                    (Sv v * tl.foldr (fun w acc => Sv w * acc) 1)
                  = (tl.foldr (fun w acc => Sv w * acc) 1)⁻¹ * ((Sv v)⁻¹ * Sv v) *
                    tl.foldr (fun w acc => Sv w * acc) 1 := by simp only [Matrix.mul_assoc]
                _ = 1 := by
                    rw [Matrix.nonsing_inv_mul _ hvu, Matrix.mul_one, Matrix.nonsing_inv_mul _ htlu]
            rw [hinv, ih, Matrix.mul_one]
            have hfold_mul : ∀ (m : List (Fin word.numTiles)) (B : ClOp Λ k₀),
                m.foldr (fun w acc => (Sv w)⁻¹ * acc) B =
                m.foldr (fun w acc => (Sv w)⁻¹ * acc) 1 * B := by
              intro m B
              induction m with
              | nil => simp
              | cons w ms ihm => simp [ihm, Matrix.mul_assoc]
            rw [hfold_mul tl.reverse (Sv v)⁻¹]
        exact hrev (nbrTiles k)
      have hSv_inv_sub : ∀ v, opNorm ((Sv v)⁻¹ - 1) ≤ (100 / 99 : ℝ) * word.epsLoc := by
        intro v
        have h := (isUnit_and_inv_sub_one_le (lt_of_le_of_lt (hEv_norm v) word.hEpsLoc_lt_one)).2
        have h1 : opNorm ((s : ℂ) • (word.tileFilter v - 1)) ≤ word.epsLoc := hEv_norm v
        have h2 : (99 / 100 : ℝ) ≤ 1 - opNorm ((s : ℂ) • (word.tileFilter v - 1)) := by linarith
        calc opNorm ((Sv v)⁻¹ - 1)
            ≤ opNorm ((s : ℂ) • (word.tileFilter v - 1)) /
                (1 - opNorm ((s : ℂ) • (word.tileFilter v - 1))) := h
          _ ≤ word.epsLoc / (99 / 100 : ℝ) := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]
              nlinarith
          _ = (100 / 99 : ℝ) * word.epsLoc := by ring
      have hSi_inv_sub : opNorm ((Si k)⁻¹ - 1) ≤ 3 * (word.maxDeg : ℝ) * word.epsLoc := by
        rw [hSi_inv_eq]
        have heq_form : ((nbrTiles k).reverse).foldr (fun v acc => (Sv v)⁻¹ * acc) 1 =
            ((nbrTiles k).reverse).foldr (fun v acc => (1 + ((Sv v)⁻¹ - 1)) * acc) 1 := by
          congr 1; funext v acc; congr 1; abel
        rw [heq_form]
        have h1 := foldr_one_add_sub_one_norm_le (nbrTiles k).reverse
          (fun v => (Sv v)⁻¹ - 1) ((100 / 99 : ℝ) * word.epsLoc) (by positivity)
          (fun v _ => hSv_inv_sub v)
        rw [List.length_reverse] at h1
        have hmx : ((nbrTiles k).length : ℝ) * ((100 / 99 : ℝ) * word.epsLoc) ≤ (1 : ℝ) / 10 := by
          have : ((nbrTiles k).length : ℝ) ≤ (word.maxDeg : ℝ) := by exact_mod_cast hlen_le k
          nlinarith
        have h2 := le_trans h1 (hpow_le _ _ (by positivity) hmx)
        have h3 : ((nbrTiles k).length : ℝ) ≤ (word.maxDeg : ℝ) := by exact_mod_cast hlen_le k
        nlinarith
      -- Combine: D k - Q k = (Si k - 1) * Q k * (Si k)⁻¹ + Q k * ((Si k)⁻¹ - 1)
      have hDQ_eq : D k - Q k = (Si k - 1) * Q k * (Si k)⁻¹ + Q k * ((Si k)⁻¹ - 1) := by
        rw [hD_loc k]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
        abel
      have hSi_inv_norm : opNorm (Si k)⁻¹ ≤ 1 + 3 * (word.maxDeg : ℝ) * word.epsLoc := by
        have : (Si k)⁻¹ = 1 + ((Si k)⁻¹ - 1) := by abel
        calc opNorm (Si k)⁻¹ = opNorm (1 + ((Si k)⁻¹ - 1)) := by conv_lhs => rw [this]
          _ ≤ opNorm (1 : ClOp Λ k₀) + opNorm ((Si k)⁻¹ - 1) := norm_add_le _ _
          _ ≤ 1 + 3 * (word.maxDeg : ℝ) * word.epsLoc := add_le_add opNorm_one_le hSi_inv_sub
      rw [hDQ_eq]
      have hprod_nonneg : 0 ≤ (word.maxDeg : ℝ) * word.epsLoc := by positivity
      calc opNorm ((Si k - 1) * Q k * (Si k)⁻¹ + Q k * ((Si k)⁻¹ - 1))
          ≤ opNorm ((Si k - 1) * Q k * (Si k)⁻¹) + opNorm (Q k * ((Si k)⁻¹ - 1)) := norm_add_le _ _
        _ ≤ opNorm (Si k - 1) * opNorm (Q k) * opNorm (Si k)⁻¹ +
              opNorm (Q k) * opNorm ((Si k)⁻¹ - 1) :=
            add_le_add
              (le_trans (opNorm_mul_le _ _) (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)))
              (opNorm_mul_le _ _)
        _ ≤ (2 * (word.maxDeg : ℝ) * word.epsLoc) * 1 * (1 + 3 * (word.maxDeg : ℝ) * word.epsLoc) +
              1 * (3 * (word.maxDeg : ℝ) * word.epsLoc) := by
            have hQk := hQ_norm k
            have h1 := mul_le_mul hSi_sub' hQk (opNorm_nonneg _) (by positivity)
            have h2 := mul_le_mul h1 hSi_inv_norm (opNorm_nonneg _) (by positivity)
            have h3 := mul_le_mul hQk hSi_inv_sub (opNorm_nonneg _) zero_le_one
            linarith
        _ ≤ 6 * (word.maxDeg : ℝ) * word.epsLoc := by nlinarith
    -- Define the set of overlapping resources J_i = ⋃_{v ∈ nbrTiles i} {j : v touches resRegion j}
    let J_i : Finset (Fin word.numResources) :=
      (Finset.univ.filter fun v : Fin word.numTiles =>
        ¬ Disjoint (word.resRegion i) (word.tileRegion v)).biUnion fun v =>
      Finset.univ.filter fun j : Fin word.numResources =>
        ¬ Disjoint (word.resRegion j) (word.tileRegion v)
    -- For j ∉ J_i, suppD i and suppD j are disjoint!
    have hdisj_outside : ∀ j : Fin word.numResources, j ∉ J_i →
        D i * (D j)ᴴ - (D j)ᴴ * D i = 0 := by
      intro j hj
      have hne : i ≠ j := by
        intro heq; subst heq
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hnbr_empty
        have hnd : ¬ Disjoint (word.resRegion i) (word.tileRegion v) :=
          of_decide_eq_true (List.mem_filter.mp hv).2
        exact hj (Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩⟩)
      have hsupp_disj : Disjoint (suppD i) (suppD j) := by
        rw [Finset.disjoint_union_left]
        refine ⟨?_, ?_⟩
        · rw [Finset.disjoint_union_right]
          refine ⟨word.hResDisj i j hne, ?_⟩
          rw [Finset.disjoint_biUnion_right]
          intro v hv
          have hvj := (Finset.mem_filter.mp hv).2
          by_contra hvi
          exact hj (Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩⟩)
        · rw [Finset.disjoint_biUnion_left]
          intro v₁ hv₁
          have hvi := (Finset.mem_filter.mp hv₁).2
          rw [Finset.disjoint_union_right]
          refine ⟨?_, ?_⟩
          · by_contra hvj
            exact hj (Finset.mem_biUnion.mpr ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hvj h.symm⟩⟩)
          · rw [Finset.disjoint_biUnion_right]
            intro v₂ hv₂
            by_cases hv12 : v₁ = v₂
            · subst hv12
              exact absurd (Finset.mem_biUnion.mpr ⟨v₁, hv₁,
                Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hv₂).2⟩⟩) hj
            · exact word.hTileDisj v₁ v₂ hv12
      exact sub_eq_zero.mpr (lemma_C_2_part1_disjoint_even_comm _ _ _ _ hsupp_disj
        (hD_supp i) (hD_even i) (isFermSupportedOn_conjTranspose (hD_supp j))
        (isParityEven_conjTranspose (hD_even j)))
    -- Bound |J_i| ≤ maxDeg^2
    have hJi_card : (J_i.card : ℝ) ≤ (word.maxDeg : ℝ) ^ 2 := by
      have h1 : J_i.card ≤ ∑ v ∈ (Finset.univ.filter fun v : Fin word.numTiles =>
          ¬ Disjoint (word.resRegion i) (word.tileRegion v)),
          (Finset.univ.filter fun j : Fin word.numResources =>
            ¬ Disjoint (word.resRegion j) (word.tileRegion v)).card :=
        Finset.card_biUnion_le
      have h2 : ∑ v ∈ (Finset.univ.filter fun v : Fin word.numTiles =>
          ¬ Disjoint (word.resRegion i) (word.tileRegion v)),
          (Finset.univ.filter fun j : Fin word.numResources =>
            ¬ Disjoint (word.resRegion j) (word.tileRegion v)).card ≤
          (Finset.univ.filter fun v : Fin word.numTiles =>
            ¬ Disjoint (word.resRegion i) (word.tileRegion v)).card * word.maxDeg := by
        calc _ ≤ ∑ _ ∈ (Finset.univ.filter fun v : Fin word.numTiles =>
              ¬ Disjoint (word.resRegion i) (word.tileRegion v)), word.maxDeg :=
              Finset.sum_le_sum fun v _ => word.hTileIncidence v
          _ = _ := by simp
      have h3 : J_i.card ≤ word.maxDeg * word.maxDeg :=
        le_trans h1 (le_trans h2 (Nat.mul_le_mul_right _ (word.hIncidence i)))
      have h4 : (J_i.card : ℝ) ≤ ((word.maxDeg * word.maxDeg : ℕ) : ℝ) := by exact_mod_cast h3
      simpa [sq] using h4
    -- For each j ∈ J_i, bound opNorm [D i, (D j)ᴴ] ≤ 25 * maxDeg * epsLoc
    have hcomm_bd : ∀ j : Fin word.numResources,
        opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i) ≤ 25 * (word.maxDeg : ℝ) * word.epsLoc := by
      intro j
      let Ei := D i - Q i
      let Ej := D j - Q j
      have hDi_eq : D i = Q i + Ei := by simp [Ei]
      have hDj_eq : (D j)ᴴ = Q j + Ejᴴ := by
        have : D j = Q j + Ej := by simp [Ej]
        rw [this, Matrix.conjTranspose_add, (hQ j).2.2.1.eq]
      have hexp : D i * (D j)ᴴ - (D j)ᴴ * D i =
          (Ei * Q j - Q j * Ei) + (Q i * Ejᴴ - Ejᴴ * Q i) + (Ei * Ejᴴ - Ejᴴ * Ei) := by
        rw [hDi_eq, hDj_eq]
        simp only [Matrix.add_mul, Matrix.mul_add]
        rw [hQ_comm i j]
        abel
      rw [hexp]
      have hEi := hDQ_bd i
      have hEj : opNorm Ejᴴ ≤ 6 * (word.maxDeg : ℝ) * word.epsLoc := by
        rw [opNorm_conjTranspose]; exact hDQ_bd j
      have h1 : opNorm (Ei * Q j - Q j * Ei) ≤ 2 * opNorm Ei * opNorm (Q j) := by
        calc opNorm (Ei * Q j - Q j * Ei)
            ≤ opNorm (Ei * Q j) + opNorm (Q j * Ei) := norm_sub_le _ _
          _ ≤ opNorm Ei * opNorm (Q j) + opNorm (Q j) * opNorm Ei :=
              add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
          _ = 2 * opNorm Ei * opNorm (Q j) := by ring
      have h2 : opNorm (Q i * Ejᴴ - Ejᴴ * Q i) ≤ 2 * opNorm (Q i) * opNorm Ejᴴ := by
        calc opNorm (Q i * Ejᴴ - Ejᴴ * Q i)
            ≤ opNorm (Q i * Ejᴴ) + opNorm (Ejᴴ * Q i) := norm_sub_le _ _
          _ ≤ opNorm (Q i) * opNorm Ejᴴ + opNorm Ejᴴ * opNorm (Q i) :=
              add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
          _ = 2 * opNorm (Q i) * opNorm Ejᴴ := by ring
      have h3 : opNorm (Ei * Ejᴴ - Ejᴴ * Ei) ≤ 2 * opNorm Ei * opNorm Ejᴴ := by
        calc opNorm (Ei * Ejᴴ - Ejᴴ * Ei)
            ≤ opNorm (Ei * Ejᴴ) + opNorm (Ejᴴ * Ei) := norm_sub_le _ _
          _ ≤ opNorm Ei * opNorm Ejᴴ + opNorm Ejᴴ * opNorm Ei :=
              add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
          _ = 2 * opNorm Ei * opNorm Ejᴴ := by ring
      have h1' : opNorm (Ei * Q j - Q j * Ei) ≤ 12 * (word.maxDeg : ℝ) * word.epsLoc := by
        have := mul_le_mul (mul_le_mul_of_nonneg_left hEi zero_le_two) (hQ_norm j)
          (opNorm_nonneg _) (by positivity)
        linarith
      have h2' : opNorm (Q i * Ejᴴ - Ejᴴ * Q i) ≤ 12 * (word.maxDeg : ℝ) * word.epsLoc := by
        have := mul_le_mul (mul_le_mul_of_nonneg_left (hQ_norm i) zero_le_two) hEj
          (opNorm_nonneg _) (by positivity)
        linarith
      have h3' : opNorm (Ei * Ejᴴ - Ejᴴ * Ei) ≤ 72 * ((word.maxDeg : ℝ) * word.epsLoc) ^ 2 := by
        have := mul_le_mul (mul_le_mul_of_nonneg_left hEi zero_le_two) hEj
          (opNorm_nonneg _) (by positivity)
        nlinarith
      calc opNorm ((Ei * Q j - Q j * Ei) + (Q i * Ejᴴ - Ejᴴ * Q i) + (Ei * Ejᴴ - Ejᴴ * Ei))
          ≤ opNorm ((Ei * Q j - Q j * Ei) + (Q i * Ejᴴ - Ejᴴ * Q i)) +
              opNorm (Ei * Ejᴴ - Ejᴴ * Ei) := norm_add_le _ _
        _ ≤ opNorm (Ei * Q j - Q j * Ei) + opNorm (Q i * Ejᴴ - Ejᴴ * Q i) +
              opNorm (Ei * Ejᴴ - Ejᴴ * Ei) := add_le_add (norm_add_le _ _) (le_refl _)
        _ ≤ 12 * (word.maxDeg : ℝ) * word.epsLoc + 12 * (word.maxDeg : ℝ) * word.epsLoc +
              72 * ((word.maxDeg : ℝ) * word.epsLoc) ^ 2 := by linarith
        _ ≤ 25 * (word.maxDeg : ℝ) * word.epsLoc := by nlinarith
    -- Sum over j ∈ Finset.univ by restricting to J_i
    have hsum_restrict :
        ∑ j : Fin word.numResources, opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i) =
        ∑ j ∈ J_i, opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ J_i) ?_
      intro j _ hj
      rw [hdisj_outside j hj]; simp [opNorm]
    rw [hsum_restrict]
    calc ∑ j ∈ J_i, opNorm (D i * (D j)ᴴ - (D j)ᴴ * D i)
        ≤ ∑ _ ∈ J_i, (25 * (word.maxDeg : ℝ) * word.epsLoc) :=
          Finset.sum_le_sum fun j _ => hcomm_bd j
      _ = (J_i.card : ℝ) * (25 * (word.maxDeg : ℝ) * word.epsLoc) := by simp
      _ ≤ (word.maxDeg : ℝ) ^ 2 * (25 * (word.maxDeg : ℝ) * word.epsLoc) :=
          mul_le_mul_of_nonneg_right hJi_card (by positivity)
      _ = 25 * ((word.maxDeg : ℝ) ^ 3 * word.epsLoc) := by ring
      _ ≤ 25 * ((1 : ℝ) / 100) := by nlinarith
      _ ≤ (1 : ℝ) / 2 := by norm_num

/-! ## Theorem C.1: Graded 2D Reduction Engine -/

/-- Convex mixture of `IsFermThermallyTrivial` states stays `IsFermThermallyTrivial`. -/
lemma isFermThermallyTrivial_convex_mix
    {Λ : Finset Site} {k₀ m : ℕ} {ℓ ε₁ ε₂ : ℝ}
    {ρ : ClOp Λ k₀} {wProb : Fin m → ℝ} {target : Fin m → ClOp Λ k₀}
    (hw0 : ∀ α, 0 ≤ wProb α) (hw1 : ∑ α : Fin m, wProb α = 1)
    (herr : traceNorm (ρ - ∑ α : Fin m, (wProb α : ℂ) • target α) ≤ ε₁)
    (htriv : ∀ α : Fin m, IsFermThermallyTrivial Λ k₀ ℓ ε₂ (target α)) :
    IsFermThermallyTrivial Λ k₀ ℓ (ε₁ + ε₂) ρ := by
  -- Extract witness for each α via Classical.choice
  choose m' p' anc' loc' layers' hp'0 hp'1 hloc' hrange' herr' using htriv
  let idx := Σ α : Fin m, Fin (m' α)
  let N := Fintype.card idx
  let e : Fin N ≃ idx := (Fintype.equivFin idx).symm
  refine ⟨N, fun k => wProb (e k).1 * p' (e k).1 (e k).2,
    fun k => anc' (e k).1 (e k).2,
    fun k => loc' (e k).1 (e k).2,
    fun k => layers' (e k).1 (e k).2,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro k; exact mul_nonneg (hw0 _) (hp'0 _ _)
  · calc ∑ k : Fin N, wProb (e k).1 * p' (e k).1 (e k).2
        = ∑ x : idx, wProb x.1 * p' x.1 x.2 := e.sum_comp (fun x : idx => wProb x.1 * p' x.1 x.2)
      _ = ∑ α : Fin m, ∑ β : Fin (m' α), wProb α * p' α β := Fintype.sum_sigma _
      _ = ∑ α : Fin m, wProb α * ∑ β : Fin (m' α), p' α β := by
          apply Finset.sum_congr rfl; intro α _; rw [Finset.mul_sum]
      _ = ∑ α : Fin m, wProb α * 1 := by
          apply Finset.sum_congr rfl; intro α _; rw [hp'1 α]
      _ = 1 := by simpa using hw1
  · intro k x; exact hloc' (e k).1 (e k).2 x
  · intro k; exact hrange' (e k).1 (e k).2
  · -- Trace norm triangle inequality
    let approxα : Fin m → ClOp Λ k₀ := fun α =>
      ∑ β : Fin (m' α), (p' α β : ℂ) •
        fermPartialTraceAnc
          (fermCircuitUnitary (layers' α β) * prodFermSiteState (loc' α β) *
            (fermCircuitUnitary (layers' α β))ᴴ)
    have hsum_eq :
        ∑ k : Fin N, ((wProb (e k).1 * p' (e k).1 (e k).2 : ℝ) : ℂ) •
          fermPartialTraceAnc
            (fermCircuitUnitary (layers' (e k).1 (e k).2) *
              prodFermSiteState (loc' (e k).1 (e k).2) *
              (fermCircuitUnitary (layers' (e k).1 (e k).2))ᴴ) =
        ∑ α : Fin m, (wProb α : ℂ) • approxα α := by
      rw [e.sum_comp (fun x : idx => ((wProb x.1 * p' x.1 x.2 : ℝ) : ℂ) •
        fermPartialTraceAnc
          (fermCircuitUnitary (layers' x.1 x.2) *
            prodFermSiteState (loc' x.1 x.2) *
            (fermCircuitUnitary (layers' x.1 x.2))ᴴ)), Fintype.sum_sigma]
      apply Finset.sum_congr rfl; intro α _
      simp only [approxα, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro β _
      rw [smul_smul]; congr 1; push_cast; rfl
    rw [hsum_eq]
    have hsplit : ρ - ∑ α : Fin m, (wProb α : ℂ) • approxα α =
        (ρ - ∑ α : Fin m, (wProb α : ℂ) • target α) +
        ∑ α : Fin m, (wProb α : ℂ) • (target α - approxα α) := by
      simp only [smul_sub, Finset.sum_sub_distrib]; abel
    rw [hsplit]
    calc traceNorm ((ρ - ∑ α : Fin m, (wProb α : ℂ) • target α) +
            ∑ α : Fin m, (wProb α : ℂ) • (target α - approxα α))
        ≤ traceNorm (ρ - ∑ α : Fin m, (wProb α : ℂ) • target α) +
            traceNorm (∑ α : Fin m, (wProb α : ℂ) • (target α - approxα α)) :=
          traceNorm_add_le _ _
      _ ≤ ε₁ + ∑ α : Fin m, traceNorm ((wProb α : ℂ) • (target α - approxα α)) :=
          add_le_add herr (traceNorm_sum_le _ _)
      _ = ε₁ + ∑ α : Fin m, wProb α * traceNorm (target α - approxα α) := by
          congr 1; apply Finset.sum_congr rfl; intro α _
          exact traceNorm_smul_nonneg (hw0 α) _
      _ ≤ ε₁ + ∑ α : Fin m, wProb α * ε₂ :=
          add_le_add (le_refl _) (Finset.sum_le_sum fun α _ =>
            mul_le_mul_of_nonneg_left (herr' α) (hw0 α))
      _ = ε₁ + ε₂ := by rw [← Finset.sum_mul, hw1, one_mul]

/-- **Theorem C.1 (Graded 2D Reduction Engine, Two-Sided Loewner Case (a))**. -/
theorem theorem_C1_proof
    (hCuts : GoISection3CutsAndPercolation)
    (hFlow : GoIProp317SpectralFlowBlocking)
    (k₀ r : ℕ) (β J a c₀ q : ℝ)
    (hk₀ : 1 ≤ k₀) (hβ : 0 < β) (hJ : 0 ≤ J)
    (ha : 0 < a) (hc₀ : 0 < c₀) (hq0 : 0 ≤ q) (hq1 : q < (1 : ℝ) / 100) :
    ∃ (C_poly : ℝ) (deg : ℕ), 0 < C_poly ∧
      ∀ (L : ℕ) (ε : ℝ) (sys : LocalEvenFermHam (openSquare L) k₀ r J),
        0 < L → 0 < ε → ε < (1 : ℝ) / 2 →
        (let ℓ : ℝ := Real.log (100 * ((openSquare L).card : ℝ) / ε)
         let b : ℕ := Nat.ceil (a * Real.log ℓ)
         ∀ (Lx Ly : ℕ) (H_side : ℝ)
           (C : SideAnchoredContacts Lx Ly (b / 4) H_side 1 2)
           (D : Finset Site) (hTsub : openRect Lx Ly ⊆ openSquare L)
           (hDsubT : D ⊆ openRect Lx Ly) (hKi : ∀ i : Fin C.p, C.K i ⊆ D),
           C.t_K ≤ 4 * (b / 100) →
           SatisfiesFermContactLoewner hKi q (c₀ * ℓ ^ (-3 : ℤ))
             (gibbsUnnorm β (sys.HCore (Finset.Subset.trans hDsubT hTsub)))) →
        IsFermThermallyTrivial (openSquare L) k₀
          (C_poly * (Real.log (((openSquare L).card : ℝ) / ε)) ^ deg)
          ε (gibbsState β sys.H) := by
  obtain ⟨C_diam, deg_diam, hCdiam, hcuts_all⟩ :=
    hCuts k₀ r β J hk₀ hβ hJ a c₀ q ha hc₀ hq0 hq1
  obtain ⟨C_poly, deg, hCpoly, hflow_all⟩ :=
    hFlow k₀ C_diam deg_diam hk₀ hCdiam
  refine ⟨C_poly, deg, hCpoly, ?_⟩
  intro L ε sys hL hε0 hε1 hLoewner
  obtain ⟨net, hnet_basis, hnet_alg⟩ := lemma_C_3_parity_even_net_proof (openSquare L) k₀ hk₀
  obtain ⟨m, wProb, anc, words, postLayers, hw0, hw1, hsmall, hdiam, hpost, htrpos, herr⟩ :=
    hcuts_all L ε sys net hL hε0 hε1 hnet_basis hnet_alg hLoewner
  have htriv_each : ∀ α : Fin m,
      IsFermThermallyTrivial (openSquare L) k₀
        (C_poly * (Real.log (((openSquare L).card : ℝ) / ε)) ^ deg)
        (ε / 2) (wordPostTarget (words α) (postLayers α)) := by
    intro α
    have hQ : ∀ i : Fin (words α).numResources,
        IsParityEven (wordResourceProj (words α) i) ∧
        IsFermSupportedOn ((words α).resRegion i) (wordResourceProj (words α) i) ∧
        (wordResourceProj (words α) i).IsHermitian ∧
        wordResourceProj (words α) i * wordResourceProj (words α) i =
          wordResourceProj (words α) i := by
      intro i
      refine ⟨isParityEven_sub isParityEven_one ((words α).hResEven i),
        Submodule.sub_mem _ (isFermSupportedOn_one _) ((words α).hResSupp i), ?_, ?_⟩
      · simp only [wordResourceProj, Matrix.IsHermitian, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_one, ((words α).hResHerm i).eq]
      · simp only [wordResourceProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
          Matrix.mul_one, (words α).hResIdem i]
        abel
    have hgap := fun s hs0 hs1 =>
      lemma_C_5_parent_path_gap_proof (words α) (wordResourceProj (words α))
        (hsmall α) hQ s hs0 hs1
    exact hflow_all L (anc α) ε (words α) (postLayers α) hL hε0 hε1 (hsmall α) (hdiam α) (hpost α)
      (htrpos α) (fun s hs0 hs1 => (hgap s hs0 hs1).1)
      (fun s hs0 hs1 => ⟨(hgap s hs0 hs1).2.1, (hgap s hs0 hs1).2.2.1, (hgap s hs0 hs1).2.2.2⟩)
  have hmix := isFermThermallyTrivial_convex_mix hw0 hw1 herr htriv_each
  rwa [add_halves] at hmix

end PerturbedThermalTriviality
