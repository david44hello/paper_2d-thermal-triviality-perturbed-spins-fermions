-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.MatrixBasics
public import PerturbedThermalTriviality.Proofs.MajoranaCAR
public import PerturbedThermalTriviality.Proofs.C_FilterAndPurify
public import PerturbedThermalTriviality.Proofs.C_GradedEngine
public import PerturbedThermalTriviality.Proofs.C_MatrixODE

/-!
# Appendix C, Lemma C.2 — CP of `carCondExp` and Time-Dependent All-Rate Even LR

The following estimates use the support and overlap hypotheses below.
1. Complete positivity of `carCondExp S` (`carCondExp_completelyPositive`).
2. Time-dependent all-rate (`∀ lam ≥ 0`) Even Lieb--Robinson commutator bound against exterior
   Majorana monomials and CAR conditional expectation localization (`lemma_C_2_timedep_even_lr_comm`,
   `lemma_C_2_timedep_even_lr_ce`), for any continuous family of parity-even local Hermitian
   generators `h : Finset Site → ℝ → ClOp Λ k₀`.
3. Time-independent all-rate (`∀ lam ≥ 0`) specialization (`lemma_C_2_allrate_even_lr_ce`),
   used by both `C5_SpectralFlow` / `C5_BlockingAssembly` and `C3_GaussianQBP`.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-! ## 1. Complete positivity of `carCondExp S` (Lemma C.2(2) completion) -/

/-- Action of `id_m ⊗ carCondExp S` on block matrices `Matrix (Fin m × FockBasis Λ k₀) ... ℂ`. -/
noncomputable def idTensorCarCondExp {Λ : Finset Site} {k₀ m : ℕ} (S : Finset Site)
    (X : Matrix (Fin m × FockBasis Λ k₀) (Fin m × FockBasis Λ k₀) ℂ) :
    Matrix (Fin m × FockBasis Λ k₀) (Fin m × FockBasis Λ k₀) ℂ :=
  fun ⟨a, σ⟩ ⟨b, τ⟩ => carCondExp S (fun σ' τ' => X (a, σ') (b, τ')) σ τ

/-- `carCondExp S` is completely positive: for every `m : ℕ` and positive semidefinite
`X` on `Fin m × FockBasis Λ k₀`, `(id_m ⊗ carCondExp S)(X)` is positive semidefinite. -/
theorem carCondExp_completelyPositive {Λ : Finset Site} {k₀ m : ℕ} (S : Finset Site)
    {X : Matrix (Fin m × FockBasis Λ k₀) (Fin m × FockBasis Λ k₀) ℂ}
    (hX : X.PosSemidef) :
    (idTensorCarCondExp S X).PosSemidef := by
  -- Express as positive scalar times sum of congruences (I_m ⊗ γ_I)ᴴ * X * (I_m ⊗ γ_I)
  let liftM : Finset (MajoranaIdx Λ k₀) →
      Matrix (Fin m × FockBasis Λ k₀) (Fin m × FockBasis Λ k₀) ℂ :=
    fun I ⟨a, σ⟩ ⟨b, τ⟩ => if a = b then majoranaMonomial I σ τ else 0
  have hsum : idTensorCarCondExp S X =
      ((((2 : ℝ) ^ (2 * k₀ * (Λ \ S).card))⁻¹ : ℝ) : ℂ) •
        ∑ I ∈ (modesOf Λ k₀ (Λ \ S)).powerset, (liftM I)ᴴ * X * liftM I := by
    ext ⟨a, σ⟩ ⟨b, τ⟩
    simp only [idTensorCarCondExp, carCondExp, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hsc : ((2 : ℂ) ^ (2 * k₀ * (Λ \ S).card))⁻¹ =
        ((((2 : ℝ) ^ (2 * k₀ * (Λ \ S).card))⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsc]
    congr 1
    apply Finset.sum_congr rfl; intro I _
    change ∑ ρ : FockBasis Λ k₀,
        (∑ μ : FockBasis Λ k₀, star (majoranaMonomial I μ σ) * X (a, μ) (b, ρ)) *
          majoranaMonomial I ρ τ =
      ∑ p : Fin m × FockBasis Λ k₀,
        (∑ q : Fin m × FockBasis Λ k₀, star (liftM I q (a, σ)) * X q p) * liftM I p (b, τ)
    rw [Fintype.sum_prod_type]
    have h1 : ∀ c : Fin m, ∀ ρ : FockBasis Λ k₀,
        (∑ q : Fin m × FockBasis Λ k₀, star (liftM I q (a, σ)) * X q (c, ρ)) *
          liftM I (c, ρ) (b, τ) =
        if c = b then
          (∑ μ : FockBasis Λ k₀, star (majoranaMonomial I μ σ) * X (a, μ) (b, ρ)) *
            majoranaMonomial I ρ τ
        else 0 := by
      intro c ρ
      by_cases hcb : c = b
      · subst hcb
        simp only [liftM, ↓reduceIte]
        congr 1
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
        · simp
        · intro d _ hda; simp [hda]
        · intro h; exact absurd (Finset.mem_univ a) h
      · simp [liftM, hcb]
    simp_rw [h1]
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hcb; simp [hcb]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [hsum]
  have hc : (0 : ℝ) ≤ ((2 : ℝ) ^ (2 * k₀ * (Λ \ S).card))⁻¹ := by positivity
  have hpsd_sum : (∑ I ∈ (modesOf Λ k₀ (Λ \ S)).powerset, (liftM I)ᴴ * X * liftM I).PosSemidef := by
    classical
    induction (modesOf Λ k₀ (Λ \ S)).powerset using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | insert I s hI ih =>
      rw [Finset.sum_insert hI]
      exact (hX.conjTranspose_mul_mul_same (liftM I)).add ih
  -- Nonnegative real scalar preserves PosSemidef
  have hsmul : ∀ (r : ℝ) {A : Matrix (Fin m × FockBasis Λ k₀) (Fin m × FockBasis Λ k₀) ℂ},
      0 ≤ r → A.PosSemidef → ((r : ℂ) • A).PosSemidef := by
    intro r A hr hA
    have : (r : ℂ) • A = (Real.sqrt r : ℂ) • ((Real.sqrt r : ℂ) • A) := by
      rw [smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hr]
    have hdiag : (r : ℂ) • A = ((Real.sqrt r : ℂ) • (1 : Matrix _ _ ℂ))ᴴ * A *
        ((Real.sqrt r : ℂ) • (1 : Matrix _ _ ℂ)) := by
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
        Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hr]
    rw [hdiag]
    exact hA.conjTranspose_mul_mul_same _
  exact hsmul _ hc hpsd_sum

/-! ## 2. Time-dependent Even Lieb--Robinson differential step -/

/-- Generic time-dependent Lieb--Robinson differential step for continuous Hermitian
`H, H_rest : ℝ → Matrix ι ι ℂ` with `H(s) - H_rest(s) = ∑_{x ∈ terms} h x s`. -/
lemma lr_comm_diff_step_timedep {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (H H_rest : ℝ → Matrix ι ι ℂ) (A M : Matrix ι ι ℂ)
    (terms : Finset α) (h : α → ℝ → Matrix ι ι ℂ) (s₀ t : ℝ)
    (hH_cont : Continuous H) (hHrest_cont : Continuous H_rest)
    (hh_cont : ∀ x ∈ terms, Continuous (h x))
    (hH_herm : ∀ s, (H s).IsHermitian) (hHrest_herm : ∀ s, (H_rest s).IsHermitian)
    (hsplit : ∀ s, H s - H_rest s = ∑ x ∈ terms, h x s)
    (hcomm_rest : ∀ s, A * H_rest s = H_rest s * A)
    (hcomm_M : A * M = M * A) :
    let Ut := timeOrderedExp (fun u => Complex.I • H u) s₀ t
    opNorm (Utᴴ * A * Ut * M - M * (Utᴴ * A * Ut)) ≤
      2 * opNorm A * ∑ x ∈ terms,
        |∫ s in s₀..t,
          let Us := timeOrderedExp (fun u => Complex.I • H u) s₀ s
          opNorm (Usᴴ * h x s * Us * M - M * (Usᴴ * h x s * Us))| := by
  let D : ℝ → Matrix ι ι ℂ := fun u => Complex.I • H u
  let D_rest : ℝ → Matrix ι ι ℂ := fun u => Complex.I • H_rest u
  have hD : Continuous D := by fun_prop
  have hDrest : Continuous D_rest := by fun_prop
  let Ufn : ℝ → Matrix ι ι ℂ := timeOrderedExp D s₀
  let Vfn : ℝ → Matrix ι ι ℂ := timeOrderedExp D_rest s₀
  let H_touch : ℝ → Matrix ι ι ℂ := fun s => ∑ x ∈ terms, h x s
  have hHtouch_eq : ∀ s, H_touch s = H s - H_rest s := fun s => (hsplit s).symm
  have hU_unit : ∀ s, IsUnitaryMat (Ufn s) := fun s =>
    timeOrderedExp_isUnitary hH_cont hH_herm s₀ s
  have hV_unit : ∀ s, IsUnitaryMat (Vfn s) := fun s =>
    timeOrderedExp_isUnitary hHrest_cont hHrest_herm s₀ s
  have hV_comm_A : ∀ s, A * Vfn s = Vfn s * A := fun s =>
    commute_timeOrderedExp hDrest (fun u => by
      simp only [D_rest, Matrix.mul_smul, Matrix.smul_mul, hcomm_rest u]) s₀ s
  have hVadj_comm_A : ∀ s, A * (Vfn s)ᴴ = (Vfn s)ᴴ * A := by
    intro s
    have hV1 := hV_unit s
    have hV2 : Vfn s * (Vfn s)ᴴ = 1 := unitary_mul_conjTranspose hV1
    calc A * (Vfn s)ᴴ = ((Vfn s)ᴴ * Vfn s) * A * (Vfn s)ᴴ := by rw [hV1, Matrix.one_mul]
      _ = (Vfn s)ᴴ * (Vfn s * A) * (Vfn s)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (Vfn s)ᴴ * (A * Vfn s) * (Vfn s)ᴴ := by rw [← hV_comm_A s]
      _ = (Vfn s)ᴴ * A * (Vfn s * (Vfn s)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = (Vfn s)ᴴ * A := by rw [hV2, Matrix.mul_one]
  let φ : ℝ → Matrix ι ι ℂ := fun s => (Vfn s)ᴴ * (Ufn s * M * (Ufn s)ᴴ) * Vfn s
  let g : ℝ → Matrix ι ι ℂ := fun s => A * φ s - φ s * A
  let g' : ℝ → Matrix ι ι ℂ := fun s =>
    (Vfn s)ᴴ * (Complex.I • (A * (H_touch s * (Ufn s * M * (Ufn s)ᴴ) -
        (Ufn s * M * (Ufn s)ᴴ) * H_touch s) -
      (H_touch s * (Ufn s * M * (Ufn s)ᴴ) -
        (Ufn s * M * (Ufn s)ᴴ) * H_touch s) * A)) * Vfn s
  let hstar_clm : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := fun X Y => Matrix.conjTranspose_add X Y
      map_smul' := fun r X => by
        simp only [RingHom.id_apply, ← Complex.coe_smul, Matrix.conjTranspose_smul,
          Complex.star_def, Complex.conj_ofReal]
      cont := continuous_star }
  have hderiv_φ : ∀ s : ℝ, HasDerivAt φ
      ((Vfn s)ᴴ * (Complex.I • (H_touch s * (Ufn s * M * (Ufn s)ᴴ) -
        (Ufn s * M * (Ufn s)ᴴ) * H_touch s)) * Vfn s) s := by
    intro s
    have hU := hasDerivAt_timeOrderedExp hD s₀ s
    have hU' : HasDerivAt (fun r => (Ufn r)ᴴ) ((Ufn s)ᴴ * (-(Complex.I • H s))) s := by
      have h1 : HasDerivAt (fun r => (Ufn r)ᴴ) (D s * Ufn s)ᴴ s :=
        hstar_clm.hasFDerivAt.comp_hasDerivAt s hU
      have heq : (D s * Ufn s)ᴴ = (Ufn s)ᴴ * (-(Complex.I • H s)) := by
        simp only [D, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_I, (hH_herm s).eq, neg_smul]
      rwa [heq] at h1
    have hV := hasDerivAt_timeOrderedExp hDrest s₀ s
    have hV' : HasDerivAt (fun r => (Vfn r)ᴴ) ((Vfn s)ᴴ * (-(Complex.I • H_rest s))) s := by
      have h1 : HasDerivAt (fun r => (Vfn r)ᴴ) (D_rest s * Vfn s)ᴴ s :=
        hstar_clm.hasFDerivAt.comp_hasDerivAt s hV
      have heq : (D_rest s * Vfn s)ᴴ = (Vfn s)ᴴ * (-(Complex.I • H_rest s)) := by
        simp only [D_rest, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_I, (hHrest_herm s).eq, neg_smul]
      rwa [heq] at h1
    have hUM : HasDerivAt (fun r => Ufn r * M) ((Complex.I • H s) * Ufn s * M) s := by
      simpa [D, Matrix.mul_zero, add_zero] using hasDerivAt_mul_mat hU (hasDerivAt_const s M)
    have hMid : HasDerivAt (fun r => Ufn r * M * (Ufn r)ᴴ)
        (((Complex.I • H s) * Ufn s * M) * (Ufn s)ᴴ +
          (Ufn s * M) * ((Ufn s)ᴴ * (-(Complex.I • H s)))) s :=
      hasDerivAt_mul_mat hUM hU'
    have hAll := hasDerivAt_mul_mat (hasDerivAt_mul_mat hV' hMid) hV
    convert hAll using 1
    rw [hHtouch_eq s]
    simp only [Vfn, D_rest, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_sub, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc]
    abel
  have hderiv_g : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have h1 := (hasDerivAt_mul_mat (hasDerivAt_const s A) (hderiv_φ s)).sub
      (hasDerivAt_mul_mat (hderiv_φ s) (hasDerivAt_const s A))
    convert h1 using 1
    simp only [g', zero_mul, zero_add, mul_zero, add_zero]
    let X := H_touch s * (Ufn s * M * (Ufn s)ᴴ) - (Ufn s * M * (Ufn s)ᴴ) * H_touch s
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
  have hg0 : g s₀ = 0 := by
    have hU0 : Ufn s₀ = 1 := timeOrderedExp_self D s₀
    have hV0 : Vfn s₀ = 1 := timeOrderedExp_self D_rest s₀
    simp only [g, φ, hU0, hV0, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact sub_eq_zero.mpr hcomm_M
  have hUcont : Continuous Ufn := continuous_timeOrderedExp hD s₀
  have hVcont : Continuous Vfn := continuous_timeOrderedExp hDrest s₀
  have hHtouch_cont : Continuous H_touch := by
    have : H_touch = fun s => H s - H_rest s := funext hHtouch_eq
    rw [this]; exact hH_cont.sub hHrest_cont
  have hcont_g' : Continuous g' := by
    have hUadj : Continuous (fun s => (Ufn s)ᴴ) := continuous_star.comp hUcont
    have hVadj : Continuous (fun s => (Vfn s)ᴴ) := continuous_star.comp hVcont
    fun_prop
  have hftc : g t = ∫ s in s₀..t, g' s := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hderiv_g s) (hcont_g'.intervalIntegrable s₀ t)
    rw [hg0, sub_zero] at h
    exact h.symm
  have hnorm_eq : opNorm ((Ufn t)ᴴ * A * Ufn t * M - M * ((Ufn t)ᴴ * A * Ufn t)) = opNorm (g t) := by
    have hUt_unit := hU_unit t
    have hUt_unit' : IsUnitaryMat (Ufn t)ᴴ := isUnitaryMat_conjTranspose hUt_unit
    have hVt_unit := hV_unit t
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
        opNorm ((Ufn s)ᴴ * h x s * Ufn s * M - M * ((Ufn s)ᴴ * h x s * Ufn s)) := by
    intro s
    have hVs_unit := hV_unit s
    have hVs_unit' : IsUnitaryMat (Vfn s)ᴴ := isUnitaryMat_conjTranspose hVs_unit
    have hUs_unit := hU_unit s
    have hUs_unit' : IsUnitaryMat (Ufn s)ᴴ := isUnitaryMat_conjTranspose hUs_unit
    let C_s := H_touch s * (Ufn s * M * (Ufn s)ᴴ) - (Ufn s * M * (Ufn s)ᴴ) * H_touch s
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
        opNorm ((Ufn s)ᴴ * h x s * Ufn s * M - M * ((Ufn s)ᴴ * h x s * Ufn s)) := by
      have hCeq : C_s = ∑ x ∈ terms,
          (h x s * (Ufn s * M * (Ufn s)ᴴ) - (Ufn s * M * (Ufn s)ᴴ) * h x s) := by
        simp only [C_s, H_touch, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
      rw [hCeq]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun x _ => ?_)
      have hUU' : Ufn s * (Ufn s)ᴴ = 1 := unitary_mul_conjTranspose hUs_unit
      have hconj : h x s * (Ufn s * M * (Ufn s)ᴴ) - (Ufn s * M * (Ufn s)ᴴ) * h x s =
          Ufn s * ((Ufn s)ᴴ * h x s * Ufn s * M - M * ((Ufn s)ᴴ * h x s * Ufn s)) * (Ufn s)ᴴ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Ufn s) (Ufn s)ᴴ, hUU', Matrix.one_mul, Matrix.mul_one]
      change opNorm _ ≤ _
      rw [hconj, opNorm_mul_unitary _ hUs_unit', opNorm_unitary_mul hUs_unit]
    rw [h1]
    exact le_trans h2 (mul_le_mul_of_nonneg_left h3 (mul_nonneg zero_le_two (opNorm_nonneg A)))
  have hcont_term : ∀ x ∈ terms, Continuous (fun s : ℝ =>
      opNorm ((Ufn s)ᴴ * h x s * Ufn s * M - M * ((Ufn s)ᴴ * h x s * Ufn s))) := by
    intro x hx
    have hUadj : Continuous (fun s => (Ufn s)ᴴ) := continuous_star.comp hUcont
    have hhx := hh_cont x hx
    unfold opNorm
    fun_prop
  have hcont_sum : ∀ S : Finset α, (∀ x ∈ S, Continuous (h x)) →
      Continuous (fun s : ℝ => ∑ x ∈ S,
        opNorm ((Ufn s)ᴴ * h x s * Ufn s * M - M * ((Ufn s)ᴴ * h x s * Ufn s))) := by
    classical
    intro S hSc
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hUadj : Continuous (fun r => (Ufn r)ᴴ) := continuous_star.comp hUcont
      have hha := hSc a (Finset.mem_insert_self a s)
      have hca : Continuous (fun r : ℝ =>
          opNorm ((Ufn r)ᴴ * h a r * Ufn r * M - M * ((Ufn r)ᴴ * h a r * Ufn r))) := by
        unfold opNorm; fun_prop
      exact hca.add (ih fun x hx => hSc x (Finset.mem_insert_of_mem hx))
  have hint_sum : ∀ S : Finset α, (∀ x ∈ S, Continuous (h x)) →
      ∫ s in s₀..t, ∑ x ∈ S,
        opNorm ((Ufn s)ᴴ * h x s * Ufn s * M - M * ((Ufn s)ᴴ * h x s * Ufn s)) =
      ∑ x ∈ S, ∫ s in s₀..t,
        opNorm ((Ufn s)ᴴ * h x s * Ufn s * M - M * ((Ufn s)ᴴ * h x s * Ufn s)) := by
    classical
    intro S hSc
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hUadj : Continuous (fun r => (Ufn r)ᴴ) := continuous_star.comp hUcont
      have hha := hSc a (Finset.mem_insert_self a s)
      have hca : Continuous (fun r : ℝ =>
          opNorm ((Ufn r)ᴴ * h a r * Ufn r * M - M * ((Ufn r)ᴴ * h a r * Ufn r))) := by
        unfold opNorm; fun_prop
      have hcs := hcont_sum s (fun x hx => hSc x (Finset.mem_insert_of_mem hx))
      rw [intervalIntegral.integral_add (hca.intervalIntegrable s₀ t)
        (hcs.intervalIntegrable s₀ t), ih (fun x hx => hSc x (Finset.mem_insert_of_mem hx))]
  change opNorm ((Ufn t)ᴴ * A * Ufn t * M - M * ((Ufn t)ᴴ * A * Ufn t)) ≤ _
  rw [hnorm_eq, hftc]
  have hint1 : ‖∫ s in s₀..t, g' s‖ ≤ |∫ s in s₀..t, opNorm (g' s)| :=
    intervalIntegral.norm_integral_le_abs_integral_norm
  have hint2 : |∫ s in s₀..t, opNorm (g' s)| ≤
      |∫ s in s₀..t, 2 * opNorm A *
        ∑ x ∈ terms, opNorm ((Ufn s)ᴴ * h x s * Ufn s * M - M * ((Ufn s)ᴴ * h x s * Ufn s))| := by
    by_cases hle : s₀ ≤ t
    · have h1 : 0 ≤ ∫ s in s₀..t, opNorm (g' s) :=
        intervalIntegral.integral_nonneg hle fun s _ => opNorm_nonneg _
      have h2 : 0 ≤ ∫ s in s₀..t, 2 * opNorm A *
          ∑ x ∈ terms, opNorm ((Ufn s)ᴴ * h x s * Ufn s * M - M * ((Ufn s)ᴴ * h x s * Ufn s)) :=
        intervalIntegral.integral_nonneg hle fun s _ =>
          mul_nonneg (mul_nonneg zero_le_two (opNorm_nonneg A))
            (Finset.sum_nonneg fun x _ => opNorm_nonneg _)
      rw [abs_of_nonneg h1, abs_of_nonneg h2]
      exact intervalIntegral.integral_mono_on hle
        ((continuous_norm.comp hcont_g').intervalIntegrable s₀ t)
        ((continuous_const.mul (hcont_sum terms hh_cont)).intervalIntegrable s₀ t)
        fun s _ => hbd_g' s
    · push Not at hle
      have hlt : t ≤ s₀ := le_of_lt hle
      rw [intervalIntegral.integral_symm t s₀, intervalIntegral.integral_symm t s₀, abs_neg, abs_neg]
      have h1 : 0 ≤ ∫ s in t..s₀, opNorm (g' s) :=
        intervalIntegral.integral_nonneg hlt fun s _ => opNorm_nonneg _
      have h2 : 0 ≤ ∫ s in t..s₀, 2 * opNorm A *
          ∑ x ∈ terms, opNorm ((Ufn s)ᴴ * h x s * Ufn s * M - M * ((Ufn s)ᴴ * h x s * Ufn s)) :=
        intervalIntegral.integral_nonneg hlt fun s _ =>
          mul_nonneg (mul_nonneg zero_le_two (opNorm_nonneg A))
            (Finset.sum_nonneg fun x _ => opNorm_nonneg _)
      rw [abs_of_nonneg h1, abs_of_nonneg h2]
      exact intervalIntegral.integral_mono_on hlt
        ((continuous_norm.comp hcont_g').intervalIntegrable t s₀)
        ((continuous_const.mul (hcont_sum terms hh_cont)).intervalIntegrable t s₀)
        fun s _ => hbd_g' s
  have hint3 :
      |∫ s in s₀..t, 2 * opNorm A *
        ∑ x ∈ terms, opNorm ((Ufn s)ᴴ * h x s * Ufn s * M - M * ((Ufn s)ᴴ * h x s * Ufn s))| =
      2 * opNorm A * ∑ x ∈ terms,
        |∫ s in s₀..t,
          opNorm ((Ufn s)ᴴ * h x s * Ufn s * M - M * ((Ufn s)ᴴ * h x s * Ufn s))| := by
    rw [intervalIntegral.integral_const_mul, abs_mul,
      abs_of_nonneg (mul_nonneg zero_le_two (opNorm_nonneg A)), hint_sum terms hh_cont]
    congr 1
    by_cases hle : s₀ ≤ t
    · rw [abs_of_nonneg (Finset.sum_nonneg fun x _ =>
          intervalIntegral.integral_nonneg hle fun s _ => opNorm_nonneg _)]
      apply Finset.sum_congr rfl; intro x _
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg hle fun s _ => opNorm_nonneg _)]
    · push Not at hle
      have hneg : ∀ x, ∫ s in s₀..t,
          opNorm ((Ufn s)ᴴ * h x s * Ufn s * M - M * ((Ufn s)ᴴ * h x s * Ufn s)) ≤ 0 := by
        intro x
        rw [intervalIntegral.integral_symm]
        linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (le_of_lt hle)
          (f := fun s => opNorm ((Ufn s)ᴴ * h x s * Ufn s * M - M * ((Ufn s)ᴴ * h x s * Ufn s)))
          (fun s _ => opNorm_nonneg _)]
      rw [abs_of_nonpos (Finset.sum_nonpos fun x _ => hneg x), ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro x _
      rw [abs_of_nonpos (hneg x)]
  exact le_trans hint1 (le_trans hint2 (le_of_eq hint3))

/-! ## 3. Time-dependent all-rate Even Lieb--Robinson (Lemma C.2(3)) -/

/-- A continuous time-dependent finite-range parity-even fermionic generator `K(t) = ∑_X h_X(t)`. -/
structure TimeDepEvenFermGen (Λ : Finset Site) (k₀ : ℕ) where
  h : Finset Site → ℝ → ClOp Λ k₀
  h_cont : ∀ X : Finset Site, Continuous (h X)
  h_supp : ∀ X : Finset Site, ∀ t : ℝ, IsFermSupportedOn X (h X t)
  h_herm : ∀ X : Finset Site, ∀ t : ℝ, (h X t).IsHermitian
  h_even : ∀ X : Finset Site, ∀ t : ℝ, IsParityEven (h X t)
  h_active : Finset Site → Prop
  h_inactive : ∀ X : Finset Site, ¬ h_active X → ∀ t : ℝ, h X t = 0
  h_sub : ∀ X : Finset Site, h_active X → X ⊆ Λ

/-- Total time-dependent generator `K(t) = ∑_{X ⊆ Λ} h_X(t)`. -/
def TimeDepEvenFermGen.K {Λ : Finset Site} {k₀ : ℕ}
    (G : TimeDepEvenFermGen Λ k₀) (t : ℝ) : ClOp Λ k₀ :=
  ∑ X ∈ Λ.powerset, G.h X t

/-- Reachability along active terms of a time-dependent generator `G`. -/
inductive TimeDepEvenFermGen.Reachable {Λ : Finset Site} {k₀ : ℕ}
    (G : TimeDepEvenFermGen Λ k₀) (S₀ : Finset Site) : ℕ → Site → Prop
  | base {x : Site} (hx : x ∈ S₀) : Reachable G S₀ 0 x
  | step {k : ℕ} {x y : Site} {X : Finset Site}
      (hreach : Reachable G S₀ k x)
      (hX : G.h_active X) (hx : x ∈ X) (hy : y ∈ X) :
      Reachable G S₀ (k + 1) y

lemma TimeDepEvenFermGen.K_cont {Λ : Finset Site} {k₀ : ℕ} (G : TimeDepEvenFermGen Λ k₀) :
    Continuous G.K := by
  unfold TimeDepEvenFermGen.K
  have h : ∀ X ∈ Λ.powerset, Continuous (G.h X) := fun X _ => G.h_cont X
  fun_prop

lemma TimeDepEvenFermGen.K_herm {Λ : Finset Site} {k₀ : ℕ} (G : TimeDepEvenFermGen Λ k₀) (t : ℝ) :
    (G.K t).IsHermitian := by
  simp only [TimeDepEvenFermGen.K, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun X _ => (G.h_herm X t).eq

lemma TimeDepEvenFermGen.K_even {Λ : Finset Site} {k₀ : ℕ} (G : TimeDepEvenFermGen Λ k₀) (t : ℝ) :
    IsParityEven (G.K t) :=
  isParityEven_sum _ _ fun X _ => G.h_even X t

/-- All-rate exponential bound `(x)^l / l! ≤ exp (e^λ * x - λ * l)` for `x ≥ 0`, `λ ≥ 0`. -/
lemma pow_div_factorial_le_exp_rate {x lam : ℝ} (hx : 0 ≤ x) (l : ℕ) :
    x ^ l / (l.factorial : ℝ) ≤ Real.exp (Real.exp lam * x - lam * (l : ℝ)) := by
  have h1 : (Real.exp lam * x) ^ l / (l.factorial : ℝ) ≤ Real.exp (Real.exp lam * x) :=
    Real.pow_div_factorial_le_exp (Real.exp lam * x) (mul_nonneg (le_of_lt (Real.exp_pos lam)) hx) l
  rw [mul_pow, ← Real.exp_natCast_mul] at h1
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm lam (l : ℝ)]
  have h2 : x ^ l / (l.factorial : ℝ) * Real.exp ((l : ℝ) * lam) =
      Real.exp ((l : ℝ) * lam) * x ^ l / (l.factorial : ℝ) := by ring
  rw [h2]
  exact h1

/-- **Lemma C.2, Part (3) (Time-Dependent, All-Rate Commutator Bound):**
For a continuous time-dependent parity-even generator `G` with supremum term bounds `w X`
(`∀ u ∈ uIcc s₀ t, opNorm (G.h X u) ≤ w X`) and overlap bound `χ`, parity-even seed `O` on `S₀`,
and any Majorana monomial `M = majoranaMonomial I` supported outside `S` at interaction distance
`≥ l_S` from `S₀`, the evolved operator `O(t) = U(t, s₀)ᴴ * O * U(t, s₀)` satisfies
`opNorm [O(t), M] ≤ 2 * opNorm O * (2 * χ * |t - s₀|)^l_S / l_S!`. -/
theorem lemma_C_2_timedep_even_lr_comm
    {Λ : Finset Site} {k₀ : ℕ} {χ s₀ t : ℝ} {S₀ S : Finset Site} {l_S : ℕ}
    (G : TimeDepEvenFermGen Λ k₀) (w : Finset Site → ℝ) (O : ClOp Λ k₀)
    (I : Finset (MajoranaIdx Λ k₀))
    (hχ : 0 ≤ χ) (hw0 : ∀ X, 0 ≤ w X)
    (hw : ∀ X ∈ Λ.powerset, ∀ u ∈ Set.uIcc s₀ t, opNorm (G.h X u) ≤ w X)
    (hOsupp : IsFermSupportedOn S₀ O) (hOeven : IsParityEven O)
    (hOvl0 : ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X S₀), w X ≤ χ)
    (hOvl : ∀ Y ∈ Λ.powerset, G.h_active Y →
      ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y), w X ≤ χ)
    (hI_out : ∀ a ∈ I, (a.1.1 : Site) ∈ Λ \ S)
    (hDist : ∀ k < l_S, ∀ x ∈ Λ \ S, ¬ G.Reachable S₀ k x) :
    let U : ClOp Λ k₀ := timeOrderedExp (fun u => Complex.I • G.K u) s₀ t
    let Ot : ClOp Λ k₀ := Uᴴ * O * U
    let M : ClOp Λ k₀ := majoranaMonomial I
    opNorm (Ot * M - M * Ot) ≤
      2 * opNorm O * ((2 * χ * |t - s₀|) ^ l_S / (l_S.factorial : ℝ)) := by
  let Ufn : ℝ → ClOp Λ k₀ := timeOrderedExp (fun u => Complex.I • G.K u) s₀
  let M : ClOp Λ k₀ := majoranaMonomial I
  have hU_unit : ∀ u, IsUnitaryMat (Ufn u) := fun u =>
    timeOrderedExp_isUnitary G.K_cont G.K_herm s₀ u
  have hGK_cont : Continuous G.K := G.K_cont
  have hU_cont : Continuous Ufn := continuous_timeOrderedExp (by fun_prop) s₀
  have hM_unit : IsUnitaryMat M := majoranaMonomial_isUnitary I
  have hM_norm : opNorm M ≤ 1 := by
    have h1 := opNorm_unitary_mul hM_unit (1 : ClOp Λ k₀)
    rw [Matrix.mul_one] at h1
    rw [h1]
    exact opNorm_one_le
  have hdiff_step : ∀ (Y : Finset Site) (A : ClOp Λ k₀) (r : ℝ),
      IsFermSupportedOn Y A → IsParityEven A →
      (∀ a ∈ I, (a.1.1 : Site) ∉ Y) →
      opNorm ((Ufn r)ᴴ * A * Ufn r * M - M * ((Ufn r)ᴴ * A * Ufn r)) ≤
        2 * opNorm A * ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y),
          |∫ u in s₀..r,
            opNorm ((Ufn u)ᴴ * G.h X u * Ufn u * M - M * ((Ufn u)ᴴ * G.h X u * Ufn u))| := by
    intro Y A r hAY hEA hYdisj
    let K_rest : ℝ → ClOp Λ k₀ := fun u => ∑ X ∈ Λ.powerset.filter (fun X => Disjoint X Y), G.h X u
    have hKrest_cont : Continuous K_rest := by
      have h : ∀ X ∈ Λ.powerset.filter (fun X => Disjoint X Y), Continuous (G.h X) := fun X _ => G.h_cont X
      fun_prop
    have hKrest_herm : ∀ u, (K_rest u).IsHermitian := fun u => by
      simp only [K_rest, Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun X _ => (G.h_herm X u).eq
    have hK_split : ∀ u, G.K u - K_rest u =
        ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y), G.h X u := fun u => by
      have h := Finset.sum_filter_add_sum_filter_not Λ.powerset (fun X => Disjoint X Y) (fun X => G.h X u)
      change (∑ X ∈ Λ.powerset, G.h X u) - K_rest u = _
      rw [← h]; abel
    have hKrest_comm : ∀ u, A * K_rest u = K_rest u * A := fun u => by
      simp only [K_rest, Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl; intro X hX
      have hdisj : Disjoint Y X := (Finset.mem_filter.mp hX).2.symm
      exact lemma_C_2_part1_disjoint_even_comm Y X A (G.h X u) hdisj hAY hEA
        (G.h_supp X u) (G.h_even X u)
    exact lr_comm_diff_step_timedep G.K K_rest A M
      (Λ.powerset.filter fun X => ¬ Disjoint X Y) G.h s₀ r
      G.K_cont hKrest_cont (fun X _ => G.h_cont X)
      G.K_herm hKrest_herm hK_split hKrest_comm (even_supp_comm_monomial hAY hEA hYdisj)
  -- Inductive bound over all r ∈ Set.uIcc s₀ t
  have hind : ∀ (n : ℕ) (Y : Finset Site) (A : ClOp Λ k₀) (r : ℝ),
      r ∈ Set.uIcc s₀ t →
      IsFermSupportedOn Y A → IsParityEven A →
      (∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y), w X ≤ χ) →
      (∀ k < n, ∀ x ∈ Λ \ S, ¬ G.Reachable Y k x) →
      opNorm ((Ufn r)ᴴ * A * Ufn r * M - M * ((Ufn r)ᴴ * A * Ufn r)) ≤
        2 * opNorm A * ((2 * χ * |r - s₀|) ^ n / (n.factorial : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro Y A r _ _ _ _ _
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      have hUr := hU_unit r
      have hUr' : IsUnitaryMat (Ufn r)ᴴ := isUnitaryMat_conjTranspose hUr
      have hAnorm : opNorm ((Ufn r)ᴴ * A * Ufn r) = opNorm A := by
        rw [opNorm_mul_unitary _ hUr, opNorm_unitary_mul hUr']
      calc opNorm ((Ufn r)ᴴ * A * Ufn r * M - M * ((Ufn r)ᴴ * A * Ufn r))
          ≤ opNorm ((Ufn r)ᴴ * A * Ufn r * M) + opNorm (M * ((Ufn r)ᴴ * A * Ufn r)) := norm_sub_le _ _
        _ ≤ opNorm ((Ufn r)ᴴ * A * Ufn r) * opNorm M + opNorm M * opNorm ((Ufn r)ᴴ * A * Ufn r) :=
            add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
        _ ≤ opNorm A * 1 + 1 * opNorm A := by
            rw [hAnorm]
            exact add_le_add
              (mul_le_mul_of_nonneg_left hM_norm (opNorm_nonneg A))
              (mul_le_mul_of_nonneg_right hM_norm (opNorm_nonneg A))
        _ = 2 * opNorm A := by ring
    | succ n ih =>
      intro Y A r hr hAY hEA hYovl hYdist
      have hYdisj : ∀ a ∈ I, (a.1.1 : Site) ∉ Y := by
        intro a ha hmemY
        exact hYdist 0 (Nat.zero_lt_succ n) a.1.1.1 (hI_out a ha)
          (TimeDepEvenFermGen.Reachable.base hmemY)
      have hstep := hdiff_step Y A r hAY hEA hYdisj
      have hsub_uIcc : Set.uIcc s₀ r ⊆ Set.uIcc s₀ t :=
        Set.uIcc_subset_uIcc Set.left_mem_uIcc hr
      have hterm_bd : ∀ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y),
          |∫ u in s₀..r,
            opNorm ((Ufn u)ᴴ * G.h X u * Ufn u * M - M * ((Ufn u)ᴴ * G.h X u * Ufn u))| ≤
          2 * w X * ((2 * χ) ^ n / (n.factorial : ℝ)) *
            (|r - s₀| ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
        intro X hX
        by_cases hXact : G.h_active X
        · have hXpow : X ∈ Λ.powerset := (Finset.mem_filter.mp hX).1
          have hXnd : ¬ Disjoint X Y := (Finset.mem_filter.mp hX).2
          obtain ⟨z, hzX, hzY⟩ := Finset.not_disjoint_iff.mp hXnd
          have hXdist : ∀ k < n, ∀ x ∈ Λ \ S, ¬ G.Reachable X k x := by
            intro k hk x hx hreach
            have hshift : ∀ m y, G.Reachable X m y → G.Reachable Y (m + 1) y := by
              intro m y hr'
              induction hr' with
              | base hy =>
                exact TimeDepEvenFermGen.Reachable.step
                  (TimeDepEvenFermGen.Reachable.base hzY) hXact hzX hy
              | step _ hZ ha hb ih_r =>
                exact TimeDepEvenFermGen.Reachable.step ih_r hZ ha hb
            exact hYdist (k + 1) (Nat.succ_lt_succ hk) x hx (hshift k x hreach)
          have hXovl : ∑ Z ∈ Λ.powerset.filter (fun Z => ¬ Disjoint Z X), w Z ≤ χ :=
            hOvl X hXpow hXact
          have hpt : ∀ u ∈ Set.uIcc s₀ r,
              opNorm ((Ufn u)ᴴ * G.h X u * Ufn u * M - M * ((Ufn u)ᴴ * G.h X u * Ufn u)) ≤
              2 * w X * ((2 * χ) ^ n / (n.factorial : ℝ)) * |u - s₀| ^ n := by
            intro u hu
            have hut : u ∈ Set.uIcc s₀ t := hsub_uIcc hu
            have h1 := ih X (G.h X u) u hut (G.h_supp X u) (G.h_even X u) hXovl hXdist
            have h2 : opNorm (G.h X u) ≤ w X := hw X hXpow u hut
            calc opNorm ((Ufn u)ᴴ * G.h X u * Ufn u * M - M * ((Ufn u)ᴴ * G.h X u * Ufn u))
                ≤ 2 * opNorm (G.h X u) * ((2 * χ * |u - s₀|) ^ n / (n.factorial : ℝ)) := h1
              _ ≤ 2 * w X * ((2 * χ * |u - s₀|) ^ n / (n.factorial : ℝ)) := by
                  gcongr
              _ = 2 * w X * ((2 * χ) ^ n / (n.factorial : ℝ)) * |u - s₀| ^ n := by
                  rw [mul_pow]; ring
          have hcont_l : Continuous (fun u : ℝ =>
              opNorm ((Ufn u)ᴴ * G.h X u * Ufn u * M - M * ((Ufn u)ᴴ * G.h X u * Ufn u))) := by
            have hUadj : Continuous (fun u => (Ufn u)ᴴ) := continuous_star.comp hU_cont
            have hXh := G.h_cont X
            unfold opNorm; fun_prop
          have hcont_r : Continuous (fun u : ℝ =>
              2 * w X * ((2 * χ) ^ n / (n.factorial : ℝ)) * |u - s₀| ^ n) := by
            fun_prop
          have hmono : |∫ u in s₀..r,
              opNorm ((Ufn u)ᴴ * G.h X u * Ufn u * M - M * ((Ufn u)ᴴ * G.h X u * Ufn u))| ≤
              |∫ u in s₀..r, 2 * w X * ((2 * χ) ^ n / (n.factorial : ℝ)) * |u - s₀| ^ n| := by
            by_cases hle : s₀ ≤ r
            · have h1 : 0 ≤ ∫ u in s₀..r,
                  opNorm ((Ufn u)ᴴ * G.h X u * Ufn u * M - M * ((Ufn u)ᴴ * G.h X u * Ufn u)) :=
                intervalIntegral.integral_nonneg hle fun u _ => opNorm_nonneg _
              have h2 : 0 ≤ ∫ u in s₀..r,
                  2 * w X * ((2 * χ) ^ n / (n.factorial : ℝ)) * |u - s₀| ^ n :=
                intervalIntegral.integral_nonneg hle fun u _ => by
                  have := hw0 X; positivity
              rw [abs_of_nonneg h1, abs_of_nonneg h2]
              exact intervalIntegral.integral_mono_on hle
                (hcont_l.intervalIntegrable s₀ r) (hcont_r.intervalIntegrable s₀ r)
                fun u hu => hpt u (Set.uIcc_of_le hle ▸ hu)
            · push Not at hle
              have hlt : r ≤ s₀ := le_of_lt hle
              rw [intervalIntegral.integral_symm r s₀, intervalIntegral.integral_symm r s₀,
                abs_neg, abs_neg]
              have h1 : 0 ≤ ∫ u in r..s₀,
                  opNorm ((Ufn u)ᴴ * G.h X u * Ufn u * M - M * ((Ufn u)ᴴ * G.h X u * Ufn u)) :=
                intervalIntegral.integral_nonneg hlt fun u _ => opNorm_nonneg _
              have h2 : 0 ≤ ∫ u in r..s₀,
                  2 * w X * ((2 * χ) ^ n / (n.factorial : ℝ)) * |u - s₀| ^ n :=
                intervalIntegral.integral_nonneg hlt fun u _ => by
                  have := hw0 X; positivity
              rw [abs_of_nonneg h1, abs_of_nonneg h2]
              exact intervalIntegral.integral_mono_on hlt
                (hcont_l.intervalIntegrable r s₀) (hcont_r.intervalIntegrable r s₀)
                fun u hu => hpt u (Set.uIcc_of_ge hlt ▸ hu)
          refine le_trans hmono ?_
          have hwX := hw0 X
          rw [intervalIntegral.integral_const_mul, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ 2 * w X * ((2 * χ) ^ n / (n.factorial : ℝ))),
            integral_abs_sub_pow]
        · have h0 : ∀ u, G.h X u = 0 := G.h_inactive X hXact
          simp only [h0, Matrix.mul_zero, Matrix.zero_mul, sub_self, opNorm, norm_zero,
            intervalIntegral.integral_zero, abs_zero]
          have hwX := hw0 X
          positivity
      refine le_trans hstep ?_
      have hA0 : 0 ≤ opNorm A := opNorm_nonneg A
      calc 2 * opNorm A * ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y),
            |∫ u in s₀..r,
              opNorm ((Ufn u)ᴴ * G.h X u * Ufn u * M - M * ((Ufn u)ᴴ * G.h X u * Ufn u))|
          ≤ 2 * opNorm A * ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y),
              (2 * w X * ((2 * χ) ^ n / (n.factorial : ℝ)) *
                (|r - s₀| ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_bd) (by positivity)
        _ = 2 * opNorm A * (2 * (∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y), w X) *
              ((2 * χ) ^ n / (n.factorial : ℝ)) * (|r - s₀| ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) := by
            congr 1
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        _ ≤ 2 * opNorm A * (2 * χ * ((2 * χ) ^ n / (n.factorial : ℝ)) *
              (|r - s₀| ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) := by
            gcongr
        _ = 2 * opNorm A * ((2 * χ * |r - s₀|) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
            rw [Nat.factorial_succ, Nat.cast_mul, mul_pow (2 * χ) |r - s₀| (n + 1),
              pow_succ' (2 * χ) n]
            ring
  exact hind l_S S₀ O t Set.right_mem_uIcc hOsupp hOeven hOvl0 hDist

/-- **Lemma C.2, Part (3) (Time-Dependent, All-Rate CAR Conditional Expectation Bound):**
`opNorm (O(t) - carCondExp S (O(t))) ≤ 2 * opNorm O * exp (2 * e^λ * χ * |t - s₀| - λ * l_S)`
for **every** exponential rate `lam : ℝ`. -/
theorem lemma_C_2_timedep_even_lr_ce
    {Λ : Finset Site} {k₀ : ℕ} {χ s₀ t : ℝ} {S₀ S : Finset Site} {l_S : ℕ}
    (G : TimeDepEvenFermGen Λ k₀) (w : Finset Site → ℝ) (O : ClOp Λ k₀)
    (hχ : 0 ≤ χ) (hw0 : ∀ X, 0 ≤ w X)
    (hw : ∀ X ∈ Λ.powerset, ∀ u ∈ Set.uIcc s₀ t, opNorm (G.h X u) ≤ w X)
    (hOsupp : IsFermSupportedOn S₀ O) (hOeven : IsParityEven O)
    (hOvl0 : ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X S₀), w X ≤ χ)
    (hOvl : ∀ Y ∈ Λ.powerset, G.h_active Y →
      ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y), w X ≤ χ)
    (hDist : ∀ k < l_S, ∀ x ∈ Λ \ S, ¬ G.Reachable S₀ k x)
    (lam : ℝ) :
    let U : ClOp Λ k₀ := timeOrderedExp (fun u => Complex.I • G.K u) s₀ t
    let Ot : ClOp Λ k₀ := Uᴴ * O * U
    opNorm (Ot - carCondExp S Ot) ≤
      2 * opNorm O * Real.exp (2 * Real.exp lam * χ * |t - s₀| - lam * (l_S : ℝ)) := by
  intro U Ot
  have hGK_cont : Continuous G.K := G.K_cont
  have hU_even : IsParityEven U :=
    timeOrderedExp_isParityEven (by fun_prop)
      (fun u => isParityEven_smul _ (G.K_even u)) s₀ t
  have hOt_even : IsParityEven Ot :=
    isParityEven_mul (isParityEven_mul (isParityEven_conjTranspose hU_even) hOeven) hU_even
  obtain ⟨_, _, _, _, _, _, I, hI, hce_bd⟩ := lemma_C_2_part2_carCondExp S S S Ot hOt_even
  have hI_out : ∀ a ∈ I, (a.1.1 : Site) ∈ Λ \ S := by
    intro a ha
    have := Finset.mem_powerset.mp hI ha
    simp only [modesOf, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hcomm := lemma_C_2_timedep_even_lr_comm G w O I hχ hw0 hw hOsupp hOeven hOvl0 hOvl hI_out hDist
  have hexp := pow_div_factorial_le_exp_rate (x := 2 * χ * |t - s₀|) (lam := lam) (by positivity) l_S
  have heq : Real.exp lam * (2 * χ * |t - s₀|) - lam * (l_S : ℝ) =
      2 * Real.exp lam * χ * |t - s₀| - lam * (l_S : ℝ) := by ring
  rw [heq] at hexp
  exact le_trans hce_bd (le_trans hcomm
    (mul_le_mul_of_nonneg_left hexp (mul_nonneg zero_le_two (opNorm_nonneg O))))

/-- **Time-Independent All-Rate Even Lieb--Robinson Bound** (`∀ lam : ℝ`):
specialization of `lemma_C_2_timedep_even_lr_ce` to a constant `LocalEvenFermHam`. -/
theorem lemma_C_2_allrate_even_lr_ce
    {Λ : Finset Site} {k₀ r : ℕ} {J χ u : ℝ} {S₀ S : Finset Site} {l_S : ℕ}
    (K : LocalEvenFermHam Λ k₀ r J) (O : ClOp Λ k₀)
    (hχ : 0 ≤ χ) (hOsupp : IsFermSupportedOn S₀ O) (hOeven : IsParityEven O)
    (hOvl0 : ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X S₀), opNorm (K.h X) ≤ χ)
    (hOvl : ∀ Y ∈ Λ.powerset, K.h Y ≠ 0 →
      ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y), opNorm (K.h X) ≤ χ)
    (hDist : ∀ k < l_S, ∀ x ∈ Λ \ S, ¬ K.InteractReachable S₀ k x)
    (lam : ℝ) :
    let U : ClOp Λ k₀ := matExp ((Complex.I * (u : ℂ)) • K.H)
    let Ou : ClOp Λ k₀ := Uᴴ * O * U
    opNorm (Ou - carCondExp S Ou) ≤
      2 * opNorm O * Real.exp (2 * Real.exp lam * χ * |u| - lam * (l_S : ℝ)) := by
  let G : TimeDepEvenFermGen Λ k₀ :=
    { h := fun X _ => K.h X
      h_cont := fun _ => continuous_const
      h_supp := fun X _ => K.h_supp X
      h_herm := fun X _ => K.h_herm X
      h_even := fun X _ => K.h_even X
      h_active := fun X => K.h X ≠ 0
      h_inactive := fun X hX _ => by push Not at hX; exact hX
      h_sub := fun X hX => K.h_sub X hX }
  have hReach : ∀ k x, G.Reachable S₀ k x → K.InteractReachable S₀ k x := by
    intro k x hr
    induction hr with
    | base hx => exact LocalEvenFermHam.InteractReachable.base hx
    | step _ hX hx hy ih => exact LocalEvenFermHam.InteractReachable.step ih hX hx hy
  have hDist' : ∀ k < l_S, ∀ x ∈ Λ \ S, ¬ G.Reachable S₀ k x :=
    fun k hk x hx hr => hDist k hk x hx (hReach k x hr)
  have h := lemma_C_2_timedep_even_lr_ce G (fun X => opNorm (K.h X)) O (s₀ := 0) (t := u)
    hχ (fun X => opNorm_nonneg _) (fun _ _ _ _ => le_rfl) hOsupp hOeven hOvl0 hOvl hDist' lam
  have hUeq : timeOrderedExp (fun _ => Complex.I • G.K 0) 0 u =
      matExp ((Complex.I * (u : ℂ)) • K.H) := by
    rw [timeOrderedExp_const]
    congr 1
    simp only [sub_zero, smul_smul, G, TimeDepEvenFermGen.K, LocalEvenFermHam.H, mul_comm]
  have hKeq : (fun x : ℝ => Complex.I • G.K x) = fun _ => Complex.I • G.K 0 := rfl
  simpa only [hKeq, hUeq, sub_zero] using h

end PerturbedThermalTriviality
