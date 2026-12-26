-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_GradedKraus
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Parity-preserving unitary extension

For two column families with equal Gram matrices and matching grading
signs, a unitary correction fixes the columns already matched. Its difference
from identity has rank at most one. The parity of the change vector makes
the correction even. Zero and dependent columns are allowed.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality
namespace TileKraus

section Extension

variable {ι η : Type*} [Fintype η] [DecidableEq η]

private lemma correction_unitary {d : η → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hd : star d ⬝ᵥ d = z + star z) :
    IsUnitaryMat (1 - z⁻¹ • ketBra d d) := by
  let B := ketBra d d
  have hB : Bᴴ = B := by
    ext x y; simp [B, ketBra, Matrix.conjTranspose_apply, mul_comm]
  have hsq : B * B = (z + star z) • B := by
    ext x y
    rw [← hd]
    simp only [B, ketBra, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
      Pi.star_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hc : star (z⁻¹) * z⁻¹ * (z + star z) = star (z⁻¹) + z⁻¹ := by
    rw [star_inv₀]
    field_simp [hz, star_ne_zero.mpr hz]
  change (1 - z⁻¹ • B)ᴴ * (1 - z⁻¹ • B) = 1
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hB,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, hsq, smul_smul, smul_smul, hc, add_smul]
  abel

omit [DecidableEq η] in
private lemma ketBra_commutes {P : Matrix η η ℂ} (hP : P.IsHermitian)
    {d : η → ℂ} {s : ℂ} (hs : star s = s) (hd : P *ᵥ d = s • d) :
    P * ketBra d d = ketBra d d * P := by
  have hleft : P * ketBra d d = s • ketBra d d := by
    ext x y
    have hx := congrFun hd x
    change (∑ z, P x z * (d z * star (d y))) = s * (d x * star (d y))
    simp only [← mul_assoc, ← Finset.sum_mul]
    exact congrArg (fun q => q * star (d y)) hx
  have hstar : (ketBra d d)ᴴ = ketBra d d := by
    ext i j; simp [ketBra, Matrix.conjTranspose_apply, mul_comm]
  have hright := congrArg Matrix.conjTranspose hleft
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hstar, hP.eq, hs] at hright
  exact hleft.trans hright.symm

private lemma match_one_column {P : Matrix η η ℂ} (hP : P.IsHermitian)
    {x y : η → ℂ} {s : ℂ} (hs : star s = s) (hx : P *ᵥ x = s • x) (hy : P *ᵥ y = s • y)
    (hxy : star x ⬝ᵥ x = star y ⬝ᵥ y) :
    ∃ U : Matrix η η ℂ, IsUnitaryMat U ∧ P * U = U * P ∧ U *ᵥ x = y ∧
      ∀ w : η → ℂ, star x ⬝ᵥ w = star y ⬝ᵥ w → U *ᵥ w = w := by
  by_cases he : x = y
  · exact ⟨1, isUnitaryMat_one, by simp, by simp [he], fun w _ => Matrix.one_mulVec _⟩
  let d := x - y
  let z := star d ⬝ᵥ x
  have hstar : star (star d ⬝ᵥ x) = star x ⬝ᵥ d := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
  have hd : star d ⬝ᵥ d = z + star z := by
    unfold z
    rw [hstar]
    simp only [d, star_sub, sub_dotProduct, dotProduct_sub, hxy]
    ring
  have hz : z ≠ 0 := by
    intro h
    rw [h, star_zero, add_zero] at hd
    exact he (sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hd))
  have hde : P *ᵥ d = s • d := by rw [show d = x - y from rfl, Matrix.mulVec_sub, hx, hy, smul_sub]
  refine ⟨1 - z⁻¹ • ketBra d d, correction_unitary hz hd, ?_, ?_, ?_⟩
  · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, ketBra_commutes hP hs hde]
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ketBra_mulVec,
      smul_smul, inv_mul_cancel₀ hz, one_smul]
    exact sub_sub_cancel _ _
  · intro w hw
    have hzero : star d ⬝ᵥ w = 0 := by rw [show d = x - y from rfl, star_sub, sub_dotProduct, hw, sub_self]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ketBra_mulVec, hzero,
      zero_smul, smul_zero, sub_zero]

theorem graded_gram_extension [Fintype ι] [DecidableEq ι] {P : Matrix η η ℂ}
    (hP : P.IsHermitian) (s : ι → ℂ) (hs : ∀ i, star (s i) = s i)
    {A B : Matrix η ι ℂ} (ha : P * A = A * Matrix.diagonal s)
    (hb : P * B = B * Matrix.diagonal s) (hg : Aᴴ * A = Bᴴ * B) :
    ∃ U : Matrix η η ℂ, IsUnitaryMat U ∧ P * U = U * P ∧ U * A = B := by
  let x := fun i j => A j i
  let y := fun i j => B j i
  have hx (i : ι) : P *ᵥ x i = s i • x i := by
    funext j
    have h := congrFun (congrFun ha j) i
    rw [Matrix.mul_diagonal, mul_comm] at h
    exact h
  have hy (i : ι) : P *ᵥ y i = s i • y i := by
    funext j
    have h := congrFun (congrFun hb j) i
    rw [Matrix.mul_diagonal, mul_comm] at h
    exact h
  have hxy (i j : ι) : star (x i) ⬝ᵥ x j = star (y i) ⬝ᵥ y j :=
    congrFun (congrFun hg i) j
  have aux (t : Finset ι) : ∃ U : Matrix η η ℂ, IsUnitaryMat U ∧ P * U = U * P ∧
      ∀ i ∈ t, U *ᵥ x i = y i := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1, isUnitaryMat_one, by simp, by simp⟩
    | insert i t _ ih =>
      obtain ⟨U, hu, hup, hut⟩ := ih
      have hinner (j : ι) : star (U *ᵥ x i) ⬝ᵥ U *ᵥ x j = star (y i) ⬝ᵥ y j := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hu,
          Matrix.vecMul_one, hxy]
      have hp : P *ᵥ (U *ᵥ x i) = s i • (U *ᵥ x i) := by
        rw [Matrix.mulVec_mulVec, hup, ← Matrix.mulVec_mulVec, hx i, Matrix.mulVec_smul]
      obtain ⟨V, hv, hvp, hvi, hvt⟩ :=
        match_one_column hP (hs i) hp (hy i) (hinner i)
      refine ⟨V * U, isUnitaryMat_mul hv hu, ?_, ?_⟩
      · rw [← Matrix.mul_assoc, hvp, Matrix.mul_assoc, hup, Matrix.mul_assoc]
      · intro j hj
        rw [← Matrix.mulVec_mulVec]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hvi
        · have h := hinner j
          rw [hut j hj] at h
          rw [hut j hj, hvt _ h]
  obtain ⟨U, hu, hp, hmap⟩ := aux Finset.univ
  exact ⟨U, hu, hp, Matrix.ext fun i j => congrFun (hmap j (Finset.mem_univ _)) i⟩

end Extension

end TileKraus
namespace TileKraus

section Whitening

open Filter

variable {A : Finset Site} {a : ℕ} {G P : ClOp A a} {ε : ℝ}

private lemma positive_filter (hg : G.PosSemidef) (hp : P.PosDef)
    (heg : IsParityEven G) (hep : IsParityEven P) (hε : 0 ≤ ε) (hε' : ε < 1)
    (hl : loewnerLe (((1 - ε : ℝ) : ℂ) • P) G)
    (hu : loewnerLe G (((1 + ε : ℝ) : ℂ) • P)) :
    ∃ T : ClOp A a, T.PosSemidef ∧ IsParityEven T ∧ ‖T - 1‖ ≤ ε ∧
      (T * CFC.sqrt P)ᴴ * (T * CFC.sqrt P) = G := by
  let S := CFC.sqrt P
  let Z := S⁻¹ * G * S⁻¹
  have hs : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq
  have hinv : S⁻¹ᴴ = S⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hs]
  have hz : Z.PosSemidef := by
    have h := hg.conjTranspose_mul_mul_same S⁻¹
    rwa [hinv] at h
  have hunit : IsUnit S.det := by
    have hsq : S * S = P := CFC.sqrt_mul_sqrt_self P (Matrix.nonneg_iff_posSemidef.mpr hp.posSemidef)
    have hd : IsUnit (S * S).det := hsq.symm ▸ (Matrix.isUnit_iff_isUnit_det P).mp hp.isUnit
    rw [Matrix.det_mul] at hd
    exact isUnit_of_mul_isUnit_left hd
  have ht := lemma_C_4_part2_whitened_filter G P ε heg hep hg hp hε hε' hl hu
  have hpT : (CFC.sqrt Z).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Z)
  refine ⟨CFC.sqrt Z, hpT, ht.1, ht.2, ?_⟩
  change (CFC.sqrt Z * S)ᴴ * (CFC.sqrt Z * S) = _
  rw [Matrix.conjTranspose_mul, hs, hpT.isHermitian.eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (CFC.sqrt Z), CFC.sqrt_mul_sqrt_self Z (Matrix.nonneg_iff_posSemidef.mpr hz)]
  unfold Z
  simp only [Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul S hunit, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv S hunit, Matrix.one_mul]

private noncomputable def regularize (G : ClOp A a) (n : ℕ) :=
  ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • (1 : ClOp A a) + G

private lemma regularize_positive (hg : G.PosSemidef) (n : ℕ) : (regularize G n).PosDef := by
  have ht : (0 : ℂ) < ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) :=
    Complex.pos_iff.mpr ⟨by rw [Complex.ofReal_re]; positivity, by simp⟩
  exact (Matrix.PosDef.one.smul ht).add_posSemidef hg

private lemma regularize_even (he : IsParityEven G) (n : ℕ) : IsParityEven (regularize G n) :=
  isParityEven_add (isParityEven_smul _ isParityEven_one) he

private lemma regularize_tendsto (G : ClOp A a) :
    Tendsto (regularize G) atTop (nhds G) := by
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hc := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp ht
  change Tendsto (fun n : ℕ =>
    ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • (1 : ClOp A a) + G) atTop (nhds G)
  simpa only [Function.comp_def, Complex.ofReal_zero, zero_smul, zero_add] using
    (hc.smul (tendsto_const_nhds (x := (1 : ClOp A a)))).add (tendsto_const_nhds (x := G))

/-- Positive semidefinite product references, including zero eigenvalues.
The full-space filter is obtained by a compact limit of strictly positive
regularizations. Its Gram identity is exact, with no loss in the bound. -/
theorem singular_filter (hg : G.PosSemidef) (hp : P.PosSemidef)
    (heg : IsParityEven G) (hep : IsParityEven P) (hε : 0 ≤ ε) (hε' : ε < 1)
    (hl : loewnerLe (((1 - ε : ℝ) : ℂ) • P) G)
    (hu : loewnerLe G (((1 + ε : ℝ) : ℂ) • P)) :
    ∃ T : ClOp A a, T.PosSemidef ∧ IsParityEven T ∧ ‖T - 1‖ ≤ ε ∧
      (T * CFC.sqrt P)ᴴ * (T * CFC.sqrt P) = G := by
  have hex (n : ℕ) : ∃ T : ClOp A a, T.PosSemidef ∧ IsParityEven T ∧ ‖T - 1‖ ≤ ε ∧
      (T * CFC.sqrt (regularize P n))ᴴ * (T * CFC.sqrt (regularize P n)) = regularize G n := by
    apply positive_filter (regularize_positive hg n).posSemidef (regularize_positive hp n)
      (regularize_even heg n) (regularize_even hep n) hε hε'
    · unfold regularize
      rw [smul_add]
      apply loewnerLe_add _ hl
      rw [smul_smul, ← Complex.ofReal_mul]
      exact loewnerLe_smul_mono Matrix.PosSemidef.one
        (mul_le_of_le_one_left (by positivity) (by linarith))
    · unfold regularize
      rw [smul_add]
      apply loewnerLe_add _ hu
      rw [smul_smul, ← Complex.ofReal_mul]
      exact loewnerLe_smul_mono Matrix.PosSemidef.one
        (le_mul_of_one_le_left (by positivity) (by linarith))
  choose T ht hte hnorm hgram using hex
  have hball (n : ℕ) : T n ∈ Metric.closedBall (1 : ClOp A a) ε := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hnorm n
  obtain ⟨U, huB, φ, hφ, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hball
  rw [Metric.mem_closedBall, dist_eq_norm] at huB
  have hpos : (0 : ClOp A a) ≤ U := ge_of_tendsto' hlim fun n =>
    Matrix.nonneg_iff_posSemidef.mpr (ht (φ n))
  have he : IsParityEven U := by
    have hp' := tendsto_const_nhds (x := (parityOp : ClOp A a)) (f := atTop (α := ℕ))
    exact tendsto_nhds_unique ((hp'.mul hlim).congr (fun n => hte (φ n))) (hlim.mul hp')
  refine ⟨U, Matrix.nonneg_iff_posSemidef.mp hpos, he, huB, ?_⟩
  have hs : Tendsto (fun n => CFC.sqrt (regularize P n)) atTop (nhds (CFC.sqrt P)) :=
    (CFC.continuousOn_sqrt P (Matrix.nonneg_iff_posSemidef.mpr hp)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨regularize_tendsto P, Eventually.of_forall fun n =>
        Matrix.nonneg_iff_posSemidef.mpr (regularize_positive hp n).posSemidef⟩)
  have hprod := hlim.mul (hs.comp hφ.tendsto_atTop)
  have hstar := (continuous_star.tendsto _).comp hprod
  exact tendsto_nhds_unique ((hstar.mul hprod).congr (fun n => hgram (φ n)))
    ((regularize_tendsto G).comp hφ.tendsto_atTop)

end Whitening

end TileKraus

namespace TileKraus

section Polar

variable {A D T : Finset Site} {a d t : ℕ} {η : Type*} [Fintype η] [DecidableEq η]

/-- An input embedded with blank ancillas is sent to the full Kraus stack by
the whitened filter followed by a parity-preserving unitary. No invertibility
assumption is made on the reference effect. -/
theorem graded_polar {Q : Matrix η η ℂ} (hQ : Q.IsHermitian)
    {L J : Matrix η (FockBasis A a) ℂ} (hl : Q * L = L * parityOp)
    (hj : Q * J = J * parityOp) (hiso : Jᴴ * J = 1)
    {P : ClOp A a} (hp : P.PosSemidef) (hep : IsParityEven P)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1)
    (hlo : loewnerLe (((1 - ε : ℝ) : ℂ) • P) (Lᴴ * L))
    (hhi : loewnerLe (Lᴴ * L) (((1 + ε : ℝ) : ℂ) • P)) :
    ∃ (R : ClOp A a) (U : Matrix η η ℂ), R.PosSemidef ∧ IsParityEven R ∧ ‖R - 1‖ ≤ ε ∧
      IsUnitaryMat U ∧ Q * U = U * Q ∧ L = U * J * R * CFC.sqrt P := by
  have he : IsParityEven (Lᴴ * L) := by
    have h := congrArg Matrix.conjTranspose hl
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ.eq, parityOp_isHermitian_local.eq] at h
    unfold IsParityEven
    rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc, hl, Matrix.mul_assoc]
  obtain ⟨R, hr, her, hn, hg⟩ :=
    singular_filter (Matrix.posSemidef_conjTranspose_mul_self L) hp he hep hε hε' hlo hhi
  let Z := R * CFC.sqrt P
  have hez : IsParityEven Z := isParityEven_mul her (parityOp_mul_cfc_sqrt hp hep)
  have hjz : Q * (J * Z) = (J * Z) * Matrix.diagonal basisSign := by
    rw [← Matrix.mul_assoc, hj, Matrix.mul_assoc, hez, ← parity_diagonal, ← Matrix.mul_assoc J Z]
  have hgl : (J * Z)ᴴ * (J * Z) = Lᴴ * L := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hiso, Matrix.one_mul]
    exact hg
  obtain ⟨U, hu, hpu, hmap⟩ := graded_gram_extension hQ basisSign basisSign_star hjz
    (hl.trans (by rw [parity_diagonal])) hgl
  refine ⟨R, U, hr, her, hn, hu, hpu, ?_⟩
  rw [Matrix.mul_assoc U J, Matrix.mul_assoc U, Matrix.mul_assoc J]
  exact hmap.symm

/-- Extend a Fock occupation vector by vacuum on all modes outside the embedding. -/
noncomputable def blank (e : FermPairIdx A a ↪ FermPairIdx T t) (v : FockBasis A a) :
    FockBasis T t :=
  Function.extend e v (fun _ => false)

lemma blank_injective (e : FermPairIdx A a ↪ FermPairIdx T t) : Function.Injective (blank e) := by
  intro v w h
  funext p
  have hp := congrFun h (e p)
  simpa only [blank, e.injective.extend_apply] using hp

lemma blank_sign (e : FermPairIdx A a ↪ FermPairIdx T t) (v : FockBasis A a) :
    basisSign (blank e v) = basisSign v := by
  classical
  let f := fun p => if blank e v p then (-1 : ℂ) else 1
  have ht : ∏ p ∈ Finset.univ.image e, f p = ∏ p, f p := by
    refine Finset.prod_subset (Finset.subset_univ _) ?_
    intro p _ h
    have hn : ¬ ∃ q, e q = p := fun ⟨q, hq⟩ => h (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hq⟩)
    simp [f, blank, Function.extend_apply' _ _ _ hn]
  simp only [basisSign, parityOp, ↓reduceIte]
  change ∏ p, f p = _
  rw [← ht, Finset.prod_image e.injective.injOn]
  simp only [f, blank, e.injective.extend_apply]

noncomputable def blankIndex (D : Finset Site) (d : ℕ) (e : FermPairIdx A a ↪ FermPairIdx T t)
    (v : FockBasis A a) : FockBasis D d × FockBasis T t :=
  (fun _ => false, blank e v)

noncomputable def blankInclusion (D : Finset Site) (d : ℕ) (e : FermPairIdx A a ↪ FermPairIdx T t) :
    Matrix (FockBasis D d × FockBasis T t) (FockBasis A a) ℂ :=
  fun p v => if p = blankIndex D d e v then 1 else 0

lemma blankInclusion_isometry (e : FermPairIdx A a ↪ FermPairIdx T t) :
    (blankInclusion D d e)ᴴ * blankInclusion D d e = 1 := by
  have hi : Function.Injective (blankIndex D d e) := fun x y h =>
    blank_injective e (congrArg Prod.snd h)
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (blankIndex D d e x)]
  · simp [Matrix.conjTranspose_apply, blankInclusion, hi.eq_iff]
  · intro p _ h; simp [Matrix.conjTranspose_apply, blankInclusion, h]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma blankInclusion_graded (e : FermPairIdx A a ↪ FermPairIdx T t) :
    stackParity D T d t * blankInclusion D d e = blankInclusion D d e * parityOp := by
  ext p x
  rw [stackParity, Matrix.diagonal_mul, parity_diagonal, Matrix.mul_diagonal]
  by_cases h : p = blankIndex D d e x
  · have h0 : basisSign (fun _ : FermPairIdx D d => false) = 1 := by simp [basisSign, parityOp]
    subst p
    simp only [blankIndex, h0, blank_sign, one_mul, blankInclusion, ↓reduceIte]
    simp
  · simp [blankInclusion, h]

/-- The extension acts on both parity sectors of the entire environment and
output. Its input is the original Fock space with the other modes vacant. -/
theorem stack_polar (e : FermPairIdx A a ↪ FermPairIdx T t)
    {V : FockBasis D d → Matrix (FockBasis T t) (FockBasis A a) ℂ}
    (hv : GradedColumns V) {F : ClOp T t} (hf : IsParityEven F)
    {ρ : ClOp D d} (hρ : ρ.PosSemidef) (he : IsParityEven ρ)
    {P : ClOp A a} (hp : P.PosSemidef) (hep : IsParityEven P)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1)
    (hlo : loewnerLe (((1 - ε : ℝ) : ℂ) • P) (effect V F ρ))
    (hhi : loewnerLe (effect V F ρ) (((1 + ε : ℝ) : ℂ) • P)) :
    ∃ (R : ClOp A a) (U : Matrix (FockBasis D d × FockBasis T t)
       (FockBasis D d × FockBasis T t) ℂ),
      R.PosSemidef ∧ IsParityEven R ∧ ‖R - 1‖ ≤ ε ∧ IsUnitaryMat U ∧
      stackParity D T d t * U = U * stackParity D T d t ∧
      stack V F ρ = U * blankInclusion D d e * R * CFC.sqrt P := by
  rw [← stack_gram V F hρ] at hlo hhi
  exact graded_polar (stackParity_hermitian D T d t) (stack_intertwines hv hf hρ he)
    (blankInclusion_graded e) (blankInclusion_isometry e) hp hep hε hε' hlo hhi

end Polar

end TileKraus

namespace TileKraus

section Assembly

variable {A D T : Finset Site} {a d t p : ℕ}

/-- Apply the extension to the good outcomes of an actual contact decomposition.
The reference on the input is obtained by contracting the product contact
marginal. Factoring that contracted reference over disjoint legs is separate. -/
theorem contact_polar (e : FermPairIdx A a ↪ FermPairIdx T t)
    {Ki : Fin p → Finset Site} (hKi : ∀ i, Ki i ⊆ D)
    {q δ : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ δ)
    {W : ClOp D d} (hcontact : SatisfiesFermContactLoewner hKi q δ W)
    {V : FockBasis D d → Matrix (FockBasis T t) (FockBasis A a) ℂ}
    (hv : GradedColumns V) {F₀ E : ClOp T t} (hf : IsParityEven F₀)
    (he : IsParityEven E) (herr : opNorm E ≤ (1 : ℝ) / 9) (hsmall : δ + 6 * opNorm E < 1)
    (hloc : TestsOn (Finset.univ.biUnion Ki) V F₀) :
    let K := Finset.univ.biUnion Ki
    have hIK : ∀ i, Ki i ⊆ K := fun i _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
    have hKD : K ⊆ D := Finset.biUnion_subset.mpr fun i _ => hKi i
    let F := (1 + E) * F₀
    let ε := δ + 6 * opNorm E
    ∃ (m : ℕ) (ω : Fin m → ClOp D d) (good : Finset (Fin m)),
      W = ∑ u, ω u ∧
      (∀ u, (ω u).PosSemidef ∧ IsParityEven (ω u)) ∧
      loewnerLe (∑ u ∈ goodᶜ, effect V F (ω u))
        (((2 * q : ℝ) : ℂ) • (∑ u, effect V F (ω u))) ∧
      (∀ u ∈ good, ∃ (σ : (i : Fin p) → ClOp (Ki i) d) (R : ClOp A a)
          (U : Matrix (FockBasis D d × FockBasis T t) (FockBasis D d × FockBasis T t) ℂ),
        (∀ i, (σ i).PosDef ∧ IsParityEven (σ i)) ∧
        R.PosSemidef ∧ IsParityEven R ∧ ‖R - 1‖ ≤ ε ∧
        IsUnitaryMat U ∧ stackParity D T d t * U = U * stackParity D T d t ∧
        let G₀ := effect V F₀ (extendMarginal hKD (prodFermContacts hIK σ))
        stack V F (ω u) = U * blankInclusion D d e * R * CFC.sqrt G₀) := by
  intro K hIK hKD F ε
  have hE := opNorm_nonneg E
  obtain ⟨m, ω, good, hsum, hω, _, hbad, hgood⟩ :=
    contact_effect_bounds hKi hq hd (by linarith) hcontact hv hf he herr hloc
  refine ⟨m, ω, good, hsum, hω, hbad, ?_⟩
  intro u hu
  obtain ⟨σ, hσ, hp, hep, hl, hh⟩ := hgood u hu
  have hF : IsParityEven F := isParityEven_mul (isParityEven_add isParityEven_one he) hf
  obtain ⟨R, U, hr, her, hn, hU, heU, heq⟩ := stack_polar e hv hF (hω u).1 (hω u).2
    hp hep (by linarith) hsmall hl hh
  exact ⟨σ, R, U, hσ, hr, her, hn, hU, heU, heq⟩

/-- Purify one resource and prepare it by an even unitary on the same set of
sites, allowing the product basis vector to be chosen in its parity sector. -/
theorem resource_purification_gate {ρ : ClOp A a} (hρ : IsDensityMat ρ) (he : IsParityEven ρ) :
    ∃ (σ : FockBasis A (a + a)) (U : ClOp A (a + a)),
      IsUnitaryMat U ∧ IsParityEven U ∧
      let X := U * ketBra (Pi.single σ 1) (Pi.single σ 1) * Uᴴ
      IsDensityMat X ∧ IsParityEven X ∧ X * X = X ∧ fermPartialTraceAnc (anc := a) X = ρ := by
  obtain ⟨ψ, hD, hE, hId, hTr⟩ := lemma_C_4_part3_even_purification ρ hρ he
  obtain ⟨σ, U, hu, heu, hprep⟩ := exists_even_unitary_prep_rank1 hD.1.isHermitian hId hD.2 hE
  refine ⟨σ, U, hu, heu, ?_⟩
  dsimp only
  rw [hprep]
  exact ⟨hD, hE, hId, hTr⟩

end Assembly

end TileKraus

namespace TileKraus

/-- A proper nonzero one-mode projection and a nonidentical effect exercise
the singular case of the filter theorem. -/
theorem singular_filter_example :
    ∃ (P G T : ClOp (openSquare 1) 1), P.PosSemidef ∧ ¬P.PosDef ∧ P ≠ 0 ∧ P * P = P ∧
      G = (((1 : ℝ) / 2 : ℝ) : ℂ) • P ∧ G ≠ P ∧
      T.PosSemidef ∧ IsParityEven T ∧ ‖T - 1‖ ≤ (1 : ℝ) / 2 ∧
      (T * CFC.sqrt P)ᴴ * (T * CFC.sqrt P) = G := by
  let Ω := FockBasis (openSquare 1) 1
  let vac : Ω := fun _ => false
  let occ : Ω := fun _ => true
  have hne : occ ≠ vac := by
    intro h
    have hp := congrFun h (⟨(1, 1), by decide⟩, (0 : Fin 1))
    exact (by decide : true ≠ false) hp
  let f : Ω → ℂ := fun i => if i = vac then 1 else 0
  let P : ClOp (openSquare 1) 1 := Matrix.diagonal f
  let G := (((1 : ℝ) / 2 : ℝ) : ℂ) • P
  have hp : P.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    unfold f; split <;> simp
  have hep : IsParityEven P := by
    unfold IsParityEven P
    rw [parity_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm _ _
  have hn : ¬P.PosDef := by
    intro h
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp h).2
      (show (Pi.single occ (1 : ℂ) : Ω → ℂ) ≠ 0 from by
        intro he; simpa using congrFun he occ)
    have hzero : P *ᵥ (Pi.single occ (1 : ℂ) : Ω → ℂ) = 0 := by
      funext i
      by_cases hi : i = occ
      · subst i; simp [P, Matrix.mulVec_diagonal, f, hne]
      · simp [P, Matrix.mulVec_diagonal, hi]
    simp [hzero] at hpos
  have h0 : P ≠ 0 := by
    intro h
    have hh := congrFun (congrFun h vac) vac
    simp [P, f] at hh
  have hgp : G ≠ P := by
    intro h
    have hh := congrFun (congrFun h vac) vac
    norm_num [G, P, f] at hh
  have hg : G.PosSemidef := hp.smul (complex_ofReal_nonneg_b1 (by norm_num))
  obtain ⟨T, ht, het, hnorm, hgram⟩ := singular_filter hg hp
    (isParityEven_smul _ hep) hep (ε := 1 / 2) (by norm_num) (by norm_num)
    (loewnerLe_smul_mono hp (by norm_num)) (loewnerLe_smul_mono hp (by norm_num))
  have hid : P * P = P := by
    unfold P
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    unfold f; split <;> simp
  exact ⟨P, G, T, hp, hn, h0, hid, rfl, hgp, ht, het, hnorm, hgram⟩

end TileKraus

end PerturbedThermalTriviality
