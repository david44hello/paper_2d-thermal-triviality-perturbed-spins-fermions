-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_GradedKraus
public import PerturbedThermalTriviality.Proofs.C3_LineCut

/-!
# Parallel cuts and propagation of relative amplitude errors

The two sides of an amplitude are estimated with the operator norm.
After squaring, the error in the normalized state is in the trace norm.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality
namespace CutAmplitude

variable {ι : Type*} [Fintype ι]

noncomputable def hs (X : Matrix ι ι ℂ) := vecNorm (fun p : ι × ι => X p.1 p.2)

lemma hs_nonneg (X : Matrix ι ι ℂ) : 0 ≤ hs X := vecNorm_nonneg _

lemma hs_sq (X : Matrix ι ι ℂ) : hs X ^ 2 = (Xᴴ * X).trace.re := by
  rw [hs, vecNorm_sq, ← re_star_dotProduct_self]
  congr 1
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

lemma hs_adj (X : Matrix ι ι ℂ) : hs Xᴴ = hs X := by
  have he : hs Xᴴ ^ 2 = hs X ^ 2 := by
    rw [hs_sq, hs_sq, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  nlinarith [hs_nonneg X, hs_nonneg Xᴴ]

lemma hs_add (X Y : Matrix ι ι ℂ) : hs (X + Y) ≤ hs X + hs Y := by
  simp only [hs, vecNorm_eq_euclidean]
  exact norm_add_le (WithLp.toLp 2 (fun p : ι × ι => X p.1 p.2) : EuclideanSpace ℂ (ι × ι))
    (WithLp.toLp 2 (fun p : ι × ι => Y p.1 p.2))

lemma hs_columns (X : Matrix ι ι ℂ) :
    hs X ^ 2 = ∑ j, vecNorm (fun i => X i j) ^ 2 := by
  simp only [hs, vecNorm_sq, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

variable [DecidableEq ι]

lemma hs_left (X Y : Matrix ι ι ℂ) : hs (X * Y) ≤ opNorm X * hs Y := by
  have hsq : hs (X * Y) ^ 2 ≤ (opNorm X * hs Y) ^ 2 := by
    rw [hs_columns, mul_pow, hs_columns, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (vecNorm_nonneg _) (vecNorm_mulVec_le X (fun i => Y i j)) 2
  nlinarith [hs_nonneg (X * Y), mul_nonneg (opNorm_nonneg X) (hs_nonneg Y)]

lemma hs_right (X Y : Matrix ι ι ℂ) : hs (X * Y) ≤ hs X * opNorm Y := by
  have h := hs_left Yᴴ Xᴴ
  rwa [← Matrix.conjTranspose_mul, hs_adj, hs_adj, opNorm_conjTranspose, mul_comm] at h

lemma hs_unitary {U : Matrix ι ι ℂ} (hu : IsUnitaryMat U) (X : Matrix ι ι ℂ) :
    hs (U * X) = hs X := by
  have hsq : hs (U * X) ^ 2 = hs X ^ 2 := by
    rw [hs_sq, hs_sq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ,
      hu, Matrix.one_mul]
  nlinarith [hs_nonneg (U * X), hs_nonneg X]

omit [DecidableEq ι] in
lemma hs_pair (X Y : Matrix ι ι ℂ) :
    (X * Yᴴ).trace.re ≤ hs X * hs Y := by
  let u := fun p : ι × ι => Y p.1 p.2
  let v := fun p : ι × ι => X p.1 p.2
  let x : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 u
  let y : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 v
  have he : @inner ℂ _ _ x y = (X * Yᴴ).trace := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change v ⬝ᵥ star u = _
    simp only [dotProduct, v, u, Pi.star_apply, Fintype.sum_prod_type, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h := norm_inner_le_norm (𝕜 := ℂ) x y
  rw [he, mul_comm] at h
  simp only [hs, vecNorm_eq_euclidean]
  exact (Complex.re_le_norm _).trans h

lemma traceNorm_mul_adj_le (X Y : Matrix ι ι ℂ) :
    traceNorm (X * Yᴴ) ≤ hs X * hs Y := by
  obtain ⟨U, hu, he⟩ := exists_unitary_trace_eq_traceNorm (X * Yᴴ)
  rw [← he, ← Matrix.mul_assoc, ← hs_unitary hu X]
  exact hs_pair _ _

lemma squared_amplitude_error {X Y : Matrix ι ι ℂ} {x : ℝ} (hx : 0 ≤ x)
    (h : hs (Y - X) ≤ x * hs X) :
    traceNorm (Y * Yᴴ - X * Xᴴ) ≤ (2 * x + x ^ 2) * (X * Xᴴ).trace.re := by
  have hy : hs Y ≤ (1 + x) * hs X := by
    have ht := hs_add (Y - X) X
    rw [sub_add_cancel] at ht
    linarith
  have he : Y * Yᴴ - X * Xᴴ = (Y - X) * Yᴴ + X * (Y - X)ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [he, Matrix.trace_mul_comm X, ← hs_sq]
  calc
    _ ≤ _ := traceNorm_add_le _ _
    _ ≤ hs (Y - X) * hs Y + hs X * hs (Y - X) :=
      add_le_add (traceNorm_mul_adj_le _ _) (traceNorm_mul_adj_le _ _)
    _ ≤ (x * hs X) * ((1 + x) * hs X) + hs X * (x * hs X) :=
      add_le_add (mul_le_mul h hy (hs_nonneg _) (mul_nonneg hx (hs_nonneg _)))
        (mul_le_mul_of_nonneg_left h (hs_nonneg _))
    _ = _ := by ring

lemma two_sided_error {L R : Matrix ι ι ℂ} {a b : ℝ} (ha : opNorm (L - 1) ≤ a)
    (hb : opNorm (R - 1) ≤ b) (X : Matrix ι ι ℂ) :
    hs (L * X * R - X) ≤ ((1 + a) * (1 + b) - 1) * hs X := by
  have ha' := (opNorm_nonneg _).trans ha
  have hR : opNorm R ≤ 1 + b := by
    have h : opNorm (1 + (R - 1)) ≤ opNorm (1 : Matrix ι ι ℂ) + opNorm (R - 1) := norm_add_le _ _
    rw [add_sub_cancel] at h
    exact h.trans (add_le_add opNorm_one_le hb)
  have he : L * X * R - X = (L - 1) * X * R + X * (R - 1) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one]; abel
  rw [he]
  refine (hs_add _ _).trans ?_
  have h1 := (hs_left (L - 1) X).trans (mul_le_mul_of_nonneg_right ha (hs_nonneg _))
  have h2 := (hs_right ((L - 1) * X) R).trans
    (mul_le_mul h1 hR (opNorm_nonneg _) (mul_nonneg ha' (hs_nonneg _)))
  have h3 := (hs_right X (R - 1)).trans (mul_le_mul_of_nonneg_left hb (hs_nonneg _))
  linarith only [h2, h3]

end CutAmplitude
namespace CutAmplitude

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma traceNorm_psd {X : Matrix ι ι ℂ} (hx : X.PosSemidef) : traceNorm X = X.trace.re := by
  rw [traceNorm, hx.isHermitian.eq, CFC.sqrt_mul_self X hx.nonneg]

lemma traceNorm_neg (X : Matrix ι ι ℂ) : traceNorm (-X) = traceNorm X := by
  simp [traceNorm]

lemma abs_trace_le (X : Matrix ι ι ℂ) : |X.trace.re| ≤ traceNorm X := by
  have hp := re_trace_unitary_mul_le_traceNorm 1 X isUnitaryMat_one
  have hn := re_trace_unitary_mul_le_traceNorm 1 (-X) isUnitaryMat_one
  rw [Matrix.one_mul] at hp
  rw [Matrix.one_mul, Matrix.trace_neg, Complex.neg_re, traceNorm_neg] at hn
  exact abs_le.mpr ⟨by linarith, hp⟩

lemma traceNorm_real_scale (c : ℝ) (X : Matrix ι ι ℂ) :
    traceNorm ((c : ℂ) • X) = |c| * traceNorm X := by
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h, traceNorm_smul_nonneg h]
  · have h' := traceNorm_smul_nonneg (neg_nonneg.mpr h) X
    rw [abs_of_nonpos h, ← h', Complex.ofReal_neg, neg_smul, traceNorm_neg]

lemma normalize_error {X Y : Matrix ι ι ℂ} {q : ℝ} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (ht : 0 < X.trace.re) (hq : q < 1) (h : traceNorm (Y - X) ≤ q * X.trace.re) :
    0 < Y.trace.re ∧ traceNorm (Y.trace⁻¹ • Y - X.trace⁻¹ • X) ≤ 2 * q := by
  let s := Y.trace.re
  let t := X.trace.re
  have hd : |s - t| ≤ q * t := by
    have h1 := (abs_trace_le (Y - X)).trans h
    rwa [Matrix.trace_sub, Complex.sub_re] at h1
  have hs : 0 < s := by
    have hl := (abs_le.mp hd).1
    change 0 < t at ht
    nlinarith
  refine ⟨hs, ?_⟩
  have hx' : X.trace = (t : ℂ) := posSemidef_trace_eq_ofReal hx
  have hy' : Y.trace = (s : ℂ) := posSemidef_trace_eq_ofReal hy
  change 0 < t at ht
  rw [hx', hy', ← Complex.ofReal_inv, ← Complex.ofReal_inv]
  have he : ((s⁻¹ : ℝ) : ℂ) • Y - ((t⁻¹ : ℝ) : ℂ) • X =
      ((s⁻¹ - t⁻¹ : ℝ) : ℂ) • Y + ((t⁻¹ : ℝ) : ℂ) • (Y - X) := by
    rw [Complex.ofReal_sub, sub_smul, smul_sub]; abel
  rw [he]
  refine (traceNorm_add_le _ _).trans ?_
  rw [traceNorm_real_scale, traceNorm_psd hy, traceNorm_smul_nonneg (inv_nonneg.mpr ht.le)]
  have hfirst : |s⁻¹ - t⁻¹| * s ≤ q := by
    rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs, show (s⁻¹ - t⁻¹) * s = (t - s) / t by field_simp,
      abs_div, abs_of_pos ht, abs_sub_comm]
    exact (div_le_iff₀ ht).mpr hd
  have hsecond : t⁻¹ * traceNorm (Y - X) ≤ q := by
    rw [inv_mul_eq_div]; exact (div_le_iff₀ ht).mpr h
  change |s⁻¹ - t⁻¹| * s + _ ≤ _
  linarith only [hfirst, hsecond]

/-- Relative amplitude error x costs at most 2(2x+x²) in normalized trace norm.
The perturbed amplitude cannot vanish under the stated smallness condition. -/
theorem normalized_amplitude_error {X Y : Matrix ι ι ℂ} {x : ℝ} (hx : 0 ≤ x)
    (hsmall : 2 * x + x ^ 2 < 1) (hpos : 0 < (X * Xᴴ).trace.re)
    (h : hs (Y - X) ≤ x * hs X) :
    0 < (Y * Yᴴ).trace.re ∧ traceNorm ((Y * Yᴴ).trace⁻¹ • (Y * Yᴴ) -
      (X * Xᴴ).trace⁻¹ • (X * Xᴴ)) ≤ 2 * (2 * x + x ^ 2) :=
  normalize_error (Matrix.posSemidef_self_mul_conjTranspose X)
    (Matrix.posSemidef_self_mul_conjTranspose Y) hpos hsmall (squared_amplitude_error hx h)

end CutAmplitude

namespace CutAmplitude

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The previous cut amplitude has V as its accumulated left unitary
and B its right frame. Replace both propagators in a thermal cut at once. -/
theorem parallel_cut_step {V B B' U U' F F' P Ω Ω₀ : Matrix ι ι ℂ}
    (hv : IsUnitaryMat V) (hB : B * B' = 1) (hu : IsUnitaryMat U)
    (hf : F' * F = 1) (hΩ : Ω = U * Ω₀ * Fᴴ)
    {a b : ℝ} (hl : opNorm (U' * Uᴴ - 1) ≤ Real.exp a - 1)
    (hr : opNorm (B' * (P * F')ᴴ * B - 1) ≤ Real.exp b - 1) :
    hs (V * U' * Ω₀ * Pᴴ * B - V * Ω * B) ≤ (Real.exp (a + b) - 1) * hs (V * Ω * B) := by
  have h := two_sided_error hl hr (Ω * B)
  have hstar : Fᴴ * F'ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hf, Matrix.conjTranspose_one]
  have hmul : U' * Uᴴ * (Ω * B) * (B' * (P * F')ᴴ * B) = U' * Ω₀ * Pᴴ * B := by
    rw [hΩ, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul, ← Matrix.mul_assoc B B', hB, Matrix.one_mul,
      ← Matrix.mul_assoc Fᴴ F'ᴴ, hstar, Matrix.one_mul]
  rw [hmul, add_sub_cancel, add_sub_cancel, ← Real.exp_add] at h
  rw [Matrix.mul_assoc V Ω B, Matrix.mul_assoc V U' Ω₀,
    Matrix.mul_assoc V (U' * Ω₀) Pᴴ, Matrix.mul_assoc V _ B,
    ← Matrix.mul_sub, hs_unitary hv, hs_unitary hv]
  exact h

omit [DecidableEq ι] in
lemma hs_chain {X Y Z : Matrix ι ι ℂ} {a b : ℝ}
    (hb : 0 ≤ b) (hxy : hs (Y - X) ≤ (Real.exp a - 1) * hs X)
    (hyz : hs (Z - Y) ≤ (Real.exp b - 1) * hs Y) :
    hs (Z - X) ≤ (Real.exp (a + b) - 1) * hs X := by
  have hy : hs Y ≤ Real.exp a * hs X := by
    have h := hs_add (Y - X) X
    rw [sub_add_cancel] at h
    linarith
  have hz := hyz.trans (mul_le_mul_of_nonneg_left hy
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hb)))
  have ht := hs_add (Z - Y) (Y - X)
  rw [sub_add_sub_cancel] at ht
  rw [Real.exp_add]
  linarith only [ht, hxy, hz]

omit [DecidableEq ι] in
/-- Summing relative losses does not cost a factor for the number of branches. -/
theorem amplitude_chain (X : ℕ → Matrix ι ι ℂ) (cost : ℕ → ℝ) (m : ℕ)
    (hc : ∀ j < m, 0 ≤ cost j)
    (hstep : ∀ j < m, hs (X (j + 1) - X j) ≤ (Real.exp (cost j) - 1) * hs (X j)) :
    hs (X m - X 0) ≤ (Real.exp (∑ j ∈ Finset.range m, cost j) - 1) * hs (X 0) := by
  induction m with
  | zero => simp [hs, vecNorm]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact hs_chain (hc m (Nat.lt_succ_self _))
      (ih (fun j hj => hc j (by omega)) (fun j hj => hstep j (by omega)))
      (hstep m (Nat.lt_succ_self _))

end CutAmplitude

namespace GaussianLineData

variable {Λ : Finset Site} {k₀ r : ℕ} {J : ℝ} {α : Type*} (A : GaussianLineData Λ k₀ r J α)

lemma truncated_even (z : ℝ) (N : ℕ) (s : ℝ) : IsParityEven (A.truncated z N s) := by
  apply isParityEven_sum; intro i hi
  exact (lemma_C_2_part2_carCondExp _ Λ Λ _
    (qbpGenerator_isParityEven z (A.herm s) (A.even s) (A.seed_even i hi))).2.1

lemma truncated_evolution_even (z : ℝ) (N : ℕ) (a b : ℝ) :
    IsParityEven (timeOrderedExp (A.truncated z N) a b) :=
  timeOrderedExp_isParityEven (A.continuous_truncated z N) (A.truncated_even z N) a b

lemma truncated_evolution_supported (z : ℝ) (N : ℕ) (a b : ℝ) {S : Finset Site}
    (hS : ∀ i ∈ A.seeds, qbpBall Λ (A.center i) r N ⊆ S) :
    IsFermSupportedOn S (timeOrderedExp (A.truncated z N) a b) := by
  refine timeOrderedExp_isFermSupportedOn (A.continuous_truncated z N) ?_
    (A.truncated_even z N) a b
  intro u
  unfold truncated IsFermSupportedOn
  refine Submodule.sum_mem _ fun i hi => isFermSupportedOn_mono_cg (hS i hi) ?_
  exact (lemma_C_2_part2_carCondExp _ Λ Λ _
    (qbpGenerator_isParityEven z (A.herm u) (A.even u) (A.seed_even i hi))).2.2.1

/-- In the unshifted gauge every spatially truncated cut remains unitary. -/
theorem truncated_unitary (hV : ∀ i ∈ A.seeds, (A.V i).IsHermitian) (N : ℕ) (a b : ℝ) :
    IsUnitaryMat (timeOrderedExp (A.truncated 0 N) a b) := by
  let K := fun s => (-Complex.I) • A.truncated 0 N s
  have hc : Continuous K := (A.continuous_truncated 0 N).const_smul (-Complex.I)
  have hK (u : ℝ) : (K u).IsHermitian := by
    have he (i : α) : -Complex.I • qbpGenerator 0 (A.H u) (A.V i) =
        qbpAverage 0 (A.H u) (A.V i) := by
      rw [qbpGenerator, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    unfold K truncated
    rw [Finset.smul_sum]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl; intro i hi
    rw [← carCondExp_smul_complex, he]
    have heven : IsParityEven (qbpAverage 0 (A.H u) (A.V i)) := by
      rw [← he i]
      exact isParityEven_smul _ (qbpGenerator_isParityEven 0 (A.herm u)
        (A.even u) (A.seed_even i hi))
    exact (lemma_C_2_part2_carCondExp _ Λ Λ _ heven).2.2.2.1
      (qbpAverage_zero_isHermitian (A.herm u) (hV i hi))
  have h := timeOrderedExp_isUnitary hc hK a b
  simpa only [K, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] using h

noncomputable def truncCost (z K ξ lam : ℝ) (N : ℕ) :=
  A.deletionCost z K ξ lam * A.totalStrength * Real.exp (-lam * N)

/-- Apply both Gaussian relative bounds in one cut. The right-hand frame B is
arbitrary provided conjugation by its adjoint satisfies the given ball estimate. -/
theorem amplitude_step {K ξ lam : ℝ} (hK : 0 ≤ K) (hξ : 0 ≤ ξ) (hlam : 0 ≤ lam)
    (N : ℕ) {V B B' Ω Ω₀ : ClOp Λ k₀} (hv : IsUnitaryMat V)
    (hB : B * B' = 1) (hB' : B' * B = 1)
    (hframe : ∀ c n X, IsFermSupportedOn (l1Ball Λ n c) X → IsParityEven X →
      ‖Bᴴ * X * B'ᴴ‖ ≤ K * Real.exp (ξ * n) * ‖X‖)
    (hu : IsUnitaryMat (timeOrderedExp (A.generator 0) 0 1))
    (hΩ : Ω = timeOrderedExp (A.generator 0) 0 1 * Ω₀ * (timeOrderedExp (A.generator (1 / 2)) 0 1)ᴴ) :
    let U' := timeOrderedExp (A.truncated 0 N) 0 1
    let P := timeOrderedExp (A.truncated (1 / 2) N) 0 1
    CutAmplitude.hs (V * U' * Ω₀ * Pᴴ * B - V * Ω * B) ≤
      (Real.exp (A.truncCost 0 1 0 lam N + A.truncCost (1 / 2) K ξ lam N) - 1) *
        CutAmplitude.hs (V * Ω * B) := by
  intro U' P
  let U := timeOrderedExp (A.generator 0) 0 1
  have hu' : Uᴴ = timeOrderedExp (A.generator 0) 1 0 := by
    calc Uᴴ = Uᴴ * (U * timeOrderedExp (A.generator 0) 1 0) := by
                rw [timeOrderedExp_mul_inv (A.continuous_generator 0) 0 1, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  have h1 : Bᴴ * B'ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hB', Matrix.conjTranspose_one]
  have h2 : B'ᴴ * Bᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hB, Matrix.conjTranspose_one]
  have hr := (A.gaussian_line_ratio (1 / 2) N hK hξ hlam h1 h2 hframe).1
  have hl := (A.gaussian_line_ratio_plain 0 N hlam).1
  refine CutAmplitude.parallel_cut_step hv hB hu
    (timeOrderedExp_inv_mul (A.continuous_generator (1 / 2)) 0 1) hΩ ?_ ?_
  · rw [hu']; exact hl
  · rw [← opNorm_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc Bᴴ]
    exact hr

end GaussianLineData

/-- One concrete parallel cut of whole terms. The input frame is allowed
to contain earlier cuts. The unshifted approximation is an even unitary. -/
theorem parallel_whole_term_cut {Λ : Finset Site} {k₀ r : ℕ} {J : ℝ}
    (H : LocalEvenFermHam Λ k₀ r J) (s : Finset (Finset Site))
    (hs : s ⊆ Λ.powerset) (hnz : ∀ X ∈ s, H.h X ≠ 0)
    (center : Finset Site → Site) (hcenter : ∀ X ∈ s, center X ∈ X)
    (lines : Finset (Bool × ℤ)) (hline : ∀ X ∈ s, ∃ l ∈ lines, onCutLine l (center X))
    {K ξ lam : ℝ} (hK : 0 ≤ K) (hξ : 0 ≤ ξ) (hlam : 0 ≤ lam)
    (N : ℕ) {V B B' : ClOp Λ k₀} (hv : IsUnitaryMat V)
    (hB : B * B' = 1) (hB' : B' * B = 1)
    (hframe : ∀ c n X, IsFermSupportedOn (l1Ball Λ n c) X → IsParityEven X →
      ‖Bᴴ * X * B'ᴴ‖ ≤ K * Real.exp (ξ * n) * ‖X‖) :
    let A := wholeTermCut H s hs hnz center hcenter lines hline
    let U := timeOrderedExp (A.truncated 0 N) 0 1
    let P := timeOrderedExp (A.truncated (1 / 2) N) 0 1
    let Ω := fun X : ClOp Λ k₀ => matExp ((-(1 / 2 : ℝ) : ℂ) • X)
    let H₀ := ∑ X ∈ Λ.powerset \ s, H.h X
    let cost := A.truncCost 0 1 0 lam N + A.truncCost (1 / 2) K ξ lam N
    IsUnitaryMat U ∧ IsParityEven U ∧ IsParityEven P ∧ IsUnit P.det ∧
      CutAmplitude.hs (V * U * Ω H₀ * Pᴴ * B - V * Ω H.H * B) ≤
        (Real.exp cost - 1) * CutAmplitude.hs (V * Ω H.H * B) := by
  intro A U P Ω H₀ cost
  obtain ⟨hu, _, _, _, _, hΩ⟩ := wholeTermCut_thermal H s hs hnz center hcenter lines hline
  exact ⟨A.truncated_unitary (fun X _ => H.h_herm X) N 0 1, A.truncated_evolution_even _ _ _ _,
    A.truncated_evolution_even _ _ _ _,
    timeOrderedExp_isUnit_det (A.continuous_truncated (1 / 2) N) 0 1,
    A.amplitude_step hK hξ hlam N hv hB hB' hframe hu hΩ⟩

end PerturbedThermalTriviality
