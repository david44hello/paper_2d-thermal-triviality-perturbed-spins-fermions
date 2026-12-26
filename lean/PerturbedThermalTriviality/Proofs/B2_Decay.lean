-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.MatrixBasics
public import PerturbedThermalTriviality.Proofs.MajoranaCAR
public import PerturbedThermalTriviality.Proofs.B2_CombesThomas
public import PerturbedThermalTriviality.Proofs.B2_Dilation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Section 6.3 (Part 1): Uniform Exponential Decay for Free-Fermion Matrices

Proves geometry-free uniform exponential decay (depending only on `(k₀, r, β, J)`) for:
1. 2D lattice exponential sums (`sum_exp_neg_l1Dist_le`, `sum_exp_neg_l1Dist_majorana_le`).
2. Tilted matrix exponential bounds for finite-range matrices (`exp_imag_time_decay`).
3. Uniform exponential decay of `W_TT`, `G_TT`, `S_TT`, `S_K⁻¹`, `X_K`, `B`, `C`
   (`lemma_6_3_part1_decay`), together with the general tilted power-decay lemma
   `tilted_power_decay` used for both `G_KK` and the block-diagonal `G_0` in Lemma 6.3(2).
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

attribute [local instance] Classical.propDecidable

namespace PerturbedThermalTriviality

/-! ### 1. Basic `l1Dist` and 2D lattice sum helpers -/

lemma l1Dist_self_eq_zero (x : Site) : l1Dist x x = 0 := by
  simp [l1Dist]

lemma l1Dist_symm (x y : Site) : l1Dist x y = l1Dist y x := by
  unfold l1Dist; omega

lemma l1Dist_tri (x y z : Site) : l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  unfold l1Dist
  have h1 : (x.1 - z.1).natAbs ≤ (x.1 - y.1).natAbs + (y.1 - z.1).natAbs := by
    have := Int.natAbs_add_le (x.1 - y.1) (y.1 - z.1)
    rwa [sub_add_sub_cancel] at this
  have h2 : (x.2 - z.2).natAbs ≤ (x.2 - y.2).natAbs + (y.2 - z.2).natAbs := by
    have := Int.natAbs_add_le (x.2 - y.2) (y.2 - z.2)
    rwa [sub_add_sub_cancel] at this
  omega

lemma abs_sub_l1Dist_le (x y z : Site) :
    |(l1Dist x z : ℝ) - (l1Dist y z : ℝ)| ≤ (l1Dist x y : ℝ) := by
  have h1 : l1Dist x z ≤ l1Dist x y + l1Dist y z := l1Dist_tri x y z
  have h2 : l1Dist y z ≤ l1Dist y x + l1Dist x z := l1Dist_tri y x z
  rw [l1Dist_symm y x] at h2
  rw [abs_le]
  constructor
  · have : (l1Dist y z : ℝ) ≤ (l1Dist x y : ℝ) + (l1Dist x z : ℝ) := by exact_mod_cast h2
    linarith
  · have : (l1Dist x z : ℝ) ≤ (l1Dist x y : ℝ) + (l1Dist y z : ℝ) := by exact_mod_cast h1
    linarith

/-- Uniform 1D geometric sum bound on `Icc (-N : ℤ) N`. -/
private lemma sum_Icc_exp_neg_natAbs_le (N : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.exp (-γ * (m.natAbs : ℝ)) ≤
      2 / (1 - Real.exp (-γ)) := by
  have hr_pos : 0 < Real.exp (-γ) := Real.exp_pos _
  have hr_lt1 : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mr : 0 < 1 - Real.exp (-γ) := by linarith
  have hgeom : ∀ M : ℕ, ∑ k ∈ Finset.range M, (Real.exp (-γ)) ^ k ≤ (1 - Real.exp (-γ))⁻¹ := by
    intro M
    have hsum := geom_sum_eq (ne_of_lt hr_lt1) M
    rw [hsum]
    have hnum : (Real.exp (-γ)) ^ M - 1 = -(1 - (Real.exp (-γ)) ^ M) := by ring
    have hden : Real.exp (-γ) - 1 = -(1 - Real.exp (-γ)) := by ring
    rw [hnum, hden, neg_div_neg_eq, div_eq_mul_inv]
    have hpow : 0 ≤ (Real.exp (-γ)) ^ M := pow_nonneg (le_of_lt hr_pos) M
    nlinarith [inv_pos.mpr h1mr]
  let S₁ := (Finset.range (N + 1)).image (fun k : ℕ => (k : ℤ))
  let S₂ := (Finset.range (N + 1)).image (fun k : ℕ => -(k : ℤ))
  have hsub : Finset.Icc (-(N : ℤ)) (N : ℤ) ⊆ S₁ ∪ S₂ := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases h0 : 0 ≤ m
    · left
      refine ⟨m.toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · right
      refine ⟨(-m).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  have hunion_le :
      ∑ m ∈ S₁ ∪ S₂, Real.exp (-γ * (m.natAbs : ℝ)) ≤
      (∑ m ∈ S₁, Real.exp (-γ * (m.natAbs : ℝ))) + (∑ m ∈ S₂, Real.exp (-γ * (m.natAbs : ℝ))) := by
    have h := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := fun m : ℤ => Real.exp (-γ * (m.natAbs : ℝ)))
    have hnn : 0 ≤ ∑ m ∈ S₁ ∩ S₂, Real.exp (-γ * (m.natAbs : ℝ)) :=
      Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)
    linarith
  have hS₁ : ∑ m ∈ S₁, Real.exp (-γ * (m.natAbs : ℝ)) =
      ∑ k ∈ Finset.range (N + 1), Real.exp (-γ * (k : ℝ)) := by
    simp only [S₁]
    rw [Finset.sum_image (g := fun k : ℕ => (k : ℤ)) (fun _ _ _ _ h => Int.ofNat.inj h)]
    apply Finset.sum_congr rfl; intro k _; simp
  have hS₂ : ∑ m ∈ S₂, Real.exp (-γ * (m.natAbs : ℝ)) =
      ∑ k ∈ Finset.range (N + 1), Real.exp (-γ * (k : ℝ)) := by
    simp only [S₂]
    rw [Finset.sum_image (g := fun k : ℕ => -(k : ℤ)) (fun _ _ _ _ h => Int.ofNat.inj (neg_inj.mp h))]
    apply Finset.sum_congr rfl; intro k _; simp
  calc ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.exp (-γ * (m.natAbs : ℝ))
      ≤ ∑ m ∈ S₁ ∪ S₂, Real.exp (-γ * (m.natAbs : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_of_lt (Real.exp_pos _))
    _ ≤ (∑ m ∈ S₁, Real.exp (-γ * (m.natAbs : ℝ))) + (∑ m ∈ S₂, Real.exp (-γ * (m.natAbs : ℝ))) :=
        hunion_le
    _ = (∑ k ∈ Finset.range (N + 1), Real.exp (-γ * (k : ℝ))) +
        (∑ k ∈ Finset.range (N + 1), Real.exp (-γ * (k : ℝ))) := by rw [hS₁, hS₂]
    _ = 2 * ∑ k ∈ Finset.range (N + 1), (Real.exp (-γ)) ^ k := by
        have hpow : ∀ k : ℕ, Real.exp (-γ * (k : ℝ)) = (Real.exp (-γ)) ^ k := fun k => by
          rw [← Real.exp_natCast_mul]; congr 1; ring
        simp_rw [hpow]; ring
    _ ≤ 2 * (1 - Real.exp (-γ))⁻¹ := mul_le_mul_of_nonneg_left (hgeom (N + 1)) (by norm_num)
    _ = 2 / (1 - Real.exp (-γ)) := by rw [div_eq_mul_inv]

/-- Uniform 2D lattice exponential sum bound over any finite subset `Λ ⊆ ℤ²`. -/
theorem sum_exp_neg_l1Dist_le (Λ : Finset Site) (x : Site) {γ : ℝ} (hγ : 0 < γ) :
    ∑ y ∈ Λ, Real.exp (-γ * (l1Dist x y : ℝ)) ≤ (2 / (1 - Real.exp (-γ))) ^ 2 := by
  let N : ℕ := Λ.sup fun y => max (x.1 - y.1).natAbs (x.2 - y.2).natAbs
  have hsub : Λ ⊆ (Finset.Icc (x.1 - (N : ℤ)) (x.1 + (N : ℤ))) ×ˢ
      (Finset.Icc (x.2 - (N : ℤ)) (x.2 + (N : ℤ))) := by
    intro y hy
    have hle : max (x.1 - y.1).natAbs (x.2 - y.2).natAbs ≤ N := Finset.le_sup (f := fun y =>
      max (x.1 - y.1).natAbs (x.2 - y.2).natAbs) hy
    have h1 : (x.1 - y.1).natAbs ≤ N := le_trans (le_max_left _ _) hle
    have h2 : (x.2 - y.2).natAbs ≤ N := le_trans (le_max_right _ _) hle
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hshift : ∀ a : ℤ,
      ∑ t ∈ Finset.Icc (a - (N : ℤ)) (a + (N : ℤ)), Real.exp (-γ * ((a - t).natAbs : ℝ)) =
      ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.exp (-γ * (m.natAbs : ℝ)) := by
    intro a
    refine Finset.sum_bij (fun t _ => a - t) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
    · intro t₁ _ t₂ _ h; omega
    · intro m hm; refine ⟨a - m, ?_, by ring⟩; rw [Finset.mem_Icc] at hm ⊢; omega
    · intro t _; rfl
  have hsum_prod :
      ∑ y ∈ (Finset.Icc (x.1 - (N : ℤ)) (x.1 + (N : ℤ))) ×ˢ
          (Finset.Icc (x.2 - (N : ℤ)) (x.2 + (N : ℤ))),
        Real.exp (-γ * (l1Dist x y : ℝ)) =
      (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.exp (-γ * (m.natAbs : ℝ))) ^ 2 := by
    rw [Finset.sum_product]
    have hfac : ∀ t₁ t₂ : ℤ,
        Real.exp (-γ * (l1Dist x (t₁, t₂) : ℝ)) =
        Real.exp (-γ * ((x.1 - t₁).natAbs : ℝ)) * Real.exp (-γ * ((x.2 - t₂).natAbs : ℝ)) := by
      intro t₁ t₂
      rw [← Real.exp_add]
      congr 1
      simp only [l1Dist, Nat.cast_add]; ring
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, hshift x.1, hshift x.2, sq]
  calc ∑ y ∈ Λ, Real.exp (-γ * (l1Dist x y : ℝ))
      ≤ ∑ y ∈ (Finset.Icc (x.1 - (N : ℤ)) (x.1 + (N : ℤ))) ×ˢ
          (Finset.Icc (x.2 - (N : ℤ)) (x.2 + (N : ℤ))),
          Real.exp (-γ * (l1Dist x y : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_of_lt (Real.exp_pos _))
    _ = (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.exp (-γ * (m.natAbs : ℝ))) ^ 2 := hsum_prod
    _ ≤ (2 / (1 - Real.exp (-γ))) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
          (sum_Icc_exp_neg_natAbs_le N hγ) 2

/-- Uniform 2D lattice exponential sum bound over `MajoranaIdx Λ k₀`. -/
theorem sum_exp_neg_l1Dist_majorana_le (Λ : Finset Site) (k₀ : ℕ) (x : Site) {γ : ℝ} (hγ : 0 < γ) :
    ∑ a : MajoranaIdx Λ k₀, Real.exp (-γ * (l1Dist x a.1.1.1 : ℝ)) ≤
      (2 * k₀ : ℝ) * (2 / (1 - Real.exp (-γ))) ^ 2 := by
  have heq : ∑ a : MajoranaIdx Λ k₀, Real.exp (-γ * (l1Dist x a.1.1.1 : ℝ)) =
      (2 * k₀ : ℝ) * ∑ y ∈ Λ, Real.exp (-γ * (l1Dist x y : ℝ)) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hconst : ∀ y : Λ,
        (∑ _i : Fin k₀, ∑ _s : Fin 2, Real.exp (-γ * (l1Dist x y.1 : ℝ))) =
        (2 * k₀ : ℝ) * Real.exp (-γ * (l1Dist x y.1 : ℝ)) := by
      intro y
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp_rw [hconst, ← Finset.mul_sum, Finset.sum_coe_sort Λ (fun y => Real.exp (-γ * (l1Dist x y : ℝ)))]
  rw [heq]
  exact mul_le_mul_of_nonneg_left (sum_exp_neg_l1Dist_le Λ x hγ) (by positivity)

/-- Cardinality of `l1Ball Λ r x` is at most `(2 * r + 1)^2`. -/
theorem card_l1Ball_le (Λ : Finset Site) (r : ℕ) (x : Site) :
    (l1Ball Λ r x).card ≤ (2 * r + 1) ^ 2 := by
  have hsub : l1Ball Λ r x ⊆
      (Finset.Icc (x.1 - (r : ℤ)) (x.1 + (r : ℤ))) ×ˢ
      (Finset.Icc (x.2 - (r : ℤ)) (x.2 + (r : ℤ))) := by
    intro y hy
    have hd : (x.1 - y.1).natAbs + (x.2 - y.2).natAbs ≤ r := (Finset.mem_filter.mp hy).2
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  calc (l1Ball Λ r x).card
      ≤ ((Finset.Icc (x.1 - (r : ℤ)) (x.1 + (r : ℤ))) ×ˢ
          (Finset.Icc (x.2 - (r : ℤ)) (x.2 + (r : ℤ)))).card := Finset.card_le_card hsub
    _ = (2 * r + 1) ^ 2 := by
        rw [Finset.card_product, Int.card_Icc, Int.card_Icc, sq]
        have h1 : (x.1 + (r : ℤ) + 1 - (x.1 - (r : ℤ))).toNat = 2 * r + 1 := by omega
        have h2 : (x.2 + (r : ℤ) + 1 - (x.2 - (r : ℤ))).toNat = 2 * r + 1 := by omega
        rw [h1, h2]

/-! ### 2. Basic matrix norm and exponential helpers -/

lemma norm_entry_le_opNorm_d {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (i j : ι) :
    ‖M i j‖ ≤ opNorm M := by
  let L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    (Matrix.toEuclideanLin M).toContinuousLinearMap
  let e : EuclideanSpace ℂ ι := (WithLp.equiv 2 (ι → ℂ)).symm (Pi.single j (1 : ℂ))
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      change ∑ x : ι, ‖(Pi.single j (1 : ℂ) : ι → ℂ) x‖ ^ 2 = 1
      simp [Pi.single_apply, apply_ite norm]
    nlinarith [norm_nonneg e]
  have hLe : (L e) i = M i j := by
    change (M *ᵥ Pi.single j (1 : ℂ)) i = M i j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have h1 : ‖M i j‖ ^ 2 ≤ ‖L e‖ ^ 2 := by
    rw [← hLe, EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (f := fun k => ‖(L e) k‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : ‖L e‖ ≤ opNorm M := by
    change ‖L e‖ ≤ ‖M‖
    rw [Matrix.l2_opNorm_def]
    simpa [L, he_norm] using ContinuousLinearMap.le_opNorm L e
  nlinarith [norm_nonneg (M i j), norm_nonneg (L e), opNorm_nonneg M]

lemma opNorm_one_le_d {ι : Type*} [Fintype ι] [DecidableEq ι] :
    opNorm (1 : Matrix ι ι ℂ) ≤ 1 := by
  have hrow : ∀ i : ι, ∑ j : ι, ‖(1 : Matrix ι ι ℂ) i j‖ ≤ 1 := fun i => by
    simp [Matrix.one_apply, apply_ite norm]
  have hcol : ∀ j : ι, ∑ i : ι, ‖(1 : Matrix ι ι ℂ) i j‖ ≤ 1 := fun j => by
    simp [Matrix.one_apply, apply_ite norm]
  simpa using schur_test_opNorm (1 : Matrix ι ι ℂ) 1 1 zero_le_one zero_le_one hrow hcol

lemma opNorm_pow_le_d {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ∀ k : ℕ, opNorm (A ^ k) ≤ (opNorm A) ^ k
  | 0 => by simpa using opNorm_one_le_d (ι := ι)
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact le_trans (opNorm_mul_le _ _)
      (mul_le_mul_of_nonneg_right (opNorm_pow_le_d A k) (opNorm_nonneg A))

private lemma real_exp_eq_tsum_inv_fact (x : ℝ) :
    Real.exp x = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * x ^ k := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  simp [smul_eq_mul]

private lemma real_exp_summable_inv_fact (x : ℝ) :
    Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * x ^ k) := by
  have h := Real.summable_pow_div_factorial x
  exact h.congr fun k => by rw [div_eq_inv_mul]

lemma opNorm_matExp_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : opNorm (matExp A) ≤ Real.exp (opNorm A) := by
  unfold matExp opNorm
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), real_exp_eq_tsum_inv_fact]
  have hsumA : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) A
  have hsumR := real_exp_summable_inv_fact ‖A‖
  have hterm : ∀ k : ℕ, ‖((k.factorial : ℂ)⁻¹) • A ^ k‖ ≤ ((k.factorial : ℝ)⁻¹) * ‖A‖ ^ k := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (opNorm_pow_le_d A k) (by positivity)
  exact le_trans (norm_tsum_le_tsum_norm hsumA.norm)
    (Summable.tsum_le_tsum hterm hsumA.norm hsumR)

/-- Perturbation bound `‖matExp (A + Δ) - matExp A‖ ≤ ‖Δ‖ * exp (‖A‖ + ‖Δ‖)`. -/
theorem norm_matExp_add_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Δ : Matrix ι ι ℂ) :
    opNorm (matExp (A + Δ) - matExp A) ≤ opNorm Δ * Real.exp (opNorm A + opNorm Δ) := by
  have hpow : ∀ k : ℕ, ‖(A + Δ) ^ k - A ^ k‖ ≤ (‖A‖ + ‖Δ‖) ^ k - ‖A‖ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : (A + Δ) ^ (k + 1) - A ^ (k + 1) =
          ((A + Δ) ^ k - A ^ k) * (A + Δ) + A ^ k * Δ := by
        rw [pow_succ, pow_succ, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]; abel
      rw [hsplit]
      calc ‖((A + Δ) ^ k - A ^ k) * (A + Δ) + A ^ k * Δ‖
          ≤ ‖((A + Δ) ^ k - A ^ k) * (A + Δ)‖ + ‖A ^ k * Δ‖ := norm_add_le _ _
        _ ≤ ‖(A + Δ) ^ k - A ^ k‖ * ‖A + Δ‖ + ‖A ^ k‖ * ‖Δ‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ ((‖A‖ + ‖Δ‖) ^ k - ‖A‖ ^ k) * (‖A‖ + ‖Δ‖) + ‖A‖ ^ k * ‖Δ‖ := by
            have hnn : 0 ≤ (‖A‖ + ‖Δ‖) ^ k - ‖A‖ ^ k :=
              sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg A) (by linarith [norm_nonneg Δ]) k)
            exact add_le_add
              (mul_le_mul ih (norm_add_le A Δ) (norm_nonneg _) hnn)
              (mul_le_mul_of_nonneg_right (opNorm_pow_le_d A k) (norm_nonneg Δ))
        _ = (‖A‖ + ‖Δ‖) ^ (k + 1) - ‖A‖ ^ (k + 1) := by rw [pow_succ, pow_succ]; ring
  have hsum1 : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (A + Δ) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) (A + Δ)
  have hsum2 : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) A
  have hsumR1 := real_exp_summable_inv_fact (‖A‖ + ‖Δ‖)
  have hsumR2 := real_exp_summable_inv_fact ‖A‖
  have hdiff_eq : matExp (A + Δ) - matExp A =
      ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • ((A + Δ) ^ k - A ^ k) := by
    unfold matExp
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    change (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • (A + Δ) ^ k) -
        (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • A ^ k) = _
    rw [← hsum1.tsum_sub hsum2]
    refine tsum_congr fun k => by rw [smul_sub]
  have hsum_diff : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • ((A + Δ) ^ k - A ^ k)) :=
    (hsum1.sub hsum2).congr fun k => by rw [smul_sub]
  have hterm : ∀ k : ℕ,
      ‖((k.factorial : ℂ)⁻¹) • ((A + Δ) ^ k - A ^ k)‖ ≤
      ((k.factorial : ℝ)⁻¹) * (‖A‖ + ‖Δ‖) ^ k - ((k.factorial : ℝ)⁻¹) * ‖A‖ ^ k := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (hpow k) (by positivity)
  have hexp_diff : Real.exp (‖A‖ + ‖Δ‖) - Real.exp ‖A‖ ≤ ‖Δ‖ * Real.exp (‖A‖ + ‖Δ‖) := by
    rw [Real.exp_add]
    have h1 : 1 - Real.exp (-‖Δ‖) ≤ ‖Δ‖ := by linarith [Real.add_one_le_exp (-‖Δ‖)]
    have h2 : (Real.exp ‖Δ‖ - 1) ≤ ‖Δ‖ * Real.exp ‖Δ‖ := by
      have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos ‖Δ‖))
      rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
      exact hm
    calc Real.exp ‖A‖ * Real.exp ‖Δ‖ - Real.exp ‖A‖
        = Real.exp ‖A‖ * (Real.exp ‖Δ‖ - 1) := by ring
      _ ≤ Real.exp ‖A‖ * (‖Δ‖ * Real.exp ‖Δ‖) :=
          mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos _))
      _ = ‖Δ‖ * (Real.exp ‖A‖ * Real.exp ‖Δ‖) := by ring
  change ‖matExp (A + Δ) - matExp A‖ ≤ ‖Δ‖ * Real.exp (‖A‖ + ‖Δ‖)
  rw [hdiff_eq]
  calc ‖∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • ((A + Δ) ^ k - A ^ k)‖
      ≤ ∑' k : ℕ, ‖((k.factorial : ℂ)⁻¹) • ((A + Δ) ^ k - A ^ k)‖ :=
        norm_tsum_le_tsum_norm hsum_diff.norm
    _ ≤ ∑' k : ℕ, (((k.factorial : ℝ)⁻¹) * (‖A‖ + ‖Δ‖) ^ k - ((k.factorial : ℝ)⁻¹) * ‖A‖ ^ k) :=
        Summable.tsum_le_tsum hterm hsum_diff.norm (hsumR1.sub hsumR2)
    _ = (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * (‖A‖ + ‖Δ‖) ^ k) -
        (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * ‖A‖ ^ k) := hsumR1.tsum_sub hsumR2
    _ = Real.exp (‖A‖ + ‖Δ‖) - Real.exp ‖A‖ := by
        rw [← real_exp_eq_tsum_inv_fact, ← real_exp_eq_tsum_inv_fact]
    _ ≤ ‖Δ‖ * Real.exp (‖A‖ + ‖Δ‖) := hexp_diff

/-! ### 3. Tilted diagonal conjugation helpers -/

/-- Diagonal exponential weight matrix `D_α(u₀)_{vv} = e^{α * l1Dist v.site u₀.site}`. -/
noncomputable def tiltDiag {Λ : Finset Site} {k₀ : ℕ} (α : ℝ) (u₀ : MajoranaIdx Λ k₀) :
    Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ :=
  Matrix.diagonal fun v => (Real.exp (α * (l1Dist v.1.1.1 u₀.1.1.1 : ℝ)) : ℂ)

lemma tiltDiag_mul_neg {Λ : Finset Site} {k₀ : ℕ} (α : ℝ) (u₀ : MajoranaIdx Λ k₀) :
    tiltDiag α u₀ * tiltDiag (-α) u₀ = 1 ∧ tiltDiag (-α) u₀ * tiltDiag α u₀ = 1 := by
  constructor
  · unfold tiltDiag
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with v
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  · unfold tiltDiag
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with v
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp

lemma tiltDiag_isUnit {Λ : Finset Site} {k₀ : ℕ} (α : ℝ) (u₀ : MajoranaIdx Λ k₀) :
    IsUnit (tiltDiag α u₀) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have h := (tiltDiag_mul_neg α u₀).1
  exact isUnit_iff_exists_inv.mpr ⟨(tiltDiag (-α) u₀).det, by rw [← Matrix.det_mul, h, Matrix.det_one]⟩

lemma tiltDiag_inv {Λ : Finset Site} {k₀ : ℕ} (α : ℝ) (u₀ : MajoranaIdx Λ k₀) :
    (tiltDiag α u₀)⁻¹ = tiltDiag (-α) u₀ := by
  have hu : IsUnit (tiltDiag α u₀).det := (Matrix.isUnit_iff_isUnit_det _).mp (tiltDiag_isUnit α u₀)
  calc (tiltDiag α u₀)⁻¹
      = (tiltDiag α u₀)⁻¹ * (tiltDiag α u₀ * tiltDiag (-α) u₀) := by
        rw [(tiltDiag_mul_neg α u₀).1, Matrix.mul_one]
    _ = ((tiltDiag α u₀)⁻¹ * tiltDiag α u₀) * tiltDiag (-α) u₀ := by rw [Matrix.mul_assoc]
    _ = tiltDiag (-α) u₀ := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

lemma tiltDiag_conj_apply {Λ : Finset Site} {k₀ : ℕ} (α : ℝ) (u₀ : MajoranaIdx Λ k₀)
    (A : Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ) (v w : MajoranaIdx Λ k₀) :
    (tiltDiag α u₀ * A * tiltDiag (-α) u₀) v w =
      (Real.exp (α * ((l1Dist v.1.1.1 u₀.1.1.1 : ℝ) - (l1Dist w.1.1.1 u₀.1.1.1 : ℝ))) : ℂ) * A v w := by
  simp only [tiltDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have h1 : (Real.exp (α * (l1Dist v.1.1.1 u₀.1.1.1 : ℝ)) : ℂ) * A v w *
      (Real.exp (-α * (l1Dist w.1.1.1 u₀.1.1.1 : ℝ)) : ℂ) =
      ((Real.exp (α * (l1Dist v.1.1.1 u₀.1.1.1 : ℝ)) *
        Real.exp (-α * (l1Dist w.1.1.1 u₀.1.1.1 : ℝ)) : ℝ) : ℂ) * A v w := by
    push_cast; ring
  rw [h1, ← Real.exp_add]
  congr 2; ring

lemma norm_entry_le_of_tiltDiag_opNorm {Λ : Finset Site} {k₀ : ℕ} (α : ℝ)
    (u₀ : MajoranaIdx Λ k₀) (A : Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ)
    {C : ℝ} (hC : opNorm (tiltDiag α u₀ * A * tiltDiag (-α) u₀) ≤ C)
    (v : MajoranaIdx Λ k₀) :
    ‖A v u₀‖ ≤ C * Real.exp (-α * (l1Dist v.1.1.1 u₀.1.1.1 : ℝ)) := by
  have h1 := tiltDiag_conj_apply α u₀ A v u₀
  rw [l1Dist_self_eq_zero, Nat.cast_zero, sub_zero] at h1
  have h2 : ‖(tiltDiag α u₀ * A * tiltDiag (-α) u₀) v u₀‖ ≤ C :=
    le_trans (norm_entry_le_opNorm_d _ v u₀) hC
  rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))] at h2
  have hm := mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos (-α * (l1Dist v.1.1.1 u₀.1.1.1 : ℝ))))
  have hcancel : Real.exp (α * (l1Dist v.1.1.1 u₀.1.1.1 : ℝ)) * ‖A v u₀‖ *
      Real.exp (-α * (l1Dist v.1.1.1 u₀.1.1.1 : ℝ)) = ‖A v u₀‖ := by
    calc Real.exp (α * (l1Dist v.1.1.1 u₀.1.1.1 : ℝ)) * ‖A v u₀‖ *
          Real.exp (-α * (l1Dist v.1.1.1 u₀.1.1.1 : ℝ))
        = (Real.exp (α * (l1Dist v.1.1.1 u₀.1.1.1 : ℝ)) *
          Real.exp (-α * (l1Dist v.1.1.1 u₀.1.1.1 : ℝ))) * ‖A v u₀‖ := by ring
      _ = Real.exp 0 * ‖A v u₀‖ := by rw [← Real.exp_add]; congr 2; ring
      _ = ‖A v u₀‖ := by simp
  rwa [hcancel] at hm

private lemma abs_exp_sub_one_le {t R : ℝ} (_hR : 0 ≤ R) (ht : |t| ≤ R) :
    |Real.exp t - 1| ≤ Real.exp R - 1 := by
  rw [abs_le] at ht ⊢
  constructor
  · have h1 : Real.exp (-R) ≤ Real.exp t := Real.exp_le_exp.mpr ht.1
    have h2 : Real.exp R + Real.exp (-R) ≥ 2 := by
      have hpos : 0 < Real.exp R := Real.exp_pos R
      have hsq : 0 ≤ (Real.exp R - 1) ^ 2 := sq_nonneg _
      have hprod : Real.exp R * Real.exp (-R) = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    linarith
  · linarith [Real.exp_le_exp.mpr ht.2]

private lemma abs_exp_sub_one_le_mul_exp (t : ℝ) :
    |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht))]
    have h1 : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
    have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos t))
    rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
    exact hm
  · push Not at ht
    have hle : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr (le_of_lt ht)
    rw [abs_of_neg ht, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have h1 : 1 - Real.exp t ≤ -t := by linarith [Real.add_one_le_exp t]
    have h2 : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
    nlinarith

/-- Tilted perturbation bound for any finite-range matrix `A` on `MajoranaIdx Λ k₀`. -/
theorem tilted_range_matrix_perturbation_bound
    {Λ : Finset Site} {k₀ r : ℕ} {M α : ℝ}
    (A : Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ)
    (hM : 0 ≤ M) (hα : 0 ≤ α)
    (hNorm : opNorm A ≤ M)
    (hRange : ∀ a b : MajoranaIdx Λ k₀, r < l1Dist a.1.1.1 b.1.1.1 → A a b = 0)
    (u₀ : MajoranaIdx Λ k₀) :
    opNorm (tiltDiag α u₀ * A * tiltDiag (-α) u₀ - A) ≤
      (Real.exp (α * (r : ℝ)) - 1) * (((2 * r + 1 : ℕ) : ℝ) ^ 2 * (2 * k₀ : ℝ) * M) := by
  let Δ := tiltDiag α u₀ * A * tiltDiag (-α) u₀ - A
  let B := (Real.exp (α * (r : ℝ)) - 1) * (((2 * r + 1 : ℕ) : ℝ) ^ 2 * (2 * k₀ : ℝ) * M)
  have hB0 : 0 ≤ B := by
    have h1 : 0 ≤ Real.exp (α * (r : ℝ)) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hα (Nat.cast_nonneg r)))
    positivity
  have hentry : ∀ v w : MajoranaIdx Λ k₀,
      ‖Δ v w‖ ≤ if l1Dist v.1.1.1 w.1.1.1 ≤ r then (Real.exp (α * (r : ℝ)) - 1) * M else 0 := by
    intro v w
    by_cases hd : l1Dist v.1.1.1 w.1.1.1 ≤ r
    · simp only [hd, ↓reduceIte]
      have hsub : Δ v w =
          ((Real.exp (α * ((l1Dist v.1.1.1 u₀.1.1.1 : ℝ) - (l1Dist w.1.1.1 u₀.1.1.1 : ℝ))) - 1 : ℝ) : ℂ) *
            A v w := by
        simp only [Δ, Matrix.sub_apply, tiltDiag_conj_apply, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have harg : |α * ((l1Dist v.1.1.1 u₀.1.1.1 : ℝ) - (l1Dist w.1.1.1 u₀.1.1.1 : ℝ))| ≤ α * (r : ℝ) := by
        rw [abs_mul, abs_of_nonneg hα]
        exact mul_le_mul_of_nonneg_left
          (le_trans (abs_sub_l1Dist_le v.1.1.1 w.1.1.1 u₀.1.1.1) (by exact_mod_cast hd)) hα
      exact mul_le_mul (abs_exp_sub_one_le (mul_nonneg hα (Nat.cast_nonneg r)) harg)
        (le_trans (norm_entry_le_opNorm_d A v w) hNorm) (norm_nonneg _)
        (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hα (Nat.cast_nonneg r))))
    · simp only [hd, ↓reduceIte]
      have h0 : A v w = 0 := hRange v w (Nat.lt_of_not_ge hd)
      simp [Δ, Matrix.sub_apply, tiltDiag_conj_apply, h0]
  have hcard_modes : ∀ x : Site,
      ((Finset.univ.filter fun w : MajoranaIdx Λ k₀ => l1Dist x w.1.1.1 ≤ r).card : ℝ) ≤
        ((2 * r + 1 : ℕ) : ℝ) ^ 2 * (2 * k₀ : ℝ) := by
    intro x
    let S := Finset.univ.filter fun w : MajoranaIdx Λ k₀ => l1Dist x w.1.1.1 ≤ r
    let X : Finset Λ := (l1Ball Λ r x).attach.image fun y => (⟨y.1, (Finset.mem_filter.mp y.2).1⟩ : Λ)
    have hsub : S ⊆ (X ×ˢ (Finset.univ : Finset (Fin k₀))) ×ˢ (Finset.univ : Finset (Fin 2)) := by
      intro w hw
      have hdw : l1Dist x w.1.1.1 ≤ r := (Finset.mem_filter.mp hw).2
      have hmem : w.1.1.1 ∈ l1Ball Λ r x := Finset.mem_filter.mpr ⟨w.1.1.2, hdw⟩
      rw [Finset.mem_product, Finset.mem_product]
      exact ⟨⟨Finset.mem_image.mpr ⟨⟨w.1.1.1, hmem⟩, Finset.mem_attach _ _, rfl⟩,
        Finset.mem_univ _⟩, Finset.mem_univ _⟩
    have hle : S.card ≤ (l1Ball Λ r x).card * (k₀ * 2) := by
      calc S.card
          ≤ ((X ×ˢ (Finset.univ : Finset (Fin k₀))) ×ˢ (Finset.univ : Finset (Fin 2))).card :=
            Finset.card_le_card hsub
        _ = X.card * k₀ * 2 := by simp [Finset.card_product]
        _ = X.card * (k₀ * 2) := by ring
        _ ≤ (l1Ball Λ r x).attach.card * (k₀ * 2) :=
            Nat.mul_le_mul_right _ Finset.card_image_le
        _ = (l1Ball Λ r x).card * (k₀ * 2) := by simp
    have hle2 : S.card ≤ (2 * r + 1) ^ 2 * (2 * k₀) := by
      calc S.card ≤ (l1Ball Λ r x).card * (k₀ * 2) := hle
        _ ≤ (2 * r + 1) ^ 2 * (k₀ * 2) := Nat.mul_le_mul_right _ (card_l1Ball_le Λ r x)
        _ = (2 * r + 1) ^ 2 * (2 * k₀) := by ring
    exact_mod_cast hle2
  have hRow : ∀ v : MajoranaIdx Λ k₀, ∑ w : MajoranaIdx Λ k₀, ‖Δ v w‖ ≤ B := by
    intro v
    calc ∑ w : MajoranaIdx Λ k₀, ‖Δ v w‖
        ≤ ∑ w : MajoranaIdx Λ k₀,
            if l1Dist v.1.1.1 w.1.1.1 ≤ r then (Real.exp (α * (r : ℝ)) - 1) * M else 0 :=
          Finset.sum_le_sum fun w _ => hentry v w
      _ = ((Finset.univ.filter fun w : MajoranaIdx Λ k₀ => l1Dist v.1.1.1 w.1.1.1 ≤ r).card : ℝ) *
            ((Real.exp (α * (r : ℝ)) - 1) * M) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((2 * r + 1 : ℕ) : ℝ) ^ 2 * (2 * k₀ : ℝ)) * ((Real.exp (α * (r : ℝ)) - 1) * M) :=
          mul_le_mul_of_nonneg_right (hcard_modes v.1.1.1)
            (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hα (Nat.cast_nonneg r)))) hM)
      _ = B := by simp only [B]; ring
  have hCol : ∀ w : MajoranaIdx Λ k₀, ∑ v : MajoranaIdx Λ k₀, ‖Δ v w‖ ≤ B := by
    intro w
    calc ∑ v : MajoranaIdx Λ k₀, ‖Δ v w‖
        ≤ ∑ v : MajoranaIdx Λ k₀,
            if l1Dist w.1.1.1 v.1.1.1 ≤ r then (Real.exp (α * (r : ℝ)) - 1) * M else 0 :=
          Finset.sum_le_sum fun v _ => by rw [l1Dist_symm w.1.1.1 v.1.1.1]; exact hentry v w
      _ = ((Finset.univ.filter fun v : MajoranaIdx Λ k₀ => l1Dist w.1.1.1 v.1.1.1 ≤ r).card : ℝ) *
            ((Real.exp (α * (r : ℝ)) - 1) * M) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((2 * r + 1 : ℕ) : ℝ) ^ 2 * (2 * k₀ : ℝ)) * ((Real.exp (α * (r : ℝ)) - 1) * M) :=
          mul_le_mul_of_nonneg_right (hcard_modes w.1.1.1)
            (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hα (Nat.cast_nonneg r)))) hM)
      _ = B := by simp only [B]; ring
  have hres := schur_test_opNorm Δ B B hB0 hB0 hRow hCol
  rwa [Real.sqrt_mul_self hB0] at hres

/-- Uniform exponential decay for imaginary-time evolution `exp(-i s A₀)` on `|s| ≤ β / 2`. -/
theorem exp_imag_time_decay
    (k₀ r : ℕ) (β J : ℝ) (hβ : 0 < β) (hJ : 0 ≤ J) :
    ∃ C_E : ℝ, 0 < C_E ∧
      ∀ (T : Finset Site) (lam : ℝ) (sys : QuadraticMajoranaHam T k₀ r J lam)
        (s : ℝ), |s| ≤ β / 2 →
        ∀ a b : MajoranaIdx T k₀,
          ‖matExp ((-s : ℂ) • (Complex.I • sys.A₀.map Complex.ofReal)) a b‖ ≤
            C_E * Real.exp (-(l1Dist a.1.1.1 b.1.1.1 : ℝ)) := by
  let M₁ : ℝ := J + (Real.exp (r : ℝ) - 1) * (((2 * r + 1 : ℕ) : ℝ) ^ 2 * (2 * k₀ : ℝ) * J)
  refine ⟨Real.exp ((β / 2) * M₁), Real.exp_pos _, ?_⟩
  intro T lam sys s hs a b
  let A0C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ := sys.A₀.map Complex.ofReal
  have hRangeC : ∀ u v : MajoranaIdx T k₀, r < l1Dist u.1.1.1 v.1.1.1 → A0C u v = 0 := by
    intro u v hd
    simp [A0C, sys.hRange u v hd]
  have hTilt := tilted_range_matrix_perturbation_bound A0C hJ zero_le_one sys.hNorm hRangeC b
  simp only [one_mul] at hTilt
  have hDA_norm : opNorm (tiltDiag 1 b * A0C * tiltDiag (-1) b) ≤ M₁ := by
    have hsplit : tiltDiag 1 b * A0C * tiltDiag (-1) b =
        A0C + (tiltDiag 1 b * A0C * tiltDiag (-1) b - A0C) := by abel
    have htri : opNorm (A0C + (tiltDiag 1 b * A0C * tiltDiag (-1) b - A0C)) ≤
        opNorm A0C + opNorm (tiltDiag 1 b * A0C * tiltDiag (-1) b - A0C) :=
      norm_add_le A0C (tiltDiag 1 b * A0C * tiltDiag (-1) b - A0C)
    rw [← hsplit] at htri
    exact le_trans htri (add_le_add sys.hNorm hTilt)
  have hconj : tiltDiag 1 b * matExp ((-s : ℂ) • (Complex.I • A0C)) * tiltDiag (-1) b =
      matExp ((-s : ℂ) • (Complex.I • (tiltDiag 1 b * A0C * tiltDiag (-1) b))) := by
    rw [← tiltDiag_inv 1 b]
    unfold matExp
    rw [← Matrix.exp_conj _ _ (tiltDiag_isUnit 1 b)]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hnorm_arg : opNorm ((-s : ℂ) • (Complex.I • (tiltDiag 1 b * A0C * tiltDiag (-1) b))) ≤
      (β / 2) * M₁ := by
    change ‖(-s : ℂ) • (Complex.I • (tiltDiag 1 b * A0C * tiltDiag (-1) b))‖ ≤ (β / 2) * M₁
    rw [norm_smul, norm_smul, Complex.norm_I, one_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hM₁0 : 0 ≤ M₁ := by
      have h1 : 0 ≤ Real.exp (r : ℝ) - 1 := sub_nonneg.mpr (Real.one_le_exp (Nat.cast_nonneg r))
      positivity
    exact mul_le_mul hs hDA_norm (opNorm_nonneg _) (by positivity)
  have hDexp_norm : opNorm (tiltDiag 1 b * matExp ((-s : ℂ) • (Complex.I • A0C)) * tiltDiag (-1) b) ≤
      Real.exp ((β / 2) * M₁) := by
    rw [hconj]
    exact le_trans (opNorm_matExp_le _) (Real.exp_le_exp.mpr hnorm_arg)
  simpa using norm_entry_le_of_tiltDiag_opNorm 1 b _ hDexp_norm a

/-- Tilted perturbation bound for any exponentially decaying matrix `G` on `MajoranaIdx Λ k₀`. -/
theorem tilted_exp_decay_perturbation_bound
    {Λ : Finset Site} {k₀ : ℕ} {C_G α₁ α₂ : ℝ}
    (G : Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ)
    (hCG : 0 ≤ C_G) (hα₁ : 0 < α₁) (hα₂0 : 0 ≤ α₂) (hα₂ : α₂ ≤ α₁ / 2)
    (hDec : ∀ u v : MajoranaIdx Λ k₀, ‖G u v‖ ≤ C_G * Real.exp (-α₁ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)))
    (u₀ : MajoranaIdx Λ k₀) :
    opNorm (tiltDiag α₂ u₀ * G * tiltDiag (-α₂) u₀ - G) ≤
      C_G * (4 * α₂ / α₁) * (2 * k₀ : ℝ) * (2 / (1 - Real.exp (-(α₁ / 4)))) ^ 2 := by
  let Δ := tiltDiag α₂ u₀ * G * tiltDiag (-α₂) u₀ - G
  let B := C_G * (4 * α₂ / α₁) * (2 * k₀ : ℝ) * (2 / (1 - Real.exp (-(α₁ / 4)))) ^ 2
  have hB0 : 0 ≤ B := by
    have h1 : 0 < 1 - Real.exp (-(α₁ / 4)) := by
      have := Real.exp_lt_one_iff.mpr (show -(α₁ / 4) < 0 by linarith)
      linarith
    positivity
  have hxe : ∀ x : ℝ, 0 ≤ x → x * Real.exp (-(α₁ / 4) * x) ≤ 4 / α₁ := by
    intro x hx
    have h1 : (α₁ / 4) * x ≤ Real.exp ((α₁ / 4) * x) := by linarith [Real.add_one_le_exp ((α₁ / 4) * x)]
    have hpos : 0 < Real.exp ((α₁ / 4) * x) := Real.exp_pos _
    have hprod : x * Real.exp (-(α₁ / 4) * x) * Real.exp ((α₁ / 4) * x) = x := by
      rw [mul_assoc, ← Real.exp_add]; simp
    have h2 : (α₁ / 4) * (x * Real.exp (-(α₁ / 4) * x)) * Real.exp ((α₁ / 4) * x) ≤
        1 * Real.exp ((α₁ / 4) * x) := by
      calc (α₁ / 4) * (x * Real.exp (-(α₁ / 4) * x)) * Real.exp ((α₁ / 4) * x)
          = (α₁ / 4) * (x * Real.exp (-(α₁ / 4) * x) * Real.exp ((α₁ / 4) * x)) := by ring
        _ = (α₁ / 4) * x := by rw [hprod]
        _ ≤ 1 * Real.exp ((α₁ / 4) * x) := by rw [one_mul]; exact h1
    have h3 : (α₁ / 4) * (x * Real.exp (-(α₁ / 4) * x)) ≤ 1 := le_of_mul_le_mul_right h2 hpos
    rw [le_div_iff₀ hα₁]
    linarith
  have hentry : ∀ v w : MajoranaIdx Λ k₀,
      ‖Δ v w‖ ≤ C_G * (4 * α₂ / α₁) * Real.exp (-(α₁ / 4) * (l1Dist v.1.1.1 w.1.1.1 : ℝ)) := by
    intro v w
    set d : ℝ := (l1Dist v.1.1.1 w.1.1.1 : ℝ)
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    have hsub : Δ v w =
        ((Real.exp (α₂ * ((l1Dist v.1.1.1 u₀.1.1.1 : ℝ) - (l1Dist w.1.1.1 u₀.1.1.1 : ℝ))) - 1 : ℝ) : ℂ) *
          G v w := by
      simp only [Δ, Matrix.sub_apply, tiltDiag_conj_apply, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have harg : |α₂ * ((l1Dist v.1.1.1 u₀.1.1.1 : ℝ) - (l1Dist w.1.1.1 u₀.1.1.1 : ℝ))| ≤ α₂ * d := by
      rw [abs_mul, abs_of_nonneg hα₂0]
      exact mul_le_mul_of_nonneg_left (abs_sub_l1Dist_le v.1.1.1 w.1.1.1 u₀.1.1.1) hα₂0
    have hexp1 : |Real.exp (α₂ * ((l1Dist v.1.1.1 u₀.1.1.1 : ℝ) - (l1Dist w.1.1.1 u₀.1.1.1 : ℝ))) - 1| ≤
        α₂ * d * Real.exp (α₂ * d) := by
      calc |Real.exp (α₂ * ((l1Dist v.1.1.1 u₀.1.1.1 : ℝ) - (l1Dist w.1.1.1 u₀.1.1.1 : ℝ))) - 1|
          ≤ |α₂ * ((l1Dist v.1.1.1 u₀.1.1.1 : ℝ) - (l1Dist w.1.1.1 u₀.1.1.1 : ℝ))| *
              Real.exp |α₂ * ((l1Dist v.1.1.1 u₀.1.1.1 : ℝ) - (l1Dist w.1.1.1 u₀.1.1.1 : ℝ))| :=
            abs_exp_sub_one_le_mul_exp _
        _ ≤ (α₂ * d) * Real.exp (α₂ * d) :=
            mul_le_mul harg (Real.exp_le_exp.mpr harg) (le_of_lt (Real.exp_pos _)) (mul_nonneg hα₂0 hd0)
    have hexp_comb : Real.exp (α₂ * d) * Real.exp (-α₁ * d) ≤
        Real.exp (-(α₁ / 4) * d) * Real.exp (-(α₁ / 4) * d) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc |Real.exp (α₂ * ((l1Dist v.1.1.1 u₀.1.1.1 : ℝ) - (l1Dist w.1.1.1 u₀.1.1.1 : ℝ))) - 1| * ‖G v w‖
        ≤ (α₂ * d * Real.exp (α₂ * d)) * (C_G * Real.exp (-α₁ * d)) :=
          mul_le_mul hexp1 (hDec v w) (norm_nonneg _) (by positivity)
      _ = C_G * α₂ * d * (Real.exp (α₂ * d) * Real.exp (-α₁ * d)) := by ring
      _ ≤ C_G * α₂ * d * (Real.exp (-(α₁ / 4) * d) * Real.exp (-(α₁ / 4) * d)) :=
          mul_le_mul_of_nonneg_left hexp_comb (by positivity)
      _ = C_G * α₂ * (d * Real.exp (-(α₁ / 4) * d)) * Real.exp (-(α₁ / 4) * d) := by ring
      _ ≤ C_G * α₂ * (4 / α₁) * Real.exp (-(α₁ / 4) * d) := by
          gcongr
          exact hxe d hd0
      _ = C_G * (4 * α₂ / α₁) * Real.exp (-(α₁ / 4) * d) := by ring
  have hRow : ∀ v : MajoranaIdx Λ k₀, ∑ w : MajoranaIdx Λ k₀, ‖Δ v w‖ ≤ B := by
    intro v
    calc ∑ w : MajoranaIdx Λ k₀, ‖Δ v w‖
        ≤ ∑ w : MajoranaIdx Λ k₀,
            C_G * (4 * α₂ / α₁) * Real.exp (-(α₁ / 4) * (l1Dist v.1.1.1 w.1.1.1 : ℝ)) :=
          Finset.sum_le_sum fun w _ => hentry v w
      _ = C_G * (4 * α₂ / α₁) *
            ∑ w : MajoranaIdx Λ k₀, Real.exp (-(α₁ / 4) * (l1Dist v.1.1.1 w.1.1.1 : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ C_G * (4 * α₂ / α₁) * ((2 * k₀ : ℝ) * (2 / (1 - Real.exp (-(α₁ / 4)))) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_l1Dist_majorana_le Λ k₀ v.1.1.1 (by linarith))
            (by positivity)
      _ = B := by simp only [B]; ring
  have hCol : ∀ w : MajoranaIdx Λ k₀, ∑ v : MajoranaIdx Λ k₀, ‖Δ v w‖ ≤ B := by
    intro w
    calc ∑ v : MajoranaIdx Λ k₀, ‖Δ v w‖
        ≤ ∑ v : MajoranaIdx Λ k₀,
            C_G * (4 * α₂ / α₁) * Real.exp (-(α₁ / 4) * (l1Dist w.1.1.1 v.1.1.1 : ℝ)) :=
          Finset.sum_le_sum fun v _ => by rw [l1Dist_symm w.1.1.1 v.1.1.1]; exact hentry v w
      _ = C_G * (4 * α₂ / α₁) *
            ∑ v : MajoranaIdx Λ k₀, Real.exp (-(α₁ / 4) * (l1Dist w.1.1.1 v.1.1.1 : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ C_G * (4 * α₂ / α₁) * ((2 * k₀ : ℝ) * (2 / (1 - Real.exp (-(α₁ / 4)))) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_l1Dist_majorana_le Λ k₀ w.1.1.1 (by linarith))
            (by positivity)
      _ = B := by simp only [B]; ring
  have hres := schur_test_opNorm Δ B B hB0 hB0 hRow hCol
  rwa [Real.sqrt_mul_self hB0] at hres

/-! ### 4. Spectral norm helpers for Hermitian matrices -/

private lemma hermitian_eigenvalue_le_opNorm {κ : Type*} [Fintype κ] [DecidableEq κ]
    {H : Matrix κ κ ℂ} (hH : H.IsHermitian) (i : κ) :
    |hH.eigenvalues i| ≤ opNorm H := by
  let eb := hH.eigenvectorBasis i
  have heb_norm : ‖eb‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  let LH : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ :=
    (Matrix.toEuclideanLin H).toContinuousLinearMap
  have hLH : LH eb = (hH.eigenvalues i : ℂ) • eb := by
    ext k; exact congrFun (hH.mulVec_eigenvectorBasis i) k
  have hle := ContinuousLinearMap.le_opNorm LH eb
  have hnormH : ‖LH‖ = opNorm H := by
    change ‖(Matrix.toEuclideanLin H).toContinuousLinearMap‖ = ‖H‖
    rw [Matrix.l2_opNorm_def]; rfl
  rw [hLH, norm_smul, Complex.norm_real, Real.norm_eq_abs, heb_norm, mul_one, hnormH, mul_one] at hle
  exact hle

private lemma opNorm_unitary_le_one_dec {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix κ κ ℂ} (hUU : Uᴴ * U = 1) : opNorm U ≤ 1 := by
  change ‖U‖ ≤ 1
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have hsq : ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) U) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hnorm_v : ∀ v : κ → ℂ, ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := fun v => by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
      apply Finset.sum_congr rfl; intro i _; rw [Complex.conj_mul']; push_cast; rfl
    have heq : ((∑ i, ‖(U *ᵥ x.ofLp) i‖ ^ 2 : ℝ) : ℂ) = ((∑ i, ‖x.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
      rw [hnorm_v, hnorm_v]
      have h1 : star x.ofLp ⬝ᵥ ((Uᴴ * U) *ᵥ x.ofLp) = star (U *ᵥ x.ofLp) ⬝ᵥ (U *ᵥ x.ofLp) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
      rw [← h1, hUU, Matrix.one_mulVec]
    exact_mod_cast heq
  nlinarith [norm_nonneg (((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) U) x), norm_nonneg x]

private lemma opNorm_unitary_conj_real_diag_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix κ κ ℂ} (hUU : Uᴴ * U = 1) (d : κ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i, |d i| ≤ C) :
    opNorm (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) ≤ C := by
  have hU1 : opNorm U ≤ 1 := opNorm_unitary_le_one_dec hUU
  have hD : opNorm (Matrix.diagonal (fun i => (d i : ℂ))) ≤ C := by
    have hrow : ∀ i : κ, ∑ j : κ, ‖Matrix.diagonal (fun k => (d k : ℂ)) i j‖ ≤ C := by
      intro i
      rw [Finset.sum_eq_single i]
      · simpa [Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs] using hd i
      · intro j _ hne; simp [Matrix.diagonal_apply_ne _ (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcol : ∀ j : κ, ∑ i : κ, ‖Matrix.diagonal (fun k => (d k : ℂ)) i j‖ ≤ C := by
      intro j
      rw [Finset.sum_eq_single j]
      · simpa [Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs] using hd j
      · intro i _ hne; simp [Matrix.diagonal_apply_ne _ hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h := schur_test_opNorm (Matrix.diagonal (fun i => (d i : ℂ))) C C hC hC hrow hcol
    rwa [Real.sqrt_mul_self hC] at h
  have hD0 : 0 ≤ opNorm (Matrix.diagonal (fun i => (d i : ℂ))) := opNorm_nonneg _
  have hU0 : 0 ≤ opNorm U := opNorm_nonneg _
  have hUh : opNorm Uᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact hU1
  calc opNorm (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ)
      ≤ opNorm (U * Matrix.diagonal (fun i => (d i : ℂ))) * opNorm Uᴴ := opNorm_mul_le _ _
    _ ≤ (opNorm U * opNorm (Matrix.diagonal (fun i => (d i : ℂ)))) * opNorm Uᴴ :=
        mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
    _ ≤ (1 * C) * 1 := mul_le_mul (mul_le_mul hU1 hD hD0 zero_le_one) hUh (opNorm_nonneg _) (by positivity)
    _ = C := by ring

lemma hermitian_matExp_neg_spectral {κ : Type*} [Fintype κ] [DecidableEq κ]
    {H : Matrix κ κ ℂ} (hH : H.IsHermitian) :
    let U : Matrix κ κ ℂ := (hH.eigenvectorUnitary : Matrix κ κ ℂ)
    matExp (-H) = U * Matrix.diagonal (fun i => (Real.exp (-hH.eigenvalues i) : ℂ)) * Uᴴ := by
  intro U
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one
      (by rw [← Matrix.det_mul, hUU', Matrix.det_one]))
  have hU_inv : U⁻¹ = Uᴴ := by
    have hu : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU_unit
    calc U⁻¹ = U⁻¹ * (U * Uᴴ) := by rw [hUU', Matrix.mul_one]
      _ = (U⁻¹ * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = Uᴴ := by rw [Matrix.nonsing_inv_mul U hu, Matrix.one_mul]
  have hspec : H = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  have hneg : -H = U * Matrix.diagonal (fun i => ((-hH.eigenvalues i : ℝ) : ℂ)) * U⁻¹ := by
    rw [hU_inv]; conv_lhs => rw [hspec]
    rw [← Matrix.neg_mul, ← Matrix.mul_neg]
    congr 2; ext i j
    simp only [Matrix.diagonal_apply, Matrix.neg_apply, Complex.ofReal_neg]
    split_ifs <;> simp
  unfold matExp
  rw [hneg, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, hU_inv]
  congr 2; ext i j; simp only [Matrix.diagonal_apply]
  split_ifs
  · change (Pi.evalRingHom (fun _ : κ => ℂ) i) (NormedSpace.exp (fun k => ((-hH.eigenvalues k : ℝ) : ℂ))) = _
    rw [NormedSpace.map_exp (Pi.evalRingHom (fun _ => ℂ) i) (continuous_apply i),
      Pi.evalRingHom_apply, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  · rfl

lemma spectral_opNorm_B0_and_GTT {κ : Type*} [Fintype κ] [DecidableEq κ]
    {H : Matrix κ κ ℂ} {M : ℝ} (hH : H.IsHermitian) (hM0 : 0 ≤ M) (hHnorm : opNorm H ≤ M) :
    let E := matExp (-H)
    let cM := 1 + Real.exp M
    IsUnit (1 + E).det ∧
    opNorm (1 - ((cM⁻¹ : ℝ) : ℂ) • (1 + E)) ≤ 1 - cM⁻¹ ∧
    opNorm ((2 : ℂ) • (1 + E)⁻¹ - 1) ≤ Real.tanh (M / 2) := by
  intro E cM
  have hcM_pos : 0 < cM := by positivity
  let U : Matrix κ κ ℂ := (hH.eigenvectorUnitary : Matrix κ κ ℂ)
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hE_spec : E = U * Matrix.diagonal (fun i => (Real.exp (-hH.eigenvalues i) : ℂ)) * Uᴴ :=
    hermitian_matExp_neg_spectral hH
  have h1_eq : (1 : Matrix κ κ ℂ) = U * 1 * Uᴴ := by rw [Matrix.mul_one, hUU']
  have h1E_spec : 1 + E =
      U * Matrix.diagonal (fun i => ((1 + Real.exp (-hH.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
    calc 1 + E
        = U * (1 : Matrix κ κ ℂ) * Uᴴ + U * Matrix.diagonal (fun i => (Real.exp (-hH.eigenvalues i) : ℂ)) * Uᴴ := by
          rw [hE_spec]; congr 1
      _ = U * (1 + Matrix.diagonal (fun i => (Real.exp (-hH.eigenvalues i) : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_add, Matrix.add_mul]
      _ = U * Matrix.diagonal (fun i => ((1 + Real.exp (-hH.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
          congr 2; ext i j
          simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, Complex.ofReal_add, Complex.ofReal_one]
          split_ifs <;> simp
  let R := U * Matrix.diagonal (fun i => (((1 + Real.exp (-hH.eigenvalues i))⁻¹ : ℝ) : ℂ)) * Uᴴ
  have h1ER : (1 + E) * R = 1 := by
    rw [h1E_spec]
    calc U * Matrix.diagonal (fun i => ((1 + Real.exp (-hH.eigenvalues i) : ℝ) : ℂ)) * Uᴴ * R
        = U * (Matrix.diagonal (fun i => ((1 + Real.exp (-hH.eigenvalues i) : ℝ) : ℂ)) *
          Matrix.diagonal (fun i => (((1 + Real.exp (-hH.eigenvalues i))⁻¹ : ℝ) : ℂ))) * Uᴴ := by
          simp only [R, Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
      _ = U * 1 * Uᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with h
          · subst h
            rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
          · rfl
      _ = 1 := by rw [Matrix.mul_one, hUU']
  have h1E_det : IsUnit (1 + E).det :=
    isUnit_iff_exists_inv.mpr ⟨R.det, by rw [← Matrix.det_mul, h1ER, Matrix.det_one]⟩
  have h1E_inv : (1 + E)⁻¹ = R := by
    calc (1 + E)⁻¹ = (1 + E)⁻¹ * ((1 + E) * R) := by rw [h1ER, Matrix.mul_one]
      _ = ((1 + E)⁻¹ * (1 + E)) * R := by rw [Matrix.mul_assoc]
      _ = R := by rw [Matrix.nonsing_inv_mul _ h1E_det, Matrix.one_mul]
  refine ⟨h1E_det, ?_, ?_⟩
  · have hB_spec : 1 - ((cM⁻¹ : ℝ) : ℂ) • (1 + E) =
        U * Matrix.diagonal (fun i => ((1 - cM⁻¹ * (1 + Real.exp (-hH.eigenvalues i)) : ℝ) : ℂ)) * Uᴴ := by
      calc 1 - ((cM⁻¹ : ℝ) : ℂ) • (1 + E)
          = U * (1 : Matrix κ κ ℂ) * Uᴴ - ((cM⁻¹ : ℝ) : ℂ) • (U * Matrix.diagonal (fun i => ((1 + Real.exp (-hH.eigenvalues i) : ℝ) : ℂ)) * Uᴴ) := by
            rw [h1E_spec]; congr 1
        _ = U * (1 - ((cM⁻¹ : ℝ) : ℂ) • Matrix.diagonal (fun i => ((1 + Real.exp (-hH.eigenvalues i) : ℝ) : ℂ))) * Uᴴ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = U * Matrix.diagonal (fun i => ((1 - cM⁻¹ * (1 + Real.exp (-hH.eigenvalues i)) : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext i j
            simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
            split_ifs <;> push_cast <;> ring
    rw [hB_spec]
    have h1mc : 0 ≤ 1 - cM⁻¹ := by
      rw [sub_nonneg, inv_le_one₀ hcM_pos]; linarith [Real.one_le_exp hM0]
    apply opNorm_unitary_conj_real_diag_le hUU _ h1mc
    intro i
    have heig : |hH.eigenvalues i| ≤ M := le_trans (hermitian_eigenvalue_le_opNorm hH i) hHnorm
    have hexp_le : Real.exp (-hH.eigenvalues i) ≤ Real.exp M :=
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp heig).1])
    have hnn : 0 ≤ 1 - cM⁻¹ * (1 + Real.exp (-hH.eigenvalues i)) := by
      have : cM⁻¹ * (1 + Real.exp (-hH.eigenvalues i)) ≤ cM⁻¹ * cM :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [inv_mul_cancel₀ (ne_of_gt hcM_pos)] at this; linarith
    rw [abs_of_nonneg hnn]
    have : cM⁻¹ * 1 ≤ cM⁻¹ * (1 + Real.exp (-hH.eigenvalues i)) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-hH.eigenvalues i)]) (by positivity)
    linarith
  · have hG_spec : (2 : ℂ) • (1 + E)⁻¹ - 1 =
        U * Matrix.diagonal (fun i => ((2 * (1 + Real.exp (-hH.eigenvalues i))⁻¹ - 1 : ℝ) : ℂ)) * Uᴴ := by
      calc (2 : ℂ) • (1 + E)⁻¹ - 1
          = (2 : ℂ) • (U * Matrix.diagonal (fun i => (((1 + Real.exp (-hH.eigenvalues i))⁻¹ : ℝ) : ℂ)) * Uᴴ) - U * 1 * Uᴴ := by
            rw [h1E_inv, ← h1_eq]
        _ = U * ((2 : ℂ) • Matrix.diagonal (fun i => (((1 + Real.exp (-hH.eigenvalues i))⁻¹ : ℝ) : ℂ)) - 1) * Uᴴ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = U * Matrix.diagonal (fun i => ((2 * (1 + Real.exp (-hH.eigenvalues i))⁻¹ - 1 : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext i j
            simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
            split_ifs <;> push_cast <;> ring
    rw [hG_spec]
    have htanh0 : 0 ≤ Real.tanh (M / 2) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      exact div_nonneg (by linarith [Real.exp_le_exp.mpr (by linarith : -(M / 2) ≤ M / 2)]) (by positivity)
    apply opNorm_unitary_conj_real_diag_le hUU _ htanh0
    intro i
    have heig : |hH.eigenvalues i| ≤ M := le_trans (hermitian_eigenvalue_le_opNorm hH i) hHnorm
    have ha_eq : Real.tanh (M / 2) = 2 * (1 + Real.exp (-M))⁻¹ - 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hp1 : 0 < 1 + Real.exp (-M) := by positivity
      have hp2 : 0 < Real.exp (M / 2) + Real.exp (-(M / 2)) := by positivity
      rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
      field_simp [ne_of_gt hp1, ne_of_gt hp2]
      have hmul : Real.exp (M / 2) * Real.exp (-M) = Real.exp (-(M / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [hmul]
    rw [ha_eq, abs_le]
    have hlo : -M ≤ hH.eigenvalues i := (abs_le.mp heig).1
    have hhi : hH.eigenvalues i ≤ M := (abs_le.mp heig).2
    have hpM : 0 < 1 + Real.exp (-M) := by positivity
    have hp_i : 0 < 1 + Real.exp (-hH.eigenvalues i) := by positivity
    constructor
    · have hexp_le : Real.exp (-hH.eigenvalues i) ≤ Real.exp M := Real.exp_le_exp.mpr (by linarith)
      have hinv_ge : (1 + Real.exp M)⁻¹ ≤ (1 + Real.exp (-hH.eigenvalues i))⁻¹ :=
        inv_anti₀ hp_i (by linarith)
      have hsum1 : (1 + Real.exp (-M))⁻¹ + (1 + Real.exp M)⁻¹ = 1 := by
        have hprod : Real.exp (-M) * Real.exp M = 1 := by rw [← Real.exp_add]; simp
        have hpM2 : 0 < 1 + Real.exp M := by positivity
        field_simp [ne_of_gt hpM, ne_of_gt hpM2]; linarith
      linarith
    · have hexp_ge : Real.exp (-M) ≤ Real.exp (-hH.eigenvalues i) := Real.exp_le_exp.mpr (by linarith)
      have hinv_le : (1 + Real.exp (-hH.eigenvalues i))⁻¹ ≤ (1 + Real.exp (-M))⁻¹ :=
        inv_anti₀ hpM (by linarith)
      linarith

/-! ### 5. Power series for `(1 - G^2)^{-1/2}` -/

/-- Binomial coefficients `c_n = (2n)! / (4^n (n!)^2)` of `(1 - t)^{-1/2} = ∑_{n ≥ 0} c_n t^n`. -/
noncomputable def invSqrtCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => invSqrtCoeff n * ((2 * n + 1 : ℝ) / (2 * n + 2 : ℝ))

lemma invSqrtCoeff_bounds : ∀ n : ℕ, 0 < invSqrtCoeff n ∧ invSqrtCoeff n ≤ 1
  | 0 => ⟨by norm_num [invSqrtCoeff], by norm_num [invSqrtCoeff]⟩
  | n + 1 => by
    obtain ⟨hpos, hle⟩ := invSqrtCoeff_bounds n
    have hfrac_pos : 0 < (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) := by positivity
    have hfrac_le : (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    refine ⟨mul_pos hpos hfrac_pos, ?_⟩
    simpa [invSqrtCoeff] using mul_le_mul hle hfrac_le (le_of_lt hfrac_pos) zero_le_one

private lemma summable_invSqrtCoeff_pow {t : ℝ} (ht : |t| < 1) :
    Summable (fun n : ℕ => invSqrtCoeff n * t ^ n) := by
  have hgeom : Summable (fun n : ℕ => |t| ^ n) :=
    summable_geometric_of_lt_one (abs_nonneg t) ht
  refine Summable.of_norm_bounded hgeom fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (invSqrtCoeff_bounds n).1, abs_pow]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg t) n) (invSqrtCoeff_bounds n).2

private lemma hasDerivAt_invSqrtSeries {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (fun s : ℝ => ∑' n : ℕ, invSqrtCoeff n * s ^ n)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * t ^ n) t := by
  let r : ℝ := (|t| + 1) / 2
  have htr : |t| < r := by simp only [r]; linarith
  have hr1 : r < 1 := by simp only [r]; linarith
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg t) htr
  let δ : ℝ := (r - |t|) / 2
  have hδ0 : 0 < δ := by simp only [δ]; linarith
  have hsum_d : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * t ^ n) := by
    have hdom : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ n) := by
      let q : ℝ := (r + 1) / 2
      have hq1 : q < 1 := by simp only [q]; linarith
      have hrq : r < q := by simp only [q]; linarith
      have hε : 0 < q / r - 1 := by rw [sub_pos, one_lt_div hr0]; exact hrq
      have hdom' : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n ≤ (1 + (q / r - 1)⁻¹) * q ^ n := by
        intro n
        have hbern : 1 + (n : ℝ) * (q / r - 1) ≤ (q / r) ^ n := by
          have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ q / r - 1) n
          simpa [add_sub_cancel] using this
        have hn : ((n + 1 : ℕ) : ℝ) ≤ (1 + (q / r - 1)⁻¹) * (q / r) ^ n := by
          have h1 : (n : ℝ) ≤ (q / r - 1)⁻¹ * (q / r) ^ n := by
            rw [inv_mul_eq_div, le_div_iff₀ hε]; linarith
          have h2 : (1 : ℝ) ≤ (q / r) ^ n := one_le_pow₀ (by linarith)
          push_cast; nlinarith
        calc ((n + 1 : ℕ) : ℝ) * r ^ n
            ≤ ((1 + (q / r - 1)⁻¹) * (q / r) ^ n) * r ^ n :=
              mul_le_mul_of_nonneg_right hn (pow_nonneg (le_of_lt hr0) n)
          _ = (1 + (q / r - 1)⁻¹) * ((q / r) * r) ^ n := by rw [mul_assoc, ← mul_pow]
          _ = (1 + (q / r - 1)⁻¹) * q ^ n := by rw [div_mul_cancel₀ _ (ne_of_gt hr0)]
      exact Summable.of_nonneg_of_le (fun n => by positivity) hdom'
        ((summable_geometric_of_lt_one (by positivity) hq1).mul_left _)
    refine Summable.of_norm_bounded hdom fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (invSqrtCoeff_bounds _).1, abs_pow]
    calc ((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * |t| ^ n
        ≤ ((n + 1 : ℕ) : ℝ) * 1 * r ^ n :=
          mul_le_mul (mul_le_mul_of_nonneg_left (invSqrtCoeff_bounds _).2 (Nat.cast_nonneg _))
            (pow_le_pow_left₀ (abs_nonneg t) (le_of_lt htr) n) (by positivity) (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) * r ^ n := by ring
  have hsum_sq : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ n) := by
    let q : ℝ := (r + 1) / 2
    have hq1 : q < 1 := by simp only [q]; linarith
    have hrq : r < q := by simp only [q]; linarith
    have hε : 0 < Real.sqrt (q / r) - 1 := by
      rw [sub_pos, Real.lt_sqrt zero_le_one, one_pow, one_lt_div hr0]; exact hrq
    have hdom : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ n ≤ (1 + (Real.sqrt (q / r) - 1)⁻¹) ^ 2 * q ^ n := by
      intro n
      have hbern : 1 + (n : ℝ) * (Real.sqrt (q / r) - 1) ≤ (Real.sqrt (q / r)) ^ n := by
        have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ Real.sqrt (q / r) - 1) n
        simpa [add_sub_cancel] using this
      have hn : ((n + 1 : ℕ) : ℝ) ≤ (1 + (Real.sqrt (q / r) - 1)⁻¹) * (Real.sqrt (q / r)) ^ n := by
        have h1 : (n : ℝ) ≤ (Real.sqrt (q / r) - 1)⁻¹ * (Real.sqrt (q / r)) ^ n := by
          rw [inv_mul_eq_div, le_div_iff₀ hε]; linarith
        have h2 : (1 : ℝ) ≤ (Real.sqrt (q / r)) ^ n := one_le_pow₀ (by linarith)
        push_cast; nlinarith
      have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (1 + (Real.sqrt (q / r) - 1)⁻¹) ^ 2 * (q / r) ^ n := by
        calc ((n + 1 : ℕ) : ℝ) ^ 2
            ≤ ((1 + (Real.sqrt (q / r) - 1)⁻¹) * (Real.sqrt (q / r)) ^ n) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2
          _ = (1 + (Real.sqrt (q / r) - 1)⁻¹) ^ 2 * ((Real.sqrt (q / r)) ^ 2) ^ n := by
              rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
          _ = (1 + (Real.sqrt (q / r) - 1)⁻¹) ^ 2 * (q / r) ^ n := by
              rw [Real.sq_sqrt (by positivity)]
      calc ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ n
          ≤ ((1 + (Real.sqrt (q / r) - 1)⁻¹) ^ 2 * (q / r) ^ n) * r ^ n :=
            mul_le_mul_of_nonneg_right hsq (pow_nonneg (le_of_lt hr0) n)
        _ = (1 + (Real.sqrt (q / r) - 1)⁻¹) ^ 2 * ((q / r) * r) ^ n := by rw [mul_assoc, ← mul_pow]
        _ = (1 + (Real.sqrt (q / r) - 1)⁻¹) ^ 2 * q ^ n := by rw [div_mul_cancel₀ _ (ne_of_gt hr0)]
    exact Summable.of_nonneg_of_le (fun n => by positivity) hdom
      ((summable_geometric_of_lt_one (by positivity) hq1).mul_left _)
  let M : ℝ := r⁻¹ * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ n
  rw [hasDerivAt_iff_tendsto_slope]
  have hsub_zero : Filter.Tendsto (fun s : ℝ => |s - t|) (nhdsWithin t {t}ᶜ) (nhds 0) := by
    have hcont : ContinuousAt (fun s : ℝ => |s - t|) t :=
      (continuous_id.sub (continuous_const (y := t))).abs.continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have htend : Filter.Tendsto
      (fun s : ℝ => (s - t)⁻¹ * ((∑' n : ℕ, invSqrtCoeff n * s ^ n) -
        (∑' n : ℕ, invSqrtCoeff n * t ^ n) -
        (s - t) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * t ^ n)))
      (nhdsWithin t {t}ᶜ) (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hsub_zero.mul_const M)
    have hev : ∀ᶠ s in nhdsWithin t {t}ᶜ, |s - t| ≤ δ :=
      hsub_zero.eventually (Iic_mem_nhds hδ0)
    filter_upwards [hev, self_mem_nhdsWithin] with s hs hne
    have hs_r : |s| ≤ r := by
      have htri : |s| ≤ |s - t| + |t| := by simpa using abs_add_le (s - t) t
      simp only [δ] at hs
      linarith
    have ht_r : |t| ≤ r := le_of_lt htr
    have hsum_s := summable_invSqrtCoeff_pow (lt_of_le_of_lt hs_r hr1)
    have hsum_t := summable_invSqrtCoeff_pow ht
    have hsplit_s := hsum_s.tsum_eq_zero_add
    have hsplit_t := hsum_t.tsum_eq_zero_add
    have hsum_s1 : Summable (fun n : ℕ => invSqrtCoeff (n + 1) * s ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr hsum_s
    have hsum_t1 : Summable (fun n : ℕ => invSqrtCoeff (n + 1) * t ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr hsum_t
    have hsum_sd : Summable (fun n : ℕ => (s - t) * (((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * t ^ n)) :=
      hsum_d.mul_left (s - t)
    have hcomb :
        (∑' n : ℕ, invSqrtCoeff n * s ^ n) - (∑' n : ℕ, invSqrtCoeff n * t ^ n) -
          (s - t) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * t ^ n) =
        ∑' n : ℕ, invSqrtCoeff (n + 1) *
          (s ^ (n + 1) - t ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * (s - t) * t ^ n) := by
      rw [hsplit_s, hsplit_t, ← tsum_mul_left]
      simp only [pow_zero, mul_one, add_sub_add_left_eq_sub]
      rw [← hsum_s1.tsum_sub hsum_t1, ← (hsum_s1.sub hsum_t1).tsum_sub hsum_sd]
      refine tsum_congr fun n => by ring
    have hterm_rem : ∀ n : ℕ,
        |invSqrtCoeff (n + 1) * (s ^ (n + 1) - t ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * (s - t) * t ^ n)| ≤
        |s - t| ^ 2 * (r⁻¹ * (((n + 1 : ℕ) : ℝ) ^ 2 * r ^ n)) := by
      intro n
      have hdiff : s ^ (n + 1) - t ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * (s - t) * t ^ n =
          (s - t) * ∑ j ∈ Finset.range (n + 1), (s ^ j - t ^ j) * t ^ (n - j) := by
        have h1 : s ^ (n + 1) - t ^ (n + 1) = (s - t) * ∑ j ∈ Finset.range (n + 1), s ^ j * t ^ (n - j) := by
          rw [mul_comm]; simpa [Nat.add_sub_cancel] using (geom_sum₂_mul s t (n + 1)).symm
        have h2 : ((n + 1 : ℕ) : ℝ) * t ^ n = ∑ j ∈ Finset.range (n + 1), t ^ j * t ^ (n - j) := by
          have hc : ∀ j ∈ Finset.range (n + 1), t ^ j * t ^ (n - j) = t ^ n := fun j hj => by
            rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [h1, show ((n + 1 : ℕ) : ℝ) * (s - t) * t ^ n = (s - t) * (((n + 1 : ℕ) : ℝ) * t ^ n) by ring,
          h2, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; apply Finset.sum_congr rfl; intro j _; ring
      have hinner : ∀ j ∈ Finset.range (n + 1),
          |(s ^ j - t ^ j) * t ^ (n - j)| ≤ |s - t| * ((n + 1 : ℕ) : ℝ) * (r⁻¹ * r ^ n) := by
        intro j hj
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rcases j with _ | j
        · simp; positivity
        · have hdj : s ^ (j + 1) - t ^ (j + 1) =
              (s - t) * ∑ i ∈ Finset.range (j + 1), s ^ i * t ^ (j - i) := by
            rw [mul_comm]; simpa [Nat.add_sub_cancel] using (geom_sum₂_mul s t (j + 1)).symm
          rw [abs_mul, hdj, abs_mul, abs_pow]
          have hsum_j : |∑ i ∈ Finset.range (j + 1), s ^ i * t ^ (j - i)| ≤
              ((j + 1 : ℕ) : ℝ) * r ^ j := by
            calc |∑ i ∈ Finset.range (j + 1), s ^ i * t ^ (j - i)|
                ≤ ∑ i ∈ Finset.range (j + 1), |s ^ i * t ^ (j - i)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _i ∈ Finset.range (j + 1), r ^ j := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                  rw [abs_mul, abs_pow, abs_pow]
                  calc |s| ^ i * |t| ^ (j - i)
                      ≤ r ^ i * r ^ (j - i) :=
                        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs_r i)
                          (pow_le_pow_left₀ (abs_nonneg _) ht_r (j - i)) (by positivity) (by positivity)
                    _ = r ^ j := by rw [← pow_add, Nat.add_sub_of_le hij]
              _ = ((j + 1 : ℕ) : ℝ) * r ^ j := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hpow_r : r ^ j * r ^ (n - (j + 1)) = r⁻¹ * r ^ n := by
            rw [← pow_add]
            have hidx : j + (n - (j + 1)) + 1 = n := by omega
            have hmul : r * r ^ (j + (n - (j + 1))) = r ^ n := by
              rw [← pow_succ', hidx]
            rw [← hmul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hr0), one_mul]
          have hj_le : ((j + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ n + 1)
          calc |s - t| * |∑ i ∈ Finset.range (j + 1), s ^ i * t ^ (j - i)| * |t| ^ (n - (j + 1))
              ≤ |s - t| * (((j + 1 : ℕ) : ℝ) * r ^ j) * r ^ (n - (j + 1)) := by
                gcongr
            _ = |s - t| * ((j + 1 : ℕ) : ℝ) * (r ^ j * r ^ (n - (j + 1))) := by ring
            _ = |s - t| * ((j + 1 : ℕ) : ℝ) * (r⁻¹ * r ^ n) := by rw [hpow_r]
            _ ≤ |s - t| * ((n + 1 : ℕ) : ℝ) * (r⁻¹ * r ^ n) := by gcongr
      rw [abs_mul, abs_of_pos (invSqrtCoeff_bounds _).1]
      have h1 : |s ^ (n + 1) - t ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * (s - t) * t ^ n| ≤
          |s - t| ^ 2 * (r⁻¹ * (((n + 1 : ℕ) : ℝ) ^ 2 * r ^ n)) := by
        rw [hdiff, abs_mul]
        calc |s - t| * |∑ j ∈ Finset.range (n + 1), (s ^ j - t ^ j) * t ^ (n - j)|
            ≤ |s - t| * ∑ j ∈ Finset.range (n + 1), |(s ^ j - t ^ j) * t ^ (n - j)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
          _ ≤ |s - t| * ∑ _j ∈ Finset.range (n + 1), (|s - t| * ((n + 1 : ℕ) : ℝ) * (r⁻¹ * r ^ n)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (abs_nonneg _)
          _ = |s - t| ^ 2 * (r⁻¹ * (((n + 1 : ℕ) : ℝ) ^ 2 * r ^ n)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (invSqrtCoeff_bounds _).2) h1
    have hsum_rem : Summable (fun n : ℕ => invSqrtCoeff (n + 1) *
        (s ^ (n + 1) - t ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * (s - t) * t ^ n)) :=
      ((hsum_s1.sub hsum_t1).sub hsum_sd).congr fun n => by ring
    have hsum_dom : Summable (fun n : ℕ => |s - t| ^ 2 * (r⁻¹ * (((n + 1 : ℕ) : ℝ) ^ 2 * r ^ n))) :=
      (hsum_sq.mul_left r⁻¹).mul_left (|s - t| ^ 2)
    rw [hcomb, Real.norm_eq_abs, abs_mul, abs_inv]
    have hst_ne : |s - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
    calc |s - t|⁻¹ * |∑' n : ℕ, invSqrtCoeff (n + 1) *
            (s ^ (n + 1) - t ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * (s - t) * t ^ n)|
        ≤ |s - t|⁻¹ * ∑' n : ℕ, |invSqrtCoeff (n + 1) *
            (s ^ (n + 1) - t ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * (s - t) * t ^ n)| :=
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_rem.norm)
            (by positivity)
      _ ≤ |s - t|⁻¹ * ∑' n : ℕ, |s - t| ^ 2 * (r⁻¹ * (((n + 1 : ℕ) : ℝ) ^ 2 * r ^ n)) :=
          mul_le_mul_of_nonneg_left
            (Summable.tsum_le_tsum hterm_rem (by simpa [Real.norm_eq_abs] using hsum_rem.norm) hsum_dom)
            (by positivity)
      _ = |s - t|⁻¹ * (|s - t| ^ 2 * M) := by rw [tsum_mul_left, tsum_mul_left]
      _ = |s - t| * M := by field_simp [hst_ne]
  have hfinal := htend.add_const (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * t ^ n)
  rw [zero_add] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hne
  have hst : s - t ≠ 0 := sub_ne_zero.mpr hne
  rw [slope_def_field]
  field_simp [hst]
  ring

private lemma invSqrtSeries_eq_inv_sqrt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∑' n : ℕ, invSqrtCoeff n * t ^ n = (Real.sqrt (1 - t))⁻¹ := by
  let g : ℝ → ℝ := fun s => ∑' n : ℕ, invSqrtCoeff n * s ^ n
  let h : ℝ → ℝ := fun s => (1 - s) * (g s * g s)
  have hh_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt h 0 s := by
    intro s hs
    have hs_abs : |s| < 1 := by rw [abs_of_nonneg hs.1]; exact lt_of_le_of_lt hs.2 ht1
    have hg := hasDerivAt_invSqrtSeries hs_abs
    have h1ms : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := by
      have h1 : HasDerivAt (fun u : ℝ => (1 : ℝ) + (-u)) (-1) s := by
        simpa using (hasDerivAt_id s).neg.const_add (1 : ℝ)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by ring)
    have hsq : HasDerivAt (fun u : ℝ => g u * g u)
        (2 * g s * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * s ^ n)) s := by
      have h2 := hg.mul hg
      have heq : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * s ^ n) * g s +
          g s * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * s ^ n) =
          2 * g s * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * s ^ n) := by ring
      rwa [heq] at h2
    have hprod := h1ms.mul hsq
    have hode : 2 * (1 - s) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * s ^ n) = g s := by
      have hsum_d : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * s ^ n) := by
        let r : ℝ := (|s| + 1) / 2
        have hsr : |s| < r := by simp only [r]; linarith
        have hr1 : r < 1 := by simp only [r]; linarith
        have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg s) hsr
        let q : ℝ := (r + 1) / 2
        have hq1 : q < 1 := by simp only [q]; linarith
        have hε : 0 < q / r - 1 := by rw [sub_pos, one_lt_div hr0]; simp only [q]; linarith
        have hdom : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ n) := by
          refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
            ((summable_geometric_of_lt_one (by positivity) hq1).mul_left (1 + (q / r - 1)⁻¹))
          have hbern : 1 + (n : ℝ) * (q / r - 1) ≤ (q / r) ^ n := by
            have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ q / r - 1) n
            simpa [add_sub_cancel] using this
          have hn : ((n + 1 : ℕ) : ℝ) ≤ (1 + (q / r - 1)⁻¹) * (q / r) ^ n := by
            have h1 : (n : ℝ) ≤ (q / r - 1)⁻¹ * (q / r) ^ n := by
              rw [inv_mul_eq_div, le_div_iff₀ hε]; linarith
            have h2 : (1 : ℝ) ≤ (q / r) ^ n := one_le_pow₀ (by linarith)
            push_cast; nlinarith
          calc ((n + 1 : ℕ) : ℝ) * r ^ n
              ≤ ((1 + (q / r - 1)⁻¹) * (q / r) ^ n) * r ^ n :=
                mul_le_mul_of_nonneg_right hn (pow_nonneg (le_of_lt hr0) n)
            _ = (1 + (q / r - 1)⁻¹) * ((q / r) * r) ^ n := by rw [mul_assoc, ← mul_pow]
            _ = (1 + (q / r - 1)⁻¹) * q ^ n := by rw [div_mul_cancel₀ _ (ne_of_gt hr0)]
        refine Summable.of_norm_bounded hdom fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_pos (invSqrtCoeff_bounds _).1, abs_pow]
        calc ((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * |s| ^ n
            ≤ ((n + 1 : ℕ) : ℝ) * 1 * r ^ n :=
              mul_le_mul (mul_le_mul_of_nonneg_left (invSqrtCoeff_bounds _).2 (Nat.cast_nonneg _))
                (pow_le_pow_left₀ (abs_nonneg s) (le_of_lt hsr) n) (by positivity) (by positivity)
          _ = ((n + 1 : ℕ) : ℝ) * r ^ n := by ring
      have hterm1 : ∀ n : ℕ, 2 * (((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * s ^ n) =
          (2 * (n : ℝ) + 1) * invSqrtCoeff n * s ^ n := by
        intro n
        simp only [invSqrtCoeff]
        have hne : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
        push_cast; field_simp [hne]
      have hterm2 : ∀ n : ℕ, 2 * s * (((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * s ^ n) =
          2 * ((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * s ^ (n + 1) := by
        intro n; rw [pow_succ]; ring
      have hs1 : Summable (fun n : ℕ => 2 * (((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * s ^ n)) :=
        hsum_d.mul_left 2
      have hs2 : Summable (fun n : ℕ => 2 * s * (((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * s ^ n)) :=
        hsum_d.mul_left (2 * s)
      have hgs := summable_invSqrtCoeff_pow hs_abs
      have hsplit1 : ∑' n : ℕ, (2 * (n : ℝ) + 1) * invSqrtCoeff n * s ^ n =
          invSqrtCoeff 0 + ∑' m : ℕ, (2 * ((m + 1 : ℕ) : ℝ) + 1) * invSqrtCoeff (m + 1) * s ^ (m + 1) := by
        have hss : Summable (fun n : ℕ => (2 * (n : ℝ) + 1) * invSqrtCoeff n * s ^ n) :=
          hs1.congr hterm1
        simpa [pow_zero] using hss.tsum_eq_zero_add
      have hss1 : Summable (fun m : ℕ => (2 * ((m + 1 : ℕ) : ℝ) + 1) * invSqrtCoeff (m + 1) * s ^ (m + 1)) :=
        (summable_nat_add_iff 1).mpr (hs1.congr hterm1)
      have hss2 : Summable (fun m : ℕ => 2 * ((m + 1 : ℕ) : ℝ) * invSqrtCoeff (m + 1) * s ^ (m + 1)) :=
        hs2.congr hterm2
      calc 2 * (1 - s) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * s ^ n)
          = 2 * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * s ^ n) -
            (2 * s) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * s ^ n) := by ring
        _ = (∑' n : ℕ, (2 * (n : ℝ) + 1) * invSqrtCoeff n * s ^ n) -
            (∑' m : ℕ, 2 * ((m + 1 : ℕ) : ℝ) * invSqrtCoeff (m + 1) * s ^ (m + 1)) := by
            rw [← tsum_mul_left, ← tsum_mul_left]
            congr 1
            · exact tsum_congr hterm1
            · exact tsum_congr hterm2
        _ = invSqrtCoeff 0 + ∑' m : ℕ,
              ((2 * ((m + 1 : ℕ) : ℝ) + 1) * invSqrtCoeff (m + 1) * s ^ (m + 1) -
               2 * ((m + 1 : ℕ) : ℝ) * invSqrtCoeff (m + 1) * s ^ (m + 1)) := by
            rw [hsplit1, add_sub_assoc, ← hss1.tsum_sub hss2]
        _ = invSqrtCoeff 0 * s ^ 0 + ∑' m : ℕ, invSqrtCoeff (m + 1) * s ^ (m + 1) := by
            simp only [pow_zero, mul_one]
            congr 1; refine tsum_congr fun m => by ring
        _ = g s := hgs.tsum_eq_zero_add.symm
    have hzero : (-1) * (g s * g s) +
        (1 - s) * (2 * g s * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * s ^ n)) = 0 := by
      have h1 : (1 - s) * (2 * g s * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * s ^ n)) =
          g s * (2 * (1 - s) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invSqrtCoeff (n + 1) * s ^ n)) := by ring
      rw [h1, hode]; ring
    rwa [hzero] at hprod
  have hconst : h t = h 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := t) (f := h) (f' := fun _ => (0 : ℝ))
      (fun s hs => hh_deriv s (by simpa [Set.uIcc_of_le ht0] using hs))
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  have hh0 : h 0 = 1 := by
    have hg0 : g 0 = 1 := by
      simp only [g]
      rw [tsum_eq_single 0]
      · simp [invSqrtCoeff]
      · intro n hn; simp [zero_pow hn]
    simp [h, hg0]
  have hht : (1 - t) * (g t) ^ 2 = 1 := by
    have : (1 - t) * (g t * g t) = 1 := by simpa [h, hh0] using hconst
    linarith [sq (g t)]
  have hg_pos : 0 < g t := by
    have hsum := summable_invSqrtCoeff_pow (by rw [abs_of_nonneg ht0]; exact ht1)
    have hle := hsum.le_tsum 0 (fun n _ => mul_nonneg (le_of_lt (invSqrtCoeff_bounds n).1) (pow_nonneg ht0 n))
    simp only [invSqrtCoeff, pow_zero, mul_one] at hle
    linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr (by linarith)
  have hsq : (g t * Real.sqrt (1 - t)) ^ 2 = 1 := by
    rw [mul_pow, Real.sq_sqrt (by linarith), mul_comm]; exact hht
  have hprod1 : g t * Real.sqrt (1 - t) = 1 := by
    nlinarith [mul_pos hg_pos hsqrt_pos]
  exact eq_inv_of_mul_eq_one_left hprod1

/-- Spectral power series representation `(CFC.sqrt (1 - G * G))⁻¹ = ∑' n, c_n • G^{2n}` for
Hermitian `G` with `opNorm G < 1`. -/
theorem inv_sqrt_one_sub_sq_series {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : Matrix κ κ ℂ} (hHerm : G.IsHermitian) (hNorm : opNorm G < 1) :
    (CFC.sqrt (1 - G * G))⁻¹ = ∑' n : ℕ, (invSqrtCoeff n : ℂ) • G ^ (2 * n) := by
  let U : Matrix κ κ ℂ := (hHerm.eigenvectorUnitary : Matrix κ κ ℂ)
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  have hspec : G = U * Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hHerm.spectral_theorem
  have heig_lt1 : ∀ i, |hHerm.eigenvalues i| < 1 := fun i =>
    lt_of_le_of_lt (hermitian_eigenvalue_le_opNorm hHerm i) hNorm
  have hpow : ∀ k : ℕ, G ^ k = U * Matrix.diagonal (fun i => ((hHerm.eigenvalues i ^ k : ℝ) : ℂ)) * Uᴴ := by
    intro k
    induction k with
    | zero => simp only [pow_zero, Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one, hUU']
    | succ k ih =>
      rw [pow_succ, ih]
      conv_lhs => arg 2; rw [hspec]
      calc U * Matrix.diagonal (fun i => ((hHerm.eigenvalues i ^ k : ℝ) : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ)) * Uᴴ)
          = U * Matrix.diagonal (fun i => ((hHerm.eigenvalues i ^ k : ℝ) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => ((hHerm.eigenvalues i ^ k : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ))) * Uᴴ := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((hHerm.eigenvalues i ^ (k + 1) : ℝ) : ℂ)) * Uᴴ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            ext i j; simp only [Matrix.diagonal_apply]
            split_ifs
            · push_cast; rw [pow_succ]
            · rfl
  let D_S : Matrix κ κ ℂ := Matrix.diagonal (fun i => ((Real.sqrt (1 - (hHerm.eigenvalues i) ^ 2) : ℝ) : ℂ))
  let D_R : Matrix κ κ ℂ := Matrix.diagonal (fun i => (((Real.sqrt (1 - (hHerm.eigenvalues i) ^ 2))⁻¹ : ℝ) : ℂ))
  let S : Matrix κ κ ℂ := U * D_S * Uᴴ
  let R : Matrix κ κ ℂ := U * D_R * Uᴴ
  have h1GG_eq : 1 - G * G = U * Matrix.diagonal (fun i => ((1 - (hHerm.eigenvalues i) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    have hG2 : G * G = G ^ 2 := (sq G).symm
    rw [hG2, hpow 2]
    calc 1 - U * Matrix.diagonal (fun i => ((hHerm.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ
        = U * (1 - Matrix.diagonal (fun i => ((hHerm.eigenvalues i ^ 2 : ℝ) : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU']
      _ = U * Matrix.diagonal (fun i => ((1 - (hHerm.eigenvalues i) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          congr 2; ext i j
          simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
            Complex.ofReal_sub, Complex.ofReal_one]
          split_ifs <;> simp
  have hS_sq : S * S = 1 - G * G := by
    rw [h1GG_eq]
    calc S * S
        = U * D_S * (Uᴴ * U) * D_S * Uᴴ := by simp only [S, Matrix.mul_assoc]
      _ = U * (D_S * D_S) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((1 - (hHerm.eigenvalues i) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          congr 2; simp only [D_S, Matrix.diagonal_mul_diagonal]
          ext i j; simp only [Matrix.diagonal_apply]
          split_ifs
          · have hlt := heig_lt1 i
            have hnn : 0 ≤ 1 - (hHerm.eigenvalues i) ^ 2 := by nlinarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2]
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
          · rfl
  have hDS_herm : D_Sᴴ = D_S := by
    ext i j
    simp only [D_S, Matrix.conjTranspose_apply, Matrix.diagonal_apply, RCLike.star_def]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hS_herm : S.IsHermitian := by
    change (U * D_S * Uᴴ)ᴴ = U * D_S * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hDS_herm, Matrix.mul_assoc]
  have hS_psd : S.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hS_herm, fun v => ?_⟩
    have hD_psd : D_S.PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg _, rfl⟩
    have hquad : star v ⬝ᵥ (S *ᵥ v) = star (Uᴴ *ᵥ v) ⬝ᵥ (D_S *ᵥ (Uᴴ *ᵥ v)) := by
      calc star v ⬝ᵥ (S *ᵥ v)
          = star v ⬝ᵥ (U *ᵥ (D_S *ᵥ (Uᴴ *ᵥ v))) := by simp [S, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (star v ᵥ* U) ⬝ᵥ (D_S *ᵥ (Uᴴ *ᵥ v)) := Matrix.dotProduct_mulVec _ _ _
        _ = star (Uᴴ *ᵥ v) ⬝ᵥ (D_S *ᵥ (Uᴴ *ᵥ v)) := by
            have hvu : star v ᵥ* U = star (Uᴴ *ᵥ v) := by
              conv_lhs => rw [← Matrix.conjTranspose_conjTranspose U]
              rw [Matrix.vecMul_conjTranspose, star_star]
            rw [hvu]
    rw [hquad]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hD_psd).2 (Uᴴ *ᵥ v)
  have hsqrt_eq : CFC.sqrt (1 - G * G) = S := by
    have hSnn : (0 : Matrix κ κ ℂ) ≤ S := hS_psd.nonneg
    have h1GG_psd : (1 - G * G).PosSemidef := by
      rw [← hS_sq]
      simpa [hS_herm.eq] using Matrix.posSemidef_conjTranspose_mul_self S
    exact (CFC.sqrt_eq_iff (1 - G * G) S h1GG_psd.nonneg hSnn).mpr hS_sq
  have hSR : S * R = 1 := by
    calc S * R
        = U * D_S * (Uᴴ * U) * D_R * Uᴴ := by simp only [S, R, Matrix.mul_assoc]
      _ = U * (D_S * D_R) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (1 : Matrix κ κ ℂ) * Uᴴ := by
          congr 2; simp only [D_S, D_R, Matrix.diagonal_mul_diagonal]
          ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with h
          · subst h
            have hlt := heig_lt1 i
            have hpos : 0 < Real.sqrt (1 - (hHerm.eigenvalues i) ^ 2) :=
              Real.sqrt_pos.mpr (by nlinarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2])
            rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hpos), Complex.ofReal_one]
          · rfl
      _ = 1 := by rw [Matrix.mul_one, hUU']
  have hS_inv : S⁻¹ = R := by
    have hdet : IsUnit S.det := isUnit_iff_exists_inv.mpr ⟨R.det, by rw [← Matrix.det_mul, hSR, Matrix.det_one]⟩
    calc S⁻¹ = S⁻¹ * (S * R) := by rw [hSR, Matrix.mul_one]
      _ = (S⁻¹ * S) * R := by simp only [Matrix.mul_assoc]
      _ = R := by rw [Matrix.nonsing_inv_mul S hdet, Matrix.one_mul]
  rw [hsqrt_eq, hS_inv]
  have hsumG : Summable (fun n : ℕ => (invSqrtCoeff n : ℂ) • G ^ (2 * n)) := by
    have hgeom : Summable (fun n : ℕ => (opNorm G ^ 2) ^ n) :=
      summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith [opNorm_nonneg G, hNorm])
    refine Summable.of_norm_bounded hgeom fun n => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (invSqrtCoeff_bounds n).1)]
    calc invSqrtCoeff n * ‖G ^ (2 * n)‖
        ≤ 1 * (opNorm G) ^ (2 * n) :=
          mul_le_mul (invSqrtCoeff_bounds n).2 (opNorm_pow_le_d G (2 * n)) (norm_nonneg _) zero_le_one
      _ = (opNorm G ^ 2) ^ n := by rw [one_mul, pow_mul]
  have hcont_entry : ∀ a b : κ, Continuous (fun M : Matrix κ κ ℂ => M a b) := fun a b => by
    rw [Metric.continuous_iff]
    intro A ε hε
    refine ⟨ε, hε, fun B hB => ?_⟩
    rw [dist_eq_norm] at hB ⊢
    exact lt_of_le_of_lt (norm_entry_le_opNorm_d (B - A) a b) hB
  ext a b
  let φ : Matrix κ κ ℂ →+ ℂ := ⟨⟨fun M => M a b, rfl⟩, fun _ _ => rfl⟩
  change R a b = φ (∑' n : ℕ, (invSqrtCoeff n : ℂ) • G ^ (2 * n))
  rw [(hsumG.hasSum.map φ (hcont_entry a b)).tsum_eq.symm]
  change R a b = ∑' n : ℕ, ((invSqrtCoeff n : ℂ) • G ^ (2 * n)) a b
  have hterm : ∀ n : ℕ, ((invSqrtCoeff n : ℂ) • G ^ (2 * n)) a b =
      ∑ i : κ, U a i * ((invSqrtCoeff n * ((hHerm.eigenvalues i) ^ 2) ^ n : ℝ) : ℂ) * Uᴴ i b := by
    intro n
    rw [Matrix.smul_apply, hpow (2 * n)]
    rw [Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Matrix.mul_diagonal, pow_mul]; push_cast; ring
  simp_rw [hterm]
  have hsum_i : ∀ i : κ, Summable (fun n : ℕ =>
      U a i * ((invSqrtCoeff n * ((hHerm.eigenvalues i) ^ 2) ^ n : ℝ) : ℂ) * Uᴴ i b) := by
    intro i
    have hlt := heig_lt1 i
    have h1 : Summable (fun n : ℕ => invSqrtCoeff n * ((hHerm.eigenvalues i) ^ 2) ^ n) :=
      summable_invSqrtCoeff_pow (by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2])
    have h2 : Summable (fun n : ℕ => ((invSqrtCoeff n * ((hHerm.eigenvalues i) ^ 2) ^ n : ℝ) : ℂ)) :=
      Complex.ofRealCLM.summable h1
    exact (h2.mul_left (U a i)).mul_right (Uᴴ i b)
  rw [Summable.tsum_finsetSum (fun i _ => hsum_i i)]
  change (U * D_R * Uᴴ) a b = _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro i _
  rw [Matrix.mul_diagonal, tsum_mul_right, tsum_mul_left]
  congr 1; congr 1
  have hlt := heig_lt1 i
  have ht1 : (hHerm.eigenvalues i) ^ 2 < 1 := by nlinarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2]
  rw [← Complex.ofReal_tsum, invSqrtSeries_eq_inv_sqrt (sq_nonneg _) ht1]

/-! ### 6. Tilted power-decay theorem and uniform decay of `W_TT, G_TT, S_TT, S_K⁻¹, X_K, B, C` -/

/-- General tilted power decay: if `G` is a matrix on `MajoranaIdx Λ k₀` with `opNorm G ≤ a < 1`
and entry decay `‖G u v‖ ≤ C_G e^{-α₁ d(u, v)}`, then for an explicit `α₂ ∈ (0, α₁/2]`
depending only on `(k₀, a, C_G, α₁)`, every power `G^n` satisfies
`opNorm (tiltDiag α₂ u₀ * G^n * tiltDiag (-α₂) u₀) ≤ ((1 + a) / 2)^n`. -/
theorem tilted_power_decay
    (k₀ : ℕ) (a C_G α₁ : ℝ)
    (_ha0 : 0 ≤ a) (ha1 : a < 1) (hCG : 0 ≤ C_G) (hα₁ : 0 < α₁) :
    ∃ α₂ : ℝ, 0 < α₂ ∧ α₂ ≤ α₁ / 2 ∧
      ∀ (Λ : Finset Site) (G : Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ),
        opNorm G ≤ a →
        (∀ u v : MajoranaIdx Λ k₀, ‖G u v‖ ≤ C_G * Real.exp (-α₁ * (l1Dist u.1.1.1 v.1.1.1 : ℝ))) →
        ∀ (u₀ : MajoranaIdx Λ k₀) (n : ℕ),
          opNorm (tiltDiag α₂ u₀ * G ^ n * tiltDiag (-α₂) u₀) ≤ ((1 + a) / 2) ^ n ∧
          ∀ v : MajoranaIdx Λ k₀,
            ‖(G ^ n) v u₀‖ ≤ ((1 + a) / 2) ^ n * Real.exp (-α₂ * (l1Dist v.1.1.1 u₀.1.1.1 : ℝ)) := by
  let L_sum : ℝ := (2 * k₀ : ℝ) * (2 / (1 - Real.exp (-(α₁ / 4)))) ^ 2
  have hL0 : 0 ≤ L_sum := by
    have h1 : 0 < 1 - Real.exp (-(α₁ / 4)) := by
      have := Real.exp_lt_one_iff.mpr (show -(α₁ / 4) < 0 by linarith); linarith
    positivity
  let K_den : ℝ := C_G * (4 / α₁) * L_sum + 1
  have hKpos : 0 < K_den := by positivity
  let α₂ : ℝ := min (α₁ / 2) ((1 - a) / (2 * K_den))
  have hα₂_pos : 0 < α₂ := lt_min (by linarith) (div_pos (by linarith) (by positivity))
  have hα₂_le : α₂ ≤ α₁ / 2 := min_le_left _ _
  refine ⟨α₂, hα₂_pos, hα₂_le, ?_⟩
  intro Λ G hGnorm hGdec u₀
  have hTilt := tilted_exp_decay_perturbation_bound G hCG hα₁ (le_of_lt hα₂_pos) hα₂_le hGdec u₀
  have hTilt_le : opNorm (tiltDiag α₂ u₀ * G * tiltDiag (-α₂) u₀ - G) ≤ (1 - a) / 2 := by
    have hα₂_bd : α₂ ≤ (1 - a) / (2 * K_den) := min_le_right _ _
    have h1 : C_G * (4 * α₂ / α₁) * L_sum = α₂ * (C_G * (4 / α₁) * L_sum) := by ring
    have h2 : C_G * (4 / α₁) * L_sum ≤ K_den := by linarith
    calc opNorm (tiltDiag α₂ u₀ * G * tiltDiag (-α₂) u₀ - G)
        ≤ C_G * (4 * α₂ / α₁) * L_sum := by simpa [L_sum, mul_assoc] using hTilt
      _ = α₂ * (C_G * (4 / α₁) * L_sum) := h1
      _ ≤ ((1 - a) / (2 * K_den)) * K_den :=
          mul_le_mul hα₂_bd h2 (by positivity) (by positivity)
      _ = (1 - a) / 2 := by field_simp [ne_of_gt hKpos]
  have hDG_norm : opNorm (tiltDiag α₂ u₀ * G * tiltDiag (-α₂) u₀) ≤ (1 + a) / 2 := by
    have hsplit : tiltDiag α₂ u₀ * G * tiltDiag (-α₂) u₀ =
        G + (tiltDiag α₂ u₀ * G * tiltDiag (-α₂) u₀ - G) := by abel
    have htri : opNorm (G + (tiltDiag α₂ u₀ * G * tiltDiag (-α₂) u₀ - G)) ≤
        opNorm G + opNorm (tiltDiag α₂ u₀ * G * tiltDiag (-α₂) u₀ - G) :=
      norm_add_le G (tiltDiag α₂ u₀ * G * tiltDiag (-α₂) u₀ - G)
    rw [← hsplit] at htri
    calc opNorm (tiltDiag α₂ u₀ * G * tiltDiag (-α₂) u₀)
        ≤ opNorm G + opNorm (tiltDiag α₂ u₀ * G * tiltDiag (-α₂) u₀ - G) := htri
      _ ≤ a + (1 - a) / 2 := add_le_add hGnorm hTilt_le
      _ = (1 + a) / 2 := by ring
  have hconj_pow : ∀ n : ℕ,
      tiltDiag α₂ u₀ * G ^ n * tiltDiag (-α₂) u₀ = (tiltDiag α₂ u₀ * G * tiltDiag (-α₂) u₀) ^ n := by
    intro n
    induction n with
    | zero => simp [(tiltDiag_mul_neg α₂ u₀).1]
    | succ n ih =>
      rw [pow_succ, pow_succ, ← ih]
      calc tiltDiag α₂ u₀ * (G ^ n * G) * tiltDiag (-α₂) u₀
          = (tiltDiag α₂ u₀ * G ^ n) * (tiltDiag (-α₂) u₀ * tiltDiag α₂ u₀) * (G * tiltDiag (-α₂) u₀) := by
            rw [(tiltDiag_mul_neg α₂ u₀).2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (tiltDiag α₂ u₀ * G ^ n * tiltDiag (-α₂) u₀) * (tiltDiag α₂ u₀ * G * tiltDiag (-α₂) u₀) := by
            simp only [Matrix.mul_assoc]
  intro n
  have hpow_norm : opNorm (tiltDiag α₂ u₀ * G ^ n * tiltDiag (-α₂) u₀) ≤ ((1 + a) / 2) ^ n := by
    rw [hconj_pow n]
    exact le_trans (opNorm_pow_le_d _ n) (pow_le_pow_left₀ (opNorm_nonneg _) hDG_norm n)
  exact ⟨hpow_norm, fun v => norm_entry_le_of_tiltDiag_opNorm α₂ u₀ (G ^ n) hpow_norm v⟩

/-- Matrix multiplication preserves exponential decay (halving the decay rate). -/
lemma mat_mul_exp_decay
    {Λ₁ Λ₂ Λ₃ : Finset Site} {k₀ : ℕ} {C_A C_B α : ℝ}
    (A : Matrix (MajoranaIdx Λ₁ k₀) (MajoranaIdx Λ₂ k₀) ℂ)
    (B : Matrix (MajoranaIdx Λ₂ k₀) (MajoranaIdx Λ₃ k₀) ℂ)
    (hCA : 0 ≤ C_A) (hCB : 0 ≤ C_B) (hα : 0 < α)
    (hA : ∀ u w, ‖A u w‖ ≤ C_A * Real.exp (-α * (l1Dist u.1.1.1 w.1.1.1 : ℝ)))
    (hB : ∀ w v, ‖B w v‖ ≤ C_B * Real.exp (-α * (l1Dist w.1.1.1 v.1.1.1 : ℝ)))
    (u : MajoranaIdx Λ₁ k₀) (v : MajoranaIdx Λ₃ k₀) :
    ‖(A * B) u v‖ ≤
      (C_A * C_B * (2 * k₀ : ℝ) * (2 / (1 - Real.exp (-(α / 2)))) ^ 2) *
        Real.exp (-(α / 2) * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := by
  have hterm : ∀ w : MajoranaIdx Λ₂ k₀,
      ‖A u w * B w v‖ ≤
        C_A * C_B * Real.exp (-(α / 2) * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) *
          Real.exp (-(α / 2) * (l1Dist u.1.1.1 w.1.1.1 : ℝ)) := by
    intro w
    rw [norm_mul]
    have htri : (l1Dist u.1.1.1 v.1.1.1 : ℝ) ≤ (l1Dist u.1.1.1 w.1.1.1 : ℝ) + (l1Dist w.1.1.1 v.1.1.1 : ℝ) := by
      exact_mod_cast l1Dist_tri u.1.1.1 w.1.1.1 v.1.1.1
    have hexp : Real.exp (-α * (l1Dist u.1.1.1 w.1.1.1 : ℝ)) * Real.exp (-α * (l1Dist w.1.1.1 v.1.1.1 : ℝ)) ≤
        Real.exp (-(α / 2) * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) * Real.exp (-(α / 2) * (l1Dist u.1.1.1 w.1.1.1 : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hwv : (0 : ℝ) ≤ (l1Dist w.1.1.1 v.1.1.1 : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc ‖A u w‖ * ‖B w v‖
        ≤ (C_A * Real.exp (-α * (l1Dist u.1.1.1 w.1.1.1 : ℝ))) *
          (C_B * Real.exp (-α * (l1Dist w.1.1.1 v.1.1.1 : ℝ))) :=
          mul_le_mul (hA u w) (hB w v) (norm_nonneg _) (by positivity)
      _ = C_A * C_B * (Real.exp (-α * (l1Dist u.1.1.1 w.1.1.1 : ℝ)) *
            Real.exp (-α * (l1Dist w.1.1.1 v.1.1.1 : ℝ))) := by ring
      _ ≤ C_A * C_B * (Real.exp (-(α / 2) * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) *
            Real.exp (-(α / 2) * (l1Dist u.1.1.1 w.1.1.1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = C_A * C_B * Real.exp (-(α / 2) * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) *
            Real.exp (-(α / 2) * (l1Dist u.1.1.1 w.1.1.1 : ℝ)) := by ring
  calc ‖(A * B) u v‖
      = ‖∑ w : MajoranaIdx Λ₂ k₀, A u w * B w v‖ := by simp [Matrix.mul_apply]
    _ ≤ ∑ w : MajoranaIdx Λ₂ k₀, ‖A u w * B w v‖ := norm_sum_le _ _
    _ ≤ ∑ w : MajoranaIdx Λ₂ k₀,
          C_A * C_B * Real.exp (-(α / 2) * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) *
            Real.exp (-(α / 2) * (l1Dist u.1.1.1 w.1.1.1 : ℝ)) :=
        Finset.sum_le_sum fun w _ => hterm w
    _ = C_A * C_B * Real.exp (-(α / 2) * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) *
          ∑ w : MajoranaIdx Λ₂ k₀, Real.exp (-(α / 2) * (l1Dist u.1.1.1 w.1.1.1 : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ C_A * C_B * Real.exp (-(α / 2) * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) *
          ((2 * k₀ : ℝ) * (2 / (1 - Real.exp (-(α / 2)))) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_exp_neg_l1Dist_majorana_le Λ₂ k₀ u.1.1.1 (by linarith))
          (by positivity)
    _ = (C_A * C_B * (2 * k₀ : ℝ) * (2 / (1 - Real.exp (-(α / 2)))) ^ 2) *
          Real.exp (-(α / 2) * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := by ring

/-- Neumann series inverse for `1 - B` when `opNorm B < 1`. -/
private lemma neumann_inv_of_opNorm_lt_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℂ) (hB : opNorm B < 1) :
    IsUnit (1 - B).det ∧ opNorm (1 - B)⁻¹ ≤ (1 - opNorm B)⁻¹ := by
  have hgeom : Summable (fun k : ℕ => (opNorm B) ^ k) :=
    summable_geometric_of_lt_one (opNorm_nonneg B) hB
  have hsum : Summable (fun k : ℕ => B ^ k) :=
    Summable.of_norm_bounded hgeom (opNorm_pow_le_d B)
  let S : Matrix κ κ ℂ := ∑' k : ℕ, B ^ k
  have hS_eq : S = 1 + ∑' k : ℕ, B ^ (k + 1) := by simpa [S, pow_zero] using hsum.tsum_eq_zero_add
  have hleft : B * S = ∑' k : ℕ, B ^ (k + 1) := by
    simpa [S, pow_succ'] using (hsum.hasSum.mul_left B).tsum_eq.symm
  have hmul : (1 - B) * S = 1 := by rw [sub_mul, one_mul, hleft, hS_eq]; abel
  have hdet : IsUnit (1 - B).det :=
    isUnit_iff_exists_inv.mpr ⟨S.det, by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
  have hinv : (1 - B)⁻¹ = S := by
    calc (1 - B)⁻¹ = (1 - B)⁻¹ * ((1 - B) * S) := by rw [hmul, Matrix.mul_one]
      _ = ((1 - B)⁻¹ * (1 - B)) * S := by rw [Matrix.mul_assoc]
      _ = S := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  refine ⟨hdet, ?_⟩
  rw [hinv]
  calc opNorm S ≤ ∑' k : ℕ, ‖B ^ k‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' k : ℕ, (opNorm B) ^ k := Summable.tsum_le_tsum (opNorm_pow_le_d B) hsum.norm hgeom
    _ = (1 - opNorm B)⁻¹ := tsum_geometric_of_lt_one (opNorm_nonneg B) hB

/-- Tilted norm bounds for `(1 + matExp (-X_T))⁻¹` and `matExp ((-1/2) • X_T)`. -/
private lemma tilted_inv_one_add_exp_bounds
    {T : Finset Site} {k₀ r : ℕ} {M α₁ : ℝ}
    {X_T : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ}
    (hXT_herm : X_T.IsHermitian) (hM0 : 0 ≤ M) (hα₁ : 0 ≤ α₁)
    (hXT_norm : opNorm X_T ≤ M)
    (hXT_range : ∀ u v : MajoranaIdx T k₀, r < l1Dist u.1.1.1 v.1.1.1 → X_T u v = 0)
    (hα₁_small : (Real.exp (α₁ * (r : ℝ)) - 1) * (((2 * r + 1 : ℕ) : ℝ) ^ 2 * (2 * k₀ : ℝ) * M) ≤
        (1 / 2 : ℝ) * Real.exp (-(M + 1)))
    (u₀ : MajoranaIdx T k₀) :
    opNorm (tiltDiag α₁ u₀ * (1 + matExp (-X_T))⁻¹ * tiltDiag (-α₁) u₀) ≤ 2 ∧
    opNorm (tiltDiag α₁ u₀ * matExp (((-(1 : ℝ) / 2) : ℂ) • X_T) * tiltDiag (-α₁) u₀) ≤
      Real.exp ((M + 1) / 2) := by
  let E_T := matExp (-X_T)
  have hTiltX := tilted_range_matrix_perturbation_bound X_T hM0 hα₁ hXT_norm hXT_range u₀
  have hΔX_le : opNorm (tiltDiag α₁ u₀ * X_T * tiltDiag (-α₁) u₀ - X_T) ≤
      (1 / 2 : ℝ) * Real.exp (-(M + 1)) := le_trans hTiltX hα₁_small
  have hΔX_le1 : opNorm (tiltDiag α₁ u₀ * X_T * tiltDiag (-α₁) u₀ - X_T) ≤ 1 := by
    have : Real.exp (-(M + 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hconj_ET : tiltDiag α₁ u₀ * E_T * tiltDiag (-α₁) u₀ =
      matExp (-(tiltDiag α₁ u₀ * X_T * tiltDiag (-α₁) u₀)) := by
    rw [← tiltDiag_inv α₁ u₀]
    unfold E_T matExp
    rw [← Matrix.exp_conj _ _ (tiltDiag_isUnit α₁ u₀)]
    simp
  have hTiltET : opNorm (tiltDiag α₁ u₀ * E_T * tiltDiag (-α₁) u₀ - E_T) ≤ (1 : ℝ) / 2 := by
    rw [hconj_ET]
    let Δ := -(tiltDiag α₁ u₀ * X_T * tiltDiag (-α₁) u₀ - X_T)
    have harg : -(tiltDiag α₁ u₀ * X_T * tiltDiag (-α₁) u₀) = (-X_T) + Δ := by simp only [Δ]; abel
    rw [harg]
    have hΔn : opNorm Δ = opNorm (tiltDiag α₁ u₀ * X_T * tiltDiag (-α₁) u₀ - X_T) := by
      change ‖-_‖ = ‖_‖; exact norm_neg _
    have hAn : opNorm (-X_T) = opNorm X_T := by change ‖-_‖ = ‖_‖; exact norm_neg _
    calc opNorm (matExp (-X_T + Δ) - matExp (-X_T))
        ≤ opNorm Δ * Real.exp (opNorm (-X_T) + opNorm Δ) := norm_matExp_add_sub_le (-X_T) Δ
      _ ≤ ((1 / 2 : ℝ) * Real.exp (-(M + 1))) * Real.exp (M + 1) := by
          rw [hΔn, hAn]
          exact mul_le_mul hΔX_le (Real.exp_le_exp.mpr (add_le_add hXT_norm hΔX_le1))
            (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = (1 : ℝ) / 2 := by rw [mul_assoc, ← Real.exp_add]; simp
  let cM : ℝ := 1 + Real.exp M
  have hcM_pos : 0 < cM := by positivity
  obtain ⟨h1ET_det, hB₀_norm, _⟩ := spectral_opNorm_B0_and_GTT hXT_herm hM0 hXT_norm
  let B₀ : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ := 1 - ((cM⁻¹ : ℝ) : ℂ) • (1 + E_T)
  let Bα := tiltDiag α₁ u₀ * B₀ * tiltDiag (-α₁) u₀
  have hBα_eq : Bα = 1 - ((cM⁻¹ : ℝ) : ℂ) • (1 + tiltDiag α₁ u₀ * E_T * tiltDiag (-α₁) u₀) := by
    simp only [Bα, B₀, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, (tiltDiag_mul_neg α₁ u₀).1]
  have hBα_diff : Bα - B₀ = -(((cM⁻¹ : ℝ) : ℂ) • (tiltDiag α₁ u₀ * E_T * tiltDiag (-α₁) u₀ - E_T)) := by
    rw [hBα_eq]
    simp only [B₀, smul_add, smul_sub]
    abel
  have hBα_norm : opNorm Bα ≤ 1 - cM⁻¹ / 2 := by
    have hsplit : Bα = B₀ + (Bα - B₀) := by abel
    have htri : opNorm (B₀ + (Bα - B₀)) ≤ opNorm B₀ + opNorm (Bα - B₀) := norm_add_le B₀ (Bα - B₀)
    rw [← hsplit] at htri
    have hdiff_n : opNorm (Bα - B₀) ≤ cM⁻¹ / 2 := by
      rw [hBα_diff]
      change ‖-(((cM⁻¹ : ℝ) : ℂ) • (tiltDiag α₁ u₀ * E_T * tiltDiag (-α₁) u₀ - E_T))‖ ≤ cM⁻¹ / 2
      rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc cM⁻¹ * opNorm (tiltDiag α₁ u₀ * E_T * tiltDiag (-α₁) u₀ - E_T)
          ≤ cM⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left hTiltET (by positivity)
        _ = cM⁻¹ / 2 := by ring
    calc opNorm Bα ≤ opNorm B₀ + opNorm (Bα - B₀) := htri
      _ ≤ (1 - cM⁻¹) + cM⁻¹ / 2 := add_le_add hB₀_norm hdiff_n
      _ = 1 - cM⁻¹ / 2 := by ring
  have hBα_lt1 : opNorm Bα < 1 := by linarith [inv_pos.mpr hcM_pos]
  obtain ⟨h1mBα_det, h1mBα_inv_norm⟩ := neumann_inv_of_opNorm_lt_one Bα hBα_lt1
  have h1mBα_eq : (cM : ℂ) • (1 - Bα) = tiltDiag α₁ u₀ * (1 + E_T) * tiltDiag (-α₁) u₀ := by
    rw [hBα_eq, sub_sub_cancel, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hcM_pos),
      Complex.ofReal_one, one_smul]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, (tiltDiag_mul_neg α₁ u₀).1]
  have hInv_conj : tiltDiag α₁ u₀ * (1 + E_T)⁻¹ * tiltDiag (-α₁) u₀ = ((cM⁻¹ : ℝ) : ℂ) • (1 - Bα)⁻¹ := by
    have hmul : (tiltDiag α₁ u₀ * (1 + E_T) * tiltDiag (-α₁) u₀) * (((cM⁻¹ : ℝ) : ℂ) • (1 - Bα)⁻¹) = 1 := by
      rw [← h1mBα_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hcM_pos), Complex.ofReal_one, one_smul]
      exact Matrix.mul_nonsing_inv (1 - Bα) h1mBα_det
    have hli : (tiltDiag α₁ u₀ * (1 + E_T)⁻¹ * tiltDiag (-α₁) u₀) *
        (tiltDiag α₁ u₀ * (1 + E_T) * tiltDiag (-α₁) u₀) = 1 := by
      calc tiltDiag α₁ u₀ * (1 + E_T)⁻¹ * tiltDiag (-α₁) u₀ *
            (tiltDiag α₁ u₀ * (1 + E_T) * tiltDiag (-α₁) u₀)
          = tiltDiag α₁ u₀ * (1 + E_T)⁻¹ * (tiltDiag (-α₁) u₀ * tiltDiag α₁ u₀) *
            (1 + E_T) * tiltDiag (-α₁) u₀ := by simp only [Matrix.mul_assoc]
        _ = tiltDiag α₁ u₀ * ((1 + E_T)⁻¹ * (1 + E_T)) * tiltDiag (-α₁) u₀ := by
            rw [(tiltDiag_mul_neg α₁ u₀).2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.nonsing_inv_mul _ h1ET_det, Matrix.mul_one, (tiltDiag_mul_neg α₁ u₀).1]
    calc tiltDiag α₁ u₀ * (1 + E_T)⁻¹ * tiltDiag (-α₁) u₀
        = (tiltDiag α₁ u₀ * (1 + E_T)⁻¹ * tiltDiag (-α₁) u₀) *
          ((tiltDiag α₁ u₀ * (1 + E_T) * tiltDiag (-α₁) u₀) * (((cM⁻¹ : ℝ) : ℂ) • (1 - Bα)⁻¹)) := by
          rw [hmul, Matrix.mul_one]
      _ = ((tiltDiag α₁ u₀ * (1 + E_T)⁻¹ * tiltDiag (-α₁) u₀) *
          (tiltDiag α₁ u₀ * (1 + E_T) * tiltDiag (-α₁) u₀)) * (((cM⁻¹ : ℝ) : ℂ) • (1 - Bα)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = ((cM⁻¹ : ℝ) : ℂ) • (1 - Bα)⁻¹ := by rw [hli, Matrix.one_mul]
  constructor
  · rw [hInv_conj]
    change ‖((cM⁻¹ : ℝ) : ℂ) • (1 - Bα)⁻¹‖ ≤ 2
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hinv_le : (1 - opNorm Bα)⁻¹ ≤ (cM⁻¹ / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    calc cM⁻¹ * opNorm (1 - Bα)⁻¹
        ≤ cM⁻¹ * (1 - opNorm Bα)⁻¹ := mul_le_mul_of_nonneg_left h1mBα_inv_norm (by positivity)
      _ ≤ cM⁻¹ * (cM⁻¹ / 2)⁻¹ := mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = 2 := by field_simp [ne_of_gt hcM_pos]
  · have hconj_half : tiltDiag α₁ u₀ * matExp (((-(1 : ℝ) / 2) : ℂ) • X_T) * tiltDiag (-α₁) u₀ =
        matExp (((-(1 : ℝ) / 2) : ℂ) • (tiltDiag α₁ u₀ * X_T * tiltDiag (-α₁) u₀)) := by
      rw [← tiltDiag_inv α₁ u₀]
      unfold matExp
      rw [← Matrix.exp_conj _ _ (tiltDiag_isUnit α₁ u₀)]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [hconj_half]
    have hDX_norm : opNorm (tiltDiag α₁ u₀ * X_T * tiltDiag (-α₁) u₀) ≤ M + 1 := by
      have hsplit : tiltDiag α₁ u₀ * X_T * tiltDiag (-α₁) u₀ =
          X_T + (tiltDiag α₁ u₀ * X_T * tiltDiag (-α₁) u₀ - X_T) := by abel
      have htri : opNorm (X_T + (tiltDiag α₁ u₀ * X_T * tiltDiag (-α₁) u₀ - X_T)) ≤
          opNorm X_T + opNorm (tiltDiag α₁ u₀ * X_T * tiltDiag (-α₁) u₀ - X_T) :=
        norm_add_le X_T (tiltDiag α₁ u₀ * X_T * tiltDiag (-α₁) u₀ - X_T)
      rw [← hsplit] at htri
      exact le_trans htri (add_le_add hXT_norm hΔX_le1)
    have harg_norm : opNorm (((-(1 : ℝ) / 2) : ℂ) • (tiltDiag α₁ u₀ * X_T * tiltDiag (-α₁) u₀)) ≤
        (M + 1) / 2 := by
      change ‖((-(1 : ℝ) / 2) : ℂ) • _‖ ≤ (M + 1) / 2
      rw [norm_smul, show ‖((-(1 : ℝ) / 2) : ℂ)‖ = 1 / 2 by norm_num]
      change 1 / 2 * opNorm (tiltDiag α₁ u₀ * X_T * tiltDiag (-α₁) u₀) ≤ (M + 1) / 2
      linarith
    exact le_trans (opNorm_matExp_le _) (Real.exp_le_exp.mpr harg_norm)

/-- **Lemma 6.3, Part (1)**: Geometry-free uniform exponential decay for
`W_TT`, `G_TT`, `S_TT`, `S_K⁻¹`, `X_K`, `B`, `C`. -/
theorem lemma_6_3_part1_decay
    (k₀ r : ℕ) (β J : ℝ) (hk₀ : 1 ≤ k₀) (hβ : 0 < β) (hJ : 0 ≤ J) :
    ∃ (α_dec C_dec : ℝ), 0 < α_dec ∧ 0 < C_dec ∧
      ∀ (T K : Finset Site) (hKT : K ⊆ T) (lam : ℝ)
        (sys : QuadraticMajoranaHam T k₀ r J lam),
        let A0C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ := sys.A₀.map Complex.ofReal
        let X_T : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ := (β : ℂ) • (Complex.I • A0C)
        let E_T : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ := matExp (-X_T)
        let W_TT : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ := (2 : ℂ) • (1 + E_T)⁻¹
        let G_TT : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ := W_TT - 1
        let S_TT : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ :=
          (2 : ℂ) • matExp (((-(1 : ℝ) / 2) : ℂ) • X_T) * (1 + E_T)⁻¹
        let G_KK : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ :=
          G_TT.submatrix (liftMode hKT) (liftMode hKT)
        let W_KK : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ := 1 + G_KK
        let X_K : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ := twoAtanhMat G_KK
        let S_K : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ := CFC.sqrt (1 - G_KK * G_KK)
        let S_TK : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ :=
          fun a u => S_TT a (liftMode hKT u)
        let B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ := S_TK * S_K⁻¹
        let C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ := W_TT - B * W_KK * Bᵀ
        (∀ a b, ‖W_TT a b‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist a.1.1.1 b.1.1.1 : ℝ))) ∧
        (∀ a b, ‖G_TT a b‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist a.1.1.1 b.1.1.1 : ℝ))) ∧
        (∀ a b, ‖S_TT a b‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist a.1.1.1 b.1.1.1 : ℝ))) ∧
        (∀ u v, ‖S_K⁻¹ u v‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ))) ∧
        (∀ u v, ‖X_K u v‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ))) ∧
        (∀ a u, ‖B a u‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist a.1.1.1 u.1.1.1 : ℝ))) ∧
        (∀ a b, ‖C a b‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist a.1.1.1 b.1.1.1 : ℝ))) := by
  let _ := hk₀
  let M : ℝ := β * J
  have hM0 : 0 ≤ M := mul_nonneg (le_of_lt hβ) hJ
  let K_range : ℝ := ((2 * r + 1 : ℕ) : ℝ) ^ 2 * (2 * k₀ : ℝ) * M + 1
  have hKr_pos : 0 < K_range := by positivity
  let η : ℝ := Real.exp (-(M + 1)) / (2 * K_range)
  have hη_pos : 0 < η := by positivity
  let α₁ : ℝ := Real.log (1 + η) / ((r : ℝ) + 1)
  have hα₁_pos : 0 < α₁ := div_pos (Real.log_pos (by linarith)) (by positivity)
  have hα₁_small : (Real.exp (α₁ * (r : ℝ)) - 1) * (((2 * r + 1 : ℕ) : ℝ) ^ 2 * (2 * k₀ : ℝ) * M) ≤
      (1 / 2 : ℝ) * Real.exp (-(M + 1)) := by
    have hle : α₁ * (r : ℝ) ≤ Real.log (1 + η) := by
      have h1 : (r : ℝ) ≤ (r : ℝ) + 1 := by linarith
      have h2 : 0 ≤ Real.log (1 + η) := le_of_lt (Real.log_pos (by linarith))
      calc α₁ * (r : ℝ) = Real.log (1 + η) * ((r : ℝ) / ((r : ℝ) + 1)) := by simp only [α₁]; ring
        _ ≤ Real.log (1 + η) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr h1) h2
        _ = Real.log (1 + η) := mul_one _
    have hexp_le : Real.exp (α₁ * (r : ℝ)) - 1 ≤ η := by
      have h3 : Real.exp (α₁ * (r : ℝ)) ≤ 1 + η := by
        calc Real.exp (α₁ * (r : ℝ)) ≤ Real.exp (Real.log (1 + η)) := Real.exp_le_exp.mpr hle
          _ = 1 + η := Real.exp_log (by linarith)
      linarith
    have h1 : ((2 * r + 1 : ℕ) : ℝ) ^ 2 * (2 * k₀ : ℝ) * M ≤ K_range := by simp only [K_range]; linarith
    calc (Real.exp (α₁ * (r : ℝ)) - 1) * (((2 * r + 1 : ℕ) : ℝ) ^ 2 * (2 * k₀ : ℝ) * M)
        ≤ η * K_range := mul_le_mul hexp_le h1 (by positivity) (le_of_lt hη_pos)
      _ = (1 / 2 : ℝ) * Real.exp (-(M + 1)) := by simp only [η]; field_simp [ne_of_gt hKr_pos]
  let a : ℝ := Real.tanh (M / 2)
  have ha0 : 0 ≤ a := by
    simp only [a, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    exact div_nonneg (by linarith [Real.exp_le_exp.mpr (by linarith : -(M / 2) ≤ M / 2)]) (by positivity)
  have ha1 : a < 1 := by
    simp only [a, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    rw [div_lt_one (by positivity)]
    linarith [Real.exp_pos (-(M / 2))]
  obtain ⟨α₂, hα₂_pos, hα₂_le, hPowDec⟩ := tilted_power_decay k₀ a 5 α₁ ha0 ha1 (by norm_num) hα₁_pos
  let C_S : ℝ := 4 * Real.exp ((M + 1) / 2)
  let C_invSK : ℝ := 4 / (1 - a)
  let L_half : ℝ := (2 * k₀ : ℝ) * (2 / (1 - Real.exp (-(α₂ / 2)))) ^ 2
  let C_B : ℝ := C_S * C_invSK * L_half
  let L_quarter : ℝ := (2 * k₀ : ℝ) * (2 / (1 - Real.exp (-(α₂ / 4)))) ^ 2
  let C_BW : ℝ := C_B * 4 * L_quarter
  let L_eighth : ℝ := (2 * k₀ : ℝ) * (2 / (1 - Real.exp (-(α₂ / 8)))) ^ 2
  let C_BWB : ℝ := C_BW * C_B * L_eighth
  let α_dec : ℝ := α₂ / 8
  let C_dec : ℝ := max 5 (max C_S (max C_invSK (max C_B (4 + C_BWB))))
  have hαdec_pos : 0 < α_dec := by positivity
  have hCdec_pos : 0 < C_dec := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 5) (le_max_left _ _)
  refine ⟨α_dec, C_dec, hαdec_pos, hCdec_pos, ?_⟩
  intro T K hKT lam sys A0C X_T E_T W_TT G_TT S_TT G_KK W_KK X_K S_K S_TK B C
  have hA0C_skew : A0Cᵀ = -A0C := by
    ext u v
    have h := congrFun (congrFun sys.hSkew u) v
    simp only [A0C, Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply] at h ⊢
    exact_mod_cast h
  have hXT_skew : X_Tᵀ = -X_T := by
    simp only [X_T, Matrix.transpose_smul, hA0C_skew, smul_neg]
  have hXT_herm : X_T.IsHermitian := by
    change X_Tᴴ = X_T
    ext u v
    have h := congrFun (congrFun hA0C_skew u) v
    simp only [X_T, A0C, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.conj_I]
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    rw [show (sys.A₀ v u : ℂ) = -(sys.A₀ u v : ℂ) from h]; ring
  have hXT_norm : opNorm X_T ≤ M := by
    change ‖(β : ℂ) • (Complex.I • A0C)‖ ≤ β * J
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ,
      Complex.norm_I, one_mul]
    exact mul_le_mul_of_nonneg_left sys.hNorm (le_of_lt hβ)
  have hXT_range : ∀ u v : MajoranaIdx T k₀, r < l1Dist u.1.1.1 v.1.1.1 → X_T u v = 0 := by
    intro u v hd
    simp [X_T, A0C, sys.hRange u v hd]
  have hInvET_dec := tilted_inv_one_add_exp_bounds hXT_herm hM0 (le_of_lt hα₁_pos) hXT_norm hXT_range hα₁_small
  have hWTT_dec1 : ∀ u v : MajoranaIdx T k₀,
      ‖W_TT u v‖ ≤ 4 * Real.exp (-α₁ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := by
    intro u v
    have hnorm : opNorm (tiltDiag α₁ v * W_TT * tiltDiag (-α₁) v) ≤ 4 := by
      simp only [W_TT, Matrix.mul_smul, Matrix.smul_mul]
      change ‖(2 : ℂ) • _‖ ≤ 4
      rw [norm_smul, Complex.norm_ofNat]
      change 2 * opNorm (tiltDiag α₁ v * (1 + E_T)⁻¹ * tiltDiag (-α₁) v) ≤ 4
      linarith [(hInvET_dec v).1]
    exact norm_entry_le_of_tiltDiag_opNorm α₁ v W_TT hnorm u
  have hGTT_dec1 : ∀ u v : MajoranaIdx T k₀,
      ‖G_TT u v‖ ≤ 5 * Real.exp (-α₁ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp only [l1Dist_self_eq_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      have h1 := hWTT_dec1 u u
      simp only [l1Dist_self_eq_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h1
      calc ‖G_TT u u‖ = ‖W_TT u u - 1‖ := by simp [G_TT]
        _ ≤ ‖W_TT u u‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 4 + 1 := by simp; exact h1
        _ = 5 := by norm_num
    · have hne : G_TT u v = W_TT u v := by simp [G_TT, Matrix.one_apply_ne huv]
      rw [hne]
      exact le_trans (hWTT_dec1 u v) (mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt (Real.exp_pos _)))
  have hSTT_dec1 : ∀ u v : MajoranaIdx T k₀,
      ‖S_TT u v‖ ≤ C_S * Real.exp (-α₁ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := by
    intro u v
    have hnorm : opNorm (tiltDiag α₁ v * S_TT * tiltDiag (-α₁) v) ≤ C_S := by
      have hfact : tiltDiag α₁ v * S_TT * tiltDiag (-α₁) v =
          (2 : ℂ) • ((tiltDiag α₁ v * matExp (((-(1 : ℝ) / 2) : ℂ) • X_T) * tiltDiag (-α₁) v) *
            (tiltDiag α₁ v * (1 + E_T)⁻¹ * tiltDiag (-α₁) v)) := by
        simp only [S_TT, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_assoc (tiltDiag (-α₁) v), (tiltDiag_mul_neg α₁ v).2, Matrix.one_mul]
      rw [hfact]
      change ‖(2 : ℂ) • _‖ ≤ C_S
      rw [norm_smul, Complex.norm_ofNat]
      calc 2 * opNorm ((tiltDiag α₁ v * matExp (((-(1 : ℝ) / 2) : ℂ) • X_T) * tiltDiag (-α₁) v) *
            (tiltDiag α₁ v * (1 + E_T)⁻¹ * tiltDiag (-α₁) v))
          ≤ 2 * (opNorm (tiltDiag α₁ v * matExp (((-(1 : ℝ) / 2) : ℂ) • X_T) * tiltDiag (-α₁) v) *
              opNorm (tiltDiag α₁ v * (1 + E_T)⁻¹ * tiltDiag (-α₁) v)) :=
            mul_le_mul_of_nonneg_left (opNorm_mul_le _ _) (by norm_num)
        _ ≤ 2 * (Real.exp ((M + 1) / 2) * 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hInvET_dec v).2 (hInvET_dec v).1 (opNorm_nonneg _) (le_of_lt (Real.exp_pos _)))
              (by norm_num)
        _ = C_S := by simp only [C_S]; ring
    exact norm_entry_le_of_tiltDiag_opNorm α₁ v S_TT hnorm u
  have hGTT_herm : G_TT.IsHermitian := by
    have hW := (gaussian_wick_theorem hXT_herm hXT_skew).2.2.2.2.1.isHermitian
    change (W_TT - 1)ᴴ = W_TT - 1
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hW.eq]
  have hGTT_norm : opNorm G_TT ≤ a :=
    (spectral_opNorm_B0_and_GTT hXT_herm hM0 hXT_norm).2.2
  have hGKK_herm : G_KK.IsHermitian := by
    change G_KKᴴ = G_KK
    ext u v
    exact congrFun (congrFun hGTT_herm.eq (liftMode hKT u)) (liftMode hKT v)
  have hlift_inj : Function.Injective (liftMode (k₀ := k₀) hKT) := by
    intro u v h
    rcases u with ⟨⟨⟨ux, hux⟩, ui⟩, us⟩
    rcases v with ⟨⟨⟨vx, hvx⟩, vi⟩, vs⟩
    simp only [liftMode, Prod.mk.injEq, Subtype.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
  have hGKK_norm : opNorm G_KK ≤ a :=
    le_trans (opNorm_submatrix_le G_TT ⟨liftMode hKT, hlift_inj⟩) hGTT_norm
  have hGKK_dec1 : ∀ u v : MajoranaIdx K k₀,
      ‖G_KK u v‖ ≤ 5 * Real.exp (-α₁ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := fun u v =>
    hGTT_dec1 (liftMode hKT u) (liftMode hKT v)
  have hGKK_pow := hPowDec K G_KK hGKK_norm hGKK_dec1
  let r_a : ℝ := (1 + a) / 2
  have hra0 : 0 ≤ r_a := by positivity
  have hra1 : r_a < 1 := by simp only [r_a]; linarith
  have hcont_K : ∀ u v : MajoranaIdx K k₀, Continuous (fun M : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ => M u v) :=
    fun u v => by
      rw [Metric.continuous_iff]
      intro A ε hε
      refine ⟨ε, hε, fun B hB => ?_⟩
      rw [dist_eq_norm] at hB ⊢
      exact lt_of_le_of_lt (norm_entry_le_opNorm_d (B - A) u v) hB
  have hSKi_dec2 : ∀ u v : MajoranaIdx K k₀,
      ‖S_K⁻¹ u v‖ ≤ C_invSK * Real.exp (-α₂ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := by
    intro u v
    have hser := inv_sqrt_one_sub_sq_series hGKK_herm (lt_of_le_of_lt hGKK_norm ha1)
    have hsum : Summable (fun n : ℕ => (invSqrtCoeff n : ℂ) • G_KK ^ (2 * n)) := by
      have hgeom : Summable (fun n : ℕ => (a ^ 2) ^ n) :=
        summable_geometric_of_lt_one (sq_nonneg a) (by nlinarith)
      refine Summable.of_norm_bounded hgeom fun n => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (invSqrtCoeff_bounds n).1)]
      calc invSqrtCoeff n * ‖G_KK ^ (2 * n)‖
          ≤ 1 * a ^ (2 * n) :=
            mul_le_mul (invSqrtCoeff_bounds n).2
              (le_trans (opNorm_pow_le_d G_KK (2 * n)) (pow_le_pow_left₀ (opNorm_nonneg _) hGKK_norm _))
              (norm_nonneg _) zero_le_one
        _ = (a ^ 2) ^ n := by rw [one_mul, pow_mul]
    let φ : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ →+ ℂ := ⟨⟨fun M => M u v, rfl⟩, fun _ _ => rfl⟩
    have hval : S_K⁻¹ u v = ∑' n : ℕ, ((invSqrtCoeff n : ℂ) • G_KK ^ (2 * n)) u v := by
      change φ S_K⁻¹ = _
      rw [show S_K⁻¹ = ∑' n : ℕ, (invSqrtCoeff n : ℂ) • G_KK ^ (2 * n) from hser]
      exact (hsum.hasSum.map φ (hcont_K u v)).tsum_eq.symm
    have hsum_e : Summable (fun n : ℕ => ((invSqrtCoeff n : ℂ) • G_KK ^ (2 * n)) u v) :=
      (hsum.hasSum.map φ (hcont_K u v)).summable
    have hgeom : Summable (fun n : ℕ => r_a ^ n * Real.exp (-α₂ * (l1Dist u.1.1.1 v.1.1.1 : ℝ))) :=
      (summable_geometric_of_lt_one hra0 hra1).mul_right _
    have hterm : ∀ n : ℕ,
        ‖((invSqrtCoeff n : ℂ) • G_KK ^ (2 * n)) u v‖ ≤
          r_a ^ n * Real.exp (-α₂ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := by
      intro n
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (invSqrtCoeff_bounds n).1)]
      have hpow_le : r_a ^ (2 * n) ≤ r_a ^ n := pow_le_pow_of_le_one hra0 (le_of_lt hra1) (by omega)
      calc invSqrtCoeff n * ‖(G_KK ^ (2 * n)) u v‖
          ≤ 1 * (r_a ^ (2 * n) * Real.exp (-α₂ * (l1Dist u.1.1.1 v.1.1.1 : ℝ))) :=
            mul_le_mul (invSqrtCoeff_bounds n).2 ((hGKK_pow v (2 * n)).2 u) (norm_nonneg _) zero_le_one
        _ ≤ r_a ^ n * Real.exp (-α₂ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right hpow_le (le_of_lt (Real.exp_pos _))
    rw [hval]
    calc ‖∑' n : ℕ, ((invSqrtCoeff n : ℂ) • G_KK ^ (2 * n)) u v‖
        ≤ ∑' n : ℕ, ‖((invSqrtCoeff n : ℂ) • G_KK ^ (2 * n)) u v‖ := norm_tsum_le_tsum_norm hsum_e.norm
      _ ≤ ∑' n : ℕ, r_a ^ n * Real.exp (-α₂ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) :=
          Summable.tsum_le_tsum hterm hsum_e.norm hgeom
      _ = (1 - r_a)⁻¹ * Real.exp (-α₂ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one hra0 hra1]
      _ ≤ C_invSK * Real.exp (-α₂ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
          have h1 : (1 - r_a)⁻¹ = 2 / (1 - a) := by
            simp only [r_a]; rw [show 1 - (1 + a) / 2 = (1 - a) / 2 by ring, inv_div]
          rw [h1]; simp only [C_invSK]
          exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
  have hXK_dec2 : ∀ u v : MajoranaIdx K k₀,
      ‖X_K u v‖ ≤ C_invSK * Real.exp (-α₂ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := by
    intro u v
    have hsum : Summable (fun n : ℕ => (((2 * n + 1 : ℕ) : ℂ)⁻¹) • G_KK ^ (2 * n + 1)) := by
      have hgeom : Summable (fun n : ℕ => a ^ (2 * n + 1)) := by
        simpa [pow_succ, pow_mul] using
          (summable_geometric_of_lt_one (sq_nonneg a) (by nlinarith)).mul_right a
      refine Summable.of_norm_bounded hgeom fun n => ?_
      rw [norm_smul, norm_inv, Complex.norm_natCast]
      have hinv1 : (((2 * n + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * n + 1))
      calc (((2 * n + 1 : ℕ) : ℝ))⁻¹ * ‖G_KK ^ (2 * n + 1)‖
          ≤ 1 * a ^ (2 * n + 1) :=
            mul_le_mul hinv1
              (le_trans (opNorm_pow_le_d G_KK (2 * n + 1)) (pow_le_pow_left₀ (opNorm_nonneg _) hGKK_norm _))
              (norm_nonneg _) zero_le_one
        _ = a ^ (2 * n + 1) := one_mul _
    let φ : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ →+ ℂ := ⟨⟨fun M => M u v, rfl⟩, fun _ _ => rfl⟩
    have hval : X_K u v = (2 : ℂ) * ∑' n : ℕ, ((((2 * n + 1 : ℕ) : ℂ)⁻¹) • G_KK ^ (2 * n + 1)) u v := by
      simp only [X_K, twoAtanhMat, Matrix.smul_apply, smul_eq_mul]
      congr 1
      exact (hsum.hasSum.map φ (hcont_K u v)).tsum_eq.symm
    have hsum_e : Summable (fun n : ℕ => ((((2 * n + 1 : ℕ) : ℂ)⁻¹) • G_KK ^ (2 * n + 1)) u v) :=
      (hsum.hasSum.map φ (hcont_K u v)).summable
    have hgeom : Summable (fun n : ℕ => r_a ^ n * Real.exp (-α₂ * (l1Dist u.1.1.1 v.1.1.1 : ℝ))) :=
      (summable_geometric_of_lt_one hra0 hra1).mul_right _
    have hterm : ∀ n : ℕ,
        ‖((((2 * n + 1 : ℕ) : ℂ)⁻¹) • G_KK ^ (2 * n + 1)) u v‖ ≤
          r_a ^ n * Real.exp (-α₂ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := by
      intro n
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast]
      have hinv1 : (((2 * n + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * n + 1))
      have hpow_le : r_a ^ (2 * n + 1) ≤ r_a ^ n := pow_le_pow_of_le_one hra0 (le_of_lt hra1) (by omega)
      calc (((2 * n + 1 : ℕ) : ℝ))⁻¹ * ‖(G_KK ^ (2 * n + 1)) u v‖
          ≤ 1 * (r_a ^ (2 * n + 1) * Real.exp (-α₂ * (l1Dist u.1.1.1 v.1.1.1 : ℝ))) :=
            mul_le_mul hinv1 ((hGKK_pow v (2 * n + 1)).2 u) (norm_nonneg _) zero_le_one
        _ ≤ r_a ^ n * Real.exp (-α₂ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right hpow_le (le_of_lt (Real.exp_pos _))
    rw [hval, norm_mul, Complex.norm_ofNat]
    calc 2 * ‖∑' n : ℕ, ((((2 * n + 1 : ℕ) : ℂ)⁻¹) • G_KK ^ (2 * n + 1)) u v‖
        ≤ 2 * ∑' n : ℕ, ‖((((2 * n + 1 : ℕ) : ℂ)⁻¹) • G_KK ^ (2 * n + 1)) u v‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_e.norm) (by norm_num)
      _ ≤ 2 * ∑' n : ℕ, r_a ^ n * Real.exp (-α₂ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum hterm hsum_e.norm hgeom) (by norm_num)
      _ = 2 * ((1 - r_a)⁻¹ * Real.exp (-α₂ * (l1Dist u.1.1.1 v.1.1.1 : ℝ))) := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one hra0 hra1]
      _ = C_invSK * Real.exp (-α₂ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := by
          have h1 : 2 * (1 - r_a)⁻¹ = 4 / (1 - a) := by
            simp only [r_a]; rw [show 1 - (1 + a) / 2 = (1 - a) / 2 by ring, inv_div]; ring
          rw [← mul_assoc, h1]
  have hSTK_dec2 : ∀ a u, ‖S_TK a u‖ ≤ C_S * Real.exp (-α₂ * (l1Dist a.1.1.1 u.1.1.1 : ℝ)) := by
    intro a u
    exact le_trans (hSTT_dec1 a (liftMode hKT u))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        simp only [liftMode]
        have hd : (0 : ℝ) ≤ (l1Dist a.1.1.1 u.1.1.1 : ℝ) := Nat.cast_nonneg _
        nlinarith)) (by positivity))
  have hB_dec : ∀ a u, ‖B a u‖ ≤ C_B * Real.exp (-(α₂ / 2) * (l1Dist a.1.1.1 u.1.1.1 : ℝ)) := by
    intro a u
    simpa [B, C_B, L_half, mul_assoc] using
      mat_mul_exp_decay S_TK S_K⁻¹ (by positivity) (by positivity) hα₂_pos hSTK_dec2 hSKi_dec2 a u
  have hWKK_dec : ∀ u v : MajoranaIdx K k₀,
      ‖W_KK u v‖ ≤ 4 * Real.exp (-(α₂ / 2) * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := by
    intro u v
    have hsub : W_KK u v = W_TT (liftMode hKT u) (liftMode hKT v) := by
      simp only [W_KK, G_KK, G_TT, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.submatrix_apply]
      by_cases huv : u = v
      · subst huv; simp
      · have hne : liftMode hKT u ≠ liftMode hKT v := fun h => huv (hlift_inj h)
        simp [huv, hne]
    rw [hsub]
    exact le_trans (hWTT_dec1 (liftMode hKT u) (liftMode hKT v))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        simp only [liftMode]
        have hd : (0 : ℝ) ≤ (l1Dist u.1.1.1 v.1.1.1 : ℝ) := Nat.cast_nonneg _
        nlinarith)) (by norm_num))
  have hCB0 : 0 ≤ C_B := by
    have h1 : 0 < 1 - Real.exp (-(α₂ / 2)) := by
      have := Real.exp_lt_one_iff.mpr (show -(α₂ / 2) < 0 by linarith); linarith
    positivity
  have hBW_dec : ∀ a v, ‖(B * W_KK) a v‖ ≤ C_BW * Real.exp (-(α₂ / 4) * (l1Dist a.1.1.1 v.1.1.1 : ℝ)) := by
    intro a v
    have h := mat_mul_exp_decay B W_KK hCB0 (by norm_num) (by linarith) hB_dec hWKK_dec a v
    have hdiv : α₂ / 2 / 2 = α₂ / 4 := by ring
    rw [hdiv] at h
    simpa [C_BW, L_quarter, mul_assoc] using h
  have hBt_dec : ∀ v b, ‖Bᵀ v b‖ ≤ C_B * Real.exp (-(α₂ / 4) * (l1Dist v.1.1.1 b.1.1.1 : ℝ)) := by
    intro v b
    rw [Matrix.transpose_apply, l1Dist_symm v.1.1.1 b.1.1.1]
    exact le_trans (hB_dec b v)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have hd : (0 : ℝ) ≤ (l1Dist b.1.1.1 v.1.1.1 : ℝ) := Nat.cast_nonneg _
        nlinarith)) hCB0)
  have hBWB_dec : ∀ a b, ‖(B * W_KK * Bᵀ) a b‖ ≤ C_BWB * Real.exp (-α_dec * (l1Dist a.1.1.1 b.1.1.1 : ℝ)) := by
    intro a b
    have hCBW0 : 0 ≤ C_BW := by
      have h1 : 0 < 1 - Real.exp (-(α₂ / 4)) := by
        have := Real.exp_lt_one_iff.mpr (show -(α₂ / 4) < 0 by linarith); linarith
      positivity
    have h := mat_mul_exp_decay (B * W_KK) Bᵀ hCBW0 hCB0 (by linarith) hBW_dec hBt_dec a b
    have hdiv : α₂ / 4 / 2 = α_dec := by simp only [α_dec]; ring
    rw [hdiv] at h
    simpa [C_BWB, L_eighth, mul_assoc] using h
  have hexp_mono : ∀ (γ : ℝ) (d : ℕ), α_dec ≤ γ →
      Real.exp (-γ * (d : ℝ)) ≤ Real.exp (-α_dec * (d : ℝ)) := fun γ d hγ =>
    Real.exp_le_exp.mpr (by have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d; nlinarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    calc ‖W_TT u v‖ ≤ 4 * Real.exp (-α₁ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := hWTT_dec1 u v
      _ ≤ 5 * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) :=
          mul_le_mul (by norm_num) (hexp_mono α₁ _ (by simp only [α_dec]; linarith))
            (le_of_lt (Real.exp_pos _)) (by norm_num)
      _ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt (Real.exp_pos _))
  · intro u v
    calc ‖G_TT u v‖ ≤ 5 * Real.exp (-α₁ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := hGTT_dec1 u v
      _ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) :=
          mul_le_mul (le_max_left _ _) (hexp_mono α₁ _ (by simp only [α_dec]; linarith))
            (le_of_lt (Real.exp_pos _)) (le_of_lt hCdec_pos)
  · intro u v
    calc ‖S_TT u v‖ ≤ C_S * Real.exp (-α₁ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := hSTT_dec1 u v
      _ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) :=
          mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _))
            (hexp_mono α₁ _ (by simp only [α_dec]; linarith))
            (le_of_lt (Real.exp_pos _)) (le_of_lt hCdec_pos)
  · intro u v
    calc ‖S_K⁻¹ u v‖ ≤ C_invSK * Real.exp (-α₂ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := hSKi_dec2 u v
      _ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) :=
          mul_le_mul (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
            (hexp_mono α₂ _ (by simp only [α_dec]; linarith))
            (le_of_lt (Real.exp_pos _)) (le_of_lt hCdec_pos)
  · intro u v
    calc ‖X_K u v‖ ≤ C_invSK * Real.exp (-α₂ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := hXK_dec2 u v
      _ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) :=
          mul_le_mul (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
            (hexp_mono α₂ _ (by simp only [α_dec]; linarith))
            (le_of_lt (Real.exp_pos _)) (le_of_lt hCdec_pos)
  · intro u v
    calc ‖B u v‖ ≤ C_B * Real.exp (-(α₂ / 2) * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := hB_dec u v
      _ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) :=
          mul_le_mul (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _))))
            (hexp_mono (α₂ / 2) _ (by simp only [α_dec]; linarith))
            (le_of_lt (Real.exp_pos _)) (le_of_lt hCdec_pos)
  · intro u v
    calc ‖C u v‖ = ‖W_TT u v - (B * W_KK * Bᵀ) u v‖ := rfl
      _ ≤ ‖W_TT u v‖ + ‖(B * W_KK * Bᵀ) u v‖ := norm_sub_le _ _
      _ ≤ 4 * Real.exp (-α₁ * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) +
          C_BWB * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) :=
          add_le_add (hWTT_dec1 u v) (hBWB_dec u v)
      _ ≤ 4 * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) +
          C_BWB * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hexp_mono α₁ _ (by simp only [α_dec]; linarith)) (by norm_num))
            (le_refl _)
      _ = (4 + C_BWB) * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := by ring
      _ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _))))
            (le_of_lt (Real.exp_pos _))

end PerturbedThermalTriviality
