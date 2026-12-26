-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_FullAssembly

/-!
# Order tests for a thinned pair or tile

The relative error is taken on the right of an amplitude. On squaring
this gives a comparison with the proposed success weight. Reversing
that comparison supplies the orientation used by the thinning trial.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace PhysicalCuts

variable {ι : Type} [Fintype ι] [DecidableEq ι] {z : ℝ}

/-- If the original amplitude differs by a small right multiplier
from its replacement, the replacement is within 1 ± z in order. -/
theorem right_comparison {X Y E : Matrix ι ι ℂ}
    (hz : 0 ≤ z) (hz' : z ≤ 1/4) (herr : opNorm E ≤ z/4) (h : X = Y * (1+E)) :
    loewnerLe (((1-z : ℝ) : ℂ) • (X * Xᴴ)) (Y * Yᴴ) ∧
    loewnerLe (Y * Yᴴ) (((1+z : ℝ) : ℂ) • (X * Xᴴ)) := by
  have he : opNorm Eᴴ ≤ 1/9 := by rw [opNorm_conjTranspose]; linarith
  obtain ⟨hl, hu⟩ := lemma_C_4_part1_F_sandwich Yᴴ Eᴴ he
  have hh : (1 + Eᴴ) * Yᴴ = Xᴴ := by
    rw [h, Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_one]
  rw [hh, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
    opNorm_conjTranspose] at hl hu
  have hy := Matrix.posSemidef_self_mul_conjTranspose Y
  constructor
  · have h₁ := loewnerLe_smul_real (show 0 ≤ 1-z by linarith) hu
    rw [smul_smul, ← Complex.ofReal_mul] at h₁
    have hs : (1-z) * (1+3*opNorm E) ≤ 1 := by nlinarith [opNorm_nonneg E]
    have hm := loewnerLe_smul_mono hy hs
    rw [Complex.ofReal_one, one_smul] at hm
    exact loewnerLe_trans h₁ hm
  · have h₁ := loewnerLe_smul_real (show 0 ≤ 1+z by linarith) hl
    rw [smul_smul, ← Complex.ofReal_mul] at h₁
    have hs : 1 ≤ (1+z) * (1-3*opNorm E) := by
      nlinarith [mul_le_mul_of_nonneg_left herr hz]
    have hm := loewnerLe_smul_mono hy hs
    rw [Complex.ofReal_one, one_smul] at hm
    exact loewnerLe_trans hm h₁

/-- The ratio in the incoming frame, in the orientation of the
horizontal and interior cuts. -/
theorem incident_comparison (P Q B : Matrix ι ι ℂ)
    (hQ : IsUnit Q.det) (hB : IsUnit B.det)
    (hz : 0 ≤ z) (hz' : z ≤ 1/4)
    (herr : opNorm (B⁻¹ * ((P * Q⁻¹)ᴴ - 1) * B) ≤ z/4) :
    loewnerLe (((1-z : ℝ) : ℂ) • (Pᴴ * (B * Bᴴ) * P)) (Qᴴ * (B * Bᴴ) * Q) ∧
    loewnerLe (Qᴴ * (B * Bᴴ) * Q) (((1+z : ℝ) : ℂ) • (Pᴴ * (B * Bᴴ) * P)) := by
  have h : Pᴴ * B = Qᴴ * B * (1 + B⁻¹ * ((P * Q⁻¹)ᴴ - 1) * B) := by
    have hi : Qᴴ * (P * Q⁻¹)ᴴ = Pᴴ := by
      rw [← Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc Qᴴ B B⁻¹, Matrix.mul_nonsing_inv _ hB, Matrix.mul_one,
      Matrix.mul_sub, hi, Matrix.mul_one, Matrix.sub_mul]
    abel
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using
    right_comparison hz hz' herr h

open TrialAssembly

variable {Λ tiles : Finset Site} {k : ℕ} {p bound : ℝ} {cap : Site → ℕ}
    {E : Finset Site → Prop}

/-- Insert the tested pair with either continuation. A failure incurs
one charge at x and success keeps the complementary resources. -/
theorem Thinning.incident (x : Site) (hc : 1 ≤ cap x)
    (L : Matrix ι ι ℂ →ₗ[ℂ] ClOp Λ k) (hL : ∀ Z, Z.PosSemidef → (L Z).PosSemidef)
    (P Q B : Matrix ι ι ℂ) (hQ : IsUnit Q.det) (hB : IsUnit B.det)
    (hz : 0 ≤ z) (hz' : z ≤ 1/4) (hp : 2*z ≤ p)
    (herr : opNorm (B⁻¹ * ((P * Q⁻¹)ᴴ - 1) * B) ≤ z/4) :
    let M := Pᴴ * (B * Bᴴ) * P
    let N := Qᴴ * (B * Bᴴ) * Q
    Thinning tiles p bound (spend x cap) E (L (((1-z : ℝ) : ℂ) • N)) →
    Thinning tiles p bound (spend x cap) (fun U => E (insert x U)) (L (M - ((1-z : ℝ) : ℂ) • N)) →
    Thinning tiles p bound cap E (L M) := by
  intro M N ha hb
  have h := Matrix.posSemidef_self_mul_conjTranspose B
  obtain ⟨hl, hu⟩ := incident_comparison P Q B hQ hB hz hz' herr
  exact .split x hc L hL (h.conjTranspose_mul_mul_same P) (h.conjTranspose_mul_mul_same Q)
    hz (by linarith) hp hl hu ha hb

/-- Restore the outer cut rotations after all instruments. The rotations
need not commute with any tile operator. -/
theorem Thinning.rotated (l : List (ContactTile Λ k p)) (hl : l.Pairwise ContactTile.Separate)
    {R : ClOp Λ k} (hr : R.PosSemidef) (he : IsParityEven R)
    (hs : ∀ A ∈ l, A.Ready R) (hc : ∀ A ∈ l, 1 ≤ cap A.x)
    {U : ClOp Λ k} (hu : IsUnitaryMat U)
    (hout : ∀ H Y, ContactTile.Outcome l R H Y → E H → 0 < Y.trace.re →
      LocalLeaf bound (U * Y * Uᴴ)) :
    Thinning tiles p bound cap E (U * ContactTile.run l R * Uᴴ) := by
  have ht (Y : ClOp Λ k) : (congruence U Y).trace = Y.trace := by
    change (U * Y * Uᴴ).trace = _
    rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul]
  exact .terminal l hl hr he hs hc (congruence U) ht (fun _ h => h.mul_mul_conjTranspose_same U) hout

end PhysicalCuts

end PerturbedThermalTriviality
