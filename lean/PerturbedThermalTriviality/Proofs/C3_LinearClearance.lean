-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_GridScale

/-!
# Uniform linear clearance for all vertical seams

The shell cutoff is the ceiling of a constant times the logarithmic
scale. The clearance is chosen later. A common interval moment function
suffices across all seams, even with different sets of deleted terms.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered

structure Scale where
  r : ℕ
  width : ℕ
  a : ℝ
  hA : 0 ≤ a
  cutoff : ℝ
  hC : 0 ≤ cutoff
  moment : ℝ → ℝ
  nonneg : ∀ ξ, 0 ≤ moment ξ

namespace Scale

variable (P : Scale)

noncomputable def slope :=
  Real.exp (2*P.moment 0 + 2*P.moment (2*P.moment 0)) * P.moment (2*P.moment 0)

noncomputable def widthRate := (P.width : ℝ) + P.a + 2

noncomputable def reachRate :=
  P.widthRate + 2 * (P.r + (P.cutoff+1) * ((P.r : ℝ) + 1))

noncomputable def clearanceRate :=
  let M := P.moment 0
  let W₀ := P.moment (2*M)
  let V := P.moment (2*M+3)
  let W := P.moment (2*M+(2*M+3))
  1 + Real.log 1024 + 2*(P.slope*P.widthRate+1) +
    (4*M+3) * P.reachRate + 4*M + 2*W + 2*W₀ + P.widthRate*M + V

noncomputable def gap (ℓ : ℝ) := ⌈P.clearanceRate * ℓ⌉₊

lemma slope_nonneg : 0 ≤ P.slope := mul_nonneg (Real.exp_pos _).le (P.nonneg _)

lemma width_pos : 0 < P.widthRate := by
  have := P.hA
  unfold widthRate; positivity

lemma reach_pos : 0 < P.reachRate := by
  have := P.hC
  have := P.width_pos
  unfold reachRate; positivity

lemma clearance_ge : P.reachRate ≤ P.clearanceRate := by
  let M := P.moment 0
  have hm : 0 ≤ M := P.nonneg _
  have hw := P.nonneg (2*M)
  have hv := P.nonneg (2*M+3)
  have hw' := P.nonneg (2*M+(2*M+3))
  have h : P.reachRate ≤ (4*M+3)*P.reachRate :=
    le_mul_of_one_le_left P.reach_pos.le (by linarith)
  have hlog := Real.log_nonneg (by norm_num : 1 ≤ (1024 : ℝ))
  unfold clearanceRate
  dsimp only
  unfold M at *
  linarith only [h, hm, hw, hv, hw', hlog, mul_nonneg P.width_pos.le hm,
    mul_nonneg P.slope_nonneg P.width_pos.le]

lemma gap_bounds {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    P.reachRate * ℓ ≤ P.gap ℓ ∧ (P.gap ℓ : ℝ) ≤ (P.clearanceRate + 1)*ℓ := by
  have h := P.reach_pos.le.trans P.clearance_ge
  have hl := zero_le_one.trans hℓ
  exact ⟨(mul_le_mul_of_nonneg_right P.clearance_ge hl).trans (Nat.le_ceil _),
    le_trans (Nat.ceil_lt_add_one (mul_nonneg h hl)).le (by linarith)⟩

lemma width_bound {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    (((P.width + ⌈P.a * Real.log ℓ⌉₊ : ℕ) : ℝ) + 1) ≤ P.widthRate * ℓ := by
  have hx := Nat.ceil_lt_add_one (mul_nonneg P.hA (Real.log_nonneg hℓ))
  have hlog := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hℓ)
  unfold widthRate
  push_cast
  nlinarith [P.hA, mul_le_mul_of_nonneg_left hlog P.hA, Nat.cast_nonneg (α := ℝ) P.width]

lemma reach_bound {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    (((P.width + ⌈P.a * Real.log ℓ⌉₊ + 2 * VerticalSeam.radius P.r ⌈P.cutoff*ℓ⌉₊ : ℕ) : ℝ)) ≤
      P.reachRate * ℓ := by
  have hwidth := P.width_bound hℓ
  have hle : (⌈P.cutoff*ℓ⌉₊ : ℝ) ≤ (P.cutoff+1) * ℓ := by
    exact (Nat.ceil_lt_add_one (mul_nonneg P.hC (zero_le_one.trans hℓ))).le.trans (by linarith)
  unfold VerticalSeam.radius reachRate
  push_cast at hwidth ⊢
  linarith only [hwidth, mul_le_mul_of_nonneg_right hle (show 0 ≤ (P.r : ℝ)+1 by positivity),
    le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) P.r) hℓ]

lemma fit {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    P.width + ⌈P.a * Real.log ℓ⌉₊ + 2 * VerticalSeam.radius P.r ⌈P.cutoff*ℓ⌉₊ ≤ P.gap ℓ := by
  exact_mod_cast (P.reach_bound hℓ).trans (P.gap_bounds hℓ).1

/-- The tile power depends only on the scale parameters. The required
ceiling radius is between two linear functions of ℓ. -/
theorem grid {L n : ℕ} {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (hbig : 8 * ((P.clearanceRate+1) +
      (rateConstant P.slope P.width + 1) * (2*(P.clearanceRate+1)+1)) ≤ ℓ)
    (hn : n + 1 ≤ L) :
    let H := ⌈ℓ^(ratePower P.slope P.a + 3)⌉₊
    let w := L / (H/2) - 1
    let p := lowerRate P.slope P.a ℓ P.width
    4*H ≤ L → ∃ G : Grid L H n w (opportunities p ℓ),
      G.gap = P.gap ℓ ∧ G.stride = 2*P.gap ℓ+1 ∧ ℓ ≤ p^2 * (opportunities p ℓ : ℝ) :=
  make_grid P.slope_nonneg P.hA hℓ (by linarith [P.clearance_ge, P.reach_pos] :
    1 ≤ P.clearanceRate + 1) (P.gap_bounds hℓ).2 hbig hn

/-- The same radius and trial rate work on every seam with these moments. -/
theorem verify {Λ : Finset Site} {k : ℕ} {J : ℝ} {α β : Type*}
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (S : VerticalSeam Λ k P.r J α β)
    (hw : S.width = P.width) (hb : S.b = ⌈P.a * Real.log ℓ⌉₊)
    (hN : S.N = ⌈P.cutoff * ℓ⌉₊) (hm : S.m = P.gap ℓ) (hmom : S.moment = P.moment) :
    S.clearanceCost ℓ ≤ 3 * S.m ∧ lowerRate P.slope P.a ℓ P.width ≤ 1 / (32 * S.D ^ 4) := by
  have hcost : S.responseCost = P.slope * (((P.width + ⌈P.a * Real.log ℓ⌉₊ : ℕ) : ℝ) + 1) := by
    unfold VerticalSeam.responseCost VerticalSeam.deletedMass slope
    rw [hmom, hw, hb]
    ring
  refine ⟨?_, common_rate S hcost.le⟩
  have hre : (S.reach : ℝ) ≤ P.reachRate * ℓ := by
    rw [VerticalSeam.reach, hw, hb, hN]
    exact P.reach_bound hℓ
  have hgap : P.clearanceRate * ℓ ≤ S.m := by rw [hm]; exact Nat.le_ceil _
  have h1 := mul_le_mul_of_nonneg_left (P.width_bound hℓ) P.slope_nonneg
  have h2 := mul_le_mul_of_nonneg_right (P.width_bound hℓ) (P.nonneg 0)
  have h3 := mul_le_mul_of_nonneg_left hre
    (show 0 ≤ 4 * P.moment 0 + 3 by have := P.nonneg 0; positivity)
  have h4 := le_mul_of_one_le_right (Real.log_nonneg (by norm_num : 1 ≤ (1024 : ℝ))) hℓ
  have h5 (ξ : ℝ) := le_mul_of_one_le_right (P.nonneg ξ) hℓ
  unfold VerticalSeam.clearanceCost
  dsimp only
  rw [hcost, VerticalSeam.deletedMass, hw, hb, hmom]
  unfold clearanceRate at hgap
  dsimp only at hgap
  linarith only [hgap, hℓ, h1, h2, h3, h4, h5 0, h5 (2*P.moment 0),
    h5 (2*P.moment 0 + 3), h5 (2*P.moment 0 + (2*P.moment 0 + 3)),
    Nat.cast_nonneg (α := ℝ) S.m]

variable {L H n w m k : ℕ} {J : ℝ} {α : Type*}

/-- Place a supplied Gaussian line path on the common row grid.
All seams use the same candidate indices, including the exterior ones. -/
noncomputable def seam {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hb : 0 < ⌈P.a * Real.log ℓ⌉₊)
    (G : Grid L H n w m) (hg : G.gap = P.gap ℓ) (z : ℝ) (x : ℤ)
    (A : GaussianLineData (openSquare L) k P.r J α)
    (hx : ∀ q ∈ A.seeds, (x - (A.center q).1).natAbs ≤ P.width) :
    VerticalSeam (openSquare L) k P.r J α (Fin w × Fin m) where
  G := A
  z := z
  mark := fun q => (x, G.row q)
  width := P.width
  b := ⌈P.a * Real.log ℓ⌉₊
  N := ⌈P.cutoff * ℓ⌉₊
  m := P.gap ℓ
  positive := hb
  along := fun _ => hx
  fits := P.fit hℓ
  apart := by
    intro i j hij
    have := G.separated hij
    dsimp only
    omega

theorem seam_bounds {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hb : 0 < ⌈P.a * Real.log ℓ⌉₊)
    (G : Grid L H n w m) (hg : G.gap = P.gap ℓ) (z : ℝ) (x : ℤ)
    (A : GaussianLineData (openSquare L) k P.r J α)
    (hx : ∀ q ∈ A.seeds, (x - (A.center q).1).natAbs ≤ P.width)
    (hm : A.intervalCost z = P.moment) :
    let S := P.seam hℓ hb G hg z x A hx
    S.clearanceCost ℓ ≤ 3*S.m ∧ lowerRate P.slope P.a ℓ P.width ≤ 1 / (32 * S.D ^ 4) := by
  intro S
  exact P.verify hℓ S rfl rfl rfl rfl hm

end Scale
end Staggered

end PerturbedThermalTriviality
