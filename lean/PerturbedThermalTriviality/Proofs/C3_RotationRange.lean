-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_RotationBlocks

/-!
# Polynomial growth of the four-layer range

Work on scales at least one. The estimate is uniform in the size of
the square, including the two integer ceilings in the blocking step.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

def PowerBound (f : ℝ → ℝ) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ t : ℝ, 1 ≤ t → 0 ≤ f t ∧ f t ≤ C * t ^ d

namespace PowerBound

variable {f g : ℝ → ℝ}

lemma const {c : ℝ} (hc : 0 ≤ c) : PowerBound (fun _ => c) :=
  ⟨0,c+1,by positivity,fun _ _ => ⟨hc,by simp⟩⟩

lemma scale : PowerBound (fun x => x) :=
  ⟨1,1,zero_lt_one,fun _ hx => ⟨zero_le_one.trans hx,by simp⟩⟩

lemma add (hf : PowerBound f) (hg : PowerBound g) : PowerBound (fun t => f t + g t) := by
  obtain ⟨d,C,hC,hf⟩ := hf
  obtain ⟨e,D,hD,hg⟩ := hg
  refine ⟨max d e,C+D,by positivity,fun t ht => ?_⟩
  obtain ⟨h₁,h₂⟩ := hf t ht
  obtain ⟨h₃,h₄⟩ := hg t ht
  refine ⟨add_nonneg h₁ h₃,?_⟩
  rw [add_mul]
  exact add_le_add (h₂.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht (le_max_left _ _)) hC.le))
    (h₄.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (le_max_right _ _)) hD.le))

lemma mul (hf : PowerBound f) (hg : PowerBound g) : PowerBound (fun t => f t * g t) := by
  obtain ⟨d,C,hC,hf⟩ := hf
  obtain ⟨e,D,hD,hg⟩ := hg
  refine ⟨d+e,C*D,by positivity,fun t ht => ?_⟩
  obtain ⟨h₁,h₂⟩ := hf t ht
  obtain ⟨h₃,h₄⟩ := hg t ht
  refine ⟨mul_nonneg h₁ h₃,?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact mul_le_mul h₂ h₄ h₃ (h₁.trans h₂)

lemma pow (hf : PowerBound f) (n : ℕ) : PowerBound (fun t => f t ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using const (c := 1) zero_le_one
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

end PowerBound

def NatPowerBound (f : ℝ → ℕ) : Prop := PowerBound (fun t => (f t : ℝ))

namespace NatPowerBound

variable {f g : ℝ → ℕ}

lemma const (c : ℕ) : NatPowerBound (fun _ => c) := PowerBound.const (Nat.cast_nonneg _)

lemma add (hf : NatPowerBound f) (hg : NatPowerBound g) :
    NatPowerBound (fun t => f t + g t) := by
  unfold NatPowerBound at *
  simp only [Nat.cast_add]
  exact hf.add hg

lemma mul (hf : NatPowerBound f) (hg : NatPowerBound g) :
    NatPowerBound (fun t => f t * g t) := by
  unfold NatPowerBound at *
  simp only [Nat.cast_mul]
  exact hf.mul hg

lemma pow (hf : NatPowerBound f) (n : ℕ) : NatPowerBound (fun t => f t ^ n) := by
  unfold NatPowerBound at *
  simp only [Nat.cast_pow]
  exact hf.pow n

lemma ceil {b : ℝ → ℝ} (hb : PowerBound b) : NatPowerBound (fun t => ⌈b t⌉₊) := by
  obtain ⟨d,C,hC,hh⟩ := hb.add (PowerBound.const zero_le_one)
  obtain ⟨_,_,_,hb⟩ := hb
  exact ⟨d,C,hC,fun t ht => ⟨Nat.cast_nonneg _,
    (Nat.ceil_lt_add_one (hb t ht).1).le.trans (hh t ht).2⟩⟩

open IndexedEvolution.Bounds

lemma overlap_bound {b : ℝ → ℝ} (hf : NatPowerBound f) (hb : PowerBound b) :
    PowerBound (fun t => overlap (f t) (b t)) :=
  PowerBound.mul (NatPowerBound.pow (((const 2).mul hf).add (const 1)) 2) hb

lemma layers_bound {W : ℝ} {b : ℝ → ℝ} (hw : 0 ≤ W) (hb : PowerBound b) :
    NatPowerBound (fun t => layers t W (b t)) :=
  ceil ((((PowerBound.const (show 0 ≤ 2 * Real.exp 1 by positivity)).mul hb).add
    ((PowerBound.const (show (0:ℝ) ≤ 3 by norm_num)).mul PowerBound.scale)).add
      (PowerBound.const (show 0 ≤ 6 * W by positivity)))

lemma reach_bound {W : ℝ} {b : ℝ → ℝ} (hw : 0 ≤ W) (hf : NatPowerBound f) (hb : PowerBound b) :
    NatPowerBound (fun t => reach (f t) t W (b t)) := by
  have hc := (layers_bound hw (overlap_bound hf hb)).mul hf
  have hr := hf.add ((const 2).mul hc)
  have hl := layers_bound hw (overlap_bound hr (overlap_bound hc hb))
  have hp := (const 4).mul ((hf.add hc).add (const 1))
  have hq := (const 4).mul ((hr.add (hl.mul hr)).add (const 1))
  exact ((const 2).mul (hp.add hp)).add ((const 2).mul (hp.add hq))

theorem rotation_bound (P : Staggered.Scale) {J : ℝ} (hJ : 0 ≤ J) :
    NatPowerBound (fun t => StripCuts.rotationRange P.r ⌈P.cutoff*t⌉₊ t J) := by
  have hw := mul_nonneg (qbpMoment_nonneg 0 0) hJ
  have hN := ceil ((PowerBound.const P.hC).mul PowerBound.scale)
  have hr := (const P.r).add (hN.mul (const (P.r+1)))
  exact reach_bound hw ((const 2).mul hr) (overlap_bound hr (PowerBound.const hw))

end NatPowerBound

end PerturbedThermalTriviality
