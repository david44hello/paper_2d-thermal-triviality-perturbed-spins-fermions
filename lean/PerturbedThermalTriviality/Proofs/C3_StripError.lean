-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_StripCuts

/-!
# Uniform approximation cost of the parallel cut

A crude volume bound per line suffices. The uniform coefficient is
absorbed in the large-scale threshold and the shell cutoff is linear
in the logarithmic scale.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace StripCuts

open AxisCut

variable {Λ : Finset Site} {k r : ℕ} {J : ℝ} (K : LocalEvenFermHam Λ k r J)
  (v : Bool) (x : ℕ → ℤ) (N : ℕ)

noncomputable def loss (r : ℕ) (J z C ξ : ℝ) :=
  let M := costs r J z 0
  let W := costs r J z (2*M+ξ)
  C * Real.exp ((2*M+ξ)*r + 2*M + 2*W) *
    qbpShellCost r J z ((2*M+ξ)*((r : ℝ)+1)+1+1) * (1 - Real.exp (-1))⁻¹

noncomputable def paired (r : ℕ) (J C ξ : ℝ) :=
  loss r J 0 1 0 + loss r J (1/2) C ξ

noncomputable def threshold (r : ℕ) (J : ℝ) :=
  paired r J (prefactor r J) (rate r J) * J

lemma loss_eq {α : Type*} (A : GaussianLineData Λ k r J α) (z C ξ : ℝ)
    (h : A.intervalCost z = costs r J z) : A.deletionCost z C ξ 1 = loss r J z C ξ := by
  unfold GaussianLineData.deletionCost GaussianLineData.shellPrefactor
    GaussianLineData.deletionRate
  rw [h]
  rfl

lemma strength_le {α : Type*} (A : GaussianLineData Λ k r J α) (hs : A.strength = J)
    (h : ∀ i ∈ A.seeds, A.center i ∈ Λ) : A.totalStrength ≤ Λ.card * J := by
  rw [GaussianLineData.totalStrength, ← Finset.sum_fiberwise_of_maps_to (g := A.center)
    (t := Λ) h]
  refine (Finset.sum_le_sum (s := Λ) (g := fun _ => A.strength)
    (fun x _ => A.site x)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, hs]

lemma pair_bound {α : Type*} (A : GaussianLineData Λ k r J α)
    (hs : A.strength = J) (h : ∀ i ∈ A.seeds, A.center i ∈ Λ)
    (hcost : ∀ z, A.intervalCost z = costs r J z)
    {C : ℝ} (hC : 0 ≤ C) (ξ : ℝ) (N : ℕ) :
    A.truncCost 0 1 0 1 N + A.truncCost (1/2) C ξ 1 N ≤
      paired r J C ξ * J * Λ.card * Real.exp (-(N:ℝ)) := by
  have hp : 0 ≤ paired r J C ξ := by
    rw [paired, ← loss_eq A _ _ _ (hcost 0), ← loss_eq A _ _ _ (hcost (1/2))]
    exact add_nonneg (A.deletionCost_nonneg _ zero_le_one _ _)
      (A.deletionCost_nonneg _ hC _ _)
  have h₁ := mul_le_mul_of_nonneg_left (strength_le A hs h) hp
  rw [mul_comm _ J, ← mul_assoc] at h₁
  simp only [GaussianLineData.truncCost, loss_eq A _ _ _ (hcost _), neg_mul, one_mul,
    ← add_mul]
  exact mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le

lemma error_bound (j : ℕ) :
    error K v x N 1 j ≤ threshold r J * Λ.card * Real.exp (-(N:ℝ)) := by
  let Q := system K v x j
  exact pair_bound (line K v x j) rfl
    (fun X hx => Finset.mem_powerset.mp (AxisCut.sub Q v (x j) hx)
      (AxisCut.centered Q v (x j) X hx))
    (AxisCut.uniform_cost Q v (x j)) (zero_le_one.trans (prefactor_ge r K.hJ)) (rate r J) N

lemma scale_bound {n N : ℕ} {ε M ℓ : ℝ} (hn : 0 < n) (he : 0 < ε) (he' : ε < 1/2)
    (hlog : ℓ = Real.log (100 * (n : ℝ) / ε)) (hM : M ≤ ℓ) (hN : 3*ℓ ≤ N) :
    M * n * Real.exp (-(N:ℝ)) ≤ Real.exp (-ℓ) := by
  have hn' : (n : ℝ) ≤ Real.exp ℓ := by
    rw [hlog, Real.exp_log (by positivity), le_div_iff₀ he]
    nlinarith [show 0 < (n : ℝ) by exact_mod_cast hn]
  have hm : M ≤ Real.exp ℓ := by linarith [Real.add_one_le_exp ℓ]
  calc
    _ ≤ Real.exp ℓ * Real.exp ℓ * Real.exp (-(N:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hm hn' (Nat.cast_nonneg _)
        (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; linarith

lemma small_sum {m n : ℕ} {ε ℓ : ℝ} (hn : 0 < n) (he : 0 < ε) (he' : ε < 1/2)
    (hlog : ℓ = Real.log (100 * (n : ℝ) / ε)) (hm : m ≤ n)
    (f : ℕ → ℝ) (hf : ∀ i < m, f i ≤ Real.exp (-ℓ)) :
    Real.exp (∑ i ∈ Finset.range m, f i) - 1 ≤ ε/50 := by
  have h : (n : ℝ) * Real.exp (-ℓ) = ε / 100 := by
    rw [hlog, Real.exp_neg, Real.exp_log (by positivity : 0 < 100 * (n : ℝ) / ε)]
    field_simp
  have hsum : (∑ i ∈ Finset.range m, f i) ≤ ε / 100 := by
    refine (Finset.sum_le_sum (g := fun _ => Real.exp (-ℓ))
      (fun i hi => hf i (Finset.mem_range.mp hi))).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← h]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Real.exp_pos _).le
  have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(ε/100))) (Real.exp_pos (ε/100)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
  have h2 : Real.exp (ε/100) ≤ 2 := by nlinarith [Real.exp_pos (ε/100)]
  nlinarith [Real.exp_le_exp.mpr hsum]

/-- Any shell cutoff above three times the logarithmic scale is sufficient
once the fixed local constants have been absorbed. -/
theorem approximation {m : ℕ} {ε ℓ : ℝ} (hg : Spaced x r N m) (hn : 0 < Λ.card)
    (he : 0 < ε) (he' : ε < 1/2) (hlog : ℓ = Real.log (100 * (Λ.card : ℝ) / ε))
    (hm : m ≤ Λ.card) (hM : threshold r J ≤ ℓ) (hN : 3*ℓ ≤ N) :
    CutAmplitude.hs (state K v x N m - thermal K.H) ≤
      ε / 50 * CutAmplitude.hs (thermal K.H) := by
  refine (chain K v x N hg (lam := 1) zero_le_one).trans
    (mul_le_mul_of_nonneg_right (small_sum hn he he' hlog hm _ ?_) (CutAmplitude.hs_nonneg _))
  exact fun i _ => (error_bound K v x N i).trans (scale_bound hn he he' hlog hM hN)

variable {β : ℝ}

/-- Move the inverse temperature into every term before the first cut. -/
noncomputable def scaled (hβ : 0 < β) : LocalEvenFermHam Λ k r (β*J) where
  hk₀ := K.hk₀
  hJ := mul_nonneg hβ.le K.hJ
  h := fun X => (β : ℂ) • K.h X
  h_supp := fun X => isFermSupportedOn_smul _ (K.h_supp X)
  h_sub := fun X h => K.h_sub X (fun hh => h (by rw [hh,smul_zero]))
  h_diam := fun X h => K.h_diam X (fun hh => h (by rw [hh,smul_zero]))
  h_herm := fun X => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, (K.h_herm X).eq]
  h_even := fun X => isParityEven_smul _ (K.h_even X)
  h_bound := fun y hy => by
    simp only [opNorm, norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ.le,
      ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (K.h_bound y hy) hβ.le

lemma scaled_H (hβ : 0 < β) : (scaled K hβ).H = (β : ℂ) • K.H := by
  rw [LocalEvenFermHam.H, LocalEvenFermHam.H, Finset.smul_sum]
  rfl

theorem initial (hβ : 0 < β) :
    let Ω := thermal (scaled K hβ).H
    Ω * Ωᴴ = gibbsUnnorm β K.H ∧ 0 < (Ω * Ωᴴ).trace.re := by
  intro Ω
  have hh : K.H.IsHermitian := by
    simp only [LocalEvenFermHam.H, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun X _ => (K.h_herm X).eq
  have he : Ω = matExp (((-β/2 : ℝ) : ℂ) • K.H) := by
    unfold Ω thermal
    rw [scaled_H, smul_smul, show ((-(1/2 : ℝ) : ℂ) * (β : ℂ)) = ((-β/2 : ℝ) : ℂ) by
      push_cast; ring]
  have hpos := matExp_real_smul_posDef hh (-β/2)
  have h : Ω * Ωᴴ = gibbsUnnorm β K.H := by
    rw [he, hpos.isHermitian.eq]
    unfold gibbsUnnorm matExp
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    congr 2
    push_cast
    ring
  rw [h]
  refine ⟨rfl,posDef_trace_re_pos ?_⟩
  simpa only [gibbsUnnorm,Complex.ofReal_neg] using matExp_real_smul_posDef hh (-β)

end StripCuts

end PerturbedThermalTriviality
