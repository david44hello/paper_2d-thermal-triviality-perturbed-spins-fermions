-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.B2_Main
public import PerturbedThermalTriviality.Proofs.C3_TileHypothesis
public import PerturbedThermalTriviality.Proofs.B2_ContactScale
public import PerturbedThermalTriviality.Proofs.C3_SmallBox

/-!
# Thermal triviality of the perturbed quadratic model

The reduction chooses the error coefficient and a lower bound for the gap
parameter. After choosing that parameter, the same argument works at every
tile power. The translated Hamiltonian includes the isolated sites.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-- Apply Part (1) to each physical tile in local coordinates, remove
the padding, and invoke the graded reduction with zero bad weight. -/
private theorem thermal_half_accuracy
    (hBKAR : AbdesselamRivasseau1995BKAR)
    (hC1 : GradedReduction)
    (k₀ r : ℕ) (β J : ℝ)
    (hk₀ : 1 ≤ k₀) (hβ : 0 < β) (hJ : 0 ≤ J) :
    ∃ (lam₀ C_poly : ℝ) (deg : ℕ), 0 < lam₀ ∧ 0 < C_poly ∧
      ∀ (L : ℕ) (lam ε : ℝ)
        (sys : QuadraticMajoranaHam (openSquare L) k₀ r J lam),
        0 < L → 0 < ε → ε < (1 : ℝ) / 2 → lam ≤ lam₀ →
        IsFermThermallyTrivial (openSquare L) k₀
          (C_poly * (Real.log (((openSquare L).card : ℝ) / ε)) ^ deg)
          ε (gibbsState β sys.H) := by
  obtain ⟨lam₀, c, hlam₀, hc, hB2_1⟩ := theorem_B2_part_1_proof hBKAR k₀ r β J hk₀ hβ hJ
  obtain ⟨C₀, g₀, hC₀, hPart1⟩ := hB2_1 1 3 zero_lt_one (by norm_num)
  let J_eff : ℝ := (2 * (k₀ : ℝ) ^ 2 * J + lam₀) * ((2 * r + 1 : ℕ) : ℝ) ^ 2
  have hJ_eff : 0 ≤ J_eff := by positivity
  obtain ⟨a₀, c₀, qMax, _, hc₀, hqMax, hred⟩ := hC1 k₀ (2 * r) β J_eff hk₀ hβ hJ_eff
  obtain ⟨a, _, ha, hscale⟩ := exists_contact_scale a₀ c₀ C₀ c g₀ hc₀ hC₀ hc
  obtain ⟨d, C_poly, deg, _, hC_poly, hTriv⟩ := hred a c₀ 0 ha hc₀ le_rfl le_rfl hqMax.le
  refine ⟨lam₀, C_poly, deg, hlam₀, hC_poly, ?_⟩
  intro L lam ε sys hL hε0 hε1 hlam
  let sys_loc := quadHam_to_localEvenFermHam sys hlam
  have hH_eq : sys_loc.H = sys.H := quadHam_to_localEvenFermHam_H_eq sys hlam
  rw [← hH_eq]
  apply hTriv L ε sys_loc hL hε0 hε1
  intro u Lx Ly C D hTsub hDsubT hKi _hnotch _htK
  let ℓ := Real.log (100 * ((openSquare L).card : ℝ) / ε)
  let b := ⌈a * Real.log ℓ⌉₊
  let H_side := ⌈ℓ ^ d⌉₊
  let g := (b + 3) / 4
  have hcard_ge1 : (1 : ℝ) ≤ ((openSquare L).card : ℝ) := by
    have h1 : 1 ≤ (openSquare L).card := by
      have hIcc : (Finset.Icc (1 : ℤ) (L : ℤ)).card = L := by rw [Int.card_Icc]; omega
      simp only [openSquare, openRect, Finset.card_product, hIcc]
      nlinarith
    exact_mod_cast h1
  obtain ⟨hg, he⟩ := hscale a le_rfl _ ε hcard_ge1 hε0 hε1
  have hround : b / 4 ≤ g := by unfold g; omega
  have herr : C₀ * Real.exp (-c * (g : ℝ)) ≤ c₀ * ℓ ^ (-3 : ℤ) := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀.le) he
    exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hround) (neg_nonpos.mpr hc.le)
  refine quadHam_core_contacts (β := β) sys hlam hDsubT hTsub hKi C.hp_pos (by positivity) herr ?_
  let K := Finset.univ.biUnion (fun i => shiftedSites u (C.K i))
  have hIK : ∀ i, shiftedSites u (C.K i) ⊆ K := fun i _ hx =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
  have hKD : K ⊆ D := Finset.biUnion_subset.mpr fun i _ => hKi i
  have hKT : K ⊆ shiftedRect u Lx Ly := hKD.trans hDsubT
  have hlocal : ∀ i, C.K i ⊆ C.union := fun i _ hx =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
  have hsub : C.union ⊆ openRect Lx Ly := Finset.biUnion_subset.mpr fun i _ => C.hSub i
  let sys_pad := quadHam_core_pad sys hDsubT hTsub
  exact TileShift.translate_contacts u hlocal hsub (TileShift.union_eq u C.K) hIK hKT
    sys_pad β _ (hPart1 Lx Ly g H_side lam C (TileShift.anchored u sys_pad)
      (hg.trans hround) hlam)

/-- Part (2) for the full accuracy interval. On a single site the exact
preparation has range zero. Otherwise halving the tolerance costs a factor
of at most two in the logarithm of the volume divided by the tolerance. -/
theorem theorem_B2_part_2_proof
    (hBKAR : AbdesselamRivasseau1995BKAR)
    (hC1 : GradedReduction)
    (k₀ r : ℕ) (β J : ℝ)
    (hk₀ : 1 ≤ k₀) (hβ : 0 < β) (hJ : 0 ≤ J) :
    ∃ (lam₀ C_poly : ℝ) (deg : ℕ), 0 < lam₀ ∧ 0 < C_poly ∧
      ∀ (L : ℕ) (lam ε : ℝ)
        (sys : QuadraticMajoranaHam (openSquare L) k₀ r J lam),
        0 < L → 0 < ε → ε < 1 → lam ≤ lam₀ →
        IsFermThermallyTrivial (openSquare L) k₀
          (C_poly * Real.log (((openSquare L).card : ℝ) / ε) ^ deg)
          ε (gibbsState β sys.H) := by
  obtain ⟨lam₀, C, d, hlam₀, hC, hhalf⟩ := thermal_half_accuracy hBKAR hC1 k₀ r β J hk₀ hβ hJ
  refine ⟨lam₀, C * 2 ^ d, d, hlam₀, by positivity, ?_⟩
  intro L lam ε sys hL hε hε' hlam
  have hcard : (openSquare L).card = L * L := by
    have hIcc : (Finset.Icc (1 : ℤ) (L : ℤ)).card = L := by rw [Int.card_Icc]; omega
    simp only [openSquare, openRect, Finset.card_product, hIcc]
  let x := ((openSquare L).card : ℝ) / ε
  by_cases hs : L = 1
  · have hd : l1Diam (openSquare L) ≤ 0 := by
      rw [l1Diam_le_iff]
      intro u hu v hv
      simp only [openSquare, openRect, Finset.mem_product, Finset.mem_Icc] at hu hv
      unfold l1Dist
      omega
    have hx : 1 ≤ x := by
      unfold x
      rw [hcard, hs, le_div_iff₀ hε]
      simpa using hε'.le
    obtain ⟨hdens, heven⟩ := local_gibbs_density (quadHam_to_localEvenFermHam sys hlam) β
    rw [quadHam_to_localEvenFermHam_H_eq sys hlam] at hdens heven
    apply small_box_trivial hdens heven _ hε.le
    exact (show (l1Diam (openSquare L) : ℝ) ≤ 0 by exact_mod_cast hd).trans
      (mul_nonneg (by positivity) (pow_nonneg (Real.log_nonneg hx) _))
  have hx : 2 ≤ x := by
    have hn : (2 : ℝ) ≤ (openSquare L).card := by
      rw [hcard]
      exact_mod_cast (show 2 ≤ L * L by nlinarith [show 2 ≤ L by omega])
    unfold x
    rw [le_div_iff₀ hε]
    linarith
  have hlog : Real.log (((openSquare L).card : ℝ) / (ε / 2)) ≤ 2 * Real.log x := by
    rw [show ((openSquare L).card : ℝ) / (ε / 2) = 2 * x by unfold x; ring,
      Real.log_mul (by norm_num) (by linarith : x ≠ 0)]
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx]
  obtain ⟨m, p, anc, loc, layers, hp, hsum, hloc, hr, herr⟩ :=
    hhalf L lam (ε / 2) sys hL (by positivity) (by linarith) hlam
  refine ⟨m, p, anc, loc, layers, hp, hsum, hloc, fun i => (hr i).trans ?_, herr.trans (by linarith)⟩
  have hn : 1 ≤ ((openSquare L).card : ℝ) / (ε / 2) := by
    rw [show ((openSquare L).card : ℝ) / (ε / 2) = 2 * x by unfold x; ring]
    linarith
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hn) hlog d) hC.le

end PerturbedThermalTriviality
