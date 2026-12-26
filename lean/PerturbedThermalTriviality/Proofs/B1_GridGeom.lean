-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.B1_Common

/-!
# Hastings Grid, 2-Lipschitz Deformation, and 8-Color King's Graph Geometry for Theorem B1(a)

Self-contained geometric and analytic lemmas for Section 5.3 of the paper:
1. 1D grid partition of `[1, L_box]` into `q = L_box / L_grid ≥ 3` intervals of length in `[L_grid, 2 L_grid)`.
2. Candidate windows `cand v t` (`t : Fin k`, `k = L_grid / (4500 R)`) around each interior grid vertex
   `v = (g_i, g_j)`, pairwise separated by `≥ 200 R`, within `L_grid / 45` of `v`, and numerical bounds
   (`k / 8 ≥ y`, `p_del * k / 2 ≥ y`, spoiling count `≤ 2 s`, MGF sum `≤ k / 8`, large-polymer sum `≤ e^{-y}`).
3. 2-Lipschitz horizontal deformation homeomorphism `Φ : ℝ × ℝ → ℝ × ℝ` moving each interior vertex `v`
   to its chosen deleted candidate `x_v`, with 2-Lipschitz inverse `Ψ`.
4. Deformed cell partition `cell : Fin q × Fin q → Finset Site` of `openSquare L_box`:
   every cell is nonempty, `linfDiam (cell c) ≤ 3 * L_grid`, King-adjacent pairs have distance `≤ 5 * L_grid`,
   and any support `A` of `linfDiam A ≤ d' < L_grid / 10` meets only pairwise King-adjacent cells and
   if it meets `≥ 3` cells then `∃ v, ∀ z ∈ A, linfDist z x_v ≤ 4 * d'`.
5. Explicit 8-coloring of undirected King-graph edges on `Fin q × Fin q`.
-/

@[expose] public section

namespace PerturbedThermalTriviality

/-! ## 1. Numerical bounds for Hastings grid parameters -/

/-- For `n ≥ 1` and `0 < ε < 1`, `y = log (8 n / ε) > 2`. -/
lemma b1_y_gt_two {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    2 < Real.log (8 * (n : ℝ) / ε) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h8 : (8 : ℝ) < 8 * (n : ℝ) / ε := by
    rw [lt_div_iff₀ hε0]; nlinarith
  have he2 : Real.exp 2 < 8 := by
    have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have hlt : Real.exp 2 < 8 * (n : ℝ) / ε := lt_trans he2 h8
  calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
    _ < Real.log (8 * (n : ℝ) / ε) := Real.log_lt_log (Real.exp_pos 2) hlt

/-- Key parameter inequalities for `p_del = exp (-2 β J (13 R)²)`, `L_grid = ⌈40000 R p_del⁻¹ y⌉`,
and `k = L_grid / (4500 R)`. -/
lemma b1_grid_param_bounds {R n : ℕ} {β J ε : ℝ}
    (hR : 1 ≤ R) (hn : 1 ≤ n) (hβ : 0 < β) (hJ : 0 ≤ J) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let y : ℝ := Real.log (8 * (n : ℝ) / ε)
    let p_del : ℝ := Real.exp (-2 * β * J * ((13 * R : ℕ) : ℝ) ^ 2)
    let L_grid : ℕ := Nat.ceil (40000 * (R : ℝ) * p_del⁻¹ * y)
    let k : ℕ := L_grid / (4500 * R)
    0 < p_del ∧ p_del ≤ 1 ∧ 2 < y ∧
    80000 * R < L_grid ∧
    16 ≤ k ∧
    y ≤ (k : ℝ) / 8 ∧
    y ≤ p_del * (k : ℝ) / 2 := by
  dsimp only
  set y : ℝ := Real.log (8 * (n : ℝ) / ε)
  set p_del : ℝ := Real.exp (-2 * β * J * ((13 * R : ℕ) : ℝ) ^ 2)
  set L_grid : ℕ := Nat.ceil (40000 * (R : ℝ) * p_del⁻¹ * y)
  set k : ℕ := L_grid / (4500 * R)
  have hp_pos : 0 < p_del := Real.exp_pos _
  have hp_le1 : p_del ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ 2 * β * J * ((13 * R : ℕ) : ℝ) ^ 2 := by positivity
    linarith)
  have hpinv_ge1 : 1 ≤ p_del⁻¹ := (one_le_inv₀ hp_pos).mpr hp_le1
  have hy2 : 2 < y := b1_y_gt_two hn hε0 hε1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hL_ge : 40000 * (R : ℝ) * p_del⁻¹ * y ≤ (L_grid : ℝ) := Nat.le_ceil _
  have hL_gt : (80000 * (R : ℝ)) < (L_grid : ℝ) := by
    have h1 : 40000 * (R : ℝ) * 1 * 2 < 40000 * (R : ℝ) * p_del⁻¹ * y := by
      have : 2 < p_del⁻¹ * y := by nlinarith
      nlinarith
    linarith
  have hL_gt_nat : 80000 * R < L_grid := by
    have : ((80000 * R : ℕ) : ℝ) < (L_grid : ℝ) := by push_cast; exact hL_gt
    exact_mod_cast this
  -- Lower bound on `k`: `(L_grid : ℝ) / (4500 * R) - 1 < k`
  have h4500_pos : (0 : ℝ) < (4500 * R : ℝ) := by positivity
  have hk_ge_real : (L_grid : ℝ) / (4500 * (R : ℝ)) - 1 < (k : ℝ) := by
    have hmod := Nat.div_add_mod L_grid (4500 * R)
    have hlt := Nat.mod_lt L_grid (show 0 < 4500 * R by omega)
    have h1 : (L_grid : ℝ) < (4500 * (R : ℝ)) * ((k : ℝ) + 1) := by
      have hnat : L_grid < 4500 * R * (k + 1) := by
        have h1 : 4500 * R * (k + 1) = 4500 * R * k + 4500 * R := by ring
        rw [h1]
        have h2 : L_grid = 4500 * R * k + L_grid % (4500 * R) :=
          (Nat.div_add_mod L_grid (4500 * R)).symm
        omega
      have : (L_grid : ℝ) < ((4500 * R * (k + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at this; linarith
    have h2 : (L_grid : ℝ) / (4500 * (R : ℝ)) < (k : ℝ) + 1 := (div_lt_iff₀ h4500_pos).mpr (by linarith)
    linarith
  have hk_ge_8pinvy : 8 * p_del⁻¹ * y ≤ (k : ℝ) := by
    have h1 : 40000 * (R : ℝ) * p_del⁻¹ * y / (4500 * (R : ℝ)) = (80 / 9 : ℝ) * p_del⁻¹ * y := by
      field_simp [hR_pos.ne']; ring
    have h2 : (80 / 9 : ℝ) * p_del⁻¹ * y ≤ (L_grid : ℝ) / (4500 * (R : ℝ)) := by
      rw [← h1]
      exact div_le_div_of_nonneg_right hL_ge h4500_pos.le
    have h3 : (8 / 9 : ℝ) * p_del⁻¹ * y > 1 := by nlinarith
    linarith
  have hk_ge16 : 16 ≤ k := by
    have : (16 : ℝ) ≤ (k : ℝ) := by nlinarith
    exact_mod_cast this
  have hk8 : y ≤ (k : ℝ) / 8 := by nlinarith
  have hpk2 : y ≤ p_del * (k : ℝ) / 2 := by
    have hmul : 8 * y ≤ p_del * (k : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hk_ge_8pinvy hp_pos.le
      have hcancel : p_del * (8 * p_del⁻¹ * y) = 8 * y := by
        field_simp [hp_pos.ne']
      linarith
    linarith
  exact ⟨hp_pos, hp_le1, hy2, hL_gt_nat, hk_ge16, hk8, hpk2⟩

/-- MGF exponent bound: `k * (201 R)^2 * ∑_{s=1}^N s^2 (4 D)^{s-1} (e ν)^s ≤ k / 8`. -/
lemma b1_mgf_sum_le (R k N : ℕ) (hR : 1 ≤ R) :
    let D_deg : ℕ := (12 * R + 1) ^ 2
    let ν : ℝ := 3 * Real.exp 1 * b1ParamA R / 2
    (k : ℝ) * ((201 * R : ℕ) : ℝ) ^ 2 *
      (∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ 2 * ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) * (Real.exp 1 * ν) ^ s) ≤
      (k : ℝ) / 8 := by
  dsimp only
  set D_deg : ℕ := (12 * R + 1) ^ 2
  set ν : ℝ := 3 * Real.exp 1 * b1ParamA R / 2
  have hDa : (D_deg : ℝ) * b1ParamA R = (10 : ℝ) ^ (-12 : ℤ) := by
    simpa [D_deg] using b1ParamA_mul_D_b1 R
  have ha_pos : 0 < b1ParamA R := b1ParamA_pos_b1 R
  have hν_pos : 0 < ν := by positivity
  have he_le : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hD_pos : (0 : ℝ) < (D_deg : ℝ) := by positivity
  -- Bound `r := 4 * (4 * D_deg * (e * ν)) ≤ 1 / 2`.
  let x : ℝ := ((4 * D_deg : ℕ) : ℝ) * (Real.exp 1 * ν)
  have hx_eq : x = 6 * (Real.exp 1) ^ 2 * (10 : ℝ) ^ (-12 : ℤ) := by
    simp only [x, ν]; push_cast
    calc 4 * (D_deg : ℝ) * (Real.exp 1 * (3 * Real.exp 1 * b1ParamA R / 2))
        = 6 * (Real.exp 1) ^ 2 * ((D_deg : ℝ) * b1ParamA R) := by ring
      _ = 6 * (Real.exp 1) ^ 2 * (10 : ℝ) ^ (-12 : ℤ) := by rw [hDa]
  have hx_le : 4 * x ≤ (1 : ℝ) / 2 := by
    rw [hx_eq]
    have hsq : (Real.exp 1) ^ 2 ≤ 9 := by nlinarith [Real.exp_pos 1]
    have h1 : 4 * (6 * (Real.exp 1) ^ 2 * (10 : ℝ) ^ (-12 : ℤ)) ≤ 4 * (6 * 9 * (10 : ℝ) ^ (-12 : ℤ)) := by
      gcongr
    norm_num at h1; linarith
  -- Term bound for `s ≥ 1`: `s^2 * (4D)^{s-1} * (eν)^s ≤ 4 * (eν) * (4x)^{s-1}`.
  have hterm : ∀ s ∈ Finset.Icc 1 N,
      (s : ℝ) ^ 2 * ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) * (Real.exp 1 * ν) ^ s ≤
        4 * (Real.exp 1 * ν) * (4 * x) ^ (s - 1) := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hs_eq : s = (s - 1) + 1 := (Nat.sub_add_cancel hs1).symm
    have hpow1 : (Real.exp 1 * ν) ^ s = (Real.exp 1 * ν) * (Real.exp 1 * ν) ^ (s - 1) := by
      conv_lhs => rw [hs_eq, pow_succ]
      ring
    have hpow2 : (4 : ℝ) ^ s = 4 * (4 : ℝ) ^ (s - 1) := by
      conv_lhs => rw [hs_eq, pow_succ]
      ring
    calc (s : ℝ) ^ 2 * ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) * (Real.exp 1 * ν) ^ s
        ≤ (4 : ℝ) ^ s * ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) * (Real.exp 1 * ν) ^ s := by
          gcongr; exact nat_sq_le_four_pow s
      _ = 4 * (Real.exp 1 * ν) * (4 * (((4 * D_deg : ℕ) : ℝ) * (Real.exp 1 * ν))) ^ (s - 1) := by
          rw [hpow1, hpow2, mul_pow, mul_pow]; ring
      _ = 4 * (Real.exp 1 * ν) * (4 * x) ^ (s - 1) := rfl
  -- Geometric series sum `≤ 2`.
  have hgeom : ∑ s ∈ Finset.Icc 1 N, (4 * x) ^ (s - 1) ≤ 2 := by
    have h4x_nn : 0 ≤ 4 * x := by positivity
    have h4x_lt1 : 4 * x < 1 := by linarith
    have hshift : ∑ s ∈ Finset.Icc 1 N, (4 * x) ^ (s - 1) = ∑ j ∈ Finset.range N, (4 * x) ^ j := by
      refine Finset.sum_bij (fun s _ => s - 1) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_Icc] at hs; simp only [Finset.mem_range]; omega
      · intro s₁ hs₁ s₂ hs₂ heq; simp only [Finset.mem_Icc] at hs₁ hs₂; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hshift, geom_sum_eq h4x_lt1.ne]
    have hneg : ((4 * x) ^ N - 1) / (4 * x - 1) = (1 - (4 * x) ^ N) / (1 - 4 * x) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [hneg, div_le_iff₀ (by linarith)]
    have : 0 ≤ (4 * x) ^ N := pow_nonneg h4x_nn N
    linarith
  have hsum_le : ∑ s ∈ Finset.Icc 1 N,
      (s : ℝ) ^ 2 * ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) * (Real.exp 1 * ν) ^ s ≤
      8 * (Real.exp 1 * ν) := by
    calc _ ≤ ∑ s ∈ Finset.Icc 1 N, 4 * (Real.exp 1 * ν) * (4 * x) ^ (s - 1) :=
          Finset.sum_le_sum hterm
      _ = 4 * (Real.exp 1 * ν) * ∑ s ∈ Finset.Icc 1 N, (4 * x) ^ (s - 1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (Real.exp 1 * ν) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 8 * (Real.exp 1 * ν) := by ring
  -- Now bound `((201 R)^2) * 8 * (e * ν) ≤ 1 / 8`.
  have hratio : ((201 * R : ℕ) : ℝ) ^ 2 ≤ 289 * (D_deg : ℝ) := by
    have hnat : (201 * R) ^ 2 ≤ 289 * (12 * R + 1) ^ 2 := by nlinarith
    have hcast : (((201 * R) ^ 2 : ℕ) : ℝ) ≤ ((289 * (12 * R + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [D_deg, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hcoeff : ((201 * R : ℕ) : ℝ) ^ 2 * (8 * (Real.exp 1 * ν)) ≤ (1 : ℝ) / 8 := by
    have hsq : (Real.exp 1) ^ 2 ≤ 9 := by nlinarith [Real.exp_pos 1]
    calc ((201 * R : ℕ) : ℝ) ^ 2 * (8 * (Real.exp 1 * ν))
        ≤ (289 * (D_deg : ℝ)) * (8 * (Real.exp 1 * ν)) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = 289 * 12 * (Real.exp 1) ^ 2 * ((D_deg : ℝ) * b1ParamA R) := by simp only [ν]; ring
      _ = 289 * 12 * (Real.exp 1) ^ 2 * (10 : ℝ) ^ (-12 : ℤ) := by rw [hDa]
      _ ≤ 289 * 12 * 9 * (10 : ℝ) ^ (-12 : ℤ) := by gcongr
      _ ≤ (1 : ℝ) / 8 := by norm_num
  calc (k : ℝ) * ((201 * R : ℕ) : ℝ) ^ 2 *
        (∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ 2 * ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) * (Real.exp 1 * ν) ^ s)
      ≤ (k : ℝ) * ((201 * R : ℕ) : ℝ) ^ 2 * (8 * (Real.exp 1 * ν)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (k : ℝ) * (((201 * R : ℕ) : ℝ) ^ 2 * (8 * (Real.exp 1 * ν))) := by ring
    _ ≤ (k : ℝ) * ((1 : ℝ) / 8) := mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg k)
    _ = (k : ℝ) / 8 := by ring

/-- Large-polymer tail bound: for `s_min` with `60 * R * s_min ≥ L_grid` and `L_grid ≥ 40000 * R * y`
(`y > 2`), `∑_{s = s_min}^N (4 D)^{s-1} ν^s ≤ exp (-y)`. -/
lemma b1_large_poly_sum_le (R s_min N : ℕ) (y : ℝ)
    (hR : 1 ≤ R) (hy : 2 < y) (hs : y ≤ (s_min : ℝ)) :
    let D_deg : ℕ := (12 * R + 1) ^ 2
    let ν : ℝ := 3 * Real.exp 1 * b1ParamA R / 2
    ∑ s ∈ Finset.Icc s_min N, ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) * ν ^ s ≤ Real.exp (-y) := by
  dsimp only
  set D_deg : ℕ := (12 * R + 1) ^ 2
  set ν : ℝ := 3 * Real.exp 1 * b1ParamA R / 2
  have hDa : (D_deg : ℝ) * b1ParamA R = (10 : ℝ) ^ (-12 : ℤ) := by
    simpa [D_deg] using b1ParamA_mul_D_b1 R
  have ha_pos : 0 < b1ParamA R := b1ParamA_pos_b1 R
  have hν_pos : 0 < ν := by positivity
  have hD_ge1 : (1 : ℝ) ≤ ((4 * D_deg : ℕ) : ℝ) := by
    have : 1 ≤ 4 * D_deg := by simp only [D_deg]; nlinarith
    exact_mod_cast this
  let r : ℝ := ((4 * D_deg : ℕ) : ℝ) * ν
  have hr_eq : r = 6 * Real.exp 1 * (10 : ℝ) ^ (-12 : ℤ) := by
    simp only [r, ν]; push_cast
    calc 4 * (D_deg : ℝ) * (3 * Real.exp 1 * b1ParamA R / 2)
        = 6 * Real.exp 1 * ((D_deg : ℝ) * b1ParamA R) := by ring
      _ = 6 * Real.exp 1 * (10 : ℝ) ^ (-12 : ℤ) := by rw [hDa]
  have hr_le : r ≤ Real.exp (-1) / 2 := by
    have he_le : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hexp_ge : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) he_le
    rw [hr_eq]
    have h1 : 6 * Real.exp 1 * (10 : ℝ) ^ (-12 : ℤ) ≤ 6 * 3 * (10 : ℝ) ^ (-12 : ℤ) := by gcongr
    norm_num at h1; linarith
  have hr_nn : 0 ≤ r := by positivity
  have hr_le_half : r ≤ (1 : ℝ) / 2 := by
    have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hs_pos : 1 ≤ s_min := by
    have : (1 : ℝ) < (s_min : ℝ) := by linarith
    exact_mod_cast this.le
  have hterm : ∀ s ∈ Finset.Icc s_min N, ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) * ν ^ s ≤ r ^ s := by
    intro s _
    have hpow := pow_le_pow_right₀ hD_ge1 (Nat.sub_le s 1)
    calc ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) * ν ^ s
        ≤ ((4 * D_deg : ℕ) : ℝ) ^ s * ν ^ s := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = r ^ s := (mul_pow _ _ _).symm
  have hgeom : ∑ s ∈ Finset.Icc s_min N, r ^ s ≤ 2 * r ^ s_min := by
    by_cases hle : s_min ≤ N
    · have hr_lt1 : r < 1 := by linarith
      have hshift : ∑ s ∈ Finset.Icc s_min N, r ^ s =
          r ^ s_min * ∑ k ∈ Finset.range (N + 1 - s_min), r ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun s _ => s - s_min) ?_ ?_ ?_ ?_
        · intro s hs; simp only [Finset.mem_Icc] at hs; simp only [Finset.mem_range]; omega
        · intro s₁ hs₁ s₂ hs₂ heq; simp only [Finset.mem_Icc] at hs₁ hs₂; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨s_min + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro s hs; simp only [Finset.mem_Icc] at hs; rw [← pow_add, Nat.add_sub_of_le hs.1]
      rw [hshift, geom_sum_eq hr_lt1.ne]
      have hneg : (r ^ (N + 1 - s_min) - 1) / (r - 1) = (1 - r ^ (N + 1 - s_min)) / (1 - r) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hneg]
      have hfrac : (1 - r ^ (N + 1 - s_min)) / (1 - r) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ r ^ (N + 1 - s_min) := pow_nonneg hr_nn _
        linarith
      calc r ^ s_min * ((1 - r ^ (N + 1 - s_min)) / (1 - r))
          ≤ r ^ s_min * 2 := mul_le_mul_of_nonneg_left hfrac (pow_nonneg hr_nn _)
        _ = 2 * r ^ s_min := by ring
    · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]; positivity
  have h2r : 2 * r ^ s_min ≤ (Real.exp (-1)) ^ s_min := by
    have h1 : r ^ s_min ≤ (Real.exp (-1) / 2) ^ s_min := pow_le_pow_left₀ hr_nn hr_le s_min
    have h2 : (Real.exp (-1) / 2) ^ s_min = (Real.exp (-1)) ^ s_min / 2 ^ s_min := div_pow _ _ _
    have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ s_min := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ s_min := pow_le_pow_right₀ (by norm_num) hs_pos
      simpa using this
    calc 2 * r ^ s_min ≤ 2 * ((Real.exp (-1)) ^ s_min / 2 ^ s_min) := by rw [← h2]; linarith
      _ ≤ 2 * ((Real.exp (-1)) ^ s_min / 2) := by
          gcongr
      _ = (Real.exp (-1)) ^ s_min := by ring
  have hexp : (Real.exp (-1)) ^ s_min ≤ Real.exp (-y) := by
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr; linarith
  exact le_trans (Finset.sum_le_sum hterm) (le_trans hgeom (le_trans h2r hexp))

/-! ## 2. Hastings Grid, Candidate Windows, and 2-Lipschitz Deformation -/

/-- Grid coordinate `g_j` (`0 ≤ j ≤ q`) partitioning `[1, L_box]` into `q = L_box / L_grid` intervals
of length in `[L_grid, 2 * L_grid)`. -/
def gridCoord (L_box L_grid : ℕ) (j : ℕ) : ℤ :=
  let q := L_box / L_grid
  if j < q then 1 + (j * L_grid : ℤ) else (L_box : ℤ) + 1

lemma gridCoord_step {L_box L_grid : ℕ} (hq : 3 ≤ L_box / L_grid) (hL : 0 < L_grid)
    (j : ℕ) (hj : j < L_box / L_grid) :
    (L_grid : ℤ) ≤ gridCoord L_box L_grid (j + 1) - gridCoord L_box L_grid j ∧
    gridCoord L_box L_grid (j + 1) - gridCoord L_box L_grid j < 2 * (L_grid : ℤ) := by
  let q := L_box / L_grid
  have hmod := Nat.div_add_mod L_box L_grid
  have hlt := Nat.mod_lt L_box hL
  dsimp only [gridCoord]
  rw [if_pos hj]
  by_cases h1 : j + 1 < L_box / L_grid
  · rw [if_pos h1]
    have hmul : ((j + 1 : ℕ) : ℤ) * (L_grid : ℤ) = (j : ℤ) * (L_grid : ℤ) + (L_grid : ℤ) := by
      push_cast; ring
    constructor <;> (push_cast; linarith)
  · rw [if_neg h1]
    have hjeq : j + 1 = L_box / L_grid := by omega
    have hLbox : L_box = (L_box / L_grid) * L_grid + L_box % L_grid := by
      linarith [Nat.div_add_mod L_box L_grid, mul_comm L_grid (L_box / L_grid)]
    have hLbox_z : (L_box : ℤ) = ((L_box / L_grid : ℕ) : ℤ) * (L_grid : ℤ) + (L_box % L_grid : ℤ) := by
      exact_mod_cast hLbox
    have hmul : ((L_box / L_grid : ℕ) : ℤ) * (L_grid : ℤ) = (j : ℤ) * (L_grid : ℤ) + (L_grid : ℤ) := by
      rw [← hjeq]; push_cast; ring
    have hlt_z : (L_box % L_grid : ℤ) < (L_grid : ℤ) := by exact_mod_cast hlt
    have hnn_z : (0 : ℤ) ≤ (L_box % L_grid : ℤ) := Int.natCast_nonneg _
    constructor <;> linarith

/-- Interior grid vertex `v_{i,j} = (g_{i+1}, g_{j+1})` for `i, j : Fin (q - 1)`. -/
def interiorVertex (L_box L_grid : ℕ) (ij : Fin (L_box / L_grid - 1) × Fin (L_box / L_grid - 1)) : Site :=
  (gridCoord L_box L_grid (ij.1.1 + 1), gridCoord L_box L_grid (ij.2.1 + 1))

lemma interiorVertex_mem_openSquare {L_box L_grid : ℕ}
    (hq : 3 ≤ L_box / L_grid) (hL : 0 < L_grid)
    (ij : Fin (L_box / L_grid - 1) × Fin (L_box / L_grid - 1)) :
    interiorVertex L_box L_grid ij ∈ openSquare L_box := by
  let q := L_box / L_grid
  have hLbox : q * L_grid ≤ L_box := Nat.div_mul_le_self L_box L_grid
  have hi : ij.1.1 + 1 < L_box / L_grid := by have := ij.1.isLt; omega
  have hj : ij.2.1 + 1 < L_box / L_grid := by have := ij.2.isLt; omega
  simp only [openSquare, openRect, Finset.mem_product, Finset.mem_Icc, interiorVertex, gridCoord,
    hi, hj, ↓reduceIte]
  have h1 : (ij.1.1 + 1) * L_grid ≤ (q - 1) * L_grid := Nat.mul_le_mul_right L_grid (by have := ij.1.isLt; omega)
  have h2 : (ij.2.1 + 1) * L_grid ≤ (q - 1) * L_grid := Nat.mul_le_mul_right L_grid (by have := ij.2.isLt; omega)
  have h3 : (q - 1) * L_grid + L_grid ≤ L_box := by
    have : (q - 1) * L_grid + L_grid = q * L_grid := by
      have : q = (q - 1) + 1 := by omega
      conv_rhs => rw [this]
      ring
    omega
  have h1z : ((ij.1.1 : ℤ) + 1) * (L_grid : ℤ) ≤ ((q - 1 : ℕ) : ℤ) * (L_grid : ℤ) := by exact_mod_cast h1
  have h2z : ((ij.2.1 : ℤ) + 1) * (L_grid : ℤ) ≤ ((q - 1 : ℕ) : ℤ) * (L_grid : ℤ) := by exact_mod_cast h2
  have h3z : ((q - 1 : ℕ) : ℤ) * (L_grid : ℤ) + (L_grid : ℤ) ≤ (L_box : ℤ) := by exact_mod_cast h3
  have hpos1 : (0 : ℤ) ≤ ((ij.1.1 : ℤ) + 1) * (L_grid : ℤ) := by positivity
  have hpos2 : (0 : ℤ) ≤ ((ij.2.1 : ℤ) + 1) * (L_grid : ℤ) := by positivity
  constructor <;> constructor <;> (push_cast; omega)

lemma interiorVertex_sep {L_box L_grid : ℕ}
    (hq : 3 ≤ L_box / L_grid) (hL : 0 < L_grid)
    {u w : Fin (L_box / L_grid - 1) × Fin (L_box / L_grid - 1)} (hne : u ≠ w) :
    L_grid ≤ linfDist (interiorVertex L_box L_grid u) (interiorVertex L_box L_grid w) := by
  have hu1 : u.1.1 + 1 < L_box / L_grid := by have := u.1.isLt; omega
  have hu2 : u.2.1 + 1 < L_box / L_grid := by have := u.2.isLt; omega
  have hw1 : w.1.1 + 1 < L_box / L_grid := by have := w.1.isLt; omega
  have hw2 : w.2.1 + 1 < L_box / L_grid := by have := w.2.isLt; omega
  simp only [linfDist, interiorVertex, gridCoord, hu1, hu2, hw1, hw2, ↓reduceIte]
  by_cases h1 : u.1 = w.1
  · have h2 : u.2.1 ≠ w.2.1 := fun h => hne (Prod.ext h1 (Fin.ext h))
    apply le_max_of_le_right
    have habs : (1 : ℕ) ≤ ((u.2.1 : ℤ) - (w.2.1 : ℤ)).natAbs := by omega
    have hdiff : (1 + ((u.2.1 + 1 : ℕ) : ℤ) * (L_grid : ℤ)) - (1 + ((w.2.1 + 1 : ℕ) : ℤ) * (L_grid : ℤ)) =
        ((u.2.1 : ℤ) - (w.2.1 : ℤ)) * (L_grid : ℤ) := by push_cast; ring
    rw [hdiff, Int.natAbs_mul, Int.natAbs_natCast]
    exact le_trans (by omega : L_grid ≤ 1 * L_grid) (Nat.mul_le_mul_right L_grid habs)
  · have h1' : u.1.1 ≠ w.1.1 := fun h => h1 (Fin.ext h)
    apply le_max_of_le_left
    have habs : (1 : ℕ) ≤ ((u.1.1 : ℤ) - (w.1.1 : ℤ)).natAbs := by omega
    have hdiff : (1 + ((u.1.1 + 1 : ℕ) : ℤ) * (L_grid : ℤ)) - (1 + ((w.1.1 + 1 : ℕ) : ℤ) * (L_grid : ℤ)) =
        ((u.1.1 : ℤ) - (w.1.1 : ℤ)) * (L_grid : ℤ) := by push_cast; ring
    rw [hdiff, Int.natAbs_mul, Int.natAbs_natCast]
    exact le_trans (by omega : L_grid ≤ 1 * L_grid) (Nat.mul_le_mul_right L_grid habs)

/-- Candidate site `t : Fin k` in the horizontal window around interior vertex `v`. -/
def candSite (L_box L_grid R : ℕ)
    (v : Fin (L_box / L_grid - 1) × Fin (L_box / L_grid - 1))
    (t : Fin (L_grid / (4500 * R))) : Site :=
  let k := L_grid / (4500 * R)
  let p := interiorVertex L_box L_grid v
  (p.1 + ((t.1 : ℤ) - ((k / 2 : ℕ) : ℤ)) * (200 * R : ℤ), p.2)

lemma candSite_dist_vertex {L_box L_grid R : ℕ} (hR : 1 ≤ R)
    (v : Fin (L_box / L_grid - 1) × Fin (L_box / L_grid - 1))
    (t : Fin (L_grid / (4500 * R))) :
    linfDist (candSite L_box L_grid R v t) (interiorVertex L_box L_grid v) ≤ L_grid / 45 ∧
    (candSite L_box L_grid R v t).2 = (interiorVertex L_box L_grid v).2 := by
  let k := L_grid / (4500 * R)
  have h1 : ((t.1 : ℤ) - ((k / 2 : ℕ) : ℤ)).natAbs ≤ k / 2 := by
    have ht := t.isLt
    omega
  have h2 : (k / 2) * (200 * R) ≤ L_grid / 45 := by
    have hk : k * (4500 * R) ≤ L_grid := Nat.div_mul_le_self L_grid (4500 * R)
    have hmul : (k / 2) * (200 * R) * 45 ≤ L_grid := by
      have : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
      nlinarith
    exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr hmul
  refine ⟨?_, rfl⟩
  simp only [linfDist, candSite, sub_self, Int.natAbs_zero, Nat.max_zero]
  have hdiff : (interiorVertex L_box L_grid v).1 + ((t.1 : ℤ) - ((k / 2 : ℕ) : ℤ)) * (200 * R : ℤ) -
      (interiorVertex L_box L_grid v).1 = ((t.1 : ℤ) - ((k / 2 : ℕ) : ℤ)) * (200 * R : ℤ) := by ring
  rw [hdiff, Int.natAbs_mul]
  have h200 : (200 * (R : ℤ)).natAbs = 200 * R := by
    have : (200 * (R : ℤ)) = ((200 * R : ℕ) : ℤ) := by push_cast; rfl
    rw [this, Int.natAbs_natCast]
  rw [h200]
  exact le_trans (Nat.mul_le_mul_right (200 * R) h1) h2

lemma candSite_mem_openSquare {L_box L_grid R : ℕ}
    (hR : 1 ≤ R) (hq : 3 ≤ L_box / L_grid) (hL : 80000 * R < L_grid)
    (v : Fin (L_box / L_grid - 1) × Fin (L_box / L_grid - 1))
    (t : Fin (L_grid / (4500 * R))) :
    candSite L_box L_grid R v t ∈ openSquare L_box := by
  let q := L_box / L_grid
  have hLbox : q * L_grid ≤ L_box := Nat.div_mul_le_self L_box L_grid
  have hv1 : v.1.1 + 1 < L_box / L_grid := by have := v.1.isLt; omega
  have hdist := (candSite_dist_vertex hR v t).1
  have hy := (candSite_dist_vertex hR v t).2
  have hvmem := interiorVertex_mem_openSquare hq (by omega) v
  simp only [openSquare, openRect, Finset.mem_product, Finset.mem_Icc] at hvmem ⊢
  refine ⟨?_, by rw [hy]; exact hvmem.2⟩
  have hlinf : ((candSite L_box L_grid R v t).1 - (interiorVertex L_box L_grid v).1).natAbs ≤ L_grid / 45 :=
    le_trans (le_max_left _ _) hdist
  have hv_x : (interiorVertex L_box L_grid v).1 = 1 + (((v.1.1 + 1 : ℕ) : ℤ) * (L_grid : ℤ)) := by
    simp [interiorVertex, gridCoord, hv1]
  have hlow : (1 + (L_grid : ℤ)) ≤ (interiorVertex L_box L_grid v).1 := by
    rw [hv_x]; push_cast; nlinarith
  have hhi : (interiorVertex L_box L_grid v).1 + (L_grid : ℤ) ≤ (L_box : ℤ) + 1 := by
    rw [hv_x]
    have h1 : (v.1.1 + 2) * L_grid ≤ q * L_grid := Nat.mul_le_mul_right L_grid (by have := v.1.isLt; omega)
    have h2 : (v.1.1 + 2) * L_grid ≤ L_box := le_trans h1 hLbox
    have h2z : (((v.1.1 + 2 : ℕ) : ℤ) * (L_grid : ℤ)) ≤ (L_box : ℤ) := by exact_mod_cast h2
    push_cast at h2z ⊢; linarith
  have hdiv : L_grid / 45 ≤ L_grid - 1 := by omega
  omega

lemma candSite_sep {L_box L_grid R : ℕ}
    (hR : 1 ≤ R) (hq : 3 ≤ L_box / L_grid) (hL : 80000 * R < L_grid)
    {v₁ v₂ : Fin (L_box / L_grid - 1) × Fin (L_box / L_grid - 1)}
    {t₁ t₂ : Fin (L_grid / (4500 * R))} (hne : (v₁, t₁) ≠ (v₂, t₂)) :
    200 * R ≤ linfDist (candSite L_box L_grid R v₁ t₁) (candSite L_box L_grid R v₂ t₂) := by
  by_cases hv : v₁ = v₂
  · subst hv
    have ht : t₁.1 ≠ t₂.1 := fun h => hne (by rw [Fin.ext h])
    simp only [linfDist, candSite]
    apply le_max_of_le_left
    let k := L_grid / (4500 * R)
    have hdiff : ((interiorVertex L_box L_grid v₁).1 + ((t₁.1 : ℤ) - ((k / 2 : ℕ) : ℤ)) * (200 * R : ℤ)) -
        ((interiorVertex L_box L_grid v₁).1 + ((t₂.1 : ℤ) - ((k / 2 : ℕ) : ℤ)) * (200 * R : ℤ)) =
        ((t₁.1 : ℤ) - (t₂.1 : ℤ)) * (200 * R : ℤ) := by ring
    rw [hdiff, Int.natAbs_mul]
    have h1 : 1 ≤ ((t₁.1 : ℤ) - (t₂.1 : ℤ)).natAbs := by omega
    have h200 : (200 * (R : ℤ)).natAbs = 200 * R := by
      have : (200 * (R : ℤ)) = ((200 * R : ℕ) : ℤ) := by push_cast; rfl
      rw [this, Int.natAbs_natCast]
    rw [h200]
    exact le_trans (by omega : 200 * R ≤ 1 * (200 * R)) (Nat.mul_le_mul_right _ h1)
  · have hvv := interiorVertex_sep hq (by omega) hv
    have hd1 := (candSite_dist_vertex hR v₁ t₁).1
    have hd2 := (candSite_dist_vertex hR v₂ t₂).1
    have htri1 := linfDist_triangle_b1 (interiorVertex L_box L_grid v₁)
      (candSite L_box L_grid R v₁ t₁) (interiorVertex L_box L_grid v₂)
    have htri2 := linfDist_triangle_b1 (candSite L_box L_grid R v₁ t₁)
      (candSite L_box L_grid R v₂ t₂) (interiorVertex L_box L_grid v₂)
    rw [linfDist_symm_b1 (interiorVertex L_box L_grid v₁) (candSite L_box L_grid R v₁ t₁)] at htri1
    omega

/-- A connected polymer `P` of size `s` spoils at most `2 * s` candidates in any single window `v`. -/
lemma card_spoiled_by_poly_le {L_box L_grid R : ℕ} (hR : 1 ≤ R)
    (v : Fin (L_box / L_grid - 1) × Fin (L_box / L_grid - 1))
    {P : Finset Site} (hconn : IsB1Connected R P) :
    (Finset.univ.filter fun t : Fin (L_grid / (4500 * R)) =>
      ∃ u ∈ P, linfDist u (candSite L_box L_grid R v t) ≤ 100 * R * P.card).card ≤ 2 * P.card := by
  classical
  set S := Finset.univ.filter fun t : Fin (L_grid / (4500 * R)) =>
    ∃ u ∈ P, linfDist u (candSite L_box L_grid R v t) ≤ 100 * R * P.card
  by_cases hSne : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]; exact Nat.zero_le _
  let tmin : ℕ := (S.image Fin.val).min' (hSne.image _)
  have htmin_mem : ∃ t₀ ∈ S, t₀.1 = tmin := by
    obtain ⟨t₀, ht₀, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image Fin.val) (hSne.image _))
    exact ⟨t₀, ht₀, hEq⟩
  obtain ⟨t₀, ht₀, ht₀_eq⟩ := htmin_mem
  have hs_pos : 1 ≤ P.card := Finset.card_pos.mpr hconn.1
  have hsub : S.image Fin.val ⊆ Finset.Icc tmin (tmin + 2 * P.card - 1) := by
    intro m hm
    obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hm
    refine Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ (Finset.mem_image.mpr ⟨t, htS, rfl⟩), ?_⟩
    obtain ⟨_, u₁, hu₁, hd₁⟩ := Finset.mem_filter.mp ht₀
    obtain ⟨_, u₂, hu₂, hd₂⟩ := Finset.mem_filter.mp htS
    have hu12 : linfDist u₁ u₂ ≤ 6 * R * (P.card - 1) := linfDist_le_of_isB1Connected hconn u₁ hu₁ u₂ hu₂
    have hdist_c : linfDist (candSite L_box L_grid R v t₀) (candSite L_box L_grid R v t) ≤
        206 * R * P.card := by
      have ht1 := linfDist_triangle_b1 (candSite L_box L_grid R v t₀) u₁ (candSite L_box L_grid R v t)
      have ht2 := linfDist_triangle_b1 u₁ u₂ (candSite L_box L_grid R v t)
      rw [linfDist_symm_b1 (candSite L_box L_grid R v t₀) u₁] at ht1
      have : 6 * R * (P.card - 1) ≤ 6 * R * P.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have hsum : 100 * R * P.card + 6 * R * P.card + 100 * R * P.card = 206 * R * P.card := by ring
      omega
    have hdiff : ((t.1 : ℤ) - (t₀.1 : ℤ)).natAbs * (200 * R) ≤ 206 * R * P.card := by
      have h1 : ((candSite L_box L_grid R v t₀).1 - (candSite L_box L_grid R v t).1).natAbs ≤
          206 * R * P.card := le_trans (le_max_left _ _) hdist_c
      have heq : (candSite L_box L_grid R v t₀).1 - (candSite L_box L_grid R v t).1 =
          -((t.1 : ℤ) - (t₀.1 : ℤ)) * (200 * R : ℤ) := by simp [candSite]; ring
      rw [heq, Int.natAbs_mul, Int.natAbs_neg] at h1
      have h200 : (200 * (R : ℤ)).natAbs = 200 * R := by
        have : (200 * (R : ℤ)) = ((200 * R : ℕ) : ℤ) := by push_cast; rfl
        rw [this, Int.natAbs_natCast]
      rw [h200] at h1
      exact h1
    have hle : tmin ≤ t.1 := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨t, htS, rfl⟩)
    have hdiff_nat : (t.1 - tmin) * (200 * R) ≤ 206 * R * P.card := by
      have : ((t.1 : ℤ) - (t₀.1 : ℤ)).natAbs = t.1 - tmin := by omega
      rw [← this]; exact hdiff
    have hlt : t.1 - tmin < 2 * P.card := by nlinarith
    omega
  have hcard_eq : S.card = (S.image Fin.val).card :=
    (Finset.card_image_of_injective S Fin.val_injective).symm
  rw [hcard_eq]
  calc (S.image Fin.val).card ≤ (Finset.Icc tmin (tmin + 2 * P.card - 1)).card := Finset.card_le_card hsub
    _ = 2 * P.card := by rw [Nat.card_Icc]; omega

/-! ## 3. 2-Lipschitz Horizontal Deformation and Deformed Cells -/

/-- `ℓ∞` norm on `ℝ × ℝ`. -/
def linfR (z w : ℝ × ℝ) : ℝ :=
  max |z.1 - w.1| |z.2 - w.2|

lemma linfR_nonneg (z w : ℝ × ℝ) : 0 ≤ linfR z w :=
  le_max_of_le_left (abs_nonneg _)

lemma linfR_symm (z w : ℝ × ℝ) : linfR z w = linfR w z := by
  simp [linfR, abs_sub_comm]

lemma linfR_triangle (a b c : ℝ × ℝ) : linfR a c ≤ linfR a b + linfR b c := by
  simp only [linfR, max_le_iff]
  exact ⟨le_trans (abs_sub_le a.1 b.1 c.1) (add_le_add (le_max_left _ _) (le_max_left _ _)),
    le_trans (abs_sub_le a.2 b.2 c.2) (add_le_add (le_max_right _ _) (le_max_right _ _))⟩

lemma linfR_site_eq (x y : Site) :
    linfR ((x.1 : ℝ), (x.2 : ℝ)) ((y.1 : ℝ), (y.2 : ℝ)) = (linfDist x y : ℝ) := by
  simp only [linfR, linfDist]
  rw [Nat.cast_max]
  congr 1
  · rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  · rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- Single-vertex horizontal displacement bump `δ_v(z) = (x_v.1 - v.1) * max(0, 1 - 4 ‖z - v‖_∞ / L_grid)`. -/
noncomputable def deformBump (L_box L_grid : ℕ)
    (chosen : Fin (L_box / L_grid - 1) × Fin (L_box / L_grid - 1) → Site)
    (v : Fin (L_box / L_grid - 1) × Fin (L_box / L_grid - 1)) (z : ℝ × ℝ) : ℝ :=
  let vp : ℝ × ℝ := ((interiorVertex L_box L_grid v).1, (interiorVertex L_box L_grid v).2)
  ((chosen v).1 - (interiorVertex L_box L_grid v).1 : ℝ) *
    max 0 (1 - 4 * linfR z vp / (L_grid : ℝ))

/-- Horizontal deformation map `Φ(z₁, z₂) = (z₁ + ∑_v δ_v(z₁, z₂), z₂)`. -/
noncomputable def deformMap (L_box L_grid : ℕ)
    (chosen : Fin (L_box / L_grid - 1) × Fin (L_box / L_grid - 1) → Site) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + ∑ v : Fin (L_box / L_grid - 1) × Fin (L_box / L_grid - 1), deformBump L_box L_grid chosen v z, z.2)

/-- Full 2-Lipschitz bijection and deformed-cell geometry theorem:
given a choice `chosen v` for every interior vertex `v` satisfying `|chosen v .1 - v.1| ≤ L_grid / 45`
and `(chosen v).2 = v.2`, there exists an inverse `Ψ : ℝ × ℝ → ℝ × ℝ` and a partition
`cell : (Fin q × Fin q) → Finset Site` of `openSquare L_box` satisfying every geometric property
needed for Section 5.3! -/
theorem b1_deformed_grid_properties
    {L_box L_grid : ℕ} (hq : 3 ≤ L_box / L_grid) (hL : 1000 ≤ L_grid)
    (chosen : Fin (L_box / L_grid - 1) × Fin (L_box / L_grid - 1) → Site)
    (hchosen_dist : ∀ v, linfDist (chosen v) (interiorVertex L_box L_grid v) ≤ L_grid / 45)
    (hchosen_y : ∀ v, (chosen v).2 = (interiorVertex L_box L_grid v).2) :
    let q := L_box / L_grid
    let Φ := deformMap L_box L_grid chosen
    ∃ (Ψ : ℝ × ℝ → ℝ × ℝ) (cell : (Fin q × Fin q) → Finset Site),
      (∀ z, Ψ (Φ z) = z) ∧
      (∀ w, Φ (Ψ w) = w) ∧
      (∀ z w, linfR (Φ z) (Φ w) ≤ 2 * linfR z w) ∧
      (∀ z w, linfR (Ψ z) (Ψ w) ≤ 2 * linfR z w) ∧
      (∀ v, Φ (((interiorVertex L_box L_grid v).1 : ℝ), ((interiorVertex L_box L_grid v).2 : ℝ)) =
        (((chosen v).1 : ℝ), ((chosen v).2 : ℝ))) ∧
      (∀ c, cell c ⊆ openSquare L_box) ∧
      (∀ c, (cell c).Nonempty) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (cell c₁) (cell c₂)) ∧
      (Finset.univ.biUnion cell = openSquare L_box) ∧
      (∀ c, linfDiam (cell c) ≤ 3 * L_grid) ∧
      (∀ c₁ c₂, (c₁.1.1 : ℤ) - c₂.1.1 ∈ Set.Icc (-1 : ℤ) 1 →
        (c₁.2.1 : ℤ) - c₂.2.1 ∈ Set.Icc (-1 : ℤ) 1 →
        ∀ x ∈ cell c₁, ∀ y ∈ cell c₂, linfDist x y ≤ 5 * L_grid) ∧
      (∀ (A : Finset Site) (d' : ℕ), A ⊆ openSquare L_box → linfDiam A ≤ d' → 10 * d' < L_grid →
        (∀ c₁ c₂, ¬ Disjoint A (cell c₁) → ¬ Disjoint A (cell c₂) →
          ((c₁.1.1 : ℤ) - c₂.1.1).natAbs ≤ 1 ∧ ((c₁.2.1 : ℤ) - c₂.2.1).natAbs ≤ 1) ∧
        (3 ≤ (Finset.univ.filter fun c => ¬ Disjoint A (cell c)).card →
          ∃ v : Fin (q - 1) × Fin (q - 1), ∀ z ∈ A, linfDist z (chosen v) ≤ 4 * d')) := by
  classical
  dsimp only
  let q := L_box / L_grid
  let Φ := deformMap L_box L_grid chosen
  have hL_pos : (0 : ℝ) < (L_grid : ℝ) := by positivity
  let vp : Fin (q - 1) × Fin (q - 1) → ℝ × ℝ := fun v =>
    ((interiorVertex L_box L_grid v).1, (interiorVertex L_box L_grid v).2)
  let dx : Fin (q - 1) × Fin (q - 1) → ℝ := fun v =>
    ((chosen v).1 - (interiorVertex L_box L_grid v).1 : ℝ)
  have hdx_le : ∀ v, |dx v| ≤ (L_grid : ℝ) / 45 := by
    intro v
    have h1 : ((chosen v).1 - (interiorVertex L_box L_grid v).1).natAbs ≤ L_grid / 45 :=
      le_trans (le_max_left _ _) (hchosen_dist v)
    have h2 : ((L_grid / 45 : ℕ) : ℝ) ≤ (L_grid : ℝ) / 45 := by
      have : (L_grid / 45) * 45 ≤ L_grid := Nat.div_mul_le_self L_grid 45
      have hcast : ((L_grid / 45 : ℕ) : ℝ) * 45 ≤ (L_grid : ℝ) := by exact_mod_cast this
      linarith
    have habs : |dx v| = (((chosen v).1 - (interiorVertex L_box L_grid v).1).natAbs : ℝ) := by
      simp only [dx]
      rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    exact le_trans (by exact_mod_cast h1) h2
  -- Bump support and Lipschitz properties.
  have hbump_zero : ∀ v z, (L_grid : ℝ) / 4 ≤ linfR z (vp v) →
      deformBump L_box L_grid chosen v z = 0 := by
    intro v z hge
    simp only [deformBump]
    have hle : 1 - 4 * linfR z (vp v) / (L_grid : ℝ) ≤ 0 := by
      have : 1 ≤ 4 * linfR z (vp v) / (L_grid : ℝ) := by
        rw [one_le_div hL_pos]; linarith
      linarith
    rw [max_eq_left hle, mul_zero]
  have hbump_bound : ∀ v z, |deformBump L_box L_grid chosen v z| ≤ (L_grid : ℝ) / 45 := by
    intro v z
    simp only [deformBump, abs_mul]
    have hm1 : 0 ≤ max 0 (1 - 4 * linfR z (vp v) / (L_grid : ℝ)) := le_max_left _ _
    have hm2 : max 0 (1 - 4 * linfR z (vp v) / (L_grid : ℝ)) ≤ 1 := by
      apply max_le (by norm_num)
      have : 0 ≤ 4 * linfR z (vp v) / (L_grid : ℝ) := by
        exact div_nonneg (mul_nonneg (by norm_num) (linfR_nonneg _ _)) hL_pos.le
      linarith
    rw [abs_of_nonneg hm1]
    calc |dx v| * max 0 (1 - 4 * linfR z (vp v) / (L_grid : ℝ))
        ≤ |dx v| * 1 := mul_le_mul_of_nonneg_left hm2 (abs_nonneg _)
      _ = |dx v| := mul_one _
      _ ≤ (L_grid : ℝ) / 45 := hdx_le v
  have hbump_lip : ∀ v z w,
      |deformBump L_box L_grid chosen v z - deformBump L_box L_grid chosen v w| ≤
        (4 / 45 : ℝ) * linfR z w := by
    intro v z w
    simp only [deformBump, ← mul_sub, abs_mul]
    have hmax_lip : |max 0 (1 - 4 * linfR z (vp v) / (L_grid : ℝ)) -
        max 0 (1 - 4 * linfR w (vp v) / (L_grid : ℝ))| ≤ 4 * linfR z w / (L_grid : ℝ) := by
      have h1 : |max 0 (1 - 4 * linfR z (vp v) / (L_grid : ℝ)) -
          max 0 (1 - 4 * linfR w (vp v) / (L_grid : ℝ))| ≤
          |(1 - 4 * linfR z (vp v) / (L_grid : ℝ)) - (1 - 4 * linfR w (vp v) / (L_grid : ℝ))| := by
        rw [max_comm 0, max_comm 0]
        exact abs_max_sub_max_le_abs _ _ _
      have h2 : |(1 - 4 * linfR z (vp v) / (L_grid : ℝ)) - (1 - 4 * linfR w (vp v) / (L_grid : ℝ))| =
          4 / (L_grid : ℝ) * |linfR z (vp v) - linfR w (vp v)| := by
        have : (1 - 4 * linfR z (vp v) / (L_grid : ℝ)) - (1 - 4 * linfR w (vp v) / (L_grid : ℝ)) =
            -(4 / (L_grid : ℝ)) * (linfR z (vp v) - linfR w (vp v)) := by ring
        rw [this, abs_mul, abs_neg, abs_of_pos (by positivity)]
      have h3 : |linfR z (vp v) - linfR w (vp v)| ≤ linfR z w := by
        rw [abs_le]; constructor
        · linarith [linfR_triangle w z (vp v), linfR_symm w z]
        · linarith [linfR_triangle z w (vp v)]
      calc _ ≤ 4 / (L_grid : ℝ) * |linfR z (vp v) - linfR w (vp v)| := h2 ▸ h1
        _ ≤ 4 / (L_grid : ℝ) * linfR z w := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 4 * linfR z w / (L_grid : ℝ) := by ring
    calc |dx v| * |max 0 (1 - 4 * linfR z (vp v) / (L_grid : ℝ)) -
            max 0 (1 - 4 * linfR w (vp v) / (L_grid : ℝ))|
        ≤ ((L_grid : ℝ) / 45) * (4 * linfR z w / (L_grid : ℝ)) :=
          mul_le_mul (hdx_le v) hmax_lip (abs_nonneg _) (by positivity)
      _ = (4 / 45 : ℝ) * linfR z w := by field_simp [hL_pos.ne']
  -- At most ONE interior vertex has `linfR z (vp v) < L_grid / 4`.
  have hatmost1 : ∀ z v₁ v₂, linfR z (vp v₁) < (L_grid : ℝ) / 4 →
      linfR z (vp v₂) < (L_grid : ℝ) / 4 → v₁ = v₂ := by
    intro z v₁ v₂ h1 h2
    by_contra hne
    have hsep : (L_grid : ℝ) ≤ linfR (vp v₁) (vp v₂) := by
      rw [linfR_site_eq]; exact_mod_cast interiorVertex_sep hq (by omega) hne
    have htri := linfR_triangle (vp v₁) z (vp v₂)
    rw [linfR_symm (vp v₁) z] at htri
    linarith
  let Δ : ℝ × ℝ → ℝ := fun z => ∑ v, deformBump L_box L_grid chosen v z
  have hΔ_single : ∀ z v, linfR z (vp v) < (L_grid : ℝ) / 4 →
      Δ z = deformBump L_box L_grid chosen v z := by
    intro z v hv
    simp only [Δ]
    rw [Finset.sum_eq_single v]
    · intro w _ hne
      apply hbump_zero
      by_contra hlt; push Not at hlt
      exact hne (hatmost1 z w v hlt hv)
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hΔ_zero : ∀ z, (∀ v, (L_grid : ℝ) / 4 ≤ linfR z (vp v)) → Δ z = 0 := by
    intro z hall
    simp only [Δ]
    exact Finset.sum_eq_zero fun v _ => hbump_zero v z (hall v)
  have hΔ_bound : ∀ z, |Δ z| ≤ (L_grid : ℝ) / 45 := by
    intro z
    by_cases hex : ∃ v, linfR z (vp v) < (L_grid : ℝ) / 4
    · obtain ⟨v, hv⟩ := hex
      rw [hΔ_single z v hv]; exact hbump_bound v z
    · push Not at hex; rw [hΔ_zero z hex, abs_zero]; positivity
  -- Global `(4 / 45)`-Lipschitz bound on `Δ`!
  have hΔ_lip : ∀ z w, |Δ z - Δ w| ≤ (4 / 45 : ℝ) * linfR z w := by
    intro z w
    by_cases hz : ∃ v, linfR z (vp v) < (L_grid : ℝ) / 4
    · obtain ⟨v, hv⟩ := hz
      rw [hΔ_single z v hv]
      by_cases hw : ∃ u, linfR w (vp u) < (L_grid : ℝ) / 4
      · obtain ⟨u, hu⟩ := hw
        rw [hΔ_single w u hu]
        by_cases hvu : v = u
        · subst hvu; exact hbump_lip v z w
        · -- `v ≠ u`, so `linfR z w ≥ L_grid / 2`!
          have hsep : (L_grid : ℝ) ≤ linfR (vp v) (vp u) := by
            rw [linfR_site_eq]; exact_mod_cast interiorVertex_sep hq (by omega) hvu
          have htri1 := linfR_triangle (vp v) z (vp u)
          have htri2 := linfR_triangle z w (vp u)
          rw [linfR_symm (vp v) z] at htri1
          have hzw : (L_grid : ℝ) / 2 ≤ linfR z w := by linarith
          calc |deformBump L_box L_grid chosen v z - deformBump L_box L_grid chosen u w|
              ≤ |deformBump L_box L_grid chosen v z| + |deformBump L_box L_grid chosen u w| := abs_sub _ _
            _ ≤ (L_grid : ℝ) / 45 + (L_grid : ℝ) / 45 := add_le_add (hbump_bound v z) (hbump_bound u w)
            _ = (4 / 45 : ℝ) * ((L_grid : ℝ) / 2) := by ring
            _ ≤ (4 / 45 : ℝ) * linfR z w := mul_le_mul_of_nonneg_left hzw (by norm_num)
      · push Not at hw
        rw [hΔ_zero w hw, ← hbump_zero v w (hw v)]
        exact hbump_lip v z w
    · push Not at hz
      rw [hΔ_zero z hz]
      by_cases hw : ∃ u, linfR w (vp u) < (L_grid : ℝ) / 4
      · obtain ⟨u, hu⟩ := hw
        rw [hΔ_single w u hu, ← hbump_zero u z (hz u)]
        exact hbump_lip u z w
      · push Not at hw
        rw [hΔ_zero w hw, sub_self, abs_zero]
        exact mul_nonneg (by norm_num) (linfR_nonneg z w)
  -- Bi-Lipschitz bounds and bijectivity of `Φ`!
  have hΦ_lip : ∀ z w, linfR (Φ z) (Φ w) ≤ 2 * linfR z w := by
    intro z w
    have h1 : |(Φ z).1 - (Φ w).1| ≤ (49 / 45 : ℝ) * linfR z w := by
      have heq : (Φ z).1 - (Φ w).1 = (z.1 - w.1) + (Δ z - Δ w) := by simp [Φ, deformMap, Δ]; ring
      rw [heq]
      calc |(z.1 - w.1) + (Δ z - Δ w)| ≤ |z.1 - w.1| + |Δ z - Δ w| := abs_add_le _ _
        _ ≤ linfR z w + (4 / 45 : ℝ) * linfR z w := add_le_add (le_max_left _ _) (hΔ_lip z w)
        _ = (49 / 45 : ℝ) * linfR z w := by ring
    have h2 : |(Φ z).2 - (Φ w).2| ≤ linfR z w := le_max_right _ _
    exact max_le (by linarith [linfR_nonneg z w]) (by linarith [linfR_nonneg z w])
  have hΦ_anti : ∀ z w, (41 / 45 : ℝ) * linfR z w ≤ linfR (Φ z) (Φ w) := by
    intro z w
    have h1 : |z.1 - w.1| ≤ |(Φ z).1 - (Φ w).1| + (4 / 45 : ℝ) * linfR z w := by
      have heq : z.1 - w.1 = ((Φ z).1 - (Φ w).1) - (Δ z - Δ w) := by simp [Φ, deformMap, Δ]; ring
      rw [heq]
      linarith [abs_sub ((Φ z).1 - (Φ w).1) (Δ z - Δ w), hΔ_lip z w]
    have h2 : |z.2 - w.2| = |(Φ z).2 - (Φ w).2| := rfl
    have hmax : linfR z w ≤ linfR (Φ z) (Φ w) + (4 / 45 : ℝ) * linfR z w := by
      have hmx1 : |(Φ z).1 - (Φ w).1| ≤ linfR (Φ z) (Φ w) := le_max_left _ _
      have hmx2 : |(Φ z).2 - (Φ w).2| ≤ linfR (Φ z) (Φ w) := le_max_right _ _
      exact max_le (by linarith) (by linarith [linfR_nonneg z w])
    linarith
  have hΦ_inj : Function.Injective Φ := by
    intro z w heq
    have h0 : linfR (Φ z) (Φ w) = 0 := by rw [heq]; simp [linfR]
    have hle : linfR z w ≤ 0 := by linarith [hΦ_anti z w]
    have h1 : |z.1 - w.1| ≤ 0 := le_trans (le_max_left _ _) hle
    have h2 : |z.2 - w.2| ≤ 0 := le_trans (le_max_right _ _) hle
    exact Prod.ext (sub_eq_zero.mp (abs_nonpos_iff.mp h1)) (sub_eq_zero.mp (abs_nonpos_iff.mp h2))
  have hΦ_surj : Function.Surjective Φ := by
    intro ⟨y₁, y₂⟩
    let f : ℝ → ℝ := fun x => x + Δ (x, y₂)
    have hf_cont : Continuous f := by
      rw [Metric.continuous_iff]
      intro x ε hε
      refine ⟨ε / 2, by positivity, fun x' hx' => ?_⟩
      rw [Real.dist_eq] at hx' ⊢
      have hlip : |Δ (x', y₂) - Δ (x, y₂)| ≤ (4 / 45 : ℝ) * |x' - x| := by
        have := hΔ_lip (x', y₂) (x, y₂)
        simpa [linfR] using this
      have heq : f x' - f x = (x' - x) + (Δ (x', y₂) - Δ (x, y₂)) := by simp [f]; ring
      rw [heq]
      calc |(x' - x) + (Δ (x', y₂) - Δ (x, y₂))| ≤ |x' - x| + |Δ (x', y₂) - Δ (x, y₂)| := abs_add_le _ _
        _ ≤ |x' - x| + (4 / 45 : ℝ) * |x' - x| := by linarith
        _ < ε := by linarith
    let a : ℝ := y₁ - (L_grid : ℝ) / 45 - 1
    let b : ℝ := y₁ + (L_grid : ℝ) / 45 + 1
    have hab : a ≤ b := by dsimp only [a, b]; linarith
    have hfa : f a ≤ y₁ := by
      have := (abs_le.mp (hΔ_bound (a, y₂))).2
      simp only [f, a]; linarith
    have hfb : y₁ ≤ f b := by
      have := (abs_le.mp (hΔ_bound (b, y₂))).1
      simp only [f, b]; linarith
    have hmem : y₁ ∈ Set.Icc (f a) (f b) := ⟨hfa, hfb⟩
    obtain ⟨x, _, hfx⟩ := intermediate_value_Icc hab hf_cont.continuousOn hmem
    exact ⟨(x, y₂), Prod.ext hfx rfl⟩
  let eΦ : ℝ × ℝ ≃ ℝ × ℝ := Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  let Ψ : ℝ × ℝ → ℝ × ℝ := eΦ.symm
  have hΨΦ : ∀ z, Ψ (Φ z) = z := eΦ.symm_apply_apply
  have hΦΨ : ∀ w, Φ (Ψ w) = w := eΦ.apply_symm_apply
  have hΨ_lip : ∀ z w, linfR (Ψ z) (Ψ w) ≤ 2 * linfR z w := by
    intro z w
    have h1 := hΦ_anti (Ψ z) (Ψ w)
    rw [hΦΨ z, hΦΨ w] at h1
    linarith [linfR_nonneg (Ψ z) (Ψ w)]
  have hΨ_y : ∀ w, (Ψ w).2 = w.2 := by
    intro w
    have h := congrArg Prod.snd (hΦΨ w)
    simpa [Φ, deformMap] using h
  have hΨ_disp : ∀ w, |(Ψ w).1 - w.1| ≤ (L_grid : ℝ) / 45 := by
    intro w
    have h := congrArg Prod.fst (hΦΨ w)
    simp only [Φ, deformMap] at h
    have heq : (Ψ w).1 - w.1 = -Δ (Ψ w) := by linarith
    rw [heq, abs_neg]
    exact hΔ_bound (Ψ w)
  have hΦ_v : ∀ v, Φ (vp v) = (((chosen v).1 : ℝ), ((chosen v).2 : ℝ)) := by
    intro v
    have h0 : linfR (vp v) (vp v) < (L_grid : ℝ) / 4 := by
      simp [linfR]; positivity
    have hΔv : Δ (vp v) = dx v := by
      rw [hΔ_single (vp v) v h0]
      simp [deformBump, linfR, dx, vp]
    refine Prod.ext ?_ ?_
    · change (vp v).1 + Δ (vp v) = (chosen v).1
      rw [hΔv]; simp [vp, dx]
    · change (vp v).2 = (chosen v).2
      simp only [vp, hchosen_y v]
  -- Define 1D cell index `idx1D : ℝ → Fin q` using interior grid lines `g_1, ..., g_{q-1}`!
  let idx1D : ℝ → Fin q := fun t =>
    let k := ((Finset.Icc 1 (q - 1)).filter fun j => (gridCoord L_box L_grid j : ℝ) ≤ t).card
    ⟨k, by
      have hcard : k ≤ (Finset.Icc 1 (q - 1)).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc] at hcard; omega⟩
  -- Key characterization of `idx1D t`:
  have hidx_lower : ∀ (t : ℝ) (j : ℕ), 1 ≤ j → j ≤ q - 1 →
      ((gridCoord L_box L_grid j : ℝ) ≤ t ↔ j ≤ (idx1D t).1) := by
    intro t j hj1 hj2
    have hmono : ∀ a b, 1 ≤ a → a ≤ b → b ≤ q - 1 →
        (gridCoord L_box L_grid a : ℝ) ≤ (gridCoord L_box L_grid b : ℝ) := by
      intro a b ha hab hb
      have ha' : a < L_box / L_grid := by omega
      have hb' : b < L_box / L_grid := by omega
      simp only [gridCoord, ha', hb', ↓reduceIte]
      have : a * L_grid ≤ b * L_grid := Nat.mul_le_mul_right L_grid hab
      have hz : (1 : ℤ) + (a : ℤ) * (L_grid : ℤ) ≤ 1 + (b : ℤ) * (L_grid : ℤ) := by
        have : ((a * L_grid : ℕ) : ℤ) ≤ ((b * L_grid : ℕ) : ℤ) := by exact_mod_cast this
        push_cast at this; linarith
      exact_mod_cast hz
    set S := (Finset.Icc 1 (q - 1)).filter fun m => (gridCoord L_box L_grid m : ℝ) ≤ t
    constructor
    · intro hle
      have hsub : Finset.Icc 1 j ⊆ S := by
        intro m hm
        obtain ⟨hm1, hmj⟩ := Finset.mem_Icc.mp hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, by omega⟩,
          le_trans (hmono m j hm1 hmj hj2) hle⟩
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hc
      change j ≤ S.card; omega
    · intro hjle
      by_contra hgt; push Not at hgt
      have hsub : S ⊆ Finset.Icc 1 (j - 1) := by
        intro m hm
        obtain ⟨hmI, hmt⟩ := Finset.mem_filter.mp hm
        obtain ⟨hm1, hmq⟩ := Finset.mem_Icc.mp hmI
        refine Finset.mem_Icc.mpr ⟨hm1, ?_⟩
        by_contra hge; push Not at hge
        have hjm : j ≤ m := by omega
        have := le_trans (hmono j m hj1 hjm hmq) hmt
        linarith
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hc
      change j ≤ S.card at hjle
      omega
  -- Define `cellOf` and `cell`!
  let cellOf : Site → Fin q × Fin q := fun z =>
    (idx1D (Ψ (z.1, z.2)).1, idx1D (Ψ (z.1, z.2)).2)
  let cell : (Fin q × Fin q) → Finset Site := fun c =>
    (openSquare L_box).filter fun z => cellOf z = c
  -- Verify coordinate bounds for `z ∈ cell (i, j)`:
  have hcell_bounds : ∀ (c : Fin q × Fin q) (z : Site), z ∈ cell c →
      (gridCoord L_box L_grid c.1.1 : ℝ) - (L_grid : ℝ) / 45 ≤ (z.1 : ℝ) ∧
      (z.1 : ℝ) ≤ (gridCoord L_box L_grid (c.1.1 + 1) : ℝ) + (L_grid : ℝ) / 45 ∧
      (gridCoord L_box L_grid c.2.1 : ℝ) ≤ (z.2 : ℝ) ∧
      (z.2 : ℝ) ≤ (gridCoord L_box L_grid (c.2.1 + 1) : ℝ) := by
    intro ⟨i, j⟩ z hz
    obtain ⟨hzRect, hceq⟩ := Finset.mem_filter.mp hz
    have hzB : (1 : ℤ) ≤ z.1 ∧ z.1 ≤ (L_box : ℤ) ∧ (1 : ℤ) ≤ z.2 ∧ z.2 ≤ (L_box : ℤ) := by
      simp [openSquare, openRect, Finset.mem_product, Finset.mem_Icc] at hzRect
      exact ⟨hzRect.1.1, hzRect.1.2, hzRect.2.1, hzRect.2.2⟩
    have hi_eq : (idx1D (Ψ (z.1, z.2)).1).1 = i.1 := congrArg (fun p => p.1.1) hceq
    have hj_eq : (idx1D (Ψ (z.1, z.2)).2).1 = j.1 := congrArg (fun p => p.2.1) hceq
    have hdisp := hΨ_disp (z.1, z.2)
    have hsy := hΨ_y (z.1, z.2)
    have h1 : (gridCoord L_box L_grid i.1 : ℝ) - (L_grid : ℝ) / 45 ≤ (z.1 : ℝ) := by
      by_cases hi0 : i.1 = 0
      · have hq0 : 0 < L_box / L_grid := by omega
        simp only [hi0, gridCoord, hq0, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
        have : (1 : ℝ) ≤ (z.1 : ℝ) := by exact_mod_cast hzB.1
        linarith
      · have hle : (gridCoord L_box L_grid i.1 : ℝ) ≤ (Ψ (z.1, z.2)).1 :=
          (hidx_lower (Ψ (z.1, z.2)).1 i.1 (by omega) (by omega)).mpr (hi_eq ▸ le_rfl)
        linarith [(abs_le.mp hdisp).2]
    have h2 : (z.1 : ℝ) ≤ (gridCoord L_box L_grid (i.1 + 1) : ℝ) + (L_grid : ℝ) / 45 := by
      by_cases hiq : i.1 + 1 = q
      · have hnot : ¬ (i.1 + 1 < L_box / L_grid) := by omega
        simp only [gridCoord, hnot, ↓reduceIte]
        have : (z.1 : ℝ) ≤ (L_box : ℝ) := by exact_mod_cast hzB.2.1
        push_cast; linarith
      · have hlt : (Ψ (z.1, z.2)).1 < (gridCoord L_box L_grid (i.1 + 1) : ℝ) := by
          by_contra hge; push Not at hge
          have := (hidx_lower (Ψ (z.1, z.2)).1 (i.1 + 1) (by omega) (by omega)).mp hge
          omega
        linarith [(abs_le.mp hdisp).1]
    have h3 : (gridCoord L_box L_grid j.1 : ℝ) ≤ (z.2 : ℝ) := by
      by_cases hj0 : j.1 = 0
      · have hq0 : 0 < L_box / L_grid := by omega
        simp only [hj0, gridCoord, hq0, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
        exact_mod_cast hzB.2.2.1
      · have hle : (gridCoord L_box L_grid j.1 : ℝ) ≤ (Ψ (z.1, z.2)).2 :=
          (hidx_lower (Ψ (z.1, z.2)).2 j.1 (by omega) (by omega)).mpr (hj_eq ▸ le_rfl)
        simpa [hsy] using hle
    have h4 : (z.2 : ℝ) ≤ (gridCoord L_box L_grid (j.1 + 1) : ℝ) := by
      by_cases hjq : j.1 + 1 = q
      · have hnot : ¬ (j.1 + 1 < L_box / L_grid) := by omega
        simp only [gridCoord, hnot, ↓reduceIte]
        have : (z.2 : ℝ) ≤ (L_box : ℝ) := by exact_mod_cast hzB.2.2.2
        push_cast; linarith
      · have hlt : (Ψ (z.1, z.2)).2 < (gridCoord L_box L_grid (j.1 + 1) : ℝ) := by
          by_contra hge; push Not at hge
          have := (hidx_lower (Ψ (z.1, z.2)).2 (j.1 + 1) (by omega) (by omega)).mp hge
          omega
        rw [hsy] at hlt; linarith
    exact ⟨h1, h2, h3, h4⟩
  -- Every cell is nonempty (pick midpoint `(g_i + L_grid / 2, g_j + L_grid / 2)`!).
  have hcell_ne : ∀ c : Fin q × Fin q, (cell c).Nonempty := by
    intro ⟨i, j⟩
    let x₀ : ℤ := gridCoord L_box L_grid i.1 + ((L_grid / 2 : ℕ) : ℤ)
    let y₀ : ℤ := gridCoord L_box L_grid j.1 + ((L_grid / 2 : ℕ) : ℤ)
    have hsi := gridCoord_step hq (by omega) i.1 i.isLt
    have hsj := gridCoord_step hq (by omega) j.1 j.isLt
    have hx_mem : (1 : ℤ) ≤ x₀ ∧ x₀ ≤ (L_box : ℤ) := by
      have hi1 : (1 : ℤ) ≤ gridCoord L_box L_grid i.1 := by
        have hi_lt : i.1 < L_box / L_grid := i.isLt
        simp only [gridCoord, hi_lt, ↓reduceIte]
        have : (0 : ℤ) ≤ (i.1 : ℤ) * (L_grid : ℤ) := by positivity
        linarith
      have hi2 : gridCoord L_box L_grid (i.1 + 1) ≤ (L_box : ℤ) + 1 := by
        simp only [gridCoord]
        split_ifs with h
        · have h1 : (i.1 + 1) * L_grid ≤ q * L_grid := Nat.mul_le_mul_right L_grid (by omega)
          have h2 : q * L_grid ≤ L_box := Nat.div_mul_le_self L_box L_grid
          have h2z : (((i.1 + 1 : ℕ) : ℤ) * (L_grid : ℤ)) ≤ (L_box : ℤ) := by exact_mod_cast le_trans h1 h2
          push_cast at h2z ⊢; linarith
        · exact le_rfl
      omega
    have hy_mem : (1 : ℤ) ≤ y₀ ∧ y₀ ≤ (L_box : ℤ) := by
      have hj1 : (1 : ℤ) ≤ gridCoord L_box L_grid j.1 := by
        have hj_lt : j.1 < L_box / L_grid := j.isLt
        simp only [gridCoord, hj_lt, ↓reduceIte]
        have : (0 : ℤ) ≤ (j.1 : ℤ) * (L_grid : ℤ) := by positivity
        linarith
      have hj2 : gridCoord L_box L_grid (j.1 + 1) ≤ (L_box : ℤ) + 1 := by
        simp only [gridCoord]
        split_ifs with h
        · have h1 : (j.1 + 1) * L_grid ≤ q * L_grid := Nat.mul_le_mul_right L_grid (by omega)
          have h2 : q * L_grid ≤ L_box := Nat.div_mul_le_self L_box L_grid
          have h2z : (((j.1 + 1 : ℕ) : ℤ) * (L_grid : ℤ)) ≤ (L_box : ℤ) := by exact_mod_cast le_trans h1 h2
          push_cast at h2z ⊢; linarith
        · exact le_rfl
      omega
    refine ⟨(x₀, y₀), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · simp [openSquare, openRect, Finset.mem_product, Finset.mem_Icc, hx_mem, hy_mem]
    · have hdisp := hΨ_disp (x₀, y₀)
      have hsy := hΨ_y (x₀, y₀)
      have hix : idx1D (Ψ (x₀, y₀)).1 = i := by
        apply Fin.ext
        have hge : i.1 ≤ (idx1D (Ψ (x₀, y₀)).1).1 := by
          by_cases hi0 : i.1 = 0
          · omega
          · apply (hidx_lower (Ψ (x₀, y₀)).1 i.1 (by omega) (by omega)).mp
            have hx_r : (x₀ : ℝ) = (gridCoord L_box L_grid i.1 : ℝ) + ((L_grid / 2 : ℕ) : ℝ) := by
              simp only [x₀, Int.cast_add, Int.cast_natCast]
            have hhalf : (L_grid : ℝ) / 3 ≤ ((L_grid / 2 : ℕ) : ℝ) := by
              have : L_grid / 2 * 2 + 1 ≥ L_grid := by omega
              have hcast : ((L_grid / 2 : ℕ) : ℝ) * 2 + 1 ≥ (L_grid : ℝ) := by exact_mod_cast this
              have hL1000 : (1000 : ℝ) ≤ (L_grid : ℝ) := by exact_mod_cast hL
              linarith
            linarith [(abs_le.mp hdisp).1]
        have hle : (idx1D (Ψ (x₀, y₀)).1).1 ≤ i.1 := by
          by_cases hiq : i.1 + 1 = q
          · have := (idx1D (Ψ (x₀, y₀)).1).isLt; omega
          · by_contra hgt; push Not at hgt
            have h1 := (hidx_lower (Ψ (x₀, y₀)).1 (i.1 + 1) (by omega) (by omega)).mpr (by omega)
            have hstep_r : (L_grid : ℝ) ≤ (gridCoord L_box L_grid (i.1 + 1) : ℝ) - (gridCoord L_box L_grid i.1 : ℝ) := by
              exact_mod_cast hsi.1
            have hx_r : (x₀ : ℝ) = (gridCoord L_box L_grid i.1 : ℝ) + ((L_grid / 2 : ℕ) : ℝ) := by
              simp only [x₀, Int.cast_add, Int.cast_natCast]
            have hhalf : ((L_grid / 2 : ℕ) : ℝ) ≤ (L_grid : ℝ) / 2 := by
              have : (L_grid / 2) * 2 ≤ L_grid := Nat.div_mul_le_self L_grid 2
              have hcast : ((L_grid / 2 : ℕ) : ℝ) * 2 ≤ (L_grid : ℝ) := by exact_mod_cast this
              linarith
            linarith [(abs_le.mp hdisp).2]
        omega
      have hiy : idx1D (Ψ (x₀, y₀)).2 = j := by
        apply Fin.ext
        rw [hsy]
        change (idx1D (y₀ : ℝ)).1 = j.1
        have hge : j.1 ≤ (idx1D (y₀ : ℝ)).1 := by
          by_cases hj0 : j.1 = 0
          · omega
          · apply (hidx_lower (y₀ : ℝ) j.1 (by omega) (by omega)).mp
            have : gridCoord L_box L_grid j.1 ≤ y₀ := by dsimp only [y₀]; omega
            exact_mod_cast this
        have hle : (idx1D (y₀ : ℝ)).1 ≤ j.1 := by
          by_cases hjq : j.1 + 1 = q
          · have := (idx1D (y₀ : ℝ)).isLt; omega
          · by_contra hgt; push Not at hgt
            have h1 := (hidx_lower (y₀ : ℝ) (j.1 + 1) (by omega) (by omega)).mpr (by omega)
            have hlt : y₀ < gridCoord L_box L_grid (j.1 + 1) := by simp [y₀]; omega
            have hlt_r : (y₀ : ℝ) < (gridCoord L_box L_grid (j.1 + 1) : ℝ) := by exact_mod_cast hlt
            linarith
        omega
      exact Prod.ext hix hiy
  -- Cell diameter and King-adjacent pair distance bounds:
  have hcell_diam : ∀ c, linfDiam (cell c) ≤ 3 * L_grid := by
    intro c
    rw [linfDiam_le_iff]
    intro x hx y hy
    have hxb := hcell_bounds c x hx
    have hyb := hcell_bounds c y hy
    have hsi := gridCoord_step hq (by omega) c.1.1 c.1.isLt
    have hsj := gridCoord_step hq (by omega) c.2.1 c.2.isLt
    have hwi : (gridCoord L_box L_grid (c.1.1 + 1) : ℝ) - (gridCoord L_box L_grid c.1.1 : ℝ) ≤ 2 * (L_grid : ℝ) := by
      exact_mod_cast hsi.2.le
    have hwj : (gridCoord L_box L_grid (c.2.1 + 1) : ℝ) - (gridCoord L_box L_grid c.2.1 : ℝ) ≤ 2 * (L_grid : ℝ) := by
      exact_mod_cast hsj.2.le
    have hd1 : |(x.1 : ℝ) - (y.1 : ℝ)| ≤ 3 * (L_grid : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have hd2 : |(x.2 : ℝ) - (y.2 : ℝ)| ≤ 3 * (L_grid : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have hlinf_r : (linfDist x y : ℝ) ≤ 3 * (L_grid : ℝ) := by
      rw [← linfR_site_eq]; exact max_le hd1 hd2
    exact_mod_cast hlinf_r
  have hadj_dist : ∀ c₁ c₂, (c₁.1.1 : ℤ) - c₂.1.1 ∈ Set.Icc (-1 : ℤ) 1 →
      (c₁.2.1 : ℤ) - c₂.2.1 ∈ Set.Icc (-1 : ℤ) 1 →
      ∀ x ∈ cell c₁, ∀ y ∈ cell c₂, linfDist x y ≤ 5 * L_grid := by
    intro c₁ c₂ h1 h2 x hx y hy
    have hxb := hcell_bounds c₁ x hx
    have hyb := hcell_bounds c₂ y hy
    have hspan : ∀ a b : Fin q, (a.1 : ℤ) - b.1 ∈ Set.Icc (-1 : ℤ) 1 →
        (gridCoord L_box L_grid (a.1 + 1) : ℝ) - (gridCoord L_box L_grid b.1 : ℝ) ≤ 4 * (L_grid : ℝ) := by
      intro a b hab
      obtain ⟨hl, hr⟩ := Set.mem_Icc.mp hab
      by_cases heq : a.1 = b.1
      · rw [heq]; have := (gridCoord_step hq (by omega) b.1 b.isLt).2; exact_mod_cast (by omega : gridCoord L_box L_grid (b.1 + 1) - gridCoord L_box L_grid b.1 ≤ 4 * (L_grid : ℤ))
      · by_cases hlt : a.1 + 1 = b.1
        · rw [hlt, sub_self]; positivity
        · have hab1 : a.1 = b.1 + 1 := by omega
          rw [hab1]
          have hs1 := (gridCoord_step hq (by omega) b.1 b.isLt).2
          have hs2 := (gridCoord_step hq (by omega) (b.1 + 1) (by omega)).2
          have : gridCoord L_box L_grid (b.1 + 1 + 1) - gridCoord L_box L_grid b.1 ≤ 4 * (L_grid : ℤ) := by omega
          exact_mod_cast this
    have h1sym : (c₂.1.1 : ℤ) - c₁.1.1 ∈ Set.Icc (-1 : ℤ) 1 := by
      obtain ⟨hl, hr⟩ := Set.mem_Icc.mp h1; exact ⟨by omega, by omega⟩
    have h2sym : (c₂.2.1 : ℤ) - c₁.2.1 ∈ Set.Icc (-1 : ℤ) 1 := by
      obtain ⟨hl, hr⟩ := Set.mem_Icc.mp h2; exact ⟨by omega, by omega⟩
    have hd1 : |(x.1 : ℝ) - (y.1 : ℝ)| ≤ 5 * (L_grid : ℝ) := by
      rw [abs_le]; constructor <;> linarith [hspan c₁.1 c₂.1 h1, hspan c₂.1 c₁.1 h1sym]
    have hd2 : |(x.2 : ℝ) - (y.2 : ℝ)| ≤ 5 * (L_grid : ℝ) := by
      rw [abs_le]; constructor <;> linarith [hspan c₁.2 c₂.2 h2, hspan c₂.2 c₁.2 h2sym]
    have hlinf_r : (linfDist x y : ℝ) ≤ 5 * (L_grid : ℝ) := by
      rw [← linfR_site_eq]; exact max_le hd1 hd2
    exact_mod_cast hlinf_r
  -- Small-support theorem: meets only King-adjacent cells, and ≥3 cells forces proximity `≤ 4 d'` to some `chosen v`!
  have hsmall : ∀ (A : Finset Site) (d' : ℕ), A ⊆ openSquare L_box → linfDiam A ≤ d' → 10 * d' < L_grid →
      (∀ c₁ c₂, ¬ Disjoint A (cell c₁) → ¬ Disjoint A (cell c₂) →
        ((c₁.1.1 : ℤ) - c₂.1.1).natAbs ≤ 1 ∧ ((c₁.2.1 : ℤ) - c₂.2.1).natAbs ≤ 1) ∧
      (3 ≤ (Finset.univ.filter fun c => ¬ Disjoint A (cell c)).card →
        ∃ v : Fin (q - 1) × Fin (q - 1), ∀ z ∈ A, linfDist z (chosen v) ≤ 4 * d') := by
    intro A d' hAsub hAdiam hd'
    -- Helper: if `|t₁ - t₂| < L_grid`, then `|(idx1D t₁).1 - (idx1D t₂).1| ≤ 1`!
    have hidx_adj : ∀ t₁ t₂ : ℝ, |t₁ - t₂| < (L_grid : ℝ) →
        (((idx1D t₁).1 : ℤ) - (idx1D t₂).1).natAbs ≤ 1 := by
      intro t₁ t₂ hlt
      by_contra hgt; push Not at hgt
      have hcases : (idx1D t₁).1 + 2 ≤ (idx1D t₂).1 ∨ (idx1D t₂).1 + 2 ≤ (idx1D t₁).1 := by omega
      rcases hcases with h12 | h21
      · have hj1 : (idx1D t₁).1 + 1 ≤ q - 1 := by have := (idx1D t₂).isLt; omega
        have hj2 : (idx1D t₁).1 + 2 ≤ q - 1 := by have := (idx1D t₂).isLt; omega
        have hlt1 : t₁ < (gridCoord L_box L_grid ((idx1D t₁).1 + 1) : ℝ) := by
          by_contra hge; push Not at hge
          have := (hidx_lower t₁ ((idx1D t₁).1 + 1) (by omega) hj1).mp hge; omega
        have hle2 : (gridCoord L_box L_grid ((idx1D t₁).1 + 2) : ℝ) ≤ t₂ :=
          (hidx_lower t₂ ((idx1D t₁).1 + 2) (by omega) hj2).mpr h12
        have hstep := (gridCoord_step hq (by omega) ((idx1D t₁).1 + 1) (by omega)).1
        have hstep_r : (L_grid : ℝ) ≤ (gridCoord L_box L_grid ((idx1D t₁).1 + 2) : ℝ) -
            (gridCoord L_box L_grid ((idx1D t₁).1 + 1) : ℝ) := by exact_mod_cast hstep
        linarith [(abs_le.mp hlt.le).1]
      · have hj1 : (idx1D t₂).1 + 1 ≤ q - 1 := by have := (idx1D t₁).isLt; omega
        have hj2 : (idx1D t₂).1 + 2 ≤ q - 1 := by have := (idx1D t₁).isLt; omega
        have hlt2 : t₂ < (gridCoord L_box L_grid ((idx1D t₂).1 + 1) : ℝ) := by
          by_contra hge; push Not at hge
          have := (hidx_lower t₂ ((idx1D t₂).1 + 1) (by omega) hj1).mp hge; omega
        have hle1 : (gridCoord L_box L_grid ((idx1D t₂).1 + 2) : ℝ) ≤ t₁ :=
          (hidx_lower t₁ ((idx1D t₂).1 + 2) (by omega) hj2).mpr h21
        have hstep := (gridCoord_step hq (by omega) ((idx1D t₂).1 + 1) (by omega)).1
        have hstep_r : (L_grid : ℝ) ≤ (gridCoord L_box L_grid ((idx1D t₂).1 + 2) : ℝ) -
            (gridCoord L_box L_grid ((idx1D t₂).1 + 1) : ℝ) := by exact_mod_cast hstep
        linarith [(abs_le.mp hlt.le).2]
    have hΨA_diam : ∀ z ∈ A, ∀ w ∈ A, linfR (Ψ (z.1, z.2)) (Ψ (w.1, w.2)) ≤ 2 * (d' : ℝ) := by
      intro z hz w hw
      calc linfR (Ψ (z.1, z.2)) (Ψ (w.1, w.2)) ≤ 2 * linfR (z.1, z.2) (w.1, w.2) := hΨ_lip _ _
        _ = 2 * (linfDist z w : ℝ) := by rw [linfR_site_eq]
        _ ≤ 2 * (d' : ℝ) := by
          have : linfDist z w ≤ d' := le_trans (linfDist_le_linfDiam hz hw) hAdiam
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) (by norm_num)
    have h2d_lt : 2 * (d' : ℝ) < (L_grid : ℝ) := by
      have : 2 * d' < L_grid := by omega
      exact_mod_cast this
    have hadj_part : ∀ c₁ c₂, ¬ Disjoint A (cell c₁) → ¬ Disjoint A (cell c₂) →
        ((c₁.1.1 : ℤ) - c₂.1.1).natAbs ≤ 1 ∧ ((c₁.2.1 : ℤ) - c₂.2.1).natAbs ≤ 1 := by
      intro c₁ c₂ hnd1 hnd2
      rw [Finset.not_disjoint_iff] at hnd1 hnd2
      obtain ⟨z₁, hz₁A, hz₁c⟩ := hnd1
      obtain ⟨z₂, hz₂A, hz₂c⟩ := hnd2
      have hc1 := (Finset.mem_filter.mp hz₁c).2
      have hc2 := (Finset.mem_filter.mp hz₂c).2
      have hd := lt_of_le_of_lt (hΨA_diam z₁ hz₁A z₂ hz₂A) h2d_lt
      rw [← hc1, ← hc2]
      exact ⟨hidx_adj _ _ (lt_of_le_of_lt (le_max_left _ _) hd),
        hidx_adj _ _ (lt_of_le_of_lt (le_max_right _ _) hd)⟩
    refine ⟨hadj_part, ?_⟩
    intro h3
    set Cset := Finset.univ.filter fun c : Fin q × Fin q => ¬ Disjoint A (cell c)
    -- Show `Cset` has ≥ 2 distinct x-indices AND ≥ 2 distinct y-indices!
    have hcard_x : 2 ≤ (Cset.image Prod.fst).card := by
      by_contra hlt; push Not at hlt
      have hcard_y : (Cset.image Prod.snd).card ≤ 2 := by
        by_cases hne : Cset.Nonempty
        swap
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
        let ymin := (Cset.image fun c => c.2.1).min' (hne.image _)
        obtain ⟨c₀, hc₀, hc₀y⟩ := Finset.mem_image.mp (Finset.min'_mem (Cset.image fun c => c.2.1) (hne.image _))
        have hsub : (Cset.image fun c => c.2.1) ⊆ Finset.Icc ymin (ymin + 1) := by
          intro m hm
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hm
          have hge := Finset.min'_le (Cset.image fun c => c.2.1) c.2.1 (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
          have hadj := (hadj_part c c₀ (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hc₀).2).2
          exact Finset.mem_Icc.mpr ⟨hge, by omega⟩
        have h1 : (Cset.image (fun c : Fin q × Fin q => c.2)).card = (Cset.image fun c => c.2.1).card := by
          have : (Cset.image fun c => c.2.1) = (Cset.image (fun c : Fin q × Fin q => c.2)).image Fin.val := by
            ext m
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨c, hc, rfl⟩; exact ⟨c.2, ⟨c, hc, rfl⟩, rfl⟩
            · rintro ⟨j, ⟨c, hc, rfl⟩, rfl⟩; exact ⟨c, hc, rfl⟩
          rw [this, Finset.card_image_of_injective _ Fin.val_injective]
        change (Cset.image (fun c : Fin q × Fin q => c.2)).card ≤ 2
        rw [h1]
        have := Finset.card_le_card hsub
        rw [Nat.card_Icc] at this; omega
      have hprod : Cset.card ≤ (Cset.image Prod.fst).card * (Cset.image Prod.snd).card := by
        have hsub : Cset ⊆ Cset.image Prod.fst ×ˢ Cset.image Prod.snd := by
          intro c hc
          exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨c, hc, rfl⟩, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩
        rw [← Finset.card_product]; exact Finset.card_le_card hsub
      nlinarith
    have hcard_y : 2 ≤ (Cset.image Prod.snd).card := by
      by_contra hlt; push Not at hlt
      have hcard_x' : (Cset.image Prod.fst).card ≤ 2 := by
        by_cases hne : Cset.Nonempty
        swap
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
        let xmin := (Cset.image fun c => c.1.1).min' (hne.image _)
        obtain ⟨c₀, hc₀, hc₀x⟩ := Finset.mem_image.mp (Finset.min'_mem (Cset.image fun c => c.1.1) (hne.image _))
        have hsub : (Cset.image fun c => c.1.1) ⊆ Finset.Icc xmin (xmin + 1) := by
          intro m hm
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hm
          have hge := Finset.min'_le (Cset.image fun c => c.1.1) c.1.1 (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
          have hadj := (hadj_part c c₀ (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hc₀).2).1
          exact Finset.mem_Icc.mpr ⟨hge, by omega⟩
        have h1 : (Cset.image (fun c : Fin q × Fin q => c.1)).card = (Cset.image fun c => c.1.1).card := by
          have : (Cset.image fun c => c.1.1) = (Cset.image (fun c : Fin q × Fin q => c.1)).image Fin.val := by
            ext m
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨c, hc, rfl⟩; exact ⟨c.1, ⟨c, hc, rfl⟩, rfl⟩
            · rintro ⟨i, ⟨c, hc, rfl⟩, rfl⟩; exact ⟨c, hc, rfl⟩
          rw [this, Finset.card_image_of_injective _ Fin.val_injective]
        change (Cset.image (fun c : Fin q × Fin q => c.1)).card ≤ 2
        rw [h1]
        have := Finset.card_le_card hsub
        rw [Nat.card_Icc] at this; omega
      have hprod : Cset.card ≤ (Cset.image Prod.fst).card * (Cset.image Prod.snd).card := by
        have hsub : Cset ⊆ Cset.image Prod.fst ×ˢ Cset.image Prod.snd := by
          intro c hc
          exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨c, hc, rfl⟩, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩
        rw [← Finset.card_product]; exact Finset.card_le_card hsub
      nlinarith
    -- Extract two points straddling an interior vertical line `g_{i₀ + 1}` and two straddling `g_{j₀ + 1}`!
    obtain ⟨i₁, hi₁, i₂, hi₂, hi12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Cset.image Prod.fst).card)
    obtain ⟨c_x1, hc_x1, rfl⟩ := Finset.mem_image.mp hi₁
    obtain ⟨c_x2, hc_x2, rfl⟩ := Finset.mem_image.mp hi₂
    obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Cset.image Prod.snd).card)
    obtain ⟨c_y1, hc_y1, rfl⟩ := Finset.mem_image.mp hj₁
    obtain ⟨c_y2, hc_y2, rfl⟩ := Finset.mem_image.mp hj₂
    -- Order `(c_x1, c_x2)` so `c_x1.1 < c_x2.1` (and since adjacent, `c_x2.1 = c_x1.1 + 1`!).
    have hx_straddle : ∃ (i₀ : Fin (q - 1)) (z₁ z₂ : Site), z₁ ∈ A ∧ z₂ ∈ A ∧
        (Ψ (z₁.1, z₁.2)).1 < (gridCoord L_box L_grid (i₀.1 + 1) : ℝ) ∧
        (gridCoord L_box L_grid (i₀.1 + 1) : ℝ) ≤ (Ψ (z₂.1, z₂.2)).1 := by
      have hadj := (hadj_part c_x1 c_x2 (Finset.mem_filter.mp hc_x1).2 (Finset.mem_filter.mp hc_x2).2).1
      obtain ⟨z₁, hz₁A, hz₁c⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hc_x1).2
      obtain ⟨z₂, hz₂A, hz₂c⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hc_x2).2
      have heq1 : (idx1D (Ψ (z₁.1, z₁.2)).1).1 = c_x1.1.1 := congrArg (fun p => p.1.1) (Finset.mem_filter.mp hz₁c).2
      have heq2 : (idx1D (Ψ (z₂.1, z₂.2)).1).1 = c_x2.1.1 := congrArg (fun p => p.1.1) (Finset.mem_filter.mp hz₂c).2
      have hne : c_x1.1.1 ≠ c_x2.1.1 := fun h => hi12 (Fin.ext h)
      by_cases hlt : c_x1.1.1 < c_x2.1.1
      · have hsucc : c_x2.1.1 = c_x1.1.1 + 1 := by omega
        refine ⟨⟨c_x1.1.1, by have := c_x2.1.isLt; omega⟩, z₁, z₂, hz₁A, hz₂A, ?_, ?_⟩
        · by_contra hge; push Not at hge
          have := (hidx_lower (Ψ (z₁.1, z₁.2)).1 (c_x1.1.1 + 1) (by omega) (by have := c_x2.1.isLt; omega)).mp hge
          omega
        · exact (hidx_lower (Ψ (z₂.1, z₂.2)).1 (c_x1.1.1 + 1) (by omega) (by have := c_x2.1.isLt; omega)).mpr (by omega)
      · have hsucc : c_x1.1.1 = c_x2.1.1 + 1 := by omega
        refine ⟨⟨c_x2.1.1, by have := c_x1.1.isLt; omega⟩, z₂, z₁, hz₂A, hz₁A, ?_, ?_⟩
        · by_contra hge; push Not at hge
          have := (hidx_lower (Ψ (z₂.1, z₂.2)).1 (c_x2.1.1 + 1) (by omega) (by have := c_x1.1.isLt; omega)).mp hge
          omega
        · exact (hidx_lower (Ψ (z₁.1, z₁.2)).1 (c_x2.1.1 + 1) (by omega) (by have := c_x1.1.isLt; omega)).mpr (by omega)
    have hy_straddle : ∃ (j₀ : Fin (q - 1)) (w₁ w₂ : Site), w₁ ∈ A ∧ w₂ ∈ A ∧
        (Ψ (w₁.1, w₁.2)).2 < (gridCoord L_box L_grid (j₀.1 + 1) : ℝ) ∧
        (gridCoord L_box L_grid (j₀.1 + 1) : ℝ) ≤ (Ψ (w₂.1, w₂.2)).2 := by
      have hadj := (hadj_part c_y1 c_y2 (Finset.mem_filter.mp hc_y1).2 (Finset.mem_filter.mp hc_y2).2).2
      obtain ⟨w₁, hw₁A, hw₁c⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hc_y1).2
      obtain ⟨w₂, hw₂A, hw₂c⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hc_y2).2
      have heq1 : (idx1D (Ψ (w₁.1, w₁.2)).2).1 = c_y1.2.1 := congrArg (fun p => p.2.1) (Finset.mem_filter.mp hw₁c).2
      have heq2 : (idx1D (Ψ (w₂.1, w₂.2)).2).1 = c_y2.2.1 := congrArg (fun p => p.2.1) (Finset.mem_filter.mp hw₂c).2
      have hne : c_y1.2.1 ≠ c_y2.2.1 := fun h => hj12 (Fin.ext h)
      by_cases hlt : c_y1.2.1 < c_y2.2.1
      · have hsucc : c_y2.2.1 = c_y1.2.1 + 1 := by omega
        refine ⟨⟨c_y1.2.1, by have := c_y2.2.isLt; omega⟩, w₁, w₂, hw₁A, hw₂A, ?_, ?_⟩
        · by_contra hge; push Not at hge
          have := (hidx_lower (Ψ (w₁.1, w₁.2)).2 (c_y1.2.1 + 1) (by omega) (by have := c_y2.2.isLt; omega)).mp hge
          omega
        · exact (hidx_lower (Ψ (w₂.1, w₂.2)).2 (c_y1.2.1 + 1) (by omega) (by have := c_y2.2.isLt; omega)).mpr (by omega)
      · have hsucc : c_y1.2.1 = c_y2.2.1 + 1 := by omega
        refine ⟨⟨c_y2.2.1, by have := c_y1.2.isLt; omega⟩, w₂, w₁, hw₂A, hw₁A, ?_, ?_⟩
        · by_contra hge; push Not at hge
          have := (hidx_lower (Ψ (w₂.1, w₂.2)).2 (c_y2.2.1 + 1) (by omega) (by have := c_y1.2.isLt; omega)).mp hge
          omega
        · exact (hidx_lower (Ψ (w₁.1, w₁.2)).2 (c_y2.2.1 + 1) (by omega) (by have := c_y1.2.isLt; omega)).mpr (by omega)
    obtain ⟨i₀, z₁, z₂, hz₁, hz₂, hzx1, hzx2⟩ := hx_straddle
    obtain ⟨j₀, w₁, w₂, hw₁, hw₂, hwy1, hwy2⟩ := hy_straddle
    refine ⟨(i₀, j₀), fun z hz => ?_⟩
    have hdx : |(Ψ (z.1, z.2)).1 - (vp (i₀, j₀)).1| ≤ 2 * (d' : ℝ) := by
      have h1 : |(Ψ (z.1, z.2)).1 - (Ψ (z₁.1, z₁.2)).1| ≤ 2 * (d' : ℝ) :=
        le_trans (le_max_left _ _) (hΨA_diam z hz z₁ hz₁)
      have h2 : |(Ψ (z.1, z.2)).1 - (Ψ (z₂.1, z₂.2)).1| ≤ 2 * (d' : ℝ) :=
        le_trans (le_max_left _ _) (hΨA_diam z hz z₂ hz₂)
      simp only [vp, interiorVertex]
      rw [abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2,
        (abs_le.mp h2).1, (abs_le.mp h2).2]
    have hdy : |(Ψ (z.1, z.2)).2 - (vp (i₀, j₀)).2| ≤ 2 * (d' : ℝ) := by
      have h1 : |(Ψ (z.1, z.2)).2 - (Ψ (w₁.1, w₁.2)).2| ≤ 2 * (d' : ℝ) :=
        le_trans (le_max_right _ _) (hΨA_diam z hz w₁ hw₁)
      have h2 : |(Ψ (z.1, z.2)).2 - (Ψ (w₂.1, w₂.2)).2| ≤ 2 * (d' : ℝ) :=
        le_trans (le_max_right _ _) (hΨA_diam z hz w₂ hw₂)
      simp only [vp, interiorVertex]
      rw [abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2,
        (abs_le.mp h2).1, (abs_le.mp h2).2]
    have hΨv : linfR (Ψ (z.1, z.2)) (vp (i₀, j₀)) ≤ 2 * (d' : ℝ) := max_le hdx hdy
    have hdist_r : (linfDist z (chosen (i₀, j₀)) : ℝ) ≤ 4 * (d' : ℝ) := by
      rw [← linfR_site_eq, ← hΦΨ (z.1, z.2), ← hΦ_v (i₀, j₀)]
      calc linfR (Φ (Ψ (z.1, z.2))) (Φ (vp (i₀, j₀)))
          ≤ 2 * linfR (Ψ (z.1, z.2)) (vp (i₀, j₀)) := hΦ_lip _ _
        _ ≤ 2 * (2 * (d' : ℝ)) := mul_le_mul_of_nonneg_left hΨv (by norm_num)
        _ = 4 * (d' : ℝ) := by ring
    exact_mod_cast hdist_r
  refine ⟨Ψ, cell, hΨΦ, hΦΨ, hΦ_lip, hΨ_lip, hΦ_v, fun _ => Finset.filter_subset _ _,
    hcell_ne, ?_, ?_, hcell_diam, hadj_dist, hsmall⟩
  · intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro z h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  · ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cell, Finset.mem_filter]
    exact ⟨fun ⟨_, hz, _⟩ => hz, fun hz => ⟨cellOf z, hz, rfl⟩⟩

/-! ## 4. Explicit 8-coloring of undirected King's graph edges on `Fin q × Fin q` -/

/-- Canonical lexicographic order on grid cells `Fin q × Fin q`. -/
def cellLt {q : ℕ} (c₁ c₂ : Fin q × Fin q) : Prop :=
  c₁.1.1 < c₂.1.1 ∨ (c₁.1.1 = c₂.1.1 ∧ c₁.2.1 < c₂.2.1)

instance {q : ℕ} : DecidableRel (@cellLt q) := fun c₁ c₂ =>
  inferInstanceAs (Decidable (c₁.1.1 < c₂.1.1 ∨ (c₁.1.1 = c₂.1.1 ∧ c₁.2.1 < c₂.2.1)))

/-- Directed King-adjacent edge `(c₁, c₂)` with `cellLt c₁ c₂`. -/
def IsKingEdge {q : ℕ} (e : (Fin q × Fin q) × (Fin q × Fin q)) : Prop :=
  cellLt e.1 e.2 ∧ ((e.1.1.1 : ℤ) - e.2.1.1).natAbs ≤ 1 ∧ ((e.1.2.1 : ℤ) - e.2.2.1).natAbs ≤ 1

instance {q : ℕ} : DecidablePred (@IsKingEdge q) := fun e =>
  inferInstanceAs (Decidable (cellLt e.1 e.2 ∧ ((e.1.1.1 : ℤ) - e.2.1.1).natAbs ≤ 1 ∧
    ((e.1.2.1 : ℤ) - e.2.2.1).natAbs ≤ 1))

/-- Explicit 8-coloring of King's graph edges on `Fin q × Fin q`:
4 canonical directions `(0, 1), (1, 0), (1, 1), (1, -1)` × 2 parities. -/
def kingEdgeColor {q : ℕ} (e : (Fin q × Fin q) × (Fin q × Fin q)) : Fin 8 :=
  if e.1.1.1 = e.2.1.1 then
    -- Vertical `(0, 1)`: color 0 or 1 by `e.1.2.1 % 2`
    ⟨e.1.2.1 % 2, by omega⟩
  else if e.1.2.1 = e.2.2.1 then
    -- Horizontal `(1, 0)`: color 2 or 3 by `e.1.1.1 % 2`
    ⟨2 + e.1.1.1 % 2, by omega⟩
  else if e.1.2.1 < e.2.2.1 then
    -- Diagonal `(1, 1)`: color 4 or 5 by `e.1.1.1 % 2`
    ⟨4 + e.1.1.1 % 2, by omega⟩
  else
    -- Anti-diagonal `(1, -1)`: color 6 or 7 by `e.1.1.1 % 2`
    ⟨6 + e.1.1.1 % 2, by omega⟩

/-- Distinct King edges of the same color share NO endpoints! -/
lemma kingEdgeColor_disjoint {q : ℕ}
    {e₁ e₂ : (Fin q × Fin q) × (Fin q × Fin q)}
    (h1 : IsKingEdge e₁) (h2 : IsKingEdge e₂)
    (hcol : kingEdgeColor e₁ = kingEdgeColor e₂) (hne : e₁ ≠ e₂) :
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
  have hval : (kingEdgeColor e₁).1 = (kingEdgeColor e₂).1 := congrArg Fin.val hcol
  rcases h1 with ⟨hlt1, hx1, hy1⟩
  rcases h2 with ⟨hlt2, hx2, hy2⟩
  rcases hlt1 with hxlt1 | ⟨hxeq1, hylt1⟩ <;> rcases hlt2 with hxlt2 | ⟨hxeq2, hylt2⟩
  · -- Both have `e.1.1.1 < e.2.1.1` (so `e.2.1.1 = e.1.1.1 + 1`).
    have hstep1 : e₁.2.1.1 = e₁.1.1.1 + 1 := by omega
    have hstep2 : e₂.2.1.1 = e₂.1.1.1 + 1 := by omega
    have hne1 : e₁.1.1.1 ≠ e₁.2.1.1 := by omega
    have hne2 : e₂.1.1.1 ≠ e₂.2.1.1 := by omega
    simp only [kingEdgeColor, hne1, hne2, ↓reduceIte] at hval
    have hpar : e₁.1.1.1 % 2 = e₂.1.1.1 % 2 := by
      split_ifs at hval <;> simp only [Fin.val_mk] at hval <;> omega
    -- Same direction `(1, dy)` and same `e.1.1.1 % 2`!
    have hdy_eq : (e₁.2.2.1 : ℤ) - e₁.1.2.1 = (e₂.2.2.1 : ℤ) - e₂.1.2.1 := by
      split_ifs at hval <;> simp only [Fin.val_mk] at hval <;> omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; apply hne
      have hx_e : e₁.2.1 = e₂.2.1 := Fin.ext (by have := congrArg (fun p => p.1.1) h; omega)
      have hy_e : e₁.2.2 = e₂.2.2 := Fin.ext (by have := congrArg (fun p => p.2.1) h; omega)
      exact Prod.ext h (Prod.ext hx_e hy_e)
    · intro h; have := congrArg (fun p => p.1.1) h; omega
    · intro h; have := congrArg (fun p => p.1.1) h; omega
    · intro h; apply hne
      have hx_e : e₁.1.1 = e₂.1.1 := Fin.ext (by have := congrArg (fun p => p.1.1) h; omega)
      have hy_e : e₁.1.2 = e₂.1.2 := Fin.ext (by have := congrArg (fun p => p.2.1) h; omega)
      exact Prod.ext (Prod.ext hx_e hy_e) h
  · -- `e₁` non-vertical (`color ≥ 2`), `e₂` vertical (`color ≤ 1`): impossible!
    have hne1 : e₁.1.1.1 ≠ e₁.2.1.1 := by omega
    simp only [kingEdgeColor, hne1, hxeq2, ↓reduceIte] at hval
    split_ifs at hval <;> simp only [Fin.val_mk] at hval <;> omega
  · -- `e₁` vertical (`color ≤ 1`), `e₂` non-vertical (`color ≥ 2`): impossible!
    have hne2 : e₂.1.1.1 ≠ e₂.2.1.1 := by omega
    simp only [kingEdgeColor, hxeq1, hne2, ↓reduceIte] at hval
    split_ifs at hval <;> simp only [Fin.val_mk] at hval <;> omega
  · -- Both vertical: `e.2.2.1 = e.1.2.1 + 1` and `e₁.1.2.1 % 2 = e₂.1.2.1 % 2`.
    simp only [kingEdgeColor, hxeq1, hxeq2, ↓reduceIte] at hval
    have hstep1 : e₁.2.2.1 = e₁.1.2.1 + 1 := by omega
    have hstep2 : e₂.2.2.1 = e₂.1.2.1 + 1 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; apply hne
      have hx_e : e₁.2.1 = e₂.2.1 := Fin.ext (by have := congrArg (fun p => p.1.1) h; omega)
      have hy_e : e₁.2.2 = e₂.2.2 := Fin.ext (by have := congrArg (fun p => p.2.1) h; omega)
      exact Prod.ext h (Prod.ext hx_e hy_e)
    · intro h; have := congrArg (fun p => p.2.1) h; omega
    · intro h; have := congrArg (fun p => p.2.1) h; omega
    · intro h; apply hne
      have hx_e : e₁.1.1 = e₂.1.1 := Fin.ext (by have := congrArg (fun p => p.1.1) h; omega)
      have hy_e : e₁.1.2 = e₂.1.2 := Fin.ext (by have := congrArg (fun p => p.2.1) h; omega)
      exact Prod.ext (Prod.ext hx_e hy_e) h

end PerturbedThermalTriviality
