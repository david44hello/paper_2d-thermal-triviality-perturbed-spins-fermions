-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.B2_PolymerTreeBound
public import PerturbedThermalTriviality.Proofs.B2_PolymerRecursion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

set_option synthInstance.maxSize 1024

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder ContDiff

attribute [local instance] Classical.propDecidable

namespace PerturbedThermalTriviality

/-! ### 7. Final Assembly: `lemma_6_4_and_6_5_polymer_bkar_proof` -/

/-- Elementary inequality `n * (20 / 9)^n ≤ 4^n` for all `n : ℕ`, used to absorb the
majorant factor `|P| * (20/9)^|P|` into `4^|P|`. -/
private lemma nat_mul_twenty_ninths_pow_le_four_pow (n : ℕ) :
    (n : ℝ) * ((20 : ℝ) / 9) ^ n ≤ (4 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases n with _ | _ | n
    · norm_num
    · norm_num
    · have hn_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
      have hratio : ((n + 2 + 1 : ℕ) : ℝ) * ((20 : ℝ) / 9) ≤ (4 : ℝ) * ((n + 2 : ℕ) : ℝ) := by
        push_cast; linarith
      calc ((n + 2 + 1 : ℕ) : ℝ) * ((20 : ℝ) / 9) ^ (n + 2 + 1)
          = (((n + 2 + 1 : ℕ) : ℝ) * ((20 : ℝ) / 9)) * ((20 : ℝ) / 9) ^ (n + 2) := by
            rw [pow_succ]; ring
        _ ≤ ((4 : ℝ) * ((n + 2 : ℕ) : ℝ)) * ((20 : ℝ) / 9) ^ (n + 2) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = (4 : ℝ) * (((n + 2 : ℕ) : ℝ) * ((20 : ℝ) / 9) ^ (n + 2)) := by ring
        _ ≤ (4 : ℝ) * (4 : ℝ) ^ (n + 2) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (4 : ℝ) ^ (n + 2 + 1) := by rw [pow_succ]; ring

set_option maxHeartbeats 800000 in
/-- **Deletion recursion and activity estimates for Lemmas 6.5–6.6 (`lemma_6_4_and_6_5_polymer_bkar`)**. -/
theorem lemma_6_4_and_6_5_polymer_bkar_proof
    (hBKAR : AbdesselamRivasseau1995BKAR)
    (k₀ r : ℕ) (β J : ℝ)
    (hk₀ : 1 ≤ k₀) (hβ : 0 < β) (hJ : 0 ≤ J) :
    ∃ (C₂ c₂ lam₀ : ℝ), 0 < C₂ ∧ 0 < c₂ ∧ 0 < lam₀ ∧ C₂ * lam₀ < (1 : ℝ) / 4 ∧
      ∀ (T K : Finset Site) (hKT : K ⊆ T) (lam_max : ℝ)
        (sys : QuadraticMajoranaHam T k₀ r J lam_max),
        lam_max ≤ lam₀ →
        let ρK₀ : ClOp K k₀ := fermPartialTrace hKT (gibbsState β sys.H0)
        ∃ (Z Kact : ℝ → Finset (B2Label T K k₀) → ClOp K k₀),
          (∀ U : Finset (B2Label T K k₀), Z 0 U = 1) ∧
          (∀ lam ∈ Set.Icc 0 lam₀, Z lam ∅ = 1) ∧
          (∀ U : Finset (B2Label T K k₀),
            ContinuousOn (fun lam => Z lam U) (Set.Icc 0 lam₀)) ∧
          (∀ lam ∈ Set.Icc 0 lam₀, ∀ U, (Z lam U).IsHermitian) ∧
          (∀ lam ∈ Set.Icc 0 lam₀, ∀ U, IsParityEven (Z lam U)) ∧
          (∀ lam ∈ Set.Icc 0 lam₀, ∀ U (W : Finset Site),
            (∀ u : MajoranaIdx K k₀, Sum.inr u ∈ U → (u.1.1 : Site) ∈ W) →
            IsFermSupportedOn W (Z lam U)) ∧
          (∀ lam ∈ Set.Icc 0 lam₀, ∀ U (u : MajoranaIdx K k₀),
            Sum.inr u ∉ U → Z lam U * majorana u = majorana u * Z lam U) ∧
          (∀ lam ∈ Set.Icc 0 lam₀, ∀ U,
            (∀ u : MajoranaIdx K k₀, Sum.inr u ∉ U) → ∃ c : ℝ, Z lam U = (c : ℂ) • 1) ∧
          (∀ lam ∈ Set.Icc 0 lam₀, ∀ U w, w ∈ U →
            Z lam U = Z lam (U.erase w) +
              ∑ P ∈ U.powerset.filter (fun P => w ∈ P), Kact lam P * Z lam (U \ P)) ∧
          (∀ lam ∈ Set.Icc 0 lam₀, ∀ P V,
            Disjoint P V → Kact lam P * Z lam V = Z lam V * Kact lam P) ∧
          (∀ lam ∈ Set.Icc 0 lam₀, ∀ w : B2Label T K k₀, ∀ D : ℕ,
            ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter
                (fun P => w ∈ P ∧ D ≤ b2Diam P),
              opNorm (Kact lam P) * (4 : ℝ) ^ P.card ≤ C₂ * lam * Real.exp (-c₂ * (D : ℝ))) ∧
          (∀ lam ∈ Set.Icc 0 lam₀, ∀ w : B2Label T K k₀,
            ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P),
              opNorm (Kact lam P) * (P.card : ℝ) * ((20 : ℝ) / 9) ^ P.card *
                Real.exp (c₂ * (b2Diam P : ℝ) / 2) ≤ (1 : ℝ) / 2) ∧
          fermPartialTrace hKT (gibbsUnnorm β sys.H) =
            (gibbsUnnorm β sys.H0).trace •
              (CFC.sqrt ρK₀ * Z lam_max Finset.univ * CFC.sqrt ρK₀) := by
  obtain ⟨c₂, M_tree, hc₂_pos, hMtree_pos, hTreeBound⟩ :=
    b2KactTerm_order_m_bound hBKAR k₀ r β J hk₀ hβ hJ
  obtain ⟨κ₀, C₀', hκ₀_pos, hC₀'_pos, hSingleFull⟩ :=
    single_insertion_exp_decay k₀ r β J hk₀ hβ hJ
  let C₂ : ℝ := 2 * M_tree
  have hC₂_pos : 0 < C₂ := by positivity
  let lam₀ : ℝ := 1 / (8 * C₂)
  have hlam₀_pos : 0 < lam₀ := by positivity
  have hC₂_lam₀ : C₂ * lam₀ < (1 : ℝ) / 4 := by
    have : C₂ * lam₀ = (1 : ℝ) / 8 := by simp only [lam₀]; field_simp [ne_of_gt hC₂_pos]
    linarith
  have hMtree_lam₀ : M_tree * lam₀ ≤ (1 : ℝ) / 2 := by
    have : M_tree * lam₀ = (1 : ℝ) / 16 := by simp only [lam₀, C₂]; field_simp [ne_of_gt hMtree_pos]; ring
    linarith
  refine ⟨C₂, c₂, lam₀, hC₂_pos, hc₂_pos, hlam₀_pos, hC₂_lam₀, ?_⟩
  intro T K hKT lam_max sys hlam_max_le ρK₀
  -- Define Gaussian dilation matrices `B` and `C`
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
  let S_K : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ := CFC.sqrt (1 - G_KK * G_KK)
  let S_TK : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ := fun a u => S_TT a (liftMode hKT u)
  let B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ := S_TK * S_K⁻¹
  let C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ := W_TT - B * W_KK * Bᵀ
  have hDil := lemma_6_2_gaussian_stinespring_dilation hKT hβ sys
  have hB_real : ∀ a u, (B a u).im = 0 := hDil.2.2.1
  have hCh : C.IsHermitian := hDil.2.2.2.2.2.2.1.isHermitian
  have hPf_single_le1 : ∀ L : List (MajoranaIdx T k₀),
      ‖pfaffianList C (L.map fun a => Pi.single a (1 : ℂ))‖ ≤ 1 := by
    intro L
    let t1 : Matrix (Fin 1) (Fin 1) ℝ := 1
    have ht1_psd : (t1.map Complex.ofReal).PosSemidef := by
      have : t1.map Complex.ofReal = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        ext i j; simp [t1, Matrix.one_apply, apply_ite]
      rw [this]; exact Matrix.PosSemidef.one
    have h1 := hDil.2.2.2.2.2.2.2.2.2 1 t1 ht1_psd (fun b => by simp [t1]) (L.map fun a => ((0 : Fin 1), a))
    -- Show `pfaffianList (t1 ⊗ C) ((L.map (0, ·)).map single) = pfaffianList C (L.map single)`
    have hEq : pfaffianList C (L.map fun a => Pi.single a (1 : ℂ)) =
        pfaffianList (fun p₁ p₂ : Fin 1 × MajoranaIdx T k₀ => (t1 p₁.1 p₂.1 : ℂ) * C p₁.2 p₂.2)
          ((L.map fun a => ((0 : Fin 1), a)).map fun p => Pi.single p (1 : ℂ)) := by
      rw [List.map_map]
      have hgen : ∀ (n : ℕ) (xs : List (MajoranaIdx T k₀)), xs.length = n →
          pfaffianList C (xs.map fun a => Pi.single a (1 : ℂ)) =
          pfaffianList (fun p₁ p₂ : Fin 1 × MajoranaIdx T k₀ => (t1 p₁.1 p₂.1 : ℂ) * C p₁.2 p₂.2)
            (xs.map fun a => Pi.single ((0 : Fin 1), a) (1 : ℂ)) := by
        intro n; induction n using Nat.strongRecOn with
        | ind n ih =>
          intro xs hlen
          cases xs with
          | nil =>
            let W1 : Matrix (Fin 1 × MajoranaIdx T k₀) (Fin 1 × MajoranaIdx T k₀) ℂ :=
              fun p₁ p₂ => (t1 p₁.1 p₂.1 : ℂ) * C p₁.2 p₂.2
            change pfaffianList C [] = pfaffianList W1 []
            rw [pfaffianList, pfaffianList]
          | cons a as =>
            let W1 : Matrix (Fin 1 × MajoranaIdx T k₀) (Fin 1 × MajoranaIdx T k₀) ℂ :=
              fun p₁ p₂ => (t1 p₁.1 p₂.1 : ℂ) * C p₁.2 p₂.2
            change pfaffianList C (Pi.single a (1 : ℂ) :: as.map _) =
              pfaffianList W1 (Pi.single ((0 : Fin 1), a) (1 : ℂ) :: as.map _)
            rw [pfaffianList, pfaffianList]
            refine Finset.sum_bij (fun j _ => ⟨j.1, by simpa using j.2⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun k _ => ⟨⟨k.1, by simpa using k.2⟩, Finset.mem_univ _, rfl⟩) fun j _ => ?_
            have hj : j.1 < as.length := by simpa using j.2
            have hlt : (as.eraseIdx j.1).length < n := by rw [List.length_eraseIdx_of_lt hj]; simp at hlen; omega
            simp only [Fin.getElem_fin, List.getElem_map, List.eraseIdx_map]
            rw [ih _ hlt (as.eraseIdx j.1) rfl]
            congr 2
            simp [W1, t1, dotProduct, Matrix.mulVec, Pi.single_apply]
      exact hgen L.length L rfl
    rw [hEq]; exact h1
  -- Case split on `lam_max = 0` vs `0 < lam_max`!
  by_cases hlam0 : lam_max = 0
  · -- Trivial case `lam_max = 0`: `sys.V = 0`, so `Z := 1`, `Kact := 0`!
    refine ⟨fun _ _ => (1 : ClOp K k₀), fun _ _ => (0 : ClOp K k₀),
      fun _ => rfl, fun _ _ => rfl, fun _ => continuousOn_const,
      fun _ _ _ => Matrix.isHermitian_one,
      fun _ _ _ => by simp [IsParityEven],
      fun _ _ _ W _ => ?_,
      fun _ _ _ u _ => by simp,
      fun _ _ _ _ => ⟨1, by simp⟩,
      fun _ _ _ _ _ => by simp,
      fun _ _ _ _ _ => by simp,
      fun lam hlam _ _ => by
        simp only [opNorm, norm_zero, zero_mul, Finset.sum_const_zero]
        exact mul_nonneg (mul_nonneg (le_of_lt hC₂_pos) hlam.1) (le_of_lt (Real.exp_pos _)),
      fun _ _ _ => by simp only [opNorm, norm_zero, zero_mul, Finset.sum_const_zero]; norm_num,
      ?_⟩
    · -- `IsFermSupportedOn W 1`
      have h1_eq : (1 : ClOp K k₀) = majoranaMonomial (∅ : Finset (MajoranaIdx K k₀)) := by
        simp [majoranaMonomial, majoranaOrderedList]
      rw [h1_eq]
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), rfl⟩))
    · -- Full-volume identification when `lam_max = 0`: `sys.H = sys.H0`!
      have hV0 : sys.V = 0 := by
        unfold QuadraticMajoranaHam.V
        simp [hlam0]
      have hH_eq : sys.H = sys.H0 := by unfold QuadraticMajoranaHam.H; rw [hV0, add_zero]
      rw [hH_eq]
      have hd0 := dilationOp_dyson_term_eq_insRec hKT hβ sys 0 Fin.elim0
      have hΩ_sq : matExp (((-(β / 2) : ℝ) : ℂ) • sys.H0) * (1 : ClOp T k₀) *
          matExp (((-(β / 2) : ℝ) : ℂ) • sys.H0) = gibbsUnnorm β sys.H0 := by
        rw [Matrix.mul_one]
        unfold gibbsUnnorm matExp
        have hc : Commute (((-(β / 2) : ℝ) : ℂ) • sys.H0) (((-(β / 2) : ℝ) : ℂ) • sys.H0) := Commute.refl _
        rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul]
        congr 1; push_cast; ring
      have hsum0 : (∑ recs : Fin 0 → Σ x : T, InsRec T K k₀ r x,
          (interSign recs *
            (∏ j : Fin 0, (recs j).2.coeff sys B (recs j).1 (Fin.elim0 j)) *
            pfaffianList C (((List.finRange 0).flatMap fun j => (recs j).2.auxModes).map fun a => Pi.single a (1 : ℂ))) •
          ((List.finRange 0).foldr (fun j acc => (recs j).2.physOp * acc) 1)) = (1 : ClOp K k₀) := by
        simp [interSign, pfaffianList]
      dsimp only at hd0
      rw [hsum0] at hd0
      simp only [List.finRange_zero, List.foldr_nil] at hd0
      rw [hΩ_sq] at hd0
      exact hd0
  · -- Main case `0 < lam_max ≤ lam₀`!
    have hlam_pos : 0 < lam_max := lt_of_le_of_ne sys.hlam (Ne.symm hlam0)
    let θ : ℝ → ℝ := fun lam => lam / lam_max
    have hθ_mul : ∀ lam : ℝ, θ lam * lam_max = lam := fun lam => div_mul_cancel₀ lam (ne_of_gt hlam_pos)
    have hθ_nonneg : ∀ lam ∈ Set.Icc 0 lam₀, 0 ≤ θ lam := fun lam hlam =>
      div_nonneg hlam.1 (le_of_lt hlam_pos)
    let Z : ℝ → Finset (B2Label T K k₀) → ClOp K k₀ := fun lam U =>
      ∑' m : ℕ, ((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m
    let Kact : ℝ → Finset (B2Label T K k₀) → ClOp K k₀ := fun lam P =>
      ∑' m : ℕ, ((θ lam : ℂ) ^ m) • b2KactTerm (β := β) sys B C P m
    -- Single-insertion norm sum bound (without exp factor)
    have hSingle_plain : ∀ (x : T) (s : ℝ), s ∈ Set.Icc (-(β / 2)) (β / 2) →
        ∑ α : InsRec T K k₀ r x, ‖α.coeff sys B x s‖ ≤ C₀' * lam_max := by
      intro x s hs
      have h1 := hSingleFull T K hKT lam_max sys x s hs
      dsimp only at h1
      have hBeq : (Matrix.of fun a u => S_TT a (liftMode hKT u)) * S_K⁻¹ = B := rfl
      rw [hBeq] at h1
      refine le_trans ?_ h1
      apply Finset.sum_le_sum; intro α _
      have hexp : 1 ≤ Real.exp (κ₀ * ((∑ u ∈ α.2.1.1, (l1Dist x.1 u.1.1.1 : ℝ)) +
          (∑ j : Fin α.q, (l1Dist x.1 (α.2.2 j).1.1.1 : ℝ)))) :=
        Real.one_le_exp (mul_nonneg (le_of_lt hκ₀_pos)
          (add_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
            (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)))
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
    -- Uniform majorant for `Z lam U` on `[0, lam₀]`
    have hZ_term_bound : ∀ (lam : ℝ) (_ : lam ∈ Set.Icc 0 lam₀) (U : Finset (B2Label T K k₀)) (m : ℕ),
        ‖((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m‖ ≤
          (β * (T.card : ℝ) * C₀' * lam₀) ^ m / (m.factorial : ℝ) := by
      intro lam hlam U m
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hθ_nonneg lam hlam)]
      have hZm := b2ZTerm_norm_bound hβ sys B C hPf_single_le1 (le_of_lt hC₀'_pos) hSingle_plain U m
      calc (θ lam) ^ m * opNorm (b2ZTerm (β := β) sys B C U m)
          ≤ (θ lam) ^ m * ((β * (T.card : ℝ) * C₀' * lam_max) ^ m / (m.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hZm (pow_nonneg (hθ_nonneg lam hlam) m)
        _ = (β * (T.card : ℝ) * C₀' * (θ lam * lam_max)) ^ m / (m.factorial : ℝ) := by
            rw [mul_div_assoc', ← mul_pow]; congr 2; ring
        _ = (β * (T.card : ℝ) * C₀' * lam) ^ m / (m.factorial : ℝ) := by rw [hθ_mul]
        _ ≤ (β * (T.card : ℝ) * C₀' * lam₀) ^ m / (m.factorial : ℝ) := by
            have hlam0' : 0 ≤ lam := hlam.1
            have hbase : β * (T.card : ℝ) * C₀' * lam ≤ β * (T.card : ℝ) * C₀' * lam₀ :=
              mul_le_mul_of_nonneg_left hlam.2 (by positivity)
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase m) (Nat.cast_nonneg _)
    have hZ_summable_norm : ∀ (lam : ℝ) (_ : lam ∈ Set.Icc 0 lam₀) (U : Finset (B2Label T K k₀)),
        Summable (fun m : ℕ => ‖((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m‖) := fun lam hlam U =>
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hZ_term_bound lam hlam U)
        (Real.summable_pow_div_factorial _)
    have hZ_summable : ∀ (lam : ℝ) (_ : lam ∈ Set.Icc 0 lam₀) (U : Finset (B2Label T K k₀)),
        Summable (fun m : ℕ => ((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m) := fun lam hlam U =>
      (hZ_summable_norm lam hlam U).of_norm
    -- Order-`m` bound and summability for `Kact lam P` on `[0, lam₀]`
    have hK_term_bound_geo : ∀ (lam : ℝ) (_ : lam ∈ Set.Icc 0 lam₀) (P : Finset (B2Label T K k₀)) (m : ℕ),
        ‖((θ lam : ℂ) ^ m) • b2KactTerm (β := β) sys B C P m‖ ≤
          if m = 0 then 0 else (M_tree * lam) ^ m := by
      intro lam hlam P m
      by_cases hm0 : m = 0
      · subst hm0; simp [b2KactTerm]
      · simp only [hm0, ↓reduceIte]
        by_cases hPemp : P = ∅
        · subst hPemp
          have h0 : b2KactTerm (β := β) sys B C ∅ m = 0 := by
            unfold b2KactTerm
            rw [if_neg hm0]
            have hemp : (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
                recsLabelUnion recs = ∅) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro recs hrecs
              have heq := (Finset.mem_filter.mp hrecs).2
              have hmem : Sum.inl (recs ⟨0, Nat.pos_of_ne_zero hm0⟩).1 ∈ recsLabelUnion recs :=
                Finset.mem_biUnion.mpr ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
              rw [heq] at hmem; exact Finset.notMem_empty _ hmem
            rw [hemp]; simp
          rw [h0, smul_zero, norm_zero]
          exact pow_nonneg (mul_nonneg (le_of_lt hMtree_pos) hlam.1) m
        · obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hPemp
          have htree := hTreeBound T K hKT lam_max sys m (Nat.pos_of_ne_zero hm0) w₀
          have hsingle : opNorm (b2KactTerm (β := β) sys B C P m) ≤ (M_tree * lam_max) ^ m := by
            have h1 : opNorm (b2KactTerm (β := β) sys B C P m) ≤
                opNorm (b2KactTerm (β := β) sys B C P m) * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ)) := by
              have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ P.card := one_le_pow₀ (by norm_num)
              have hexp : 1 ≤ Real.exp (c₂ * (b2Diam P : ℝ)) := Real.one_le_exp (by positivity)
              calc opNorm (b2KactTerm (β := β) sys B C P m)
                  = opNorm (b2KactTerm (β := β) sys B C P m) * 1 * 1 := by ring
                _ ≤ opNorm (b2KactTerm (β := β) sys B C P m) * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)) hexp zero_le_one
                      (mul_nonneg (norm_nonneg _) (by positivity))
            exact le_trans h1 (le_trans (Finset.single_le_sum
              (f := fun Q => opNorm (b2KactTerm (β := β) sys B C Q m) * (4 : ℝ) ^ Q.card * Real.exp (c₂ * (b2Diam Q : ℝ)))
              (fun Q _ => mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity)) (le_of_lt (Real.exp_pos _)))
              (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hw₀⟩)) htree)
          rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hθ_nonneg lam hlam)]
          calc (θ lam) ^ m * opNorm (b2KactTerm (β := β) sys B C P m)
              ≤ (θ lam) ^ m * (M_tree * lam_max) ^ m :=
                mul_le_mul_of_nonneg_left hsingle (pow_nonneg (hθ_nonneg lam hlam) m)
            _ = (M_tree * (θ lam * lam_max)) ^ m := by rw [← mul_pow]; congr 1; ring
            _ = (M_tree * lam) ^ m := by rw [hθ_mul]
    have hK_summable_norm : ∀ (lam : ℝ) (_ : lam ∈ Set.Icc 0 lam₀) (P : Finset (B2Label T K k₀)),
        Summable (fun m : ℕ => ‖((θ lam : ℂ) ^ m) • b2KactTerm (β := β) sys B C P m‖) := fun lam hlam P => by
      have hlam0' : 0 ≤ lam := hlam.1
      have hlt1 : M_tree * lam < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlam.2 (le_of_lt hMtree_pos))
        (lt_of_le_of_lt hMtree_lam₀ (by norm_num))
      exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun m => le_trans (hK_term_bound_geo lam hlam P m) (by split_ifs; positivity; exact le_refl _))
        (summable_geometric_of_lt_one (mul_nonneg (le_of_lt hMtree_pos) hlam.1) hlt1)
    have hK_summable : ∀ (lam : ℝ) (_ : lam ∈ Set.Icc 0 lam₀) (P : Finset (B2Label T K k₀)),
        Summable (fun m : ℕ => ((θ lam : ℂ) ^ m) • b2KactTerm (β := β) sys B C P m) := fun lam hlam P =>
      (hK_summable_norm lam hlam P).of_norm
    -- Master weighted activity sum bound: `∑_{P ∋ w} opNorm (Kact lam P) * 4^|P| * exp (c₂ * diam P) ≤ C₂ * lam`!
    have hK_master : ∀ (lam : ℝ) (_ : lam ∈ Set.Icc 0 lam₀) (w : B2Label T K k₀),
        ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P),
          opNorm (Kact lam P) * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ)) ≤ C₂ * lam := by
      intro lam hlam w
      have hlam0' : 0 ≤ lam := hlam.1
      let Sw := (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P)
      let wt : Finset (B2Label T K k₀) → ℝ := fun P => (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ))
      have hwt_nn : ∀ P, 0 ≤ wt P := fun P => by unfold wt; positivity
      have hle_tsum : ∀ P ∈ Sw,
          opNorm (Kact lam P) * wt P ≤
          ∑' m : ℕ, ‖((θ lam : ℂ) ^ m) • b2KactTerm (β := β) sys B C P m‖ * wt P := by
        intro P _
        rw [tsum_mul_right]
        exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hK_summable_norm lam hlam P)) (hwt_nn P)
      have hsum_P_tsum :
          (∑ P ∈ Sw, ∑' m : ℕ, ‖((θ lam : ℂ) ^ m) • b2KactTerm (β := β) sys B C P m‖ * wt P) =
          ∑' m : ℕ, ∑ P ∈ Sw, ‖((θ lam : ℂ) ^ m) • b2KactTerm (β := β) sys B C P m‖ * wt P :=
        (Summable.tsum_finsetSum fun P _ => (hK_summable_norm lam hlam P).mul_right (wt P)).symm
      have hlt1 : M_tree * lam < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlam.2 (le_of_lt hMtree_pos))
        (lt_of_le_of_lt hMtree_lam₀ (by norm_num))
      have hgeo_sum : Summable (fun m : ℕ => if m = 0 then (0 : ℝ) else (M_tree * lam) ^ m) :=
        Summable.of_nonneg_of_le (fun m => by split_ifs; exact le_refl _; positivity)
          (fun m => by split_ifs; positivity; exact le_refl _)
          (summable_geometric_of_lt_one (mul_nonneg (le_of_lt hMtree_pos) hlam.1) hlt1)
      have hstep_m : ∀ m : ℕ,
          (∑ P ∈ Sw, ‖((θ lam : ℂ) ^ m) • b2KactTerm (β := β) sys B C P m‖ * wt P) ≤
          if m = 0 then 0 else (M_tree * lam) ^ m := by
        intro m
        by_cases hm0 : m = 0
        · subst hm0; simp [b2KactTerm]
        · simp only [hm0, ↓reduceIte]
          have htree := hTreeBound T K hKT lam_max sys m (Nat.pos_of_ne_zero hm0) w
          have hfactor :
              (∑ P ∈ Sw, ‖((θ lam : ℂ) ^ m) • b2KactTerm (β := β) sys B C P m‖ * wt P) =
              (θ lam) ^ m * ∑ P ∈ Sw, opNorm (b2KactTerm (β := β) sys B C P m) * wt P := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro P _
            rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hθ_nonneg lam hlam), mul_assoc]; rfl
          rw [hfactor]
          calc (θ lam) ^ m * ∑ P ∈ Sw, opNorm (b2KactTerm (β := β) sys B C P m) * wt P
              ≤ (θ lam) ^ m * (M_tree * lam_max) ^ m :=
                mul_le_mul_of_nonneg_left (by simpa only [Sw, wt, mul_assoc] using htree)
                  (pow_nonneg (hθ_nonneg lam hlam) m)
            _ = (M_tree * (θ lam * lam_max)) ^ m := by rw [← mul_pow]; congr 1; ring
            _ = (M_tree * lam) ^ m := by rw [hθ_mul]
      have htsum_geo_eq : (∑' m : ℕ, if m = 0 then (0 : ℝ) else (M_tree * lam) ^ m) =
          (M_tree * lam) * (1 - M_tree * lam)⁻¹ := by
        have hhs1 : HasSum (fun n : ℕ => (M_tree * lam) * (M_tree * lam) ^ n)
            ((M_tree * lam) * (1 - M_tree * lam)⁻¹) :=
          (hasSum_geometric_of_lt_one (mul_nonneg (le_of_lt hMtree_pos) hlam.1) hlt1).mul_left (M_tree * lam)
        have hhs0 : HasSum (fun m : ℕ => if m = 0 then (0 : ℝ) else (M_tree * lam) ^ m)
            ((M_tree * lam) * (1 - M_tree * lam)⁻¹) := by
          rw [← hasSum_nat_add_iff' 1]
          simpa [pow_succ'] using hhs1
        exact hhs0.tsum_eq
      have hgeo_le : (M_tree * lam) * (1 - M_tree * lam)⁻¹ ≤ C₂ * lam := by
        have hhalf : (1 : ℝ) / 2 ≤ 1 - M_tree * lam := by
          have := mul_le_mul_of_nonneg_left hlam.2 (le_of_lt hMtree_pos); linarith
        have hinv_le : (1 - M_tree * lam)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        calc (M_tree * lam) * (1 - M_tree * lam)⁻¹
            ≤ (M_tree * lam) * 2 := mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (le_of_lt hMtree_pos) hlam.1)
          _ = C₂ * lam := by simp only [C₂]; ring
      calc ∑ P ∈ Sw, opNorm (Kact lam P) * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ))
          = ∑ P ∈ Sw, opNorm (Kact lam P) * wt P := by apply Finset.sum_congr rfl; intro P _; simp only [wt]; ring
        _ ≤ ∑ P ∈ Sw, ∑' m : ℕ, ‖((θ lam : ℂ) ^ m) • b2KactTerm (β := β) sys B C P m‖ * wt P :=
            Finset.sum_le_sum hle_tsum
        _ = ∑' m : ℕ, ∑ P ∈ Sw, ‖((θ lam : ℂ) ^ m) • b2KactTerm (β := β) sys B C P m‖ * wt P := hsum_P_tsum
        _ ≤ ∑' m : ℕ, (if m = 0 then (0 : ℝ) else (M_tree * lam) ^ m) :=
            Summable.tsum_le_tsum hstep_m
              (Summable.of_nonneg_of_le (fun m => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (hwt_nn _))
                hstep_m hgeo_sum) hgeo_sum
        _ = (M_tree * lam) * (1 - M_tree * lam)⁻¹ := htsum_geo_eq
        _ ≤ C₂ * lam := hgeo_le
    -- Prove Hermiticity once so we can reuse it for both conjunct (4) and scalar-reality conjunct (8)!
    have hZ_herm : ∀ lam ∈ Set.Icc 0 lam₀, ∀ U, (Z lam U).IsHermitian := by
      intro lam hlam U
      let adjCLM : ClOp K k₀ →L[ℝ] ClOp K k₀ := LinearMap.toContinuousLinearMap
        { toFun := fun M => Mᴴ
          map_add' := fun X Y => Matrix.conjTranspose_add X Y
          map_smul' := fun r X => by ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul] }
      have hhs := (hZ_summable lam hlam U).hasSum
      have hadj := hhs.map adjCLM adjCLM.continuous
      have hterm : ∀ m : ℕ, adjCLM (((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m) =
          ((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m := fun m => by
        change (((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m)ᴴ = _
        rw [Matrix.conjTranspose_smul, star_pow, show star (θ lam : ℂ) = (θ lam : ℂ) by simp,
          (b2ZTerm_hermitian sys hB_real hCh U m).eq]
      have hadj' : HasSum (fun m : ℕ => ((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m) (adjCLM (Z lam U)) := by
        simpa only [Function.comp_def, hterm] using hadj
      exact hadj'.unique hhs
    -- Now assemble all 13 conjuncts!
    refine ⟨Z, Kact, ?_, ?_, ?_, hZ_herm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (1) `Z 0 U = 1`
      intro U
      unfold Z
      rw [tsum_eq_single 0]
      · simp [b2ZTerm_zero]
      · intro m hm; simp [θ, zero_div, zero_pow hm]
    · -- (2) `Z lam ∅ = 1`
      intro lam _
      unfold Z
      rw [tsum_eq_single 0]
      · simp [b2ZTerm_zero]
      · intro m hm; rw [b2ZTerm_empty sys B C (Nat.pos_of_ne_zero hm), smul_zero]
    · -- (3) `ContinuousOn (fun lam => Z lam U) (Set.Icc 0 lam₀)`
      intro U
      refine continuousOn_tsum (u := fun m : ℕ => (β * (T.card : ℝ) * C₀' * lam₀) ^ m / (m.factorial : ℝ))
        (fun m => ?_) (Real.summable_pow_div_factorial _) (fun m lam hlam => hZ_term_bound lam hlam U m)
      have hθ_cont : Continuous fun lam : ℝ => ((θ lam : ℂ) ^ m) :=
        ((Complex.continuous_ofReal.comp (continuous_id.div_const lam_max)).pow m)
      exact (hθ_cont.smul continuous_const).continuousOn
    · -- (5) `IsParityEven (Z lam U)`
      intro lam hlam U
      let lMul : ClOp K k₀ →L[ℂ] ClOp K k₀ := LinearMap.toContinuousLinearMap
        { toFun := fun M => parityOp * M, map_add' := fun X Y => Matrix.mul_add _ X Y,
          map_smul' := fun c X => Matrix.mul_smul _ c X }
      let rMul : ClOp K k₀ →L[ℂ] ClOp K k₀ := LinearMap.toContinuousLinearMap
        { toFun := fun M => M * parityOp, map_add' := fun X Y => Matrix.add_mul X Y _,
          map_smul' := fun c X => Matrix.smul_mul c X _ }
      have hhs := (hZ_summable lam hlam U).hasSum
      have hl := hhs.map lMul lMul.continuous
      have hr := hhs.map rMul rMul.continuous
      have hterm : ∀ m : ℕ, lMul (((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m) =
          rMul (((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m) := fun m => by
        change parityOp * (((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m) =
          (((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m) * parityOp
        rw [Matrix.mul_smul, Matrix.smul_mul, (b2ZTerm_parity_and_locality (β := β) sys B C U m).1]
      have hl' : HasSum (fun m : ℕ => rMul (((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m)) (lMul (Z lam U)) := by
        simpa only [Function.comp_def, hterm] using hl
      exact hl'.unique hr
    · -- (6) `IsFermSupportedOn W (Z lam U)` via trace-orthogonality + `clOp_monomial_expansion`
      intro lam hlam U W hUW
      rw [clOp_monomial_expansion (Z lam U)]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun I _ => ?_)
      by_cases hI : I ⊆ modesOf K k₀ W
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨I, Finset.mem_powerset.mpr hI, rfl⟩)))
      · -- Show `((majoranaMonomial I)ᴴ * Z lam U).trace = 0` by continuity of trace!
        let trCLM : ClOp K k₀ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
          { toFun := fun M => ((majoranaMonomial I)ᴴ * M).trace
            map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.trace_add]
            map_smul' := fun c X => by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] }
        have hhs := (hZ_summable lam hlam U).hasSum.map trCLM trCLM.continuous
        have hzero : ∀ m : ℕ, trCLM (((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m) = 0 := fun m => by
          change ((majoranaMonomial I)ᴴ * (((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m)).trace = 0
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
          have hsupp_m := (b2ZTerm_parity_and_locality (β := β) sys B C U m).2.1 W hUW
          have htr0 : ((majoranaMonomial I)ᴴ * b2ZTerm (β := β) sys B C U m).trace = 0 := by
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hsupp_m
            · intro M hM
              rcases Finset.mem_image.mp (Finset.mem_coe.mp hM) with ⟨J, hJ, rfl⟩
              have hne : I ≠ J := fun h => hI (h ▸ Finset.mem_powerset.mp hJ)
              rw [majoranaMonomial_trace_ortho, if_neg hne]
            · simp
            · intro X Y _ _ hX hY; rw [Matrix.mul_add, Matrix.trace_add, hX, hY, add_zero]
            · intro c X _ hX; rw [Matrix.mul_smul, Matrix.trace_smul, hX, smul_zero]
          rw [htr0, mul_zero]
        have hhs' : HasSum (fun _ : ℕ => (0 : ℂ)) (trCLM (Z lam U)) := by
          simpa only [Function.comp_def, hzero] using hhs
        have htrZ : ((majoranaMonomial I)ᴴ * Z lam U).trace = 0 := hhs'.unique hasSum_zero
        rw [htrZ, zero_smul]
        exact Submodule.zero_mem _
    · -- (7) Commutation with `majorana u` when `Sum.inr u ∉ U`
      intro lam hlam U u hu
      let lMul : ClOp K k₀ →L[ℂ] ClOp K k₀ := LinearMap.toContinuousLinearMap
        { toFun := fun M => M * majorana u, map_add' := fun X Y => Matrix.add_mul X Y _,
          map_smul' := fun c X => Matrix.smul_mul c X _ }
      let rMul : ClOp K k₀ →L[ℂ] ClOp K k₀ := LinearMap.toContinuousLinearMap
        { toFun := fun M => majorana u * M, map_add' := fun X Y => Matrix.mul_add _ X Y,
          map_smul' := fun c X => Matrix.mul_smul _ c X }
      have hhs := (hZ_summable lam hlam U).hasSum
      have hl := hhs.map lMul lMul.continuous
      have hr := hhs.map rMul rMul.continuous
      have hterm : ∀ m : ℕ, lMul (((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m) =
          rMul (((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m) := fun m => by
        change (((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m) * majorana u =
          majorana u * (((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m)
        rw [Matrix.smul_mul, Matrix.mul_smul, (b2ZTerm_parity_and_locality (β := β) sys B C U m).2.2.1 u hu]
      have hl' : HasSum (fun m : ℕ => rMul (((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m)) (lMul (Z lam U)) := by
        simpa only [Function.comp_def, hterm] using hl
      exact hl'.unique hr
    · -- (8) Real scalar reduction when `U` has no `K`-modes
      intro lam hlam U hnoK
      have hZ_scC : ∃ c : ℂ, Z lam U = c • (1 : ClOp K k₀) := by
        refine ⟨((2 : ℂ) ^ (k₀ * K.card))⁻¹ * ((majoranaMonomial (∅ : Finset (MajoranaIdx K k₀)))ᴴ * Z lam U).trace, ?_⟩
        conv_lhs => rw [clOp_monomial_expansion (Z lam U)]
        rw [Finset.sum_eq_single (∅ : Finset (MajoranaIdx K k₀))]
        · simp [majoranaMonomial, majoranaOrderedList, smul_smul]
        · intro I _ hIne
          let trCLM : ClOp K k₀ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
            { toFun := fun M => ((majoranaMonomial I)ᴴ * M).trace
              map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.trace_add]
              map_smul' := fun c X => by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] }
          have hhs := (hZ_summable lam hlam U).hasSum.map trCLM trCLM.continuous
          have hzero : ∀ m : ℕ, trCLM (((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m) = 0 := fun m => by
            obtain ⟨cm, hcm⟩ := (b2ZTerm_parity_and_locality (β := β) sys B C U m).2.2.2 hnoK
            change ((majoranaMonomial I)ᴴ * (((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m)).trace = 0
            rw [hcm, smul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
            have h1_eq : (1 : ClOp K k₀) = majoranaMonomial (∅ : Finset (MajoranaIdx K k₀)) := by
              simp [majoranaMonomial, majoranaOrderedList]
            rw [h1_eq, majoranaMonomial_trace_ortho, if_neg hIne, mul_zero]
          have hhs' : HasSum (fun _ : ℕ => (0 : ℂ)) (trCLM (Z lam U)) := by
            simpa only [Function.comp_def, hzero] using hhs
          rw [show ((majoranaMonomial I)ᴴ * Z lam U).trace = 0 from hhs'.unique hasSum_zero, zero_smul]
        · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset _)) h
      obtain ⟨c, hc⟩ := hZ_scC
      have hH := (hZ_herm lam hlam U).eq
      rw [hc, Matrix.conjTranspose_smul, Matrix.conjTranspose_one] at hH
      have hσ₀ : FockBasis K k₀ := fun _ => false
      have hdiag := congrFun (congrFun hH hσ₀) hσ₀
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdiag
      have him : c.im = 0 := Complex.conj_eq_iff_im.mp hdiag
      refine ⟨c.re, ?_⟩
      rw [hc]; congr 1
      exact Complex.ext rfl (by simp [him])
    · -- (9) Polymer recursion `hZ_rec`: Cauchy product + `b2ZTerm_bkar_recursion`
      intro lam hlam U w hw
      let Pw := U.powerset.filter (fun P => w ∈ P)
      have hprod_hasSum : ∀ P ∈ Pw,
          HasSum
            (fun m : ℕ =>
              ((θ lam : ℂ) ^ m) •
                ∑ k ∈ Finset.range (m + 1),
                  b2KactTerm (β := β) sys B C P k * b2ZTerm (β := β) sys B C (U \ P) (m - k))
            (Kact lam P * Z lam (U \ P)) := by
        intro P _
        have hcp := hasSum_sum_range_mul_of_summable_norm (hK_summable_norm lam hlam P)
          (hZ_summable_norm lam hlam (U \ P))
        have hterm : ∀ m : ℕ,
            (∑ k ∈ Finset.range (m + 1),
              (((θ lam : ℂ) ^ k) • b2KactTerm (β := β) sys B C P k) *
              (((θ lam : ℂ) ^ (m - k)) • b2ZTerm (β := β) sys B C (U \ P) (m - k))) =
            ((θ lam : ℂ) ^ m) •
              ∑ k ∈ Finset.range (m + 1),
                b2KactTerm (β := β) sys B C P k * b2ZTerm (β := β) sys B C (U \ P) (m - k) := fun m => by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl; intro k hk
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, Nat.add_sub_of_le hkm]
        simp_rw [hterm] at hcp
        exact hcp
      have hsum_P := hasSum_sum hprod_hasSum
      have hrhs_hasSum := (hZ_summable lam hlam (U.erase w)).hasSum.add hsum_P
      have hrec_term : ∀ m : ℕ,
          ((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C U m =
          ((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C (U.erase w) m +
            ∑ P ∈ Pw, ((θ lam : ℂ) ^ m) •
              ∑ k ∈ Finset.range (m + 1),
                b2KactTerm (β := β) sys B C P k * b2ZTerm (β := β) sys B C (U \ P) (m - k) := fun m => by
        rw [b2ZTerm_bkar_recursion hBKAR sys B C U w hw m, smul_add, Finset.smul_sum]
      have hlhs_hasSum : HasSum
          (fun m : ℕ => ((θ lam : ℂ) ^ m) • b2ZTerm (β := β) sys B C (U.erase w) m +
            ∑ P ∈ Pw, ((θ lam : ℂ) ^ m) •
              ∑ k ∈ Finset.range (m + 1),
                b2KactTerm (β := β) sys B C P k * b2ZTerm (β := β) sys B C (U \ P) (m - k))
          (Z lam U) := by
        simpa only [← hrec_term] using (hZ_summable lam hlam U).hasSum
      exact hlhs_hasSum.unique hrhs_hasSum
    · -- (10) Disjoint commutation `hK_comm`
      intro lam hlam P V hdisj
      have hterm_comm : ∀ m₁ : ℕ,
          (((θ lam : ℂ) ^ m₁) • b2KactTerm (β := β) sys B C P m₁) * Z lam V =
          Z lam V * (((θ lam : ℂ) ^ m₁) • b2KactTerm (β := β) sys B C P m₁) := by
        intro m₁
        let A := ((θ lam : ℂ) ^ m₁) • b2KactTerm (β := β) sys B C P m₁
        let lA : ClOp K k₀ →L[ℂ] ClOp K k₀ := LinearMap.toContinuousLinearMap
          { toFun := fun M => A * M, map_add' := fun X Y => Matrix.mul_add _ X Y,
            map_smul' := fun c X => Matrix.mul_smul _ c X }
        let rA : ClOp K k₀ →L[ℂ] ClOp K k₀ := LinearMap.toContinuousLinearMap
          { toFun := fun M => M * A, map_add' := fun X Y => Matrix.add_mul X Y _,
            map_smul' := fun c X => Matrix.smul_mul c X _ }
        have hhs := (hZ_summable lam hlam V).hasSum
        have hl := hhs.map lA lA.continuous
        have hr := hhs.map rA rA.continuous
        have hstep : ∀ m₂ : ℕ, lA (((θ lam : ℂ) ^ m₂) • b2ZTerm (β := β) sys B C V m₂) =
            rA (((θ lam : ℂ) ^ m₂) • b2ZTerm (β := β) sys B C V m₂) := fun m₂ => by
          change A * (((θ lam : ℂ) ^ m₂) • b2ZTerm (β := β) sys B C V m₂) =
            (((θ lam : ℂ) ^ m₂) • b2ZTerm (β := β) sys B C V m₂) * A
          simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm ((θ lam : ℂ) ^ m₁)]
          rw [b2KactTerm_comm_b2ZTerm sys B C hdisj m₁ m₂]
        have hl' : HasSum (fun m₂ : ℕ => rA (((θ lam : ℂ) ^ m₂) • b2ZTerm (β := β) sys B C V m₂)) (lA (Z lam V)) := by
          simpa only [Function.comp_def, hstep] using hl
        exact hl'.unique hr
      let lZ : ClOp K k₀ →L[ℂ] ClOp K k₀ := LinearMap.toContinuousLinearMap
        { toFun := fun M => M * Z lam V, map_add' := fun X Y => Matrix.add_mul X Y _,
          map_smul' := fun c X => Matrix.smul_mul c X _ }
      let rZ : ClOp K k₀ →L[ℂ] ClOp K k₀ := LinearMap.toContinuousLinearMap
        { toFun := fun M => Z lam V * M, map_add' := fun X Y => Matrix.mul_add _ X Y,
          map_smul' := fun c X => Matrix.mul_smul _ c X }
      have hhs := (hK_summable lam hlam P).hasSum
      have hl := hhs.map lZ lZ.continuous
      have hr := hhs.map rZ rZ.continuous
      have hl' : HasSum (fun m₁ : ℕ => rZ (((θ lam : ℂ) ^ m₁) • b2KactTerm (β := β) sys B C P m₁)) (lZ (Kact lam P)) := by
        simpa only [Function.comp_def, show ∀ m₁, lZ (((θ lam : ℂ) ^ m₁) • b2KactTerm (β := β) sys B C P m₁) =
          rZ (((θ lam : ℂ) ^ m₁) • b2KactTerm (β := β) sys B C P m₁) from hterm_comm] using hl
      exact hl'.unique hr
    · -- (11) Exponential activity bound `hK_bound`
      intro lam hlam w D
      have hmaster := hK_master lam hlam w
      have hmul : Real.exp (c₂ * (D : ℝ)) *
          (∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P ∧ D ≤ b2Diam P),
            opNorm (Kact lam P) * (4 : ℝ) ^ P.card) ≤ C₂ * lam := by
        rw [Finset.mul_sum]
        calc ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P ∧ D ≤ b2Diam P),
              Real.exp (c₂ * (D : ℝ)) * (opNorm (Kact lam P) * (4 : ℝ) ^ P.card)
            ≤ ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P ∧ D ≤ b2Diam P),
                opNorm (Kact lam P) * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ)) := by
              refine Finset.sum_le_sum fun P hP => ?_
              have hD : (D : ℝ) ≤ (b2Diam P : ℝ) := Nat.cast_le.mpr (Finset.mem_filter.mp hP).2.2
              rw [mul_comm (Real.exp (c₂ * (D : ℝ)))]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hD (le_of_lt hc₂_pos)))
                (mul_nonneg (norm_nonneg _) (by positivity))
          _ ≤ ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P),
                opNorm (Kact lam P) * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun P hP => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hP).1, (Finset.mem_filter.mp hP).2.1⟩)
                (fun P _ _ => mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity)) (le_of_lt (Real.exp_pos _)))
          _ ≤ C₂ * lam := hmaster
      have hexp_pos : 0 < Real.exp (c₂ * (D : ℝ)) := Real.exp_pos _
      calc ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P ∧ D ≤ b2Diam P),
            opNorm (Kact lam P) * (4 : ℝ) ^ P.card
          = Real.exp (-c₂ * (D : ℝ)) * (Real.exp (c₂ * (D : ℝ)) *
              ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P ∧ D ≤ b2Diam P),
                opNorm (Kact lam P) * (4 : ℝ) ^ P.card) := by
            rw [← mul_assoc, ← Real.exp_add, show -c₂ * (D : ℝ) + c₂ * (D : ℝ) = 0 by ring, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-c₂ * (D : ℝ)) * (C₂ * lam) :=
            mul_le_mul_of_nonneg_left hmul (le_of_lt (Real.exp_pos _))
        _ = C₂ * lam * Real.exp (-c₂ * (D : ℝ)) := by ring
    · -- (12) Majorant bound `hK_majorant ≤ 1 / 2`
      intro lam hlam w
      have hmaster := hK_master lam hlam w
      calc ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P),
            opNorm (Kact lam P) * (P.card : ℝ) * ((20 : ℝ) / 9) ^ P.card *
              Real.exp (c₂ * (b2Diam P : ℝ) / 2)
          ≤ ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P),
              opNorm (Kact lam P) * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ)) := by
            refine Finset.sum_le_sum fun P _ => ?_
            have hpow_le := nat_mul_twenty_ninths_pow_le_four_pow P.card
            have hexp_le : Real.exp (c₂ * (b2Diam P : ℝ) / 2) ≤ Real.exp (c₂ * (b2Diam P : ℝ)) :=
              Real.exp_le_exp.mpr (by
                have hnonneg : 0 ≤ c₂ * (b2Diam P : ℝ) := mul_nonneg (le_of_lt hc₂_pos) (Nat.cast_nonneg _)
                linarith)
            calc opNorm (Kact lam P) * (P.card : ℝ) * ((20 : ℝ) / 9) ^ P.card *
                  Real.exp (c₂ * (b2Diam P : ℝ) / 2)
                = opNorm (Kact lam P) * ((P.card : ℝ) * ((20 : ℝ) / 9) ^ P.card) *
                    Real.exp (c₂ * (b2Diam P : ℝ) / 2) := by ring
              _ ≤ opNorm (Kact lam P) * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)) hexp_le
                    (le_of_lt (Real.exp_pos _)) (mul_nonneg (norm_nonneg _) (by positivity))
        _ ≤ C₂ * lam := hmaster
        _ ≤ C₂ * lam₀ := mul_le_mul_of_nonneg_left hlam.2 (le_of_lt hC₂_pos)
        _ ≤ (1 : ℝ) / 2 := by linarith
    · -- (13) Exact full-volume identification at `lam = lam_max`, `U = Finset.univ`
      have hlam_mem : lam_max ∈ Set.Icc 0 lam₀ := ⟨sys.hlam, hlam_max_le⟩
      have hθ1 : θ lam_max = 1 := div_self (ne_of_gt hlam_pos)
      -- Continuous `ℂ`-linear maps `fermPartialTrace hKT` and `X ↦ Z₀ • (√ρK₀ * X * √ρK₀)`
      let fptCLM : ClOp T k₀ →L[ℂ] ClOp K k₀ := LinearMap.toContinuousLinearMap
        { toFun := fermPartialTrace hKT
          map_add' := fun X Y => by
            unfold fermPartialTrace
            rw [← smul_add]; congr 1
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro I _
            rw [Matrix.mul_add, Matrix.trace_add, add_smul]
          map_smul' := fun c X => by
            unfold fermPartialTrace
            simp only [RingHom.id_apply]
            rw [smul_comm]; congr 1
            rw [Finset.smul_sum]
            apply Finset.sum_congr rfl; intro I _
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_smul] }
      let sandCLM : ClOp K k₀ →L[ℂ] ClOp K k₀ := LinearMap.toContinuousLinearMap
        { toFun := fun X => (gibbsUnnorm β sys.H0).trace • (CFC.sqrt ρK₀ * X * CFC.sqrt ρK₀)
          map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul, smul_add]
          map_smul' := fun c X => by simp only [RingHom.id_apply]; rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm] }
      have hDyson := symmetric_dyson_expansion sys.H0 sys.V hβ
      have hLHS_hasSum := hDyson.map fptCLM fptCLM.continuous
      have hRHS_hasSum := (hZ_summable lam_max hlam_mem Finset.univ).hasSum.map sandCLM sandCLM.continuous
      -- Compare the `m`-th summand of `hLHS_hasSum` and `hRHS_hasSum`!
      have hterm_eq : ∀ m : ℕ,
          fptCLM ((((-1 : ℂ) ^ m) / (m.factorial : ℂ)) •
            ∫ s in symDysonCube β m,
              matExp (((-(β / 2) : ℝ) : ℂ) • sys.H0) *
              ((List.finRange m).foldr (fun j acc =>
                (matExp ((s (timeSortPerm s j) : ℂ) • sys.H0) * sys.V *
                  matExp ((-(s (timeSortPerm s j)) : ℂ) • sys.H0)) * acc) 1) *
              matExp (((-(β / 2) : ℝ) : ℂ) • sys.H0)) =
          sandCLM (((θ lam_max : ℂ) ^ m) • b2ZTerm (β := β) sys B C Finset.univ m) := by
        intro m
        rw [hθ1, Complex.ofReal_one, one_pow, one_smul]
        let Ω₀ : ClOp T k₀ := matExp (((-(β / 2) : ℝ) : ℂ) • sys.H0)
        let V_ev : ℝ → ClOp T k₀ := fun t => matExp ((t : ℂ) • sys.H0) * sys.V * matExp ((-t : ℂ) • sys.H0)
        have hVev_cont : Continuous V_ev :=
          (((continuous_matExp.comp (Complex.continuous_ofReal.smul continuous_const)).mul continuous_const).mul
            (continuous_matExp.comp (Complex.continuous_ofReal.neg.smul continuous_const)))
        have hInt_dyson : MeasureTheory.IntegrableOn
            (fun s : Fin m → ℝ =>
              Ω₀ * ((List.finRange m).foldr (fun j acc => V_ev (s (timeSortPerm s j)) * acc) 1) * Ω₀)
            (symDysonCube β m) MeasureTheory.volume := by
          refine integrableOn_symDysonCube_of_perm (β := β) (m := m) _ fun σ => ?_
          refine ⟨fun s => Ω₀ * ((List.finRange m).foldr (fun j acc => V_ev (s (σ j)) * acc) 1) * Ω₀, ?_, fun s hs => ?_⟩
          · have hfold_cont : ∀ (l : List (Fin m)),
                Continuous fun s : Fin m → ℝ => l.foldr (fun j acc => V_ev (s (σ j)) * acc) (1 : ClOp T k₀) := fun l => by
              induction l with
              | nil => exact continuous_const
              | cons j tl iht => exact (hVev_cont.comp (continuous_apply (σ j))).mul iht
            exact (continuous_const.mul (hfold_cont (List.finRange m))).mul continuous_const
          · dsimp only; rw [timeSortPerm_eq_of_strictAnti hs.2]
        have hInt_Z : MeasureTheory.IntegrableOn
            (fun s : Fin m → ℝ =>
              ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
                  ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ Finset.univ),
                b2DysonIntegrand sys B C m recs s)
            (symDysonCube β m) MeasureTheory.volume :=
          integrable_finset_sum' _ fun recs _ => b2DysonIntegrand_integrableOn (β := β) sys B C m recs
        unfold b2ZTerm
        rw [map_smul, map_smul]
        change (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) •
            (fptCLM.restrictScalars ℝ) (∫ s in symDysonCube β m,
              Ω₀ * ((List.finRange m).foldr (fun j acc => V_ev (s (timeSortPerm s j)) * acc) 1) * Ω₀) =
          (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) •
            (sandCLM.restrictScalars ℝ) (∫ s in symDysonCube β m,
              ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
                  ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ Finset.univ),
                b2DysonIntegrand sys B C m recs s)
        rw [← (fptCLM.restrictScalars ℝ).integral_comp_comm hInt_dyson,
          ← (sandCLM.restrictScalars ℝ).integral_comp_comm hInt_Z]
        congr 1
        refine MeasureTheory.setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun s _ => ?_
        -- Pointwise identity via `dilationOp_dyson_term_eq_insRec` evaluated at `s ∘ timeSortPerm s`!
        let σ := timeSortPerm s
        have hpt := dilationOp_dyson_term_eq_insRec hKT hβ sys m (fun j => s (σ j))
        change fermPartialTrace hKT (Ω₀ * ((List.finRange m).foldr (fun j acc => V_ev (s (σ j)) * acc) 1) * Ω₀) =
          (gibbsUnnorm β sys.H0).trace • (CFC.sqrt ρK₀ *
            (∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
                ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ Finset.univ),
              b2DysonIntegrand sys B C m recs s) * CFC.sqrt ρK₀)
        rw [hpt]
        congr 2; congr 1
        have huniv_filt : (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
            ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ Finset.univ) = Finset.univ := by
          ext recs; simp
        rw [huniv_filt]
        -- Reindex `recs ↦ recs ∘ σ` on `Fin m → Ins`!
        symm
        refine Finset.sum_bij (fun recs _ j => recs (σ j)) (fun _ _ => Finset.mem_univ _)
          (fun r₁ _ r₂ _ h => by funext i; have := congrFun h (σ.symm i); simpa using this)
          (fun recs' _ => ⟨fun i => recs' (σ.symm i), Finset.mem_univ _, by funext j; simp⟩)
          (fun _ _ => rfl)
      have hLHS' : HasSum (fun m : ℕ => sandCLM (((θ lam_max : ℂ) ^ m) • b2ZTerm (β := β) sys B C Finset.univ m))
          (fptCLM (gibbsUnnorm β (sys.H0 + sys.V))) := by
        simpa only [Function.comp_def, hterm_eq] using hLHS_hasSum
      exact hLHS'.unique hRHS_hasSum

end PerturbedThermalTriviality
