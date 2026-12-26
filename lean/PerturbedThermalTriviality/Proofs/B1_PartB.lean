-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.CornerGeometry
public import PerturbedThermalTriviality.Proofs.B1_Common

/-!
# Theorem B1 (Theorem 5.1), Part (b): Operator-Order Corner Contact Factorization (`δ = 0`)

Proves `theorem_B1_part_b_proof` matching `theorem_B1_part_b` in `Paper/Statements.lean`:
1. Whole-term restriction of `sys : CommutingPerturbedSpinHam (openRect Lx Ly) d R J lam`
   to any core `D ⊆ openRect Lx Ly` yields `sysD : CommutingPerturbedSpinHam D d R J lam`
   with `sysD.H = sys.HCore D`.
2. Strict `ℓ∞`-Voronoi cells around each contact strip `C.K i` (`i : Fin C.p`).
3. Bad polymer words leave a contact's strict Voronoi cell, forcing `s = |P| ≥ g / (24 R)`
   and a root `x ∈ P` within `ℓ¹`-distance `30 R s` of two distinct contacts; `[GoI, Lemma 2.6]`
   (`goI_lemma_2_6_corner_count_proof`), `card_connected_rooted_le`, and the tail inequality
   `(5.2)` bound the summed bad words by `C_pref * exp (-c_R * g) • gibbsUnnorm β (sys.HCore D)`.
4. On each good word, `[BV05]` (`BravyiVyalyi2005Structure`) on each cell complement
   `N_i = cell i \ C.K i` produces a positive decomposition with exact product contact marginals.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-! ## 1. Whole-term restriction to a core `D ⊆ Λ` -/

/-- Restrict a `CommutingPerturbedSpinHam Λ d R J lam` to a sublattice `D ⊆ Λ` by retaining
only whole terms supported inside `D`, reproducing `sys.HCore D`. -/
def restrictCommutingSpinHam {Λ D : Finset Site} {d R : ℕ} {J lam : ℝ}
    (sys : CommutingPerturbedSpinHam Λ d R J lam) (hD : D ⊆ Λ) :
    CommutingPerturbedSpinHam D d R J lam where
  hd := sys.hd
  hR := sys.hR
  hJ := sys.hJ
  hlam := sys.hlam
  h Y := if Y ⊆ D then restrictSpinOp (Nat.lt_of_lt_of_le Nat.zero_lt_one sys.hd) (sys.h Y) else 0
  v Y := if Y ⊆ D then restrictSpinOp (Nat.lt_of_lt_of_le Nat.zero_lt_one sys.hd) (sys.v Y) else 0
  h_supp Y := by
    by_cases hYD : Y ⊆ D
    · simp only [if_pos hYD]
      exact restrictSpinOp_supp (Nat.lt_of_lt_of_le Nat.zero_lt_one sys.hd) hD hYD (sys.h_supp Y)
    · simp only [if_neg hYD]; exact spinSupportedOn_zero_b1
  h_sub Y hne := by
    by_contra hnot
    exact hne (if_neg hnot)
  h_diam Y hne := by
    by_cases hYD : Y ⊆ D
    · simp only [if_pos hYD] at hne
      apply sys.h_diam Y
      intro h0; apply hne; rw [h0]; rfl
    · exact absurd (if_neg hYD) hne
  h_herm Y := by
    by_cases hYD : Y ⊆ D
    · simp only [if_pos hYD]
      exact restrictSpinOp_isHermitian _ (sys.h_herm Y)
    · simp only [if_neg hYD]; exact Matrix.isHermitian_zero
  h_comm Y₁ Y₂ := by
    by_cases h1 : Y₁ ⊆ D <;> by_cases h2 : Y₂ ⊆ D
    · simp only [if_pos h1, if_pos h2]
      have hs1 : SpinSupportedOn D (sys.h Y₁) := spinSupportedOn_mono' h1 (sys.h_supp Y₁)
      have hs2 : SpinSupportedOn D (sys.h Y₂) := spinSupportedOn_mono' h2 (sys.h_supp Y₂)
      rw [← restrictSpinOp_mul_of_supp _ hD hs1 hs2, ← restrictSpinOp_mul_of_supp _ hD hs2 hs1,
        sys.h_comm Y₁ Y₂]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  h_bound x hxD := by
    have hsub : D.powerset.filter (fun Y => x ∈ Y) ⊆ Λ.powerset.filter (fun Y => x ∈ Y) := by
      intro Y hY
      obtain ⟨hYD, hxY⟩ := Finset.mem_filter.mp hY
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp hYD) hD), hxY⟩
    calc ∑ Y ∈ D.powerset.filter (fun Y => x ∈ Y),
            opNorm (if Y ⊆ D then restrictSpinOp (Nat.lt_of_lt_of_le Nat.zero_lt_one sys.hd) (sys.h Y) else 0)
        ≤ ∑ Y ∈ D.powerset.filter (fun Y => x ∈ Y), opNorm (sys.h Y) := by
          apply Finset.sum_le_sum; intro Y hY
          have hYD : Y ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1
          rw [if_pos hYD]
          exact restrictSpinOp_opNorm_le _ hD (sys.h Y)
      _ ≤ ∑ Y ∈ Λ.powerset.filter (fun Y => x ∈ Y), opNorm (sys.h Y) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => opNorm_nonneg _)
      _ ≤ J := sys.h_bound x (hD hxD)
  v_supp Y := by
    by_cases hYD : Y ⊆ D
    · simp only [if_pos hYD]
      exact restrictSpinOp_supp (Nat.lt_of_lt_of_le Nat.zero_lt_one sys.hd) hD hYD (sys.v_supp Y)
    · simp only [if_neg hYD]; exact spinSupportedOn_zero_b1
  v_sub Y hne := by
    by_contra hnot
    exact hne (if_neg hnot)
  v_diam Y hne := by
    by_cases hYD : Y ⊆ D
    · simp only [if_pos hYD] at hne
      apply sys.v_diam Y
      intro h0; apply hne; rw [h0]; rfl
    · exact absurd (if_neg hYD) hne
  v_herm Y := by
    by_cases hYD : Y ⊆ D
    · simp only [if_pos hYD]
      exact restrictSpinOp_isHermitian _ (sys.v_herm Y)
    · simp only [if_neg hYD]; exact Matrix.isHermitian_zero
  v_bound x hxD := by
    have hsub : D.powerset.filter (fun Y => x ∈ Y) ⊆ Λ.powerset.filter (fun Y => x ∈ Y) := by
      intro Y hY
      obtain ⟨hYD, hxY⟩ := Finset.mem_filter.mp hY
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp hYD) hD), hxY⟩
    calc ∑ Y ∈ D.powerset.filter (fun Y => x ∈ Y),
            opNorm (if Y ⊆ D then restrictSpinOp (Nat.lt_of_lt_of_le Nat.zero_lt_one sys.hd) (sys.v Y) else 0)
        ≤ ∑ Y ∈ D.powerset.filter (fun Y => x ∈ Y), opNorm (sys.v Y) := by
          apply Finset.sum_le_sum; intro Y hY
          have hYD : Y ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1
          rw [if_pos hYD]
          exact restrictSpinOp_opNorm_le _ hD (sys.v Y)
      _ ≤ ∑ Y ∈ Λ.powerset.filter (fun Y => x ∈ Y), opNorm (sys.v Y) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => opNorm_nonneg _)
      _ ≤ lam := sys.v_bound x (hD hxD)

lemma restrictCommutingSpinHam_H_eq {Λ D : Finset Site} {d R : ℕ} {J lam : ℝ}
    (sys : CommutingPerturbedSpinHam Λ d R J lam) (hD : D ⊆ Λ) :
    (restrictCommutingSpinHam sys hD).H = sys.HCore D := by
  simp only [CommutingPerturbedSpinHam.H, CommutingPerturbedSpinHam.H0,
    CommutingPerturbedSpinHam.V, CommutingPerturbedSpinHam.HCore, restrictCommutingSpinHam]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro Y hY
  have hYD : Y ⊆ D := Finset.mem_powerset.mp hY
  rw [if_pos hYD, if_pos hYD, restrictSpinOp_add]

/-! ## 2. `[BV05]` contact factorization on a single good word -/

set_option maxHeartbeats 1600000 in
/-- Given pairwise disjoint cells `cell i ⊇ Ki i` (`i : Fin p`, `1 ≤ p`) inside `D`,
positive commuting operators `A i` supported on `cell i`, and a positive operator `R`
supported on `D \ K` commuting with every `A i`, `[BV05]` splits `ω = (∏_i A i) * R`
into a finite sum of `PosSemidef` operators whose `partialTraceSpin` onto `K = ⋃_i Ki i`
factors exactly as `prodSpinContacts`. -/
theorem b1_partB_bv05_contact_split
    (hBV : BravyiVyalyi2005Structure)
    {D : Finset Site} {p d : ℕ} {Ki cell : Fin p → Finset Site}
    (hd : 0 < d) (hp : 1 ≤ p)
    (hKiCell : ∀ i : Fin p, Ki i ⊆ cell i)
    (hCellD : ∀ i : Fin p, cell i ⊆ D)
    (hCellDisj : ∀ i j : Fin p, i ≠ j → Disjoint (cell i) (cell j))
    (A : (i : Fin p) → SpinOp D d)
    (hA_pos : ∀ i : Fin p, (A i).PosSemidef)
    (hA_supp : ∀ i : Fin p, SpinSupportedOn (cell i) (A i))
    (R : SpinOp D d)
    (hR_pos : R.PosSemidef)
    (hR_supp : SpinSupportedOn (D \ Finset.univ.biUnion Ki) R)
    (hAR_comm : ∀ i : Fin p, A i * R = R * A i) :
    let K : Finset Site := Finset.univ.biUnion Ki
    have hKsub : ∀ i : Fin p, Ki i ⊆ K := fun i _ hx =>
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
    let ω : SpinOp D d := ((List.finRange p).foldr (fun i acc => A i * acc) 1) * R
    ∃ (m : ℕ) (w : Fin m → SpinOp D d),
      (∀ u : Fin m, (w u).PosSemidef) ∧
      ω = ∑ u : Fin m, w u ∧
      (∀ u : Fin m, ∃ σ : (i : Fin p) → SpinOp (Ki i) d,
        (∀ i : Fin p, (σ i).PosSemidef) ∧
        partialTraceSpin (Λ := D) (S := K) (w u) = prodSpinContacts hKsub σ) := by
  classical
  dsimp only
  set K : Finset Site := Finset.univ.biUnion Ki
  have hKsub : ∀ i : Fin p, Ki i ⊆ K := fun i _ hx =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
  have hKD : K ⊆ D := Finset.biUnion_subset.mpr fun i _ => Finset.Subset.trans (hKiCell i) (hCellD i)
  have hKiDisj : ∀ i j : Fin p, i ≠ j → Disjoint (Ki i) (Ki j) := fun i j hij =>
    Disjoint.mono (hKiCell i) (hKiCell j) (hCellDisj i j hij)
  let N : Fin p → Finset Site := fun i => cell i \ Ki i
  have hNiSubCell : ∀ i : Fin p, N i ⊆ cell i := fun _ => Finset.sdiff_subset
  have hNiDK : ∀ i : Fin p, N i ⊆ D \ K := by
    intro i x hx
    obtain ⟨hxC, hxNK⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨hCellD i hxC, ?_⟩
    intro hxK
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hxK
    by_cases hij : i = j
    · subst hij; exact hxNK hxj
    · exact (Finset.disjoint_left.mp (hCellDisj i j hij)) hxC (hKiCell j hxj)
  have hNiD : ∀ i : Fin p, N i ⊆ D := fun i => Finset.Subset.trans (hNiDK i) Finset.sdiff_subset
  have hNiDisj : ∀ i j : Fin p, i ≠ j → Disjoint (N i) (N j) := fun i j hij =>
    Disjoint.mono (hNiSubCell i) (hNiSubCell j) (hCellDisj i j hij)
  let E_rem : Finset Site := (D \ K) \ Finset.univ.biUnion N
  have hEremSub : E_rem ⊆ D \ K := Finset.sdiff_subset
  -- Step 1: For each `i`, build the matrix-unit algebra `𝒜 i` on `N i` from `A i`, and apply `hBV`.
  let Ai_loc : (i : Fin p) → SpinOp (cell i) d := fun i => restrictSpinOp hd (A i)
  let coeffA : (i : Fin p) → SpinBasis (Ki i) d → SpinBasis (Ki i) d → SpinOp (N i) d :=
    fun i σ τ η₁ η₂ => Ai_loc i (mergeSpin σ η₁) (mergeSpin τ η₂)
  let 𝒜 : (i : Fin p) → StarSubalgebra ℂ (SpinOp (N i) d) := fun i =>
    StarAlgebra.adjoin ℂ (Set.range fun p : SpinBasis (Ki i) d × SpinBasis (Ki i) d => coeffA i p.1 p.2)
  have hBV_each : ∀ i : Fin p,
      ∃ (ki : ℕ) (ni mi : Fin ki → ℕ)
        (ei : SpinBasis (N i) d ≃ Σ α : Fin ki, Fin (ni α) × Fin (mi α))
        (Ui : SpinOp (N i) d),
        IsUnitaryMat Ui ∧
        (∀ X : SpinOp (N i) d, X ∈ 𝒜 i →
          ∃ M : (α : Fin ki) → Matrix (Fin (ni α)) (Fin (ni α)) ℂ,
            ∀ (α β : Fin ki) (a₁ : Fin (ni α)) (b₁ : Fin (mi α))
              (a₂ : Fin (ni β)) (b₂ : Fin (mi β)),
              (Ui * X * Uiᴴ) (ei.symm ⟨α, (a₁, b₁)⟩) (ei.symm ⟨β, (a₂, b₂)⟩) =
                if h : α = β then
                  if b₁ = h ▸ b₂ then M α a₁ (h ▸ a₂) else 0
                else 0) ∧
        (∀ Y : SpinOp (N i) d, (∀ X : SpinOp (N i) d, X ∈ 𝒜 i → X * Y = Y * X) →
          ∃ Ny : (α : Fin ki) → Matrix (Fin (mi α)) (Fin (mi α)) ℂ,
            ∀ (α β : Fin ki) (a₁ : Fin (ni α)) (b₁ : Fin (mi α))
              (a₂ : Fin (ni β)) (b₂ : Fin (mi β)),
              (Ui * Y * Uiᴴ) (ei.symm ⟨α, (a₁, b₁)⟩) (ei.symm ⟨β, (a₂, b₂)⟩) =
                if h : α = β then
                  if a₁ = h ▸ a₂ then Ny α b₁ (h ▸ b₂) else 0
                else 0) :=
    fun i => hBV (SpinBasis (N i) d) (𝒜 i)
  choose ki ni mi ei Ui hUi_unit hUi_A hUi_B using hBV_each
  have hUi_UU' : ∀ i : Fin p, Ui i * (Ui i)ᴴ = 1 := fun i => isUnitaryMat_mul_conjTranspose (hUi_unit i)
  -- Step 2: Matrix-unit coefficients of `R` on `N i` commute with `𝒜 i`.
  let R_loc : SpinOp (D \ K) d := restrictSpinOp hd R
  let coeffR : (i : Fin p) → SpinBasis ((D \ K) \ N i) d → SpinBasis ((D \ K) \ N i) d → SpinOp (N i) d :=
    fun i ξ₁ ξ₂ η₁ η₂ => R_loc (mergeSpin η₁ ξ₁) (mergeSpin η₂ ξ₂)
  have hcoeffA_herm : ∀ (i : Fin p) (σ τ : SpinBasis (Ki i) d), (coeffA i σ τ)ᴴ = coeffA i τ σ := by
    intro i σ τ; ext η₁ η₂
    simp only [Matrix.conjTranspose_apply, coeffA, Ai_loc]
    exact congrFun (congrFun (restrictSpinOp_isHermitian hd (hA_pos i).isHermitian).eq
      (mergeSpin τ η₁)) (mergeSpin σ η₂)
  have hcoeff_comm : ∀ (i : Fin p) (σ τ : SpinBasis (Ki i) d)
      (ξ₁ ξ₂ : SpinBasis ((D \ K) \ N i) d),
      coeffA i σ τ * coeffR i ξ₁ ξ₂ = coeffR i ξ₁ ξ₂ * coeffA i σ τ := by
    intro i σ τ ξ₁ ξ₂
    ext η₁ η₂
    -- Build configurations `s₁, s₂ : SpinBasis D d` with `σ`/`τ` on `Ki i`, `η₁`/`η₂` on `N i`,
    -- `ξ₁`/`ξ₂` on `(D \ K) \ N i`, and `0` on `K \ Ki i`.
    let mkK : SpinBasis (Ki i) d → SpinBasis K d := fun s x =>
      if hx : (x : Site) ∈ Ki i then s ⟨x.1, hx⟩ else ⟨0, hd⟩
    let s₁ : SpinBasis D d := mergeSpin (mkK σ) (mergeSpin η₁ ξ₁)
    let s₂ : SpinBasis D d := mergeSpin (mkK τ) (mergeSpin η₂ ξ₂)
    have hEq := congrFun (congrFun (hAR_comm i) s₁) s₂
    simp only [Matrix.mul_apply] at hEq
    -- Left side of `hEq`: `∑ γ, A i s₁ γ * R γ s₂`.
    -- `R` supported on `D \ K` forces `γ = s₂` on `K`; `A i` supported on `cell i` forces `γ = s₁` outside `cell i`.
    have hL : ∑ γ : SpinBasis D d, A i s₁ γ * R γ s₂ =
        ∑ η : SpinBasis (N i) d, coeffA i σ τ η₁ η * coeffR i ξ₁ ξ₂ η η₂ := by
      let lift : SpinBasis (N i) d → SpinBasis D d := fun η => mergeSpin (mkK τ) (mergeSpin η ξ₁)
      have hlift_inj : Function.Injective lift := by
        intro η a heq
        funext ⟨x, hx⟩
        have hxDK : x ∈ D \ K := hNiDK i hx
        have hxNK : x ∉ K := (Finset.mem_sdiff.mp hxDK).2
        have h1 := congrFun heq ⟨x, hNiD i hx⟩
        simpa [lift, mergeSpin, hxNK, hx] using h1
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lift))]
      · rw [Finset.sum_image (fun a _ b _ h => hlift_inj h)]
        apply Finset.sum_congr rfl; intro η _
        congr 1
        · -- `A i s₁ (lift η) = coeffA i σ τ η₁ η`
          have h1 := embedSpinOp_restrictSpinOp hd (hCellD i) (hA_supp i)
          rw [← h1]
          have hOut : ∀ x : D, (x : Site) ∉ cell i → s₁ x = lift η x := by
            intro x hxNC
            by_cases hxK : (x : Site) ∈ K
            · have hxNKi : (x : Site) ∉ Ki i := fun h => hxNC (hKiCell i h)
              simp [s₁, lift, mergeSpin, mkK, hxK, hxNKi]
            · have hxNNi : (x : Site) ∉ N i := fun h => hxNC (hNiSubCell i h)
              simp [s₁, lift, mergeSpin, hxK, hxNNi]
          have hr1 : restrictSpin (hCellD i) s₁ = mergeSpin σ η₁ := by
            funext ⟨x, hxC⟩
            by_cases hxKi : x ∈ Ki i
            · simp [restrictSpin, s₁, mergeSpin, mkK, hKsub i hxKi, hxKi]
            · have hxNi : x ∈ N i := Finset.mem_sdiff.mpr ⟨hxC, hxKi⟩
              have hxNK : x ∉ K := (Finset.mem_sdiff.mp (hNiDK i hxNi)).2
              simp [restrictSpin, s₁, mergeSpin, hxNK, hxNi, hxKi]
          have hr2 : restrictSpin (hCellD i) (lift η) = mergeSpin τ η := by
            funext ⟨x, hxC⟩
            by_cases hxKi : x ∈ Ki i
            · simp [restrictSpin, lift, mergeSpin, mkK, hKsub i hxKi, hxKi]
            · have hxNi : x ∈ N i := Finset.mem_sdiff.mpr ⟨hxC, hxKi⟩
              have hxNK : x ∉ K := (Finset.mem_sdiff.mp (hNiDK i hxNi)).2
              simp [restrictSpin, lift, mergeSpin, hxNK, hxNi, hxKi]
          rw [embedSpinOp, if_pos hOut, hr1, hr2]
        · -- `R (lift η) s₂ = coeffR i ξ₁ ξ₂ η η₂`
          have h1 := embedSpinOp_restrictSpinOp hd Finset.sdiff_subset hR_supp
          rw [← h1]
          have hOut : ∀ x : D, (x : Site) ∉ D \ K → lift η x = s₂ x := by
            intro x hx
            have hxK : (x : Site) ∈ K := by
              by_contra hxNK; exact hx (Finset.mem_sdiff.mpr ⟨x.2, hxNK⟩)
            simp [lift, s₂, mergeSpin, hxK]
          have hr1 : restrictSpin Finset.sdiff_subset (lift η) = mergeSpin η ξ₁ := by
            funext ⟨x, hx⟩
            have hxNK : x ∉ K := (Finset.mem_sdiff.mp hx).2
            simp [restrictSpin, lift, mergeSpin, hxNK]
          have hr2 : restrictSpin Finset.sdiff_subset s₂ = mergeSpin η₂ ξ₂ := by
            funext ⟨x, hx⟩
            have hxNK : x ∉ K := (Finset.mem_sdiff.mp hx).2
            simp [restrictSpin, s₂, mergeSpin, hxNK]
          rw [embedSpinOp, if_pos hOut, hr1, hr2]
      · intro γ _ hnot
        by_cases hKeq : ∀ x : D, (x : Site) ∈ K → γ x = s₂ x
        · by_cases hOut : ∀ x : D, (x : Site) ∉ cell i → s₁ x = γ x
          · exfalso; apply hnot
            refine Finset.mem_image.mpr ⟨restrictSpin (hNiD i) γ, Finset.mem_univ _, ?_⟩
            funext x
            by_cases hxK : (x : Site) ∈ K
            · have h1 := hKeq x hxK
              simp [lift, s₂, mergeSpin, hxK] at h1 ⊢; exact h1.symm
            · by_cases hxNi : (x : Site) ∈ N i
              · simp [lift, mergeSpin, restrictSpin, hxK, hxNi]
              · have hxNC : (x : Site) ∉ cell i := by
                  intro hxC
                  have hxKi : (x : Site) ∈ Ki i := by
                    by_contra h; exact hxNi (Finset.mem_sdiff.mpr ⟨hxC, h⟩)
                  exact hxK (hKsub i hxKi)
                have h1 := hOut x hxNC
                simp [lift, s₁, mergeSpin, hxK, hxNi] at h1 ⊢; exact h1
          · push Not at hOut
            obtain ⟨x, hxNC, hne⟩ := hOut
            rw [(hA_supp i).1 s₁ γ ⟨x, hxNC, hne⟩, zero_mul]
        · push Not at hKeq
          obtain ⟨x, hxK, hne⟩ := hKeq
          have hxNDK : (x : Site) ∉ D \ K := fun h => (Finset.mem_sdiff.mp h).2 hxK
          rw [hR_supp.1 γ s₂ ⟨x, hxNDK, hne⟩, mul_zero]
    have hR : ∑ γ : SpinBasis D d, R s₁ γ * A i γ s₂ =
        ∑ η : SpinBasis (N i) d, coeffR i ξ₁ ξ₂ η₁ η * coeffA i σ τ η η₂ := by
      let lift : SpinBasis (N i) d → SpinBasis D d := fun η => mergeSpin (mkK σ) (mergeSpin η ξ₂)
      have hlift_inj : Function.Injective lift := by
        intro η a heq
        funext ⟨x, hx⟩
        have hxDK : x ∈ D \ K := hNiDK i hx
        have hxNK : x ∉ K := (Finset.mem_sdiff.mp hxDK).2
        have h1 := congrFun heq ⟨x, hNiD i hx⟩
        simpa [lift, mergeSpin, hxNK, hx] using h1
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lift))]
      · rw [Finset.sum_image (fun a _ b _ h => hlift_inj h)]
        apply Finset.sum_congr rfl; intro η _
        congr 1
        · have h1 := embedSpinOp_restrictSpinOp hd Finset.sdiff_subset hR_supp
          rw [← h1]
          have hOut : ∀ x : D, (x : Site) ∉ D \ K → s₁ x = lift η x := by
            intro x hx
            have hxK : (x : Site) ∈ K := by
              by_contra hxNK; exact hx (Finset.mem_sdiff.mpr ⟨x.2, hxNK⟩)
            simp [lift, s₁, mergeSpin, hxK]
          have hr1 : restrictSpin Finset.sdiff_subset s₁ = mergeSpin η₁ ξ₁ := by
            funext ⟨x, hx⟩; have hxNK : x ∉ K := (Finset.mem_sdiff.mp hx).2
            simp [restrictSpin, s₁, mergeSpin, hxNK]
          have hr2 : restrictSpin Finset.sdiff_subset (lift η) = mergeSpin η ξ₂ := by
            funext ⟨x, hx⟩; have hxNK : x ∉ K := (Finset.mem_sdiff.mp hx).2
            simp [restrictSpin, lift, mergeSpin, hxNK]
          rw [embedSpinOp, if_pos hOut, hr1, hr2]
        · have h1 := embedSpinOp_restrictSpinOp hd (hCellD i) (hA_supp i)
          rw [← h1]
          have hOut : ∀ x : D, (x : Site) ∉ cell i → lift η x = s₂ x := by
            intro x hxNC
            by_cases hxK : (x : Site) ∈ K
            · have hxNKi : (x : Site) ∉ Ki i := fun h => hxNC (hKiCell i h)
              simp [s₂, lift, mergeSpin, mkK, hxK, hxNKi]
            · have hxNNi : (x : Site) ∉ N i := fun h => hxNC (hNiSubCell i h)
              simp [s₂, lift, mergeSpin, hxK, hxNNi]
          have hr1 : restrictSpin (hCellD i) (lift η) = mergeSpin σ η := by
            funext ⟨x, hxC⟩
            by_cases hxKi : x ∈ Ki i
            · simp [restrictSpin, lift, mergeSpin, mkK, hKsub i hxKi, hxKi]
            · have hxNi : x ∈ N i := Finset.mem_sdiff.mpr ⟨hxC, hxKi⟩
              have hxNK : x ∉ K := (Finset.mem_sdiff.mp (hNiDK i hxNi)).2
              simp [restrictSpin, lift, mergeSpin, hxNK, hxNi, hxKi]
          have hr2 : restrictSpin (hCellD i) s₂ = mergeSpin τ η₂ := by
            funext ⟨x, hxC⟩
            by_cases hxKi : x ∈ Ki i
            · simp [restrictSpin, s₂, mergeSpin, mkK, hKsub i hxKi, hxKi]
            · have hxNi : x ∈ N i := Finset.mem_sdiff.mpr ⟨hxC, hxKi⟩
              have hxNK : x ∉ K := (Finset.mem_sdiff.mp (hNiDK i hxNi)).2
              simp [restrictSpin, s₂, mergeSpin, hxNK, hxNi, hxKi]
          rw [embedSpinOp, if_pos hOut, hr1, hr2]
      · intro γ _ hnot
        by_cases hKeq : ∀ x : D, (x : Site) ∈ K → s₁ x = γ x
        · by_cases hOut : ∀ x : D, (x : Site) ∉ cell i → γ x = s₂ x
          · exfalso; apply hnot
            refine Finset.mem_image.mpr ⟨restrictSpin (hNiD i) γ, Finset.mem_univ _, ?_⟩
            funext x
            by_cases hxK : (x : Site) ∈ K
            · have h1 := hKeq x hxK
              simp [lift, s₁, mergeSpin, hxK] at h1 ⊢; exact h1
            · by_cases hxNi : (x : Site) ∈ N i
              · simp [lift, mergeSpin, restrictSpin, hxK, hxNi]
              · have hxNC : (x : Site) ∉ cell i := by
                  intro hxC
                  have hxKi : (x : Site) ∈ Ki i := by
                    by_contra h; exact hxNi (Finset.mem_sdiff.mpr ⟨hxC, h⟩)
                  exact hxK (hKsub i hxKi)
                have h1 := hOut x hxNC
                simp [lift, s₂, mergeSpin, hxK, hxNi] at h1 ⊢; exact h1.symm
          · push Not at hOut
            obtain ⟨x, hxNC, hne⟩ := hOut
            rw [(hA_supp i).1 γ s₂ ⟨x, hxNC, hne⟩, mul_zero]
        · push Not at hKeq
          obtain ⟨x, hxK, hne⟩ := hKeq
          have hxNDK : (x : Site) ∉ D \ K := fun h => (Finset.mem_sdiff.mp h).2 hxK
          rw [hR_supp.1 s₁ γ ⟨x, hxNDK, hne⟩, zero_mul]
    simp only [Matrix.mul_apply]
    rw [← hL, hEq, hR]
  have hcoeffR_comm_alg : ∀ (i : Fin p) (ξ₁ ξ₂ : SpinBasis ((D \ K) \ N i) d),
      ∀ X ∈ 𝒜 i, X * coeffR i ξ₁ ξ₂ = coeffR i ξ₁ ξ₂ * X := by
    intro i ξ₁ ξ₂
    -- The set `{X | X * Y = Y * X ∧ Xᴴ * Y = Y * Xᴴ}` is a `StarSubalgebra` containing all generators.
    let Y := coeffR i ξ₁ ξ₂
    let CSub : StarSubalgebra ℂ (SpinOp (N i) d) :=
      { carrier := {X | X * Y = Y * X ∧ Xᴴ * Y = Y * Xᴴ}
        mul_mem' := by
          rintro X₁ X₂ ⟨h1, h1'⟩ ⟨h2, h2'⟩
          refine ⟨by rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc], ?_⟩
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, h1', ← Matrix.mul_assoc, h2', Matrix.mul_assoc]
        one_mem' := ⟨by simp, by simp⟩
        add_mem' := by
          rintro X₁ X₂ ⟨h1, h1'⟩ ⟨h2, h2'⟩
          exact ⟨by rw [Matrix.add_mul, Matrix.mul_add, h1, h2],
            by rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, h1', h2']⟩
        zero_mem' := ⟨by simp, by simp⟩
        algebraMap_mem' := fun c => ⟨by simp [Algebra.algebraMap_eq_smul_one],
          by simp [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul]⟩
        star_mem' := by
          rintro X ⟨h1, h1'⟩
          change Xᴴ * Y = Y * Xᴴ ∧ Xᴴᴴ * Y = Y * Xᴴᴴ
          rw [Matrix.conjTranspose_conjTranspose]
          exact ⟨h1', h1⟩ }
    have hle : 𝒜 i ≤ CSub := by
      apply StarAlgebra.adjoin_le
      rintro _ ⟨⟨σ, τ⟩, rfl⟩
      refine ⟨hcoeff_comm i σ τ ξ₁ ξ₂, ?_⟩
      rw [hcoeffA_herm]
      exact hcoeff_comm i τ σ ξ₁ ξ₂
    intro X hX
    exact (hle hX).1
  -- Extract block matrices `MA i σ τ` for `coeffA i σ τ` and `NR i ξ₁ ξ₂` for `coeffR i ξ₁ ξ₂`.
  have hMA_ex : ∀ (i : Fin p) (σ τ : SpinBasis (Ki i) d),
      ∃ M : (α : Fin (ki i)) → Matrix (Fin (ni i α)) (Fin (ni i α)) ℂ,
        ∀ (α β : Fin (ki i)) (a₁ : Fin (ni i α)) (b₁ : Fin (mi i α))
          (a₂ : Fin (ni i β)) (b₂ : Fin (mi i β)),
          (Ui i * coeffA i σ τ * (Ui i)ᴴ) ((ei i).symm ⟨α, (a₁, b₁)⟩) ((ei i).symm ⟨β, (a₂, b₂)⟩) =
            if h : α = β then if b₁ = h ▸ b₂ then M α a₁ (h ▸ a₂) else 0 else 0 :=
    fun i σ τ => hUi_A i (coeffA i σ τ) (StarAlgebra.subset_adjoin ℂ _ ⟨(σ, τ), rfl⟩)
  choose MA hMA using hMA_ex
  have hNR_ex : ∀ (i : Fin p) (ξ₁ ξ₂ : SpinBasis ((D \ K) \ N i) d),
      ∃ Ny : (α : Fin (ki i)) → Matrix (Fin (mi i α)) (Fin (mi i α)) ℂ,
        ∀ (α β : Fin (ki i)) (a₁ : Fin (ni i α)) (b₁ : Fin (mi i α))
          (a₂ : Fin (ni i β)) (b₂ : Fin (mi i β)),
          (Ui i * coeffR i ξ₁ ξ₂ * (Ui i)ᴴ) ((ei i).symm ⟨α, (a₁, b₁)⟩) ((ei i).symm ⟨β, (a₂, b₂)⟩) =
            if h : α = β then if a₁ = h ▸ a₂ then Ny α b₁ (h ▸ b₂) else 0 else 0 :=
    fun i ξ₁ ξ₂ => hUi_B i (coeffR i ξ₁ ξ₂) (hcoeffR_comm_alg i ξ₁ ξ₂)
  choose NR hNR using hNR_ex
  -- Step 3: Block projectors `projN i α` on `N i`, lifted to `D`.
  let diagProj : (i : Fin p) → Fin (ki i) → SpinOp (N i) d := fun i α =>
    Matrix.diagonal fun η => if (ei i η).1 = α then (1 : ℂ) else 0
  let projN : (i : Fin p) → Fin (ki i) → SpinOp (N i) d := fun i α =>
    (Ui i)ᴴ * diagProj i α * Ui i
  have hprojN_herm : ∀ (i : Fin p) (α : Fin (ki i)), (projN i α).IsHermitian := by
    intro i α
    simp only [projN, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    congr 2; ext η₁ η₂
    by_cases h : η₁ = η₂
    · subst h; simp only [diagProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
      split_ifs <;> simp
    · simp [diagProj, h, Ne.symm h]
  have hprojN_idem : ∀ (i : Fin p) (α : Fin (ki i)), projN i α * projN i α = projN i α := by
    intro i α
    calc projN i α * projN i α = (Ui i)ᴴ * diagProj i α * (Ui i * (Ui i)ᴴ) * diagProj i α * Ui i := by
            simp only [projN, Matrix.mul_assoc]
      _ = (Ui i)ᴴ * (diagProj i α * diagProj i α) * Ui i := by
            rw [hUi_UU' i, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = projN i α := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            congr 1; ext η; split_ifs <;> simp
  have hprojN_sum : ∀ i : Fin p, ∑ α : Fin (ki i), projN i α = 1 := by
    intro i
    simp only [projN, ← Finset.mul_sum, ← Finset.sum_mul]
    have hdiag : ∑ α : Fin (ki i), diagProj i α = 1 := by
      ext η₁ η₂
      simp only [Matrix.sum_apply, diagProj, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases h : η₁ = η₂
      · subst h; simp
      · simp [h]
    rw [hdiag, Matrix.mul_one, hUi_unit i]
  -- `projN i α` commutes with `coeffA i σ τ` and `coeffR i ξ₁ ξ₂` (since `diagProj i α` commutes with block-diagonal matrices).
  have hprojN_comm_A : ∀ (i : Fin p) (α : Fin (ki i)) (σ τ : SpinBasis (Ki i) d),
      projN i α * coeffA i σ τ = coeffA i σ τ * projN i α := by
    intro i α σ τ
    suffices h : diagProj i α * (Ui i * coeffA i σ τ * (Ui i)ᴴ) =
        (Ui i * coeffA i σ τ * (Ui i)ᴴ) * diagProj i α by
      calc projN i α * coeffA i σ τ
          = (Ui i)ᴴ * (diagProj i α * (Ui i * coeffA i σ τ * (Ui i)ᴴ)) * Ui i := by
              simp only [projN, Matrix.mul_assoc]
              rw [hUi_unit i, Matrix.mul_one]
        _ = (Ui i)ᴴ * ((Ui i * coeffA i σ τ * (Ui i)ᴴ) * diagProj i α) * Ui i := by rw [h]
        _ = coeffA i σ τ * projN i α := by
              simp only [projN, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (Ui i)ᴴ (Ui i), hUi_unit i, Matrix.one_mul]
    ext η₁ η₂
    have h1 : η₁ = (ei i).symm (ei i η₁) := ((ei i).symm_apply_apply η₁).symm
    have h2 : η₂ = (ei i).symm (ei i η₂) := ((ei i).symm_apply_apply η₂).symm
    rw [h1, h2]
    rcases ei i η₁ with ⟨β₁, a₁, b₁⟩
    rcases ei i η₂ with ⟨β₂, a₂, b₂⟩
    simp only [diagProj, Matrix.diagonal_mul, Matrix.mul_diagonal, Equiv.apply_symm_apply, hMA]
    by_cases hβ : β₁ = β₂
    · subst hβ; simp only [↓reduceDIte]; ring
    · simp [hβ]
  have hprojN_comm_R : ∀ (i : Fin p) (α : Fin (ki i)) (ξ₁ ξ₂ : SpinBasis ((D \ K) \ N i) d),
      projN i α * coeffR i ξ₁ ξ₂ = coeffR i ξ₁ ξ₂ * projN i α := by
    intro i α ξ₁ ξ₂
    suffices h : diagProj i α * (Ui i * coeffR i ξ₁ ξ₂ * (Ui i)ᴴ) =
        (Ui i * coeffR i ξ₁ ξ₂ * (Ui i)ᴴ) * diagProj i α by
      calc projN i α * coeffR i ξ₁ ξ₂
          = (Ui i)ᴴ * (diagProj i α * (Ui i * coeffR i ξ₁ ξ₂ * (Ui i)ᴴ)) * Ui i := by
              simp only [projN, Matrix.mul_assoc]
              rw [hUi_unit i, Matrix.mul_one]
        _ = (Ui i)ᴴ * ((Ui i * coeffR i ξ₁ ξ₂ * (Ui i)ᴴ) * diagProj i α) * Ui i := by rw [h]
        _ = coeffR i ξ₁ ξ₂ * projN i α := by
              simp only [projN, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (Ui i)ᴴ (Ui i), hUi_unit i, Matrix.one_mul]
    ext η₁ η₂
    have h1 : η₁ = (ei i).symm (ei i η₁) := ((ei i).symm_apply_apply η₁).symm
    have h2 : η₂ = (ei i).symm (ei i η₂) := ((ei i).symm_apply_apply η₂).symm
    rw [h1, h2]
    rcases ei i η₁ with ⟨β₁, a₁, b₁⟩
    rcases ei i η₂ with ⟨β₂, a₂, b₂⟩
    simp only [diagProj, Matrix.diagonal_mul, Matrix.mul_diagonal, Equiv.apply_symm_apply, hNR]
    by_cases hβ : β₁ = β₂
    · subst hβ; simp only [↓reduceDIte]; ring
    · simp [hβ]
  -- Lift projectors to `D`: `P i α := embedSpinOp (hNiD i) (projN i α)`.
  let P : (i : Fin p) → Fin (ki i) → SpinOp D d := fun i α => embedSpinOp (hNiD i) (projN i α)
  have hP_comm_A : ∀ (i j : Fin p) (α : Fin (ki i)), P i α * A j = A j * P i α := by
    intro i j α
    by_cases hij : i = j
    · subst hij
      rw [← embedSpinOp_restrictSpinOp hd (hCellD i) (hA_supp i)]
      have hP_eq : P i α = embedSpinOp (hCellD i) (embedSpinOp (hNiSubCell i) (projN i α)) := by
        ext s t
        simp only [P, embedSpinOp]
        by_cases h1 : ∀ x : D, (x : Site) ∉ N i → s x = t x
        · have hC : ∀ x : D, (x : Site) ∉ cell i → s x = t x := fun x hx =>
            h1 x fun hxNi => hx (hNiSubCell i hxNi)
          have hCN : ∀ x : cell i, (x : Site) ∉ N i → restrictSpin (hCellD i) s x = restrictSpin (hCellD i) t x :=
            fun x hx => h1 ⟨x.1, hCellD i x.2⟩ hx
          rw [if_pos h1, if_pos hC, if_pos hCN]; rfl
        · rw [if_neg h1]
          by_cases hC : ∀ x : D, (x : Site) ∉ cell i → s x = t x
          · rw [if_pos hC]
            have hCN : ¬ ∀ x : cell i, (x : Site) ∉ N i → restrictSpin (hCellD i) s x = restrictSpin (hCellD i) t x := by
              intro hall; apply h1; intro x hxNN
              by_cases hxC : (x : Site) ∈ cell i
              · exact hall ⟨x.1, hxC⟩ hxNN
              · exact hC x hxC
            rw [if_neg hCN]
          · rw [if_neg hC]
      rw [hP_eq, ← embedSpinOp_mul, ← embedSpinOp_mul]
      congr 1
      ext x y
      have hx : x = mergeSpin (restrictSpin (hKiCell i) x) (restrictSpin Finset.sdiff_subset x) :=
        (mergeSpin_restrict (hKiCell i) x).symm
      have hy : y = mergeSpin (restrictSpin (hKiCell i) y) (restrictSpin Finset.sdiff_subset y) :=
        (mergeSpin_restrict (hKiCell i) y).symm
      rw [hx, hy]
      set σ := restrictSpin (hKiCell i) x
      set η₁ := restrictSpin Finset.sdiff_subset x
      set τ := restrictSpin (hKiCell i) y
      set η₂ := restrictSpin Finset.sdiff_subset y
      have hcomm := congrFun (congrFun (hprojN_comm_A i α σ τ) η₁) η₂
      simp only [Matrix.mul_apply] at hcomm ⊢
      have hL : ∑ z : SpinBasis (cell i) d,
          embedSpinOp (hNiSubCell i) (projN i α) (mergeSpin σ η₁) z * restrictSpinOp hd (A i) z (mergeSpin τ η₂) =
          ∑ η : SpinBasis (N i) d, projN i α η₁ η * coeffA i σ τ η η₂ := by
        rw [← Equiv.sum_comp (spinBasisSplitEquiv (hKiCell i)).symm, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single σ]
        · apply Finset.sum_congr rfl; intro η _
          have hOut : ∀ z : cell i, (z : Site) ∉ N i → mergeSpin σ η₁ z = mergeSpin σ η z := by
            intro z hz; have hzK : (z : Site) ∈ Ki i := by
              by_contra h; exact hz (Finset.mem_sdiff.mpr ⟨z.2, h⟩)
            simp [mergeSpin, hzK]
          have hr1 : restrictSpin (hNiSubCell i) (mergeSpin σ η₁) = η₁ := by
            funext ⟨z, hz⟩; have hzNK : z ∉ Ki i := (Finset.mem_sdiff.mp hz).2
            simp [restrictSpin, mergeSpin, hzNK]
          have hr2 : restrictSpin (hNiSubCell i) (mergeSpin σ η) = η := by
            funext ⟨z, hz⟩; have hzNK : z ∉ Ki i := (Finset.mem_sdiff.mp hz).2
            simp [restrictSpin, mergeSpin, hzNK]
          change embedSpinOp (hNiSubCell i) (projN i α) (mergeSpin σ η₁) (mergeSpin σ η) *
              restrictSpinOp hd (A i) (mergeSpin σ η) (mergeSpin τ η₂) = _
          rw [embedSpinOp, if_pos hOut, hr1, hr2]
        · intro σ' _ hne
          apply Finset.sum_eq_zero; intro η _
          have hex : ∃ z : Ki i, σ z ≠ σ' z := by
            by_contra h; push Not at h; exact hne (funext h).symm
          obtain ⟨⟨z, hzK⟩, hze⟩ := hex
          have hOut : ¬ ∀ w : cell i, (w : Site) ∉ N i → mergeSpin σ η₁ w = mergeSpin σ' η w := by
            intro hall
            have hzNN : z ∉ N i := fun h => (Finset.mem_sdiff.mp h).2 hzK
            have := hall ⟨z, hKiCell i hzK⟩ hzNN
            simp only [mergeSpin, hzK, ↓reduceIte] at this
            exact hze this
          change embedSpinOp (hNiSubCell i) (projN i α) (mergeSpin σ η₁) (mergeSpin σ' η) * _ = 0
          rw [embedSpinOp, if_neg hOut, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hR : ∑ z : SpinBasis (cell i) d,
          restrictSpinOp hd (A i) (mergeSpin σ η₁) z * embedSpinOp (hNiSubCell i) (projN i α) z (mergeSpin τ η₂) =
          ∑ η : SpinBasis (N i) d, coeffA i σ τ η₁ η * projN i α η η₂ := by
        rw [← Equiv.sum_comp (spinBasisSplitEquiv (hKiCell i)).symm, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single τ]
        · apply Finset.sum_congr rfl; intro η _
          have hOut : ∀ z : cell i, (z : Site) ∉ N i → mergeSpin τ η z = mergeSpin τ η₂ z := by
            intro z hz; have hzK : (z : Site) ∈ Ki i := by
              by_contra h; exact hz (Finset.mem_sdiff.mpr ⟨z.2, h⟩)
            simp [mergeSpin, hzK]
          have hr1 : restrictSpin (hNiSubCell i) (mergeSpin τ η) = η := by
            funext ⟨z, hz⟩; have hzNK : z ∉ Ki i := (Finset.mem_sdiff.mp hz).2
            simp [restrictSpin, mergeSpin, hzNK]
          have hr2 : restrictSpin (hNiSubCell i) (mergeSpin τ η₂) = η₂ := by
            funext ⟨z, hz⟩; have hzNK : z ∉ Ki i := (Finset.mem_sdiff.mp hz).2
            simp [restrictSpin, mergeSpin, hzNK]
          change restrictSpinOp hd (A i) (mergeSpin σ η₁) (mergeSpin τ η) *
              embedSpinOp (hNiSubCell i) (projN i α) (mergeSpin τ η) (mergeSpin τ η₂) = _
          rw [embedSpinOp, if_pos hOut, hr1, hr2]
        · intro τ' _ hne
          apply Finset.sum_eq_zero; intro η _
          have hex : ∃ z : Ki i, τ' z ≠ τ z := by
            by_contra h; push Not at h; exact hne (funext h)
          obtain ⟨⟨z, hzK⟩, hze⟩ := hex
          have hOut : ¬ ∀ w : cell i, (w : Site) ∉ N i → mergeSpin τ' η w = mergeSpin τ η₂ w := by
            intro hall
            have hzNN : z ∉ N i := fun h => (Finset.mem_sdiff.mp h).2 hzK
            have := hall ⟨z, hKiCell i hzK⟩ hzNN
            simp only [mergeSpin, hzK, ↓reduceIte] at this
            exact hze this
          change _ * embedSpinOp (hNiSubCell i) (projN i α) (mergeSpin τ' η) (mergeSpin τ η₂) = 0
          rw [embedSpinOp, if_neg hOut, mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hL, hR, hcomm]
    · exact spinSupportedOn_comm_b1 (embedSpinOp_supported (hNiD i) (projN i α)) (hA_supp j)
        (Disjoint.mono_left (hNiSubCell i) (hCellDisj i j hij))
  have hP_comm_R : ∀ (i : Fin p) (α : Fin (ki i)), P i α * R = R * P i α := by
    intro i α
    rw [← embedSpinOp_restrictSpinOp hd Finset.sdiff_subset hR_supp]
    have hP_eq : P i α = embedSpinOp Finset.sdiff_subset (embedSpinOp (hNiDK i) (projN i α)) := by
      ext s t
      simp only [P, embedSpinOp]
      by_cases h1 : ∀ x : D, (x : Site) ∉ N i → s x = t x
      · have hDK : ∀ x : D, (x : Site) ∉ D \ K → s x = t x := fun x hx =>
          h1 x fun hxNi => hx (hNiDK i hxNi)
        have hDKN : ∀ x : ↥(D \ K), (x : Site) ∉ N i →
            restrictSpin Finset.sdiff_subset s x = restrictSpin Finset.sdiff_subset t x :=
          fun x hx => h1 ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ hx
        rw [if_pos h1, if_pos hDK, if_pos hDKN]; rfl
      · rw [if_neg h1]
        by_cases hDK : ∀ x : D, (x : Site) ∉ D \ K → s x = t x
        · rw [if_pos hDK]
          have hDKN : ¬ ∀ x : ↥(D \ K), (x : Site) ∉ N i →
              restrictSpin Finset.sdiff_subset s x = restrictSpin Finset.sdiff_subset t x := by
            intro hall; apply h1; intro x hxNN
            by_cases hxDK : (x : Site) ∈ D \ K
            · exact hall ⟨x.1, hxDK⟩ hxNN
            · exact hDK x hxDK
          rw [if_neg hDKN]
        · rw [if_neg hDK]
    rw [hP_eq, ← embedSpinOp_mul, ← embedSpinOp_mul]
    congr 1
    ext x y
    have hx : x = mergeSpin (restrictSpin (hNiDK i) x) (restrictSpin Finset.sdiff_subset x) :=
      (mergeSpin_restrict (hNiDK i) x).symm
    have hy : y = mergeSpin (restrictSpin (hNiDK i) y) (restrictSpin Finset.sdiff_subset y) :=
      (mergeSpin_restrict (hNiDK i) y).symm
    rw [hx, hy]
    set η₁ := restrictSpin (hNiDK i) x
    set ξ₁ := restrictSpin Finset.sdiff_subset x
    set η₂ := restrictSpin (hNiDK i) y
    set ξ₂ := restrictSpin Finset.sdiff_subset y
    have hcomm := congrFun (congrFun (hprojN_comm_R i α ξ₁ ξ₂) η₁) η₂
    simp only [Matrix.mul_apply] at hcomm ⊢
    have hL : ∑ z : SpinBasis (D \ K) d,
        embedSpinOp (hNiDK i) (projN i α) (mergeSpin η₁ ξ₁) z * restrictSpinOp hd R z (mergeSpin η₂ ξ₂) =
        ∑ η : SpinBasis (N i) d, projN i α η₁ η * coeffR i ξ₁ ξ₂ η η₂ := by
      rw [← Equiv.sum_comp (spinBasisSplitEquiv (hNiDK i)).symm, Fintype.sum_prod_type]
      rw [Finset.sum_comm, Finset.sum_eq_single ξ₁]
      · apply Finset.sum_congr rfl; intro η _
        have hOut : ∀ z : ↥(D \ K), (z : Site) ∉ N i → mergeSpin η₁ ξ₁ z = mergeSpin η ξ₁ z := by
          intro z hz; simp [mergeSpin, hz]
        change embedSpinOp (hNiDK i) (projN i α) (mergeSpin η₁ ξ₁) (mergeSpin η ξ₁) *
            restrictSpinOp hd R (mergeSpin η ξ₁) (mergeSpin η₂ ξ₂) = _
        rw [embedSpinOp, if_pos hOut, restrictSpin_mergeSpin, restrictSpin_mergeSpin]
      · intro ξ' _ hne
        apply Finset.sum_eq_zero; intro η _
        have hex : ∃ z : ↥((D \ K) \ N i), ξ₁ z ≠ ξ' z := by
          by_contra h; push Not at h; exact hne (funext h).symm
        obtain ⟨⟨z, hz⟩, hze⟩ := hex
        have hzNN : z ∉ N i := (Finset.mem_sdiff.mp hz).2
        have hOut : ¬ ∀ w : ↥(D \ K), (w : Site) ∉ N i → mergeSpin η₁ ξ₁ w = mergeSpin η ξ' w := by
          intro hall
          have := hall ⟨z, (Finset.mem_sdiff.mp hz).1⟩ hzNN
          simp only [mergeSpin, hzNN, ↓reduceIte] at this
          exact hze this
        change embedSpinOp (hNiDK i) (projN i α) (mergeSpin η₁ ξ₁) (mergeSpin η ξ') * _ = 0
        rw [embedSpinOp, if_neg hOut, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hR : ∑ z : SpinBasis (D \ K) d,
        restrictSpinOp hd R (mergeSpin η₁ ξ₁) z * embedSpinOp (hNiDK i) (projN i α) z (mergeSpin η₂ ξ₂) =
        ∑ η : SpinBasis (N i) d, coeffR i ξ₁ ξ₂ η₁ η * projN i α η η₂ := by
      rw [← Equiv.sum_comp (spinBasisSplitEquiv (hNiDK i)).symm, Fintype.sum_prod_type]
      rw [Finset.sum_comm, Finset.sum_eq_single ξ₂]
      · apply Finset.sum_congr rfl; intro η _
        have hOut : ∀ z : ↥(D \ K), (z : Site) ∉ N i → mergeSpin η ξ₂ z = mergeSpin η₂ ξ₂ z := by
          intro z hz; simp [mergeSpin, hz]
        change restrictSpinOp hd R (mergeSpin η₁ ξ₁) (mergeSpin η ξ₂) *
            embedSpinOp (hNiDK i) (projN i α) (mergeSpin η ξ₂) (mergeSpin η₂ ξ₂) = _
        rw [embedSpinOp, if_pos hOut, restrictSpin_mergeSpin, restrictSpin_mergeSpin]
      · intro ξ' _ hne
        apply Finset.sum_eq_zero; intro η _
        have hex : ∃ z : ↥((D \ K) \ N i), ξ' z ≠ ξ₂ z := by
          by_contra h; push Not at h; exact hne (funext h)
        obtain ⟨⟨z, hz⟩, hze⟩ := hex
        have hzNN : z ∉ N i := (Finset.mem_sdiff.mp hz).2
        have hOut : ¬ ∀ w : ↥(D \ K), (w : Site) ∉ N i → mergeSpin η ξ' w = mergeSpin η₂ ξ₂ w := by
          intro hall
          have := hall ⟨z, (Finset.mem_sdiff.mp hz).1⟩ hzNN
          simp only [mergeSpin, hzNN, ↓reduceIte] at this
          exact hze this
        change _ * embedSpinOp (hNiDK i) (projN i α) (mergeSpin η ξ') (mergeSpin η₂ ξ₂) = 0
        rw [embedSpinOp, if_neg hOut, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hL, hR, hcomm]
  -- Step 4: Global sector index `α : (i : Fin p) → Fin (ki i)` and joint projector `P_tot α`.
  let Alpha := (i : Fin p) → Fin (ki i)
  let P_tot : Alpha → SpinOp D d := fun α =>
    (List.finRange p).foldr (fun i acc => P i (α i) * acc) 1
  have hP_comm_P : ∀ (i j : Fin p) (a : Fin (ki i)) (b : Fin (ki j)),
      i ≠ j → P i a * P j b = P j b * P i a := fun i j a b hij =>
    spinSupportedOn_comm_b1 (embedSpinOp_supported (hNiD i) _) (embedSpinOp_supported (hNiD j) _)
      (hNiDisj i j hij)
  have hPtot_herm : ∀ α : Alpha, (P_tot α).IsHermitian := by
    intro α
    suffices hgen : ∀ l : List (Fin p), l.Nodup →
        (l.foldr (fun i acc => P i (α i) * acc) 1).IsHermitian from
      hgen (List.finRange p) (List.nodup_finRange p)
    intro l
    induction l with
    | nil => intro _; exact Matrix.isHermitian_one
    | cons i xs ih =>
      intro hnod
      obtain ⟨hi_not, hxs⟩ := List.nodup_cons.mp hnod
      have h1 : (P i (α i)).IsHermitian := by
        rw [Matrix.IsHermitian, embedSpinOp_conjTranspose, (hprojN_herm i (α i)).eq]
      have h2 := ih hxs
      have hc : P i (α i) * xs.foldr (fun j acc => P j (α j) * acc) 1 =
          xs.foldr (fun j acc => P j (α j) * acc) 1 * P i (α i) :=
        foldr_mul_comm_left_b1 (fun j => P j (α j)) xs (P i (α i))
          (fun j hj => hP_comm_P i j (α i) (α j) (fun h => hi_not (h ▸ hj)))
      simp only [List.foldr_cons, Matrix.IsHermitian, Matrix.conjTranspose_mul, h1.eq, h2.eq, ← hc]
  have hPtot_idem : ∀ α : Alpha, P_tot α * P_tot α = P_tot α := by
    intro α
    suffices hgen : ∀ l : List (Fin p), l.Nodup →
        (l.foldr (fun i acc => P i (α i) * acc) 1) * (l.foldr (fun i acc => P i (α i) * acc) 1) =
          l.foldr (fun i acc => P i (α i) * acc) 1 from
      hgen (List.finRange p) (List.nodup_finRange p)
    intro l
    induction l with
    | nil => intro _; simp
    | cons i xs ih =>
      intro hnod
      obtain ⟨hi_not, hxs⟩ := List.nodup_cons.mp hnod
      have hi2 : P i (α i) * P i (α i) = P i (α i) := by
        simp only [P, ← embedSpinOp_mul, hprojN_idem]
      have hc : P i (α i) * xs.foldr (fun j acc => P j (α j) * acc) 1 =
          xs.foldr (fun j acc => P j (α j) * acc) 1 * P i (α i) :=
        foldr_mul_comm_left_b1 (fun j => P j (α j)) xs (P i (α i))
          (fun j hj => hP_comm_P i j (α i) (α j) (fun h => hi_not (h ▸ hj)))
      simp only [List.foldr_cons]
      calc (P i (α i) * xs.foldr (fun j acc => P j (α j) * acc) 1) *
              (P i (α i) * xs.foldr (fun j acc => P j (α j) * acc) 1)
          = P i (α i) * (xs.foldr (fun j acc => P j (α j) * acc) 1 * P i (α i)) *
              xs.foldr (fun j acc => P j (α j) * acc) 1 := by simp only [Matrix.mul_assoc]
        _ = (P i (α i) * P i (α i)) * (xs.foldr (fun j acc => P j (α j) * acc) 1 *
              xs.foldr (fun j acc => P j (α j) * acc) 1) := by rw [← hc]; simp only [Matrix.mul_assoc]
        _ = P i (α i) * xs.foldr (fun j acc => P j (α j) * acc) 1 := by rw [hi2, ih hxs]
  have hPtot_sum : ∑ α : Alpha, P_tot α = 1 := by
    have hPi_sum : ∀ i : Fin p, ∑ a : Fin (ki i), P i a = 1 := by
      intro i
      have h : ∑ a : Fin (ki i), embedSpinOp (hNiD i) (projN i a) =
          embedSpinOp (hNiD i) (∑ a : Fin (ki i), projN i a) := by
        induction (Finset.univ : Finset (Fin (ki i))) using Finset.induction_on with
        | empty => ext s t; simp [embedSpinOp]
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, embedSpinOp_add, ih]
      rw [h, hprojN_sum i, embedSpinOp_one]
    -- Show `∑ α : Alpha, P_tot α = (List.finRange p).foldr (fun i acc => (∑ a, P i a) * acc) 1`.
    have hdist : ∀ l : List (Fin p), l.Nodup →
        (l.foldr (fun i acc => (∑ a : Fin (ki i), P i a) * acc) 1) =
          ∑ f : (i : {i : Fin p // i ∈ l}) → Fin (ki i.1),
            l.attach.foldr (fun i acc => P i.1 (f i) * acc) 1 := by
      intro l
      induction l with
      | nil =>
        intro _
        simp only [List.foldr_nil, List.attach_nil]
        have : Unique ((i : {i : Fin p // i ∈ ([] : List (Fin p))}) → Fin (ki i.1)) :=
          ⟨⟨fun i => False.elim (List.not_mem_nil i.2)⟩,
           fun f => funext fun i => False.elim (List.not_mem_nil i.2)⟩
        simp [Fintype.sum_unique]
      | cons i xs ih =>
        intro hnod
        obtain ⟨hi_not, hxs⟩ := List.nodup_cons.mp hnod
        rw [List.foldr_cons, ih hxs, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        -- Equivalence `Fin (ki i) × ((j : {j // j ∈ xs}) → Fin (ki j.1)) ≃ ((j : {j // j ∈ i :: xs}) → Fin (ki j.1))`
        let eF : Fin (ki i) × ((j : {j : Fin p // j ∈ xs}) → Fin (ki j.1)) ≃
            ((j : {j : Fin p // j ∈ i :: xs}) → Fin (ki j.1)) :=
          { toFun := fun p j =>
              if h : j.1 = i then Fin.cast (congrArg ki h.symm) p.1
              else p.2 ⟨j.1, (List.mem_cons.mp j.2).resolve_left h⟩
            invFun := fun f => (f ⟨i, List.mem_cons_self ..⟩, fun j => f ⟨j.1, List.mem_cons_of_mem i j.2⟩)
            left_inv := fun ⟨a, g⟩ => by
              ext
              · simp
              · rename_i j
                have hne : j.1 ≠ i := fun h => hi_not (h ▸ j.2)
                simp [hne]
            right_inv := fun f => by
              funext ⟨j, hj⟩
              by_cases h : j = i
              · subst h; simp
              · simp [h] }
        rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eF]
        apply Finset.sum_congr rfl; intro ⟨a, g⟩ _
        simp only [List.attach_cons, List.foldr_cons, eF, Equiv.coe_fn_mk, ↓reduceDIte]
        congr 1
        rw [List.foldr_map]
        apply foldr_mul_congr_b1
        intro j _
        have hne : j.1 ≠ i := fun h => hi_not (h ▸ j.2)
        simp [hne]
    have h1 := hdist (List.finRange p) (List.nodup_finRange p)
    have hL : (List.finRange p).foldr (fun i acc => (∑ a : Fin (ki i), P i a) * acc) 1 = 1 := by
      have : ∀ l : List (Fin p), l.foldr (fun i acc => (∑ a : Fin (ki i), P i a) * acc) 1 = 1 := by
        intro l; induction l with
        | nil => rfl
        | cons i xs ih => simp [hPi_sum i, ih]
      exact this _
    rw [hL] at h1
    let eAll : Alpha ≃ ((i : {i : Fin p // i ∈ List.finRange p}) → Fin (ki i.1)) :=
      { toFun := fun α i => α i.1
        invFun := fun f i => f ⟨i, List.mem_finRange i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [h1, ← Equiv.sum_comp eAll]
    apply Finset.sum_congr rfl; intro α _
    simp only [P_tot, eAll, Equiv.coe_fn_mk]
    have hmap : ∀ l : List (Fin p),
        l.attach.foldr (fun i acc => P i.1 (α i.1) * acc) 1 =
          l.foldr (fun i acc => P i (α i) * acc) 1 := by
      intro l; induction l with
      | nil => rfl
      | cons i xs ih =>
        simp only [List.attach_cons, List.foldr_cons, List.foldr_map]
        rw [← ih]
    exact (hmap (List.finRange p)).symm
  -- `ω` and `P_tot α` commute, so `w α := P_tot α * ω * P_tot α` is `PosSemidef` and sums to `ω`.
  let ω : SpinOp D d := ((List.finRange p).foldr (fun i acc => A i * acc) 1) * R
  have hω_pos : ω.PosSemidef := by
    have hA_comm : ∀ i j : Fin p, A i * A j = A j * A i := by
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · exact spinSupportedOn_comm_b1 (hA_supp i) (hA_supp j) (hCellDisj i j hij)
    have hAprod_pos : ((List.finRange p).foldr (fun i acc => A i * acc) 1).PosSemidef :=
      posSemidef_foldr_mul_b1 A (List.finRange p) (fun i _ => hA_pos i) (fun i _ j _ => hA_comm i j)
    have hAprod_R : ((List.finRange p).foldr (fun i acc => A i * acc) 1) * R =
        R * ((List.finRange p).foldr (fun i acc => A i * acc) 1) :=
      (foldr_mul_comm_left_b1 A (List.finRange p) R (fun i _ => (hAR_comm i).symm)).symm
    exact posSemidef_mul_comm_b1 hAprod_pos hR_pos hAprod_R
  have hPtot_comm_ω : ∀ α : Alpha, P_tot α * ω = ω * P_tot α := by
    intro α
    have hPi_ω : ∀ i : Fin p, P i (α i) * ω = ω * P i (α i) := by
      intro i
      have hcA : P i (α i) * (List.finRange p).foldr (fun j acc => A j * acc) 1 =
          (List.finRange p).foldr (fun j acc => A j * acc) 1 * P i (α i) :=
        foldr_mul_comm_left_b1 A (List.finRange p) (P i (α i)) (fun j _ => hP_comm_A i j (α i))
      calc P i (α i) * ω
          = (P i (α i) * (List.finRange p).foldr (fun j acc => A j * acc) 1) * R :=
              (Matrix.mul_assoc _ _ _).symm
        _ = ((List.finRange p).foldr (fun j acc => A j * acc) 1 * P i (α i)) * R := by rw [hcA]
        _ = (List.finRange p).foldr (fun j acc => A j * acc) 1 * (P i (α i) * R) :=
              Matrix.mul_assoc _ _ _
        _ = (List.finRange p).foldr (fun j acc => A j * acc) 1 * (R * P i (α i)) := by
              rw [hP_comm_R i (α i)]
        _ = ω * P i (α i) := (Matrix.mul_assoc _ _ _).symm
    exact (foldr_mul_comm_left_b1 (fun i => P i (α i)) (List.finRange p) ω
      (fun i _ => (hPi_ω i).symm)).symm
  let wα : Alpha → SpinOp D d := fun α => P_tot α * ω * P_tot α
  have hwα_pos : ∀ α : Alpha, (wα α).PosSemidef := by
    intro α
    have h := hω_pos.conjTranspose_mul_mul_same (P_tot α)
    simpa only [wα, (hPtot_herm α).eq] using h
  have hwα_sum : ω = ∑ α : Alpha, wα α := by
    have h1 : ∀ α : Alpha, wα α = P_tot α * ω := fun α => by
      calc wα α = P_tot α * (ω * P_tot α) := Matrix.mul_assoc _ _ _
        _ = P_tot α * (P_tot α * ω) := by rw [← hPtot_comm_ω α]
        _ = (P_tot α * P_tot α) * ω := (Matrix.mul_assoc _ _ _).symm
        _ = P_tot α * ω := by rw [hPtot_idem α]
    simp_rw [h1, ← Finset.sum_mul, hPtot_sum, Matrix.one_mul]
  -- Step 5: Compute `partialTraceSpin (Λ := D) (S := K) (wα α)` by conjugating with `U_N = ∏_i Ui i` on `D \ K`.
  let UN_DK : SpinOp (D \ K) d :=
    (List.finRange p).foldr (fun i acc => embedSpinOp (hNiDK i) (Ui i) * acc) 1
  have hUN_DK_unit : IsUnitaryMat UN_DK := by
    suffices hgen : ∀ l : List (Fin p),
        IsUnitaryMat (l.foldr (fun i acc => embedSpinOp (hNiDK i) (Ui i) * acc) 1) from
      hgen (List.finRange p)
    intro l
    induction l with
    | nil => simp [IsUnitaryMat]
    | cons i xs ih =>
      simp only [List.foldr_cons, IsUnitaryMat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (embedSpinOp (hNiDK i) (Ui i))ᴴ,
        embedSpinOp_isUnitary (hNiDK i) (hUi_unit i), Matrix.one_mul]
      exact ih
  let U_emb : SpinOp D d := embedSpinOp Finset.sdiff_subset UN_DK
  have hU_emb_eq : U_emb = (List.finRange p).foldr (fun i acc => embedSpinOp (hNiD i) (Ui i) * acc) 1 := by
    suffices hgen : ∀ l : List (Fin p),
        embedSpinOp Finset.sdiff_subset
          (l.foldr (fun i acc => embedSpinOp (hNiDK i) (Ui i) * acc) 1) =
        l.foldr (fun i acc => embedSpinOp (hNiD i) (Ui i) * acc) 1 from
      hgen (List.finRange p)
    intro l
    induction l with
    | nil => simp [embedSpinOp_one]
    | cons i xs ih =>
      simp only [List.foldr_cons, embedSpinOp_mul, ih]
      congr 1
      ext s t
      simp only [embedSpinOp]
      by_cases h1 : ∀ x : D, (x : Site) ∉ N i → s x = t x
      · have hDK : ∀ x : D, (x : Site) ∉ D \ K → s x = t x := fun x hx =>
          h1 x fun hxNi => hx (hNiDK i hxNi)
        have hDKN : ∀ x : ↥(D \ K), (x : Site) ∉ N i →
            restrictSpin Finset.sdiff_subset s x = restrictSpin Finset.sdiff_subset t x :=
          fun x hx => h1 ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ hx
        rw [if_pos hDK, if_pos hDKN, if_pos h1]; rfl
      · rw [if_neg h1]
        by_cases hDK : ∀ x : D, (x : Site) ∉ D \ K → s x = t x
        · rw [if_pos hDK]
          have hDKN : ¬ ∀ x : ↥(D \ K), (x : Site) ∉ N i →
              restrictSpin Finset.sdiff_subset s x = restrictSpin Finset.sdiff_subset t x := by
            intro hall; apply h1; intro x hxNN
            by_cases hxDK : (x : Site) ∈ D \ K
            · exact hall ⟨x.1, hxDK⟩ hxNN
            · exact hDK x hxDK
          rw [if_neg hDKN]
        · rw [if_neg hDK]
  -- Equivalence decomposing `SpinBasis (D \ K) d` into `((i : Fin p) → SpinBasis (N i) d) × SpinBasis E_rem d`.
  let eDK : SpinBasis (D \ K) d ≃ ((i : Fin p) → SpinBasis (N i) d) × SpinBasis E_rem d :=
    { toFun := fun η => (fun i => restrictSpin (hNiDK i) η, restrictSpin hEremSub η)
      invFun := fun q x =>
        if h : ∃ i : Fin p, (x : Site) ∈ N i then
          q.1 (Classical.choose h) ⟨x.1, Classical.choose_spec h⟩
        else
          q.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, by
            intro hbi; obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hbi; exact h ⟨i, hxi⟩⟩⟩
      left_inv := fun η => by
        funext ⟨x, hx⟩
        by_cases h : ∃ i : Fin p, x ∈ N i
        · simp [h, restrictSpin]
        · simp [h, restrictSpin]
      right_inv := fun ⟨f, g⟩ => by
        ext
        · rename_i i x
          have h : ∃ j : Fin p, (x : Site) ∈ N j := ⟨i, x.2⟩
          have hj : Classical.choose h = i := by
            by_contra hne
            exact (Finset.disjoint_left.mp (hNiDisj _ _ hne)) (Classical.choose_spec h) x.2
          simp only [restrictSpin, h, ↓reduceDIte]
          have haux : ∀ (j : Fin p) (hjx : (x : Site) ∈ N j), j = i → f j ⟨x.1, hjx⟩ = f i x := by
            rintro j hjx rfl; rfl
          exact congrArg Fin.val (haux _ _ hj)
        · rename_i x
          have h : ¬ ∃ i : Fin p, (x : Site) ∈ N i := fun ⟨i, hxi⟩ =>
            (Finset.mem_sdiff.mp x.2).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩)
          simp [restrictSpin, h] }
  -- Helper: entry of `U_emb * (A i) * U_embᴴ` and `U_emb * R * U_embᴴ` and `U_emb * P_tot α * U_embᴴ`
  -- Evaluated via `eDK` and `ei i`:
  have hU_emb_unit : IsUnitaryMat U_emb := embedSpinOp_isUnitary Finset.sdiff_subset hUN_DK_unit
  have hU_emb_UU' : U_emb * U_embᴴ = 1 := isUnitaryMat_mul_conjTranspose hU_emb_unit
  -- For each `i`, `U_emb * A i * U_embᴴ = embedSpinOp (hNiD i) (Ui i) * A i * (embedSpinOp (hNiD i) (Ui i))ᴴ`!
  have hU_A_local : ∀ i : Fin p,
      U_emb * A i * U_embᴴ =
        embedSpinOp (hNiD i) (Ui i) * A i * (embedSpinOp (hNiD i) (Ui i))ᴴ := by
    intro i
    have hUi_comm_Aj : ∀ j : Fin p, j ≠ i →
        embedSpinOp (hNiD j) (Ui j) * A i = A i * embedSpinOp (hNiD j) (Ui j) := fun j hji =>
      spinSupportedOn_comm_b1 (embedSpinOp_supported (hNiD j) _) (hA_supp i)
        (Disjoint.mono_left (hNiSubCell j) (hCellDisj j i hji))
    have hUi_comm_Uj : ∀ j₁ j₂ : Fin p, j₁ ≠ j₂ →
        embedSpinOp (hNiD j₁) (Ui j₁) * embedSpinOp (hNiD j₂) (Ui j₂) =
          embedSpinOp (hNiD j₂) (Ui j₂) * embedSpinOp (hNiD j₁) (Ui j₁) := fun j₁ j₂ h =>
      spinSupportedOn_comm_b1 (embedSpinOp_supported (hNiD j₁) _) (embedSpinOp_supported (hNiD j₂) _)
        (hNiDisj j₁ j₂ h)
    let others := (List.finRange p).erase i
    have hperm : (List.finRange p).Perm (i :: others) :=
      List.perm_cons_erase (List.mem_finRange i)
    have hU_fac : U_emb = embedSpinOp (hNiD i) (Ui i) *
        others.foldr (fun j acc => embedSpinOp (hNiD j) (Ui j) * acc) 1 := by
      rw [hU_emb_eq, foldr_mul_perm_b1 (fun j => embedSpinOp (hNiD j) (Ui j)) hperm]
      · rfl
      · intro j₁ _ j₂ _
        by_cases h12 : j₁ = j₂
        · subst h12; rfl
        · exact hUi_comm_Uj j₁ j₂ h12
    let V := others.foldr (fun j acc => embedSpinOp (hNiD j) (Ui j) * acc) 1
    have hV_unit : V * Vᴴ = 1 := by
      have hV_u : IsUnitaryMat V := by
        suffices hgen : ∀ l : List (Fin p),
            IsUnitaryMat (l.foldr (fun j acc => embedSpinOp (hNiD j) (Ui j) * acc) 1) from hgen others
        intro l; induction l with
        | nil => simp [IsUnitaryMat]
        | cons j xs ih =>
          simp only [List.foldr_cons, IsUnitaryMat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (embedSpinOp (hNiD j) (Ui j))ᴴ,
            embedSpinOp_isUnitary (hNiD j) (hUi_unit j), Matrix.one_mul]
          exact ih
      exact isUnitaryMat_mul_conjTranspose hV_u
    have hV_comm_Ai : V * A i = A i * V :=
      (foldr_mul_comm_left_b1 (fun j => embedSpinOp (hNiD j) (Ui j)) others (A i) (fun j hj => by
        have hji : j ≠ i := by
          have hnod := List.nodup_finRange p
          have hperm' := hperm.nodup_iff.mp hnod
          have hnot := (List.nodup_cons.mp hperm').1
          exact fun h => hnot (h ▸ hj)
        exact (hUi_comm_Aj j hji).symm)).symm
    rw [hU_fac]
    change embedSpinOp (hNiD i) (Ui i) * V * A i * (embedSpinOp (hNiD i) (Ui i) * V)ᴴ = _
    calc embedSpinOp (hNiD i) (Ui i) * V * A i * (embedSpinOp (hNiD i) (Ui i) * V)ᴴ
        = embedSpinOp (hNiD i) (Ui i) * (V * A i) * (Vᴴ * (embedSpinOp (hNiD i) (Ui i))ᴴ) := by
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc (embedSpinOp (hNiD i) (Ui i)) V]
      _ = embedSpinOp (hNiD i) (Ui i) * (A i * V) * (Vᴴ * (embedSpinOp (hNiD i) (Ui i))ᴴ) := by
            rw [hV_comm_Ai]
      _ = embedSpinOp (hNiD i) (Ui i) * A i * (V * Vᴴ) * (embedSpinOp (hNiD i) (Ui i))ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = embedSpinOp (hNiD i) (Ui i) * A i * (embedSpinOp (hNiD i) (Ui i))ᴴ := by
            rw [hV_unit, Matrix.mul_one]
  -- Similarly, `U_emb * P_tot α * U_embᴴ = ∏_i embedSpinOp (hNiD i) (diagProj i (α i))`.
  have hU_Ptot : ∀ α : Alpha,
      U_emb * P_tot α * U_embᴴ =
        (List.finRange p).foldr (fun i acc => embedSpinOp (hNiD i) (diagProj i (α i)) * acc) 1 := by
    intro α
    suffices hgen : ∀ l : List (Fin p), l.Nodup →
        (l.foldr (fun i acc => embedSpinOp (hNiD i) (Ui i) * acc) 1) *
        (l.foldr (fun i acc => embedSpinOp (hNiD i) (projN i (α i)) * acc) 1) *
        (l.foldr (fun i acc => embedSpinOp (hNiD i) (Ui i) * acc) 1)ᴴ =
        l.foldr (fun i acc => embedSpinOp (hNiD i) (diagProj i (α i)) * acc) 1 by
      rw [hU_emb_eq]; exact hgen (List.finRange p) (List.nodup_finRange p)
    intro l
    induction l with
    | nil => intro _; simp
    | cons i xs ih =>
      intro hnod
      obtain ⟨hi_not, hxs⟩ := List.nodup_cons.mp hnod
      have hcomm1 : ∀ j ∈ xs, embedSpinOp (hNiD i) (Ui i) * embedSpinOp (hNiD j) (projN j (α j)) =
          embedSpinOp (hNiD j) (projN j (α j)) * embedSpinOp (hNiD i) (Ui i) := fun j hj =>
        spinSupportedOn_comm_b1 (embedSpinOp_supported _ _) (embedSpinOp_supported _ _)
          (hNiDisj i j fun h => hi_not (h ▸ hj))
      have hcomm2 : ∀ j ∈ xs, embedSpinOp (hNiD i) (projN i (α i)) * embedSpinOp (hNiD j) (Ui j) =
          embedSpinOp (hNiD j) (Ui j) * embedSpinOp (hNiD i) (projN i (α i)) := fun j hj =>
        spinSupportedOn_comm_b1 (embedSpinOp_supported _ _) (embedSpinOp_supported _ _)
          (hNiDisj i j fun h => hi_not (h ▸ hj))
      have hcomm3 : ∀ j ∈ xs, embedSpinOp (hNiD i) (Ui i) * embedSpinOp (hNiD j) (Ui j) =
          embedSpinOp (hNiD j) (Ui j) * embedSpinOp (hNiD i) (Ui i) := fun j hj =>
        spinSupportedOn_comm_b1 (embedSpinOp_supported _ _) (embedSpinOp_supported _ _)
          (hNiDisj i j fun h => hi_not (h ▸ hj))
      let Us := xs.foldr (fun j acc => embedSpinOp (hNiD j) (Ui j) * acc) 1
      let Ps := xs.foldr (fun j acc => embedSpinOp (hNiD j) (projN j (α j)) * acc) 1
      have hcU : embedSpinOp (hNiD i) (Ui i) * Us = Us * embedSpinOp (hNiD i) (Ui i) :=
        foldr_mul_comm_left_b1 _ xs _ hcomm3
      have hcP : embedSpinOp (hNiD i) (projN i (α i)) * Us = Us * embedSpinOp (hNiD i) (projN i (α i)) :=
        foldr_mul_comm_left_b1 _ xs _ hcomm2
      have hcP' : embedSpinOp (hNiD i) (Ui i)ᴴ * Ps = Ps * embedSpinOp (hNiD i) (Ui i)ᴴ :=
        foldr_mul_comm_left_b1 _ xs _ (fun j hj =>
          spinSupportedOn_comm_b1 (embedSpinOp_supported _ _) (embedSpinOp_supported _ _)
            (hNiDisj i j fun h => hi_not (h ▸ hj)))
      have hcUU' : embedSpinOp (hNiD i) (Ui i)ᴴ * Usᴴ = Usᴴ * embedSpinOp (hNiD i) (Ui i)ᴴ := by
        have := congrArg Matrix.conjTranspose hcU
        simpa [Matrix.conjTranspose_mul, embedSpinOp_conjTranspose] using this.symm
      have hconj_i : embedSpinOp (hNiD i) (Ui i) * embedSpinOp (hNiD i) (projN i (α i)) *
          (embedSpinOp (hNiD i) (Ui i))ᴴ = embedSpinOp (hNiD i) (diagProj i (α i)) := by
        rw [embedSpinOp_conjTranspose, ← embedSpinOp_mul, ← embedSpinOp_mul]
        congr 1
        simp only [projN, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Ui i) (Ui i)ᴴ, hUi_UU' i, Matrix.one_mul, Matrix.mul_one]
      have hc_diag : embedSpinOp (hNiD i) (diagProj i (α i)) * Us = Us * embedSpinOp (hNiD i) (diagProj i (α i)) :=
        foldr_mul_comm_left_b1 _ xs _ (fun j hj =>
          spinSupportedOn_comm_b1 (embedSpinOp_supported _ _) (embedSpinOp_supported _ _)
            (hNiDisj i j fun h => hi_not (h ▸ hj)))
      simp only [List.foldr_cons]
      change (embedSpinOp (hNiD i) (Ui i) * Us) * (embedSpinOp (hNiD i) (projN i (α i)) * Ps) *
          (embedSpinOp (hNiD i) (Ui i) * Us)ᴴ = _
      rw [Matrix.conjTranspose_mul, embedSpinOp_conjTranspose]
      calc (embedSpinOp (hNiD i) (Ui i) * Us) * (embedSpinOp (hNiD i) (projN i (α i)) * Ps) *
              (Usᴴ * embedSpinOp (hNiD i) (Ui i)ᴴ)
          = embedSpinOp (hNiD i) (Ui i) * (Us * embedSpinOp (hNiD i) (projN i (α i))) *
              Ps * (Usᴴ * embedSpinOp (hNiD i) (Ui i)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = embedSpinOp (hNiD i) (Ui i) * (embedSpinOp (hNiD i) (projN i (α i)) * Us) *
              Ps * (embedSpinOp (hNiD i) (Ui i)ᴴ * Usᴴ) := by rw [← hcP, ← hcUU']
        _ = embedSpinOp (hNiD i) (Ui i) * embedSpinOp (hNiD i) (projN i (α i)) *
              Us * (Ps * embedSpinOp (hNiD i) (Ui i)ᴴ) * Usᴴ := by simp only [Matrix.mul_assoc]
        _ = embedSpinOp (hNiD i) (Ui i) * embedSpinOp (hNiD i) (projN i (α i)) *
              (Us * embedSpinOp (hNiD i) (Ui i)ᴴ) * Ps * Usᴴ := by rw [← hcP']; simp only [Matrix.mul_assoc]
        _ = (embedSpinOp (hNiD i) (Ui i) * embedSpinOp (hNiD i) (projN i (α i)) *
              embedSpinOp (hNiD i) (Ui i)ᴴ) * (Us * Ps * Usᴴ) := by
              have hcUs : Us * embedSpinOp (hNiD i) (Ui i)ᴴ = embedSpinOp (hNiD i) (Ui i)ᴴ * Us :=
                (foldr_mul_comm_left_b1 _ xs _ (fun j hj =>
                  spinSupportedOn_comm_b1 (embedSpinOp_supported _ _) (embedSpinOp_supported _ _)
                    (hNiDisj i j fun h => hi_not (h ▸ hj)))).symm
              rw [hcUs]; simp only [Matrix.mul_assoc]
        _ = embedSpinOp (hNiD i) (diagProj i (α i)) *
              xs.foldr (fun j acc => embedSpinOp (hNiD j) (diagProj j (α j)) * acc) 1 := by
              rw [← embedSpinOp_conjTranspose, hconj_i, ih hxs]
  -- Step 6: Prove exact contact marginal factorization for each `α : Alpha`!
  have hfactor : ∀ α : Alpha,
      ∃ σ : (i : Fin p) → SpinOp (Ki i) d,
        (∀ i : Fin p, (σ i).PosSemidef) ∧
        partialTraceSpin (Λ := D) (S := K) (wα α) = prodSpinContacts hKsub σ := by
    intro α
    -- Check if every `ni i (α i) > 0` and every `mi i (α i) > 0`.
    by_cases hpos_dim : (∀ i : Fin p, 0 < ni i (α i)) ∧ (∀ i : Fin p, 0 < mi i (α i))
    · obtain ⟨hni_pos, hmi_pos⟩ := hpos_dim
      -- Define `sigmaT i : SpinOp (Ki i) d` by tracing `MA i s t (α i)` over `a : Fin (ni i (α i))`.
      let sigmaT : (i : Fin p) → SpinOp (Ki i) d := fun i s t =>
        ∑ a : Fin (ni i (α i)), MA i s t (α i) a a
      -- Show `(sigmaT i).PosSemidef`: fix `b₀ := ⟨0, hmi_pos i⟩`; `MA i s t (α i) a₁ a₂` is a principal submatrix
      -- of `(I_{Ki} ⊗ Ui i) * Ai_loc * (I_{Ki} ⊗ Ui i)ᴴ`, which is `PosSemidef`.
      have hsigmaT_pos : ∀ i : Fin p, (sigmaT i).PosSemidef := by
        intro i
        let b₀ : Fin (mi i (α i)) := ⟨0, hmi_pos i⟩
        let Mfull : Matrix (SpinBasis (Ki i) d × Fin (ni i (α i)))
            (SpinBasis (Ki i) d × Fin (ni i (α i))) ℂ :=
          fun p₁ p₂ => MA i p₁.1 p₂.1 (α i) p₁.2 p₂.2
        have hMfull_eq : ∀ p₁ p₂,
            Mfull p₁ p₂ =
              (embedSpinOp (hNiSubCell i) (Ui i) * Ai_loc i * (embedSpinOp (hNiSubCell i) (Ui i))ᴴ)
                (mergeSpin p₁.1 ((ei i).symm ⟨α i, (p₁.2, b₀)⟩))
                (mergeSpin p₂.1 ((ei i).symm ⟨α i, (p₂.2, b₀)⟩)) := by
          intro ⟨s, a₁⟩ ⟨t, a₂⟩
          dsimp only [Mfull]
          have h1 := hMA i s t (α i) (α i) a₁ b₀ a₂ b₀
          simp only [↓reduceDIte, ↓reduceIte] at h1
          rw [← h1]
          simp only [Matrix.mul_apply, embedSpinOp_conjTranspose]
          -- Compute the conjugation on `cell i = Ki i ∪ N i`
          rw [← Equiv.sum_comp (spinBasisSplitEquiv (hKiCell i)).symm, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single t]
          · apply Finset.sum_congr rfl; intro η₂ _
            congr 1
            · rw [← Equiv.sum_comp (spinBasisSplitEquiv (hKiCell i)).symm, Fintype.sum_prod_type]
              rw [Finset.sum_eq_single s]
              · apply Finset.sum_congr rfl; intro η₁ _
                have hOut : ∀ z : cell i, (z : Site) ∉ N i →
                    mergeSpin s ((ei i).symm ⟨α i, (a₁, b₀)⟩) z = mergeSpin s η₁ z := by
                  intro z hz; have hzK : (z : Site) ∈ Ki i := by
                    by_contra h; exact hz (Finset.mem_sdiff.mpr ⟨z.2, h⟩)
                  simp [mergeSpin, hzK]
                have hr1 : restrictSpin (hNiSubCell i) (mergeSpin s ((ei i).symm ⟨α i, (a₁, b₀)⟩)) =
                    (ei i).symm ⟨α i, (a₁, b₀)⟩ := by
                  funext ⟨z, hz⟩; have hzNK : z ∉ Ki i := (Finset.mem_sdiff.mp hz).2
                  simp [restrictSpin, mergeSpin, hzNK]
                have hr2 : restrictSpin (hNiSubCell i) (mergeSpin s η₁) = η₁ := by
                  funext ⟨z, hz⟩; have hzNK : z ∉ Ki i := (Finset.mem_sdiff.mp hz).2
                  simp [restrictSpin, mergeSpin, hzNK]
                change _ = embedSpinOp (hNiSubCell i) (Ui i) (mergeSpin s ((ei i).symm ⟨α i, (a₁, b₀)⟩))
                    (mergeSpin s η₁) * Ai_loc i (mergeSpin s η₁) (mergeSpin t η₂)
                rw [embedSpinOp, if_pos hOut, hr1, hr2]
              · intro s' _ hne
                apply Finset.sum_eq_zero; intro η₁ _
                have hex : ∃ z : Ki i, s z ≠ s' z := by
                  by_contra h; push Not at h; exact hne (funext h).symm
                obtain ⟨⟨z, hzK⟩, hze⟩ := hex
                have hOut : ¬ ∀ w : cell i, (w : Site) ∉ N i →
                    mergeSpin s ((ei i).symm ⟨α i, (a₁, b₀)⟩) w = mergeSpin s' η₁ w := by
                  intro hall; have hzNN : z ∉ N i := fun h => (Finset.mem_sdiff.mp h).2 hzK
                  have := hall ⟨z, hKiCell i hzK⟩ hzNN
                  simp only [mergeSpin, hzK, ↓reduceIte] at this; exact hze this
                change embedSpinOp (hNiSubCell i) (Ui i) (mergeSpin s ((ei i).symm ⟨α i, (a₁, b₀)⟩))
                    (mergeSpin s' η₁) * _ = 0
                rw [embedSpinOp, if_neg hOut, zero_mul]
              · intro h; exact False.elim (h (Finset.mem_univ _))
            · have hOut : ∀ z : cell i, (z : Site) ∉ N i →
                  mergeSpin t η₂ z = mergeSpin t ((ei i).symm ⟨α i, (a₂, b₀)⟩) z := by
                intro z hz; have hzK : (z : Site) ∈ Ki i := by
                  by_contra h; exact hz (Finset.mem_sdiff.mpr ⟨z.2, h⟩)
                simp [mergeSpin, hzK]
              have hr1 : restrictSpin (hNiSubCell i) (mergeSpin t η₂) = η₂ := by
                funext ⟨z, hz⟩; have hzNK : z ∉ Ki i := (Finset.mem_sdiff.mp hz).2
                simp [restrictSpin, mergeSpin, hzNK]
              have hr2 : restrictSpin (hNiSubCell i) (mergeSpin t ((ei i).symm ⟨α i, (a₂, b₀)⟩)) =
                  (ei i).symm ⟨α i, (a₂, b₀)⟩ := by
                funext ⟨z, hz⟩; have hzNK : z ∉ Ki i := (Finset.mem_sdiff.mp hz).2
                simp [restrictSpin, mergeSpin, hzNK]
              change _ = embedSpinOp (hNiSubCell i) (Ui i)ᴴ (mergeSpin t η₂)
                  (mergeSpin t ((ei i).symm ⟨α i, (a₂, b₀)⟩))
              rw [embedSpinOp, if_pos hOut, hr1, hr2]
          · intro t' _ hne
            apply Finset.sum_eq_zero; intro η₂ _
            have hex : ∃ z : Ki i, t' z ≠ t z := by
              by_contra h; push Not at h; exact hne (funext h)
            obtain ⟨⟨z, hzK⟩, hze⟩ := hex
            have hOut : ¬ ∀ w : cell i, (w : Site) ∉ N i →
                mergeSpin t' η₂ w = mergeSpin t ((ei i).symm ⟨α i, (a₂, b₀)⟩) w := by
              intro hall; have hzNN : z ∉ N i := fun h => (Finset.mem_sdiff.mp h).2 hzK
              have := hall ⟨z, hKiCell i hzK⟩ hzNN
              simp only [mergeSpin, hzK, ↓reduceIte] at this; exact hze this
            change _ * embedSpinOp (hNiSubCell i) (Ui i)ᴴ (mergeSpin t' η₂)
                (mergeSpin t ((ei i).symm ⟨α i, (a₂, b₀)⟩)) = 0
            rw [embedSpinOp, if_neg hOut, mul_zero]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        have hAi_conj_pos : (embedSpinOp (hNiSubCell i) (Ui i) * Ai_loc i *
            (embedSpinOp (hNiSubCell i) (Ui i))ᴴ).PosSemidef := by
          have h1 := (restrictSpinOp_posSemidef hd (hCellD i) (hA_pos i)).conjTranspose_mul_mul_same
            (embedSpinOp (hNiSubCell i) (Ui i))ᴴ
          simpa only [Matrix.conjTranspose_conjTranspose] using h1
        have hMfull_pos : Mfull.PosSemidef := by
          let emb : SpinBasis (Ki i) d × Fin (ni i (α i)) → SpinBasis (cell i) d :=
            fun p => mergeSpin p.1 ((ei i).symm ⟨α i, (p.2, b₀)⟩)
          have hemb_inj : Function.Injective emb := by
            intro ⟨s₁, a₁⟩ ⟨s₂, a₂⟩ heq
            have hs : s₁ = s₂ := by
              have h := congrArg (restrictSpin (hKiCell i)) heq
              simpa [emb, restrictSpin_mergeSpin] using h
            have ha : a₁ = a₂ := by
              have h := congrArg (restrictSpin (hNiSubCell i)) heq
              have h1 : restrictSpin (hNiSubCell i) (emb (s₁, a₁)) = (ei i).symm ⟨α i, (a₁, b₀)⟩ := by
                funext ⟨z, hz⟩; have hzNK : z ∉ Ki i := (Finset.mem_sdiff.mp hz).2
                simp [emb, restrictSpin, mergeSpin, hzNK]
              have h2 : restrictSpin (hNiSubCell i) (emb (s₂, a₂)) = (ei i).symm ⟨α i, (a₂, b₀)⟩ := by
                funext ⟨z, hz⟩; have hzNK : z ∉ Ki i := (Finset.mem_sdiff.mp hz).2
                simp [emb, restrictSpin, mergeSpin, hzNK]
              rw [h1, h2] at h
              have h3 := (ei i).symm.injective h
              simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at h3
              exact h3.1
            exact Prod.ext hs ha
          have hsub : Mfull = (embedSpinOp (hNiSubCell i) (Ui i) * Ai_loc i *
              (embedSpinOp (hNiSubCell i) (Ui i))ᴴ).submatrix emb emb := by
            ext p₁ p₂; exact hMfull_eq p₁ p₂
          rw [hsub]
          exact hAi_conj_pos.submatrix emb
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun v => ?_⟩
        · ext s t
          rw [Matrix.conjTranspose_apply]
          simp only [sigmaT, star_sum]
          apply Finset.sum_congr rfl; intro a _
          exact congrFun (congrFun hMfull_pos.isHermitian.eq (s, a)) (t, a)
        · have hquad : star v ⬝ᵥ (sigmaT i *ᵥ v) =
              ∑ a : Fin (ni i (α i)),
                star (fun p : SpinBasis (Ki i) d × Fin (ni i (α i)) => if p.2 = a then v p.1 else 0) ⬝ᵥ
                  (Mfull *ᵥ fun p => if p.2 = a then v p.1 else 0) := by
            simp only [dotProduct, Matrix.mulVec, sigmaT, Finset.sum_mul, Finset.mul_sum]
            conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro a _
            symm
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro s _
            rw [Finset.sum_eq_single a]
            · simp only [↓reduceIte, Pi.star_apply, Finset.mul_sum]
              rw [Fintype.sum_prod_type]
              apply Finset.sum_congr rfl; intro t _
              rw [Finset.sum_eq_single a]
              · simp [Mfull]
              · intro a' _ hne; simp [hne]
              · intro h; exact False.elim (h (Finset.mem_univ _))
            · intro a' _ hne; simp [hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          rw [hquad]
          exact Finset.sum_nonneg fun a _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hMfull_pos).2 _
      -- Define scalar `c_α` from `U_emb * R * U_embᴴ` on sector `α` (independent of `a`!).
      let a₀ : (i : Fin p) → Fin (ni i (α i)) := fun i => ⟨0, hni_pos i⟩
      let mkDK : ((i : Fin p) → Fin (ni i (α i))) → ((i : Fin p) → Fin (mi i (α i))) →
          SpinBasis E_rem d → SpinBasis (D \ K) d :=
        fun a b ξ => eDK.symm (fun i => (ei i).symm ⟨α i, (a i, b i)⟩, ξ)
      let R_diagT : ((i : Fin p) → Fin (mi i (α i))) → SpinBasis E_rem d → ℂ := fun b ξ =>
        (UN_DK * R_loc * UN_DKᴴ) (mkDK a₀ b ξ) (mkDK a₀ b ξ)
      -- Show `(UN_DK * R_loc * UN_DKᴴ) (mkDK a b ξ) (mkDK a b ξ) = R_diagT b ξ` for ALL `a`!
      have hR_indep_a : ∀ (a : (i : Fin p) → Fin (ni i (α i)))
          (b : (i : Fin p) → Fin (mi i (α i))) (ξ : SpinBasis E_rem d),
          (UN_DK * R_loc * UN_DKᴴ) (mkDK a b ξ) (mkDK a b ξ) = R_diagT b ξ := by
        -- Change one coordinate `i` at a time from `a i` to `a₀ i` using `hNR i`!
        intro a b ξ
        suffices hstep : ∀ (i : Fin p) (f₁ f₂ : (j : Fin p) → Fin (ni j (α j))),
            (∀ j : Fin p, j ≠ i → f₁ j = f₂ j) →
            (UN_DK * R_loc * UN_DKᴴ) (mkDK f₁ b ξ) (mkDK f₁ b ξ) =
              (UN_DK * R_loc * UN_DKᴴ) (mkDK f₂ b ξ) (mkDK f₂ b ξ) by
          -- Induct over `l : List (Fin p)` changing coordinates in `l` from `a` to `a₀`.
          have hind : ∀ (l : List (Fin p)) (f : (j : Fin p) → Fin (ni j (α j))),
              (∀ j : Fin p, j ∉ l → f j = a₀ j) →
              (UN_DK * R_loc * UN_DKᴴ) (mkDK f b ξ) (mkDK f b ξ) = R_diagT b ξ := by
            intro l
            induction l with
            | nil =>
              intro f hf
              have hfeq : f = a₀ := funext fun j => hf j (List.not_mem_nil)
              rw [hfeq]
            | cons i xs ih =>
              intro f hf
              let f' : (j : Fin p) → Fin (ni j (α j)) := fun j => if j = i then a₀ j else f j
              have h1 : (UN_DK * R_loc * UN_DKᴴ) (mkDK f b ξ) (mkDK f b ξ) =
                  (UN_DK * R_loc * UN_DKᴴ) (mkDK f' b ξ) (mkDK f' b ξ) :=
                hstep i f f' (fun j hji => by simp [f', hji])
              rw [h1]
              apply ih f'
              intro j hj
              by_cases hji : j = i
              · subst hji; simp [f']
              · simp [f', hji, hf j (by simp [hji, hj])]
          exact hind (List.finRange p) a (fun j hj => False.elim (hj (List.mem_finRange j)))
        intro i f₁ f₂ hagree
        -- Factor `UN_DK = V_other * embedSpinOp (hNiDK i) (Ui i)` where `V_other` acts on `(D \ K) \ N i`.
        let others := (List.finRange p).erase i
        have hperm : (List.finRange p).Perm (i :: others) :=
          List.perm_cons_erase (List.mem_finRange i)
        have hcomm_DK : ∀ j₁ j₂ : Fin p, j₁ ≠ j₂ →
            embedSpinOp (hNiDK j₁) (Ui j₁) * embedSpinOp (hNiDK j₂) (Ui j₂) =
              embedSpinOp (hNiDK j₂) (Ui j₂) * embedSpinOp (hNiDK j₁) (Ui j₁) := fun j₁ j₂ h =>
          spinSupportedOn_comm_b1 (embedSpinOp_supported _ _) (embedSpinOp_supported _ _)
            (hNiDisj j₁ j₂ h)
        let V_other : SpinOp (D \ K) d :=
          others.foldr (fun j acc => embedSpinOp (hNiDK j) (Ui j) * acc) 1
        have hUN_fac : UN_DK = V_other * embedSpinOp (hNiDK i) (Ui i) := by
          have h1 : UN_DK = embedSpinOp (hNiDK i) (Ui i) * V_other := by
            simp only [UN_DK]
            rw [foldr_mul_perm_b1 (fun j => embedSpinOp (hNiDK j) (Ui j)) hperm]
            · rfl
            · intro j₁ _ j₂ _
              by_cases h12 : j₁ = j₂
              · subst h12; rfl
              · exact hcomm_DK j₁ j₂ h12
          rw [h1]
          exact foldr_mul_comm_left_b1 _ others _ (fun j hj => by
            have hnod := (hperm.nodup_iff.mp (List.nodup_finRange p))
            have hji : i ≠ j := fun h => (List.nodup_cons.mp hnod).1 (h ▸ hj)
            exact hcomm_DK i j hji)
        have hV_supp : SpinSupportedOn ((D \ K) \ N i) V_other := by
          apply spinSupportedOn_foldr_b1
          intro j hj
          have hnod := (hperm.nodup_iff.mp (List.nodup_finRange p))
          have hji : j ≠ i := fun h => (List.nodup_cons.mp hnod).1 (h ▸ hj)
          apply spinSupportedOn_mono' _ (embedSpinOp_supported (hNiDK j) (Ui j))
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨hNiDK j hx, Finset.disjoint_left.mp (hNiDisj j i hji) hx⟩
        let V_loc : SpinOp ((D \ K) \ N i) d := restrictSpinOp hd V_other
        have hV_emb : embedSpinOp Finset.sdiff_subset V_loc = V_other :=
          embedSpinOp_restrictSpinOp hd Finset.sdiff_subset hV_supp
        -- Both `mkDK f₁ b ξ` and `mkDK f₂ b ξ` have the SAME projection onto `(D \ K) \ N i`!
        let rest_b : SpinBasis ((D \ K) \ N i) d := restrictSpin Finset.sdiff_subset (mkDK f₁ b ξ)
        have hrest_eq : restrictSpin Finset.sdiff_subset (mkDK f₂ b ξ) = rest_b := by
          funext ⟨x, hx⟩
          have hxNNi : x ∉ N i := (Finset.mem_sdiff.mp hx).2
          simp only [rest_b, restrictSpin, mkDK, eDK, Equiv.coe_fn_symm_mk]
          by_cases hex : ∃ j : Fin p, x ∈ N j
          · rw [dif_pos hex, dif_pos hex]
            have hji : Classical.choose hex ≠ i := fun h => hxNNi (h ▸ Classical.choose_spec hex)
            rw [hagree _ hji]
          · rw [dif_neg hex, dif_neg hex]
        -- Expand `UN_DK * R_loc * UN_DKᴴ = V_other * (embed(Ui i) * R_loc * embed(Ui i)ᴴ) * V_otherᴴ`.
        have heval : ∀ (f : (j : Fin p) → Fin (ni j (α j))),
            restrictSpin Finset.sdiff_subset (mkDK f b ξ) = rest_b →
            (UN_DK * R_loc * UN_DKᴴ) (mkDK f b ξ) (mkDK f b ξ) =
              ∑ ζ₁ : SpinBasis ((D \ K) \ N i) d, ∑ ζ₂ : SpinBasis ((D \ K) \ N i) d,
                V_loc rest_b ζ₁ * NR i ζ₁ ζ₂ (α i) (b i) (b i) * star (V_loc rest_b ζ₂) := by
          intro f hf_rest
          have hη : restrictSpin (hNiDK i) (mkDK f b ξ) = (ei i).symm ⟨α i, (f i, b i)⟩ := by
            have := eDK.apply_symm_apply (fun j => (ei j).symm ⟨α j, (f j, b j)⟩, ξ)
            exact congrFun (congrArg Prod.fst this) i
          have hmk : mkDK f b ξ = mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) rest_b := by
            rw [← hη, ← hf_rest, mergeSpin_restrict]
          rw [hUN_fac, Matrix.conjTranspose_mul]
          have hM_eq : V_other * embedSpinOp (hNiDK i) (Ui i) * R_loc *
              ((embedSpinOp (hNiDK i) (Ui i))ᴴ * V_otherᴴ) =
              V_other * (embedSpinOp (hNiDK i) (Ui i) * R_loc * (embedSpinOp (hNiDK i) (Ui i))ᴴ) * V_otherᴴ := by
            simp only [Matrix.mul_assoc]
          rw [hM_eq, ← hV_emb, hmk]
          let M := embedSpinOp (hNiDK i) (Ui i) * R_loc * (embedSpinOp (hNiDK i) (Ui i))ᴴ
          have hM_entry : ∀ ζ₁ ζ₂ : SpinBasis ((D \ K) \ N i) d,
              M (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) ζ₁)
                (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) ζ₂) =
                NR i ζ₁ ζ₂ (α i) (b i) (b i) := by
            intro ζ₁ ζ₂
            have hnr := hNR i ζ₁ ζ₂ (α i) (α i) (f i) (b i) (f i) (b i)
            simp only [↓reduceDIte, ↓reduceIte] at hnr
            rw [← hnr]
            simp only [M, Matrix.mul_apply, embedSpinOp_conjTranspose]
            rw [← Equiv.sum_comp (spinBasisSplitEquiv (hNiDK i)).symm, Fintype.sum_prod_type]
            rw [Finset.sum_comm, Finset.sum_eq_single ζ₂]
            · apply Finset.sum_congr rfl; intro η₂ _
              congr 1
              · rw [← Equiv.sum_comp (spinBasisSplitEquiv (hNiDK i)).symm, Fintype.sum_prod_type]
                rw [Finset.sum_comm, Finset.sum_eq_single ζ₁]
                · apply Finset.sum_congr rfl; intro η₁ _
                  have hOut : ∀ z : ↥(D \ K), (z : Site) ∉ N i →
                      mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) ζ₁ z = mergeSpin η₁ ζ₁ z := by
                    intro z hz; simp [mergeSpin, hz]
                  change embedSpinOp (hNiDK i) (Ui i) (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) ζ₁)
                      (mergeSpin η₁ ζ₁) * R_loc (mergeSpin η₁ ζ₁) (mergeSpin η₂ ζ₂) = _
                  rw [embedSpinOp, if_pos hOut, restrictSpin_mergeSpin, restrictSpin_mergeSpin]
                · intro ζ' _ hne
                  apply Finset.sum_eq_zero; intro η₁ _
                  have hex : ∃ z : ↥((D \ K) \ N i), ζ₁ z ≠ ζ' z := by
                    by_contra h; push Not at h; exact hne (funext h).symm
                  obtain ⟨⟨z, hz⟩, hze⟩ := hex
                  have hzNN : z ∉ N i := (Finset.mem_sdiff.mp hz).2
                  have hOut : ¬ ∀ w : ↥(D \ K), (w : Site) ∉ N i →
                      mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) ζ₁ w = mergeSpin η₁ ζ' w := by
                    intro hall
                    have := hall ⟨z, (Finset.mem_sdiff.mp hz).1⟩ hzNN
                    simp only [mergeSpin, hzNN, ↓reduceIte] at this; exact hze this
                  change embedSpinOp (hNiDK i) (Ui i) (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) ζ₁)
                      (mergeSpin η₁ ζ') * _ = 0
                  rw [embedSpinOp, if_neg hOut, zero_mul]
                · intro h; exact False.elim (h (Finset.mem_univ _))
              · have hOut : ∀ z : ↥(D \ K), (z : Site) ∉ N i →
                    mergeSpin η₂ ζ₂ z = mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) ζ₂ z := by
                  intro z hz; simp [mergeSpin, hz]
                change embedSpinOp (hNiDK i) (Ui i)ᴴ (mergeSpin η₂ ζ₂)
                    (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) ζ₂) = _
                rw [embedSpinOp, if_pos hOut, restrictSpin_mergeSpin, restrictSpin_mergeSpin]
            · intro ζ' _ hne
              apply Finset.sum_eq_zero; intro η₂ _
              have hex : ∃ z : ↥((D \ K) \ N i), ζ' z ≠ ζ₂ z := by
                by_contra h; push Not at h; exact hne (funext h)
              obtain ⟨⟨z, hz⟩, hze⟩ := hex
              have hzNN : z ∉ N i := (Finset.mem_sdiff.mp hz).2
              have hOut : ¬ ∀ w : ↥(D \ K), (w : Site) ∉ N i →
                  mergeSpin η₂ ζ' w = mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) ζ₂ w := by
                intro hall
                have := hall ⟨z, (Finset.mem_sdiff.mp hz).1⟩ hzNN
                simp only [mergeSpin, hzNN, ↓reduceIte] at this; exact hze this
              change _ * embedSpinOp (hNiDK i) (Ui i)ᴴ (mergeSpin η₂ ζ')
                  (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) ζ₂) = 0
              rw [embedSpinOp, if_neg hOut, mul_zero]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          -- Now expand `embed V_loc * M * (embed V_loc)ᴴ` without unfolding `M`!
          have houter : (embedSpinOp Finset.sdiff_subset V_loc * M *
                (embedSpinOp Finset.sdiff_subset V_loc)ᴴ)
                (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) rest_b)
                (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) rest_b) =
              ∑ z : SpinBasis (D \ K) d,
                (∑ x : SpinBasis (D \ K) d,
                  embedSpinOp Finset.sdiff_subset V_loc (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) rest_b) x *
                    M x z) *
                embedSpinOp Finset.sdiff_subset V_locᴴ z
                  (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) rest_b) := by
            rw [embedSpinOp_conjTranspose, Matrix.mul_apply]
            apply Finset.sum_congr rfl; intro z _
            rw [Matrix.mul_apply]
          rw [houter]
          rw [← Equiv.sum_comp (spinBasisSplitEquiv (hNiDK i)).symm, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single ((ei i).symm ⟨α i, (f i, b i)⟩)]
          · have hL : ∀ ζ₂ : SpinBasis ((D \ K) \ N i) d,
                (∑ x : SpinBasis (D \ K) d,
                  embedSpinOp Finset.sdiff_subset V_loc (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) rest_b) x *
                    M x (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) ζ₂)) =
                ∑ ζ₁ : SpinBasis ((D \ K) \ N i) d,
                  V_loc rest_b ζ₁ * NR i ζ₁ ζ₂ (α i) (b i) (b i) := by
              intro ζ₂
              rw [← Equiv.sum_comp (spinBasisSplitEquiv (hNiDK i)).symm, Fintype.sum_prod_type]
              rw [Finset.sum_eq_single ((ei i).symm ⟨α i, (f i, b i)⟩)]
              · apply Finset.sum_congr rfl; intro ζ₁ _
                have hOut : ∀ z : ↥(D \ K), (z : Site) ∉ (D \ K) \ N i →
                    mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) rest_b z =
                      mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) ζ₁ z := by
                  intro z hz; have hzN : (z : Site) ∈ N i := by
                    by_contra h; exact hz (Finset.mem_sdiff.mpr ⟨z.2, h⟩)
                  simp [mergeSpin, hzN]
                have hr1 : restrictSpin Finset.sdiff_subset (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) rest_b) = rest_b := by
                  funext ⟨z, hz⟩; have hzNN : z ∉ N i := (Finset.mem_sdiff.mp hz).2
                  simp [restrictSpin, mergeSpin, hzNN]
                have hr2 : restrictSpin Finset.sdiff_subset (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) ζ₁) = ζ₁ := by
                  funext ⟨z, hz⟩; have hzNN : z ∉ N i := (Finset.mem_sdiff.mp hz).2
                  simp [restrictSpin, mergeSpin, hzNN]
                change embedSpinOp Finset.sdiff_subset V_loc (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) rest_b)
                    (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) ζ₁) *
                    M (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) ζ₁)
                      (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) ζ₂) = _
                rw [embedSpinOp, if_pos hOut, hr1, hr2, hM_entry ζ₁ ζ₂]
              · intro η' _ hne
                apply Finset.sum_eq_zero; intro ζ₁ _
                have hex : ∃ z : N i, ((ei i).symm ⟨α i, (f i, b i)⟩) z ≠ η' z := by
                  by_contra h; push Not at h; exact hne (funext h).symm
                obtain ⟨⟨z, hzN⟩, hze⟩ := hex
                have hOut : ¬ ∀ w : ↥(D \ K), (w : Site) ∉ (D \ K) \ N i →
                    mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) rest_b w = mergeSpin η' ζ₁ w := by
                  intro hall
                  have hznot : z ∉ (D \ K) \ N i := fun h => (Finset.mem_sdiff.mp h).2 hzN
                  have := hall ⟨z, hNiDK i hzN⟩ hznot
                  simp only [mergeSpin, hzN, ↓reduceIte] at this; exact hze this
                change embedSpinOp Finset.sdiff_subset V_loc (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) rest_b)
                    (mergeSpin η' ζ₁) * _ = 0
                rw [embedSpinOp, if_neg hOut, zero_mul]
              · intro h; exact False.elim (h (Finset.mem_univ _))
            have hR : ∀ ζ₂ : SpinBasis ((D \ K) \ N i) d,
                embedSpinOp Finset.sdiff_subset V_locᴴ
                  (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) ζ₂)
                  (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) rest_b) =
                  star (V_loc rest_b ζ₂) := by
              intro ζ₂
              have hOut : ∀ z : ↥(D \ K), (z : Site) ∉ (D \ K) \ N i →
                  mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) ζ₂ z =
                    mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) rest_b z := by
                intro z hz; have hzN : (z : Site) ∈ N i := by
                  by_contra h; exact hz (Finset.mem_sdiff.mpr ⟨z.2, h⟩)
                simp [mergeSpin, hzN]
              have hr1 : restrictSpin Finset.sdiff_subset (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) ζ₂) = ζ₂ := by
                funext ⟨z, hz⟩; have hzNN : z ∉ N i := (Finset.mem_sdiff.mp hz).2
                simp [restrictSpin, mergeSpin, hzNN]
              have hr2 : restrictSpin Finset.sdiff_subset (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) rest_b) = rest_b := by
                funext ⟨z, hz⟩; have hzNN : z ∉ N i := (Finset.mem_sdiff.mp hz).2
                simp [restrictSpin, mergeSpin, hzNN]
              rw [embedSpinOp, if_pos hOut, hr1, hr2, Matrix.conjTranspose_apply]
            have hsum_eq :
                (∑ ζ₂ : SpinBasis ((D \ K) \ N i) d,
                  (∑ x : SpinBasis (D \ K) d,
                    embedSpinOp Finset.sdiff_subset V_loc (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) rest_b) x *
                      M x ((spinBasisSplitEquiv (hNiDK i)).symm ((ei i).symm ⟨α i, (f i, b i)⟩, ζ₂))) *
                  embedSpinOp Finset.sdiff_subset V_locᴴ
                    ((spinBasisSplitEquiv (hNiDK i)).symm ((ei i).symm ⟨α i, (f i, b i)⟩, ζ₂))
                    (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) rest_b)) =
                ∑ ζ₂ : SpinBasis ((D \ K) \ N i) d, ∑ ζ₁ : SpinBasis ((D \ K) \ N i) d,
                  V_loc rest_b ζ₁ * NR i ζ₁ ζ₂ (α i) (b i) (b i) * star (V_loc rest_b ζ₂) := by
              apply Finset.sum_congr rfl; intro ζ₂ _
              change (∑ x : SpinBasis (D \ K) d,
                  embedSpinOp Finset.sdiff_subset V_loc (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) rest_b) x *
                    M x (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) ζ₂)) *
                embedSpinOp Finset.sdiff_subset V_locᴴ
                  (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) ζ₂)
                  (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) rest_b) = _
              rw [hL ζ₂, hR ζ₂, Finset.sum_mul]
            rw [hsum_eq, Finset.sum_comm]
          · intro η' _ hne
            apply Finset.sum_eq_zero; intro ζ₂ _
            have hex : ∃ z : N i, η' z ≠ ((ei i).symm ⟨α i, (f i, b i)⟩) z := by
              by_contra h; push Not at h; exact hne (funext h)
            obtain ⟨⟨z, hzN⟩, hze⟩ := hex
            have hOut : ¬ ∀ w : ↥(D \ K), (w : Site) ∉ (D \ K) \ N i →
                mergeSpin η' ζ₂ w = mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) rest_b w := by
              intro hall
              have hznot : z ∉ (D \ K) \ N i := fun h => (Finset.mem_sdiff.mp h).2 hzN
              have := hall ⟨z, hNiDK i hzN⟩ hznot
              simp only [mergeSpin, hzN, ↓reduceIte] at this; exact hze this
            change _ * embedSpinOp Finset.sdiff_subset V_locᴴ (mergeSpin η' ζ₂)
                (mergeSpin ((ei i).symm ⟨α i, (f i, b i)⟩) rest_b) = 0
            rw [embedSpinOp, if_neg hOut, mul_zero]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [heval f₁ rfl, heval f₂ hrest_eq]
      -- Compute the nonnegative real scalar `c_α := (∑ b, ∑ ξ, R_diagT b ξ).re`.
      let c_α_c : ℂ := ∑ b : (i : Fin p) → Fin (mi i (α i)), ∑ ξ : SpinBasis E_rem d, R_diagT b ξ
      have hc_α_nn : 0 ≤ c_α_c.re ∧ c_α_c.im = 0 := by
        have hpos : (UN_DK * R_loc * UN_DKᴴ).PosSemidef := by
          have h := (restrictSpinOp_posSemidef hd Finset.sdiff_subset hR_pos).conjTranspose_mul_mul_same UN_DKᴴ
          simpa only [Matrix.conjTranspose_conjTranspose] using h
        constructor
        · simp only [c_α_c, Complex.re_sum]
          apply Finset.sum_nonneg; intro b _
          apply Finset.sum_nonneg; intro ξ _
          have h := hpos.re_dotProduct_nonneg (Pi.single (mkDK a₀ b ξ) (1 : ℂ))
          have hval : (star (Pi.single (mkDK a₀ b ξ) (1 : ℂ)) ⬝ᵥ
              ((UN_DK * R_loc * UN_DKᴴ) *ᵥ Pi.single (mkDK a₀ b ξ) (1 : ℂ))).re = (R_diagT b ξ).re := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, R_diagT]
            rw [Finset.sum_eq_single (mkDK a₀ b ξ)]
            · rw [Finset.sum_eq_single (mkDK a₀ b ξ)]
              · simp
              · intro x _ hne; simp [Pi.single_eq_of_ne hne]
              · intro h'; exact False.elim (h' (Finset.mem_univ _))
            · intro x _ hne; simp [Pi.single_eq_of_ne hne]
            · intro h'; exact False.elim (h' (Finset.mem_univ _))
          rw [RCLike.re_to_complex] at h
          rw [hval] at h; exact h
        · simp only [c_α_c, Complex.im_sum]
          apply Finset.sum_eq_zero; intro b _
          apply Finset.sum_eq_zero; intro ξ _
          have hconj : star (R_diagT b ξ) = R_diagT b ξ :=
            congrFun (congrFun hpos.isHermitian.eq (mkDK a₀ b ξ)) (mkDK a₀ b ξ)
          exact Complex.conj_eq_iff_im.mp hconj
      let i0 : Fin p := ⟨0, hp⟩
      let σ : (i : Fin p) → SpinOp (Ki i) d := fun i =>
        if i = i0 then (c_α_c.re : ℂ) • sigmaT i else sigmaT i
      refine ⟨σ, fun i => ?_, ?_⟩
      · by_cases hi : i = i0
        · simp only [σ, if_pos hi]; exact (hsigmaT_pos i).smul (complex_ofReal_nonneg_b1 hc_α_nn.1)
        · simp only [σ, if_neg hi]; exact hsigmaT_pos i
      · -- Compute `partialTraceSpin (wα α) = partialTraceSpin (U_emb * wα α * U_embᴴ)`.
        rw [← partialTraceSpin_conj_unitary_outside hKD UN_DK hUN_DK_unit (wα α)]
        change partialTraceSpin (U_emb * wα α * U_embᴴ) = prodSpinContacts hKsub σ
        have hUwU : U_emb * wα α * U_embᴴ =
            (U_emb * P_tot α * U_embᴴ) *
            ((List.finRange p).foldr (fun i acc => (U_emb * A i * U_embᴴ) * acc) 1) *
            (U_emb * R * U_embᴴ) *
            (U_emb * P_tot α * U_embᴴ) := by
          have hfold : ∀ l : List (Fin p),
              U_emb * (l.foldr (fun i acc => A i * acc) 1) * U_embᴴ =
                l.foldr (fun i acc => (U_emb * A i * U_embᴴ) * acc) 1 := by
            intro l; induction l with
            | nil => simp [hU_emb_UU']
            | cons i xs ih =>
              simp only [List.foldr_cons, ← ih]
              calc U_emb * (A i * xs.foldr (fun j acc => A j * acc) 1) * U_embᴴ
                  = U_emb * A i * (U_embᴴ * U_emb) * xs.foldr (fun j acc => A j * acc) 1 * U_embᴴ := by
                      rw [hU_emb_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                _ = (U_emb * A i * U_embᴴ) * (U_emb * xs.foldr (fun j acc => A j * acc) 1 * U_embᴴ) := by
                      simp only [Matrix.mul_assoc]
          simp only [wα, ω]
          calc U_emb * (P_tot α * ((List.finRange p).foldr (fun i acc => A i * acc) 1 * R) * P_tot α) * U_embᴴ
              = (U_emb * P_tot α * U_embᴴ) *
                (U_emb * (List.finRange p).foldr (fun i acc => A i * acc) 1 * U_embᴴ) *
                (U_emb * R * U_embᴴ) * (U_emb * P_tot α * U_embᴴ) := by
                  simp only [Matrix.mul_assoc]
                  rw [← Matrix.mul_assoc U_embᴴ U_emb, hU_emb_unit, Matrix.one_mul]
                  rw [← Matrix.mul_assoc U_embᴴ U_emb, hU_emb_unit, Matrix.one_mul]
                  rw [← Matrix.mul_assoc U_embᴴ U_emb, hU_emb_unit, Matrix.one_mul]
            _ = _ := by rw [hfold]
        -- Helper: diagonal projector `(U_emb * P_tot α * U_embᴴ)` entry formula!
        have hP_diag_entry : ∀ s t : SpinBasis D d,
            (U_emb * P_tot α * U_embᴴ) s t =
              if s = t ∧ ∀ i : Fin p, (ei i (restrictSpin (hNiD i) s)).1 = α i then 1 else 0 := by
          intro s t
          rw [hU_Ptot α]
          suffices hgen : ∀ l : List (Fin p), l.Nodup → ∀ s t : SpinBasis D d,
              (l.foldr (fun i acc => embedSpinOp (hNiD i) (diagProj i (α i)) * acc) 1) s t =
                if s = t ∧ ∀ i ∈ l, (ei i (restrictSpin (hNiD i) s)).1 = α i then 1 else 0 by
            simpa [List.mem_finRange] using hgen (List.finRange p) (List.nodup_finRange p) s t
          intro l
          induction l with
          | nil =>
            intro _ s t; simp [Matrix.one_apply]
          | cons i xs ih =>
            intro hnod s t
            obtain ⟨_, hxs⟩ := List.nodup_cons.mp hnod
            simp only [List.foldr_cons, Matrix.mul_apply]
            have hdiag : ∀ x y : SpinBasis D d,
                embedSpinOp (hNiD i) (diagProj i (α i)) x y =
                  if x = y ∧ (ei i (restrictSpin (hNiD i) x)).1 = α i then 1 else 0 := by
              intro x y
              simp only [embedSpinOp, diagProj, Matrix.diagonal_apply]
              by_cases hxy : x = y
              · subst hxy; simp
              · have hzero : ¬ (∀ z : D, (z : Site) ∉ N i → x z = y z) ∨
                    restrictSpin (hNiD i) x ≠ restrictSpin (hNiD i) y := by
                  by_contra h; push Not at h
                  apply hxy; funext z
                  by_cases hz : (z : Site) ∈ N i
                  · exact congrFun h.2 ⟨z.1, hz⟩
                  · exact h.1 z hz
                rcases hzero with h1 | h2
                · rw [if_neg h1, if_neg (fun h => hxy h.1)]
                · by_cases h1 : ∀ z : D, (z : Site) ∉ N i → x z = y z
                  · rw [if_pos h1, if_neg h2, if_neg (fun h => hxy h.1)]
                  · rw [if_neg h1, if_neg (fun h => hxy h.1)]
            simp_rw [hdiag, ih hxs]
            rw [Finset.sum_eq_single s]
            · by_cases hst : s = t
              · subst hst
                by_cases h1 : (ei i (restrictSpin (hNiD i) s)).1 = α i <;>
                  by_cases h2 : ∀ j ∈ xs, (ei j (restrictSpin (hNiD j) s)).1 = α j <;>
                  simp [h1, h2]
              · simp [hst]
            · intro x _ hne; simp [Ne.symm hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
        -- Helper: `(U_emb * A_prod * U_embᴴ)` entry on sector `α`!
        have hA_entry : ∀ (i : Fin p) (s t : SpinBasis D d)
            (hs : (ei i (restrictSpin (hNiD i) s)).1 = α i)
            (ht : (ei i (restrictSpin (hNiD i) t)).1 = α i),
            (U_emb * A i * U_embᴴ) s t =
              if (∀ x : D, (x : Site) ∉ cell i → s x = t x) ∧
                 (ei i (restrictSpin (hNiD i) s)).2.2 = hs ▸ (ht ▸ (ei i (restrictSpin (hNiD i) t)).2.2) then
                MA i (restrictSpin (Finset.Subset.trans (hKiCell i) (hCellD i)) s)
                     (restrictSpin (Finset.Subset.trans (hKiCell i) (hCellD i)) t)
                     (α i) (hs ▸ (ei i (restrictSpin (hNiD i) s)).2.1)
                     (ht ▸ (ei i (restrictSpin (hNiD i) t)).2.1)
              else 0 := by
          intro i s t hs ht
          rw [hU_A_local i]
          -- Express `U_emb_i * A i * U_emb_iᴴ = embed (hCellD i) (embed (hNiSubCell i) (Ui i) * Ai_loc i * ...)`
          have hlift : embedSpinOp (hNiD i) (Ui i) = embedSpinOp (hCellD i) (embedSpinOp (hNiSubCell i) (Ui i)) := by
            ext x y; simp only [embedSpinOp]
            by_cases h1 : ∀ z : D, (z : Site) ∉ N i → x z = y z
            · have hC : ∀ z : D, (z : Site) ∉ cell i → x z = y z := fun z hz => h1 z fun h => hz (hNiSubCell i h)
              have hCN : ∀ z : cell i, (z : Site) ∉ N i → restrictSpin (hCellD i) x z = restrictSpin (hCellD i) y z :=
                fun z hz => h1 ⟨z.1, hCellD i z.2⟩ hz
              rw [if_pos h1, if_pos hC, if_pos hCN]; rfl
            · rw [if_neg h1]
              by_cases hC : ∀ z : D, (z : Site) ∉ cell i → x z = y z
              · rw [if_pos hC]
                have hCN : ¬ ∀ z : cell i, (z : Site) ∉ N i → restrictSpin (hCellD i) x z = restrictSpin (hCellD i) y z := by
                  intro hall; apply h1; intro z hzNN
                  by_cases hzC : (z : Site) ∈ cell i
                  · exact hall ⟨z.1, hzC⟩ hzNN
                  · exact hC z hzC
                rw [if_neg hCN]
              · rw [if_neg hC]
          rw [hlift, ← embedSpinOp_restrictSpinOp hd (hCellD i) (hA_supp i),
            embedSpinOp_conjTranspose, ← embedSpinOp_mul, ← embedSpinOp_mul]
          simp only [embedSpinOp]
          by_cases hOut : ∀ x : D, (x : Site) ∉ cell i → s x = t x
          · rw [if_pos hOut]
            -- Evaluate on `cell i` using `hMA`!
            set a₁ : Fin (ni i (α i)) := hs ▸ (ei i (restrictSpin (hNiD i) s)).2.1
            set b₁ : Fin (mi i (α i)) := hs ▸ (ei i (restrictSpin (hNiD i) s)).2.2
            set a₂ : Fin (ni i (α i)) := ht ▸ (ei i (restrictSpin (hNiD i) t)).2.1
            set b₂ : Fin (mi i (α i)) := ht ▸ (ei i (restrictSpin (hNiD i) t)).2.2
            have haux_sig : ∀ (x : Σ β : Fin (ki i), Fin (ni i β) × Fin (mi i β)) (hx : x.1 = α i),
                x = ⟨α i, (hx ▸ x.2.1, hx ▸ x.2.2)⟩ := by
              rintro ⟨β, a, b⟩ hx; dsimp only at hx; subst hx; rfl
            have he1 : restrictSpin (hNiD i) s = (ei i).symm ⟨α i, (a₁, b₁)⟩ := by
              apply (ei i).injective; rw [Equiv.apply_symm_apply]
              exact haux_sig _ hs
            have he2 : restrictSpin (hNiD i) t = (ei i).symm ⟨α i, (a₂, b₂)⟩ := by
              apply (ei i).injective; rw [Equiv.apply_symm_apply]
              exact haux_sig _ ht
            have hr_s : restrictSpin (hCellD i) s =
                mergeSpin (restrictSpin (Finset.Subset.trans (hKiCell i) (hCellD i)) s)
                  ((ei i).symm ⟨α i, (a₁, b₁)⟩) := by
              funext ⟨z, hzC⟩
              by_cases hzK : z ∈ Ki i
              · simp [restrictSpin, mergeSpin, hzK]
              · have hzN : z ∈ N i := Finset.mem_sdiff.mpr ⟨hzC, hzK⟩
                have := congrFun he1 ⟨z, hzN⟩
                simpa [restrictSpin, mergeSpin, hzK] using this
            have hr_t : restrictSpin (hCellD i) t =
                mergeSpin (restrictSpin (Finset.Subset.trans (hKiCell i) (hCellD i)) t)
                  ((ei i).symm ⟨α i, (a₂, b₂)⟩) := by
              funext ⟨z, hzC⟩
              by_cases hzK : z ∈ Ki i
              · simp [restrictSpin, mergeSpin, hzK]
              · have hzN : z ∈ N i := Finset.mem_sdiff.mpr ⟨hzC, hzK⟩
                have := congrFun he2 ⟨z, hzN⟩
                simpa [restrictSpin, mergeSpin, hzK] using this
            rw [hr_s, hr_t]
            set σs := restrictSpin (Finset.Subset.trans (hKiCell i) (hCellD i)) s
            set τt := restrictSpin (Finset.Subset.trans (hKiCell i) (hCellD i)) t
            have hMA_eq := hMA i σs τt (α i) (α i) a₁ b₁ a₂ b₂
            simp only [↓reduceDIte] at hMA_eq
            have hcalc : (embedSpinOp (hNiSubCell i) (Ui i) * Ai_loc i *
                (embedSpinOp (hNiSubCell i) (Ui i))ᴴ)
                  (mergeSpin σs ((ei i).symm ⟨α i, (a₁, b₁)⟩))
                  (mergeSpin τt ((ei i).symm ⟨α i, (a₂, b₂)⟩)) =
                (Ui i * coeffA i σs τt * (Ui i)ᴴ)
                  ((ei i).symm ⟨α i, (a₁, b₁)⟩) ((ei i).symm ⟨α i, (a₂, b₂)⟩) := by
              simp only [Matrix.mul_apply, embedSpinOp_conjTranspose]
              rw [← Equiv.sum_comp (spinBasisSplitEquiv (hKiCell i)).symm, Fintype.sum_prod_type]
              rw [Finset.sum_eq_single τt]
              · apply Finset.sum_congr rfl; intro η₂ _
                congr 1
                · rw [← Equiv.sum_comp (spinBasisSplitEquiv (hKiCell i)).symm, Fintype.sum_prod_type]
                  rw [Finset.sum_eq_single σs]
                  · apply Finset.sum_congr rfl; intro η₁ _
                    have hO : ∀ z : cell i, (z : Site) ∉ N i →
                        mergeSpin σs ((ei i).symm ⟨α i, (a₁, b₁)⟩) z = mergeSpin σs η₁ z := by
                      intro z hz; have hzK : (z : Site) ∈ Ki i := by
                        by_contra h; exact hz (Finset.mem_sdiff.mpr ⟨z.2, h⟩)
                      simp [mergeSpin, hzK]
                    have hr1 : restrictSpin (hNiSubCell i) (mergeSpin σs ((ei i).symm ⟨α i, (a₁, b₁)⟩)) =
                        (ei i).symm ⟨α i, (a₁, b₁)⟩ := by
                      funext ⟨z, hz⟩; have hzNK : z ∉ Ki i := (Finset.mem_sdiff.mp hz).2
                      simp [restrictSpin, mergeSpin, hzNK]
                    have hr2 : restrictSpin (hNiSubCell i) (mergeSpin σs η₁) = η₁ := by
                      funext ⟨z, hz⟩; have hzNK : z ∉ Ki i := (Finset.mem_sdiff.mp hz).2
                      simp [restrictSpin, mergeSpin, hzNK]
                    change embedSpinOp (hNiSubCell i) (Ui i) (mergeSpin σs ((ei i).symm ⟨α i, (a₁, b₁)⟩))
                        (mergeSpin σs η₁) * Ai_loc i (mergeSpin σs η₁) (mergeSpin τt η₂) = _
                    rw [embedSpinOp, if_pos hO, hr1, hr2]
                  · intro s' _ hne
                    apply Finset.sum_eq_zero; intro η₁ _
                    have hex : ∃ z : Ki i, σs z ≠ s' z := by
                      by_contra h; push Not at h; exact hne (funext h).symm
                    obtain ⟨⟨z, hzK⟩, hze⟩ := hex
                    have hO : ¬ ∀ w : cell i, (w : Site) ∉ N i →
                        mergeSpin σs ((ei i).symm ⟨α i, (a₁, b₁)⟩) w = mergeSpin s' η₁ w := by
                      intro hall; have hzNN : z ∉ N i := fun h => (Finset.mem_sdiff.mp h).2 hzK
                      have := hall ⟨z, hKiCell i hzK⟩ hzNN
                      simp only [mergeSpin, hzK, ↓reduceIte] at this; exact hze this
                    change embedSpinOp (hNiSubCell i) (Ui i) (mergeSpin σs ((ei i).symm ⟨α i, (a₁, b₁)⟩))
                        (mergeSpin s' η₁) * _ = 0
                    rw [embedSpinOp, if_neg hO, zero_mul]
                  · intro h; exact False.elim (h (Finset.mem_univ _))
                · have hO : ∀ z : cell i, (z : Site) ∉ N i →
                      mergeSpin τt η₂ z = mergeSpin τt ((ei i).symm ⟨α i, (a₂, b₂)⟩) z := by
                    intro z hz; have hzK : (z : Site) ∈ Ki i := by
                      by_contra h; exact hz (Finset.mem_sdiff.mpr ⟨z.2, h⟩)
                    simp [mergeSpin, hzK]
                  have hr1 : restrictSpin (hNiSubCell i) (mergeSpin τt η₂) = η₂ := by
                    funext ⟨z, hz⟩; have hzNK : z ∉ Ki i := (Finset.mem_sdiff.mp hz).2
                    simp [restrictSpin, mergeSpin, hzNK]
                  have hr2 : restrictSpin (hNiSubCell i) (mergeSpin τt ((ei i).symm ⟨α i, (a₂, b₂)⟩)) =
                      (ei i).symm ⟨α i, (a₂, b₂)⟩ := by
                    funext ⟨z, hz⟩; have hzNK : z ∉ Ki i := (Finset.mem_sdiff.mp hz).2
                    simp [restrictSpin, mergeSpin, hzNK]
                  change embedSpinOp (hNiSubCell i) (Ui i)ᴴ (mergeSpin τt η₂)
                      (mergeSpin τt ((ei i).symm ⟨α i, (a₂, b₂)⟩)) = _
                  rw [embedSpinOp, if_pos hO, hr1, hr2]
              · intro t' _ hne
                apply Finset.sum_eq_zero; intro η₂ _
                have hex : ∃ z : Ki i, t' z ≠ τt z := by
                  by_contra h; push Not at h; exact hne (funext h)
                obtain ⟨⟨z, hzK⟩, hze⟩ := hex
                have hO : ¬ ∀ w : cell i, (w : Site) ∉ N i →
                    mergeSpin t' η₂ w = mergeSpin τt ((ei i).symm ⟨α i, (a₂, b₂)⟩) w := by
                  intro hall; have hzNN : z ∉ N i := fun h => (Finset.mem_sdiff.mp h).2 hzK
                  have := hall ⟨z, hKiCell i hzK⟩ hzNN
                  simp only [mergeSpin, hzK, ↓reduceIte] at this; exact hze this
                change _ * embedSpinOp (hNiSubCell i) (Ui i)ᴴ (mergeSpin t' η₂)
                    (mergeSpin τt ((ei i).symm ⟨α i, (a₂, b₂)⟩)) = 0
                rw [embedSpinOp, if_neg hO, mul_zero]
              · intro h; exact False.elim (h (Finset.mem_univ _))
            rw [hcalc, hMA_eq]
            have hb_iff : (b₁ = b₂) ↔
                ((ei i (restrictSpin (hNiD i) s)).2.2 = hs ▸ (ht ▸ (ei i (restrictSpin (hNiD i) t)).2.2)) := by
              have haux_b : ∀ (x y : Σ β : Fin (ki i), Fin (ni i β) × Fin (mi i β))
                  (hx : x.1 = α i) (hy : y.1 = α i),
                  ((hx ▸ x.2.2) = (hy ▸ y.2.2)) ↔ (x.2.2 = hx ▸ (hy ▸ y.2.2)) := by
                rintro ⟨β₁, a₁', b₁'⟩ ⟨β₂, a₂', b₂'⟩ hx hy
                dsimp only at hx hy; subst hx; subst hy; rfl
              exact haux_b _ _ hs ht
            by_cases hb : b₁ = b₂
            · rw [if_pos hb, if_pos ⟨hOut, hb_iff.mp hb⟩]
            · rw [if_neg hb, if_neg (fun h => hb (hb_iff.mpr h.2))]
          · rw [if_neg hOut, if_neg (fun h => hOut h.1)]
        -- Now evaluate `partialTraceSpin (U_emb * wα α * U_embᴴ)` entry by entry!
        ext σ_K τ_K
        rw [prodSpinContacts_apply_of_partition hKsub rfl hKiDisj σ σ_K τ_K]
        simp only [partialTraceSpin, hUwU]
        -- Reindex `η : SpinBasis (D \ K) d` via `eDK` and `ei i`!
        let eSecDK : SpinBasis (D \ K) d ≃
            ((i : Fin p) → Σ β : Fin (ki i), Fin (ni i β) × Fin (mi i β)) × SpinBasis E_rem d :=
          eDK.trans (Equiv.prodCongr (Equiv.piCongrRight ei) (Equiv.refl _))
        rw [← Equiv.sum_comp eSecDK.symm, Fintype.sum_prod_type]
        -- Only `η` with `∀ i, (η_i).1 = α i` survive the outer projectors `U_emb * P_tot α * U_embᴴ`!
        let goodSec : (((i : Fin p) → Σ β : Fin (ki i), Fin (ni i β) × Fin (mi i β))) → Prop :=
          fun q => ∀ i : Fin p, (q i).1 = α i
        let mkQ : ((i : Fin p) → Fin (ni i (α i))) → ((i : Fin p) → Fin (mi i (α i))) →
            ((i : Fin p) → Σ β : Fin (ki i), Fin (ni i β) × Fin (mi i β)) :=
          fun a b i => ⟨α i, (a i, b i)⟩
        have hsum_restrict :
            ∑ q : (i : Fin p) → Σ β : Fin (ki i), Fin (ni i β) × Fin (mi i β),
              ∑ ξ : SpinBasis E_rem d,
                ((U_emb * P_tot α * U_embᴴ) *
                 (List.finRange p).foldr (fun i acc => (U_emb * A i * U_embᴴ) * acc) 1 *
                 (U_emb * R * U_embᴴ) *
                 (U_emb * P_tot α * U_embᴴ))
                  (mergeSpin σ_K (eSecDK.symm (q, ξ)))
                  (mergeSpin τ_K (eSecDK.symm (q, ξ))) =
            ∑ a : (i : Fin p) → Fin (ni i (α i)),
              ∑ b : (i : Fin p) → Fin (mi i (α i)),
                ∑ ξ : SpinBasis E_rem d,
                  (((List.finRange p).foldr (fun i acc => (U_emb * A i * U_embᴴ) * acc) 1) *
                   (U_emb * R * U_embᴴ))
                    (mergeSpin σ_K (mkDK a b ξ))
                    (mergeSpin τ_K (mkDK a b ξ)) := by
          -- First simplify outer `U_emb * P_tot α * U_embᴴ` on the LHS.
          have hP_eval : ∀ (q : (i : Fin p) → Σ β : Fin (ki i), Fin (ni i β) × Fin (mi i β))
              (ξ : SpinBasis E_rem d),
              ((U_emb * P_tot α * U_embᴴ) *
               (List.finRange p).foldr (fun i acc => (U_emb * A i * U_embᴴ) * acc) 1 *
               (U_emb * R * U_embᴴ) *
               (U_emb * P_tot α * U_embᴴ))
                (mergeSpin σ_K (eSecDK.symm (q, ξ)))
                (mergeSpin τ_K (eSecDK.symm (q, ξ))) =
              if goodSec q then
                (((List.finRange p).foldr (fun i acc => (U_emb * A i * U_embᴴ) * acc) 1) *
                 (U_emb * R * U_embᴴ))
                  (mergeSpin σ_K (eSecDK.symm (q, ξ)))
                  (mergeSpin τ_K (eSecDK.symm (q, ξ)))
              else 0 := by
            intro q ξ
            let M := ((List.finRange p).foldr (fun i acc => (U_emb * A i * U_embᴴ) * acc) 1) *
              (U_emb * R * U_embᴴ)
            have hassoc : (U_emb * P_tot α * U_embᴴ) *
                (List.finRange p).foldr (fun i acc => (U_emb * A i * U_embᴴ) * acc) 1 *
                (U_emb * R * U_embᴴ) * (U_emb * P_tot α * U_embᴴ) =
                (U_emb * P_tot α * U_embᴴ) * M * (U_emb * P_tot α * U_embᴴ) := by
              simp only [M, Matrix.mul_assoc]
            rw [hassoc]
            have hmul_out : ((U_emb * P_tot α * U_embᴴ) * M * (U_emb * P_tot α * U_embᴴ))
                  (mergeSpin σ_K (eSecDK.symm (q, ξ))) (mergeSpin τ_K (eSecDK.symm (q, ξ))) =
                ∑ y : SpinBasis D d,
                  (∑ x : SpinBasis D d,
                    (U_emb * P_tot α * U_embᴴ) (mergeSpin σ_K (eSecDK.symm (q, ξ))) x * M x y) *
                  (U_emb * P_tot α * U_embᴴ) y (mergeSpin τ_K (eSecDK.symm (q, ξ))) := by
              rw [Matrix.mul_apply]; apply Finset.sum_congr rfl; intro y _; rw [Matrix.mul_apply]
            rw [hmul_out]
            simp_rw [hP_diag_entry]
            have hsec_eq : ∀ s : SpinBasis K d,
                (∀ i : Fin p, (ei i (restrictSpin (hNiD i) (mergeSpin s (eSecDK.symm (q, ξ))))).1 = α i) ↔
                  goodSec q := by
              intro s
              have hr : ∀ i : Fin p, restrictSpin (hNiD i) (mergeSpin s (eSecDK.symm (q, ξ))) = (ei i).symm (q i) := by
                intro i
                have h1 : restrictSpin (hNiD i) (mergeSpin s (eSecDK.symm (q, ξ))) =
                    restrictSpin (hNiDK i) (eSecDK.symm (q, ξ)) := by
                  funext ⟨z, hz⟩; have hzNK : z ∉ K := (Finset.mem_sdiff.mp (hNiDK i hz)).2
                  simp [restrictSpin, mergeSpin, hzNK]
                rw [h1]
                have h2 := eDK.apply_symm_apply (fun j => (ei j).symm (q j), ξ)
                exact congrFun (congrArg Prod.fst h2) i
              simp [goodSec, hr]
            rw [Finset.sum_eq_single (mergeSpin τ_K (eSecDK.symm (q, ξ)))]
            · rw [Finset.sum_eq_single (mergeSpin σ_K (eSecDK.symm (q, ξ)))]
              · by_cases hgq : goodSec q <;> simp [hsec_eq, hgq, M]
              · intro x _ hne; simp [Ne.symm hne]
              · intro h; exact False.elim (h (Finset.mem_univ _))
            · intro y _ hne; simp [hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          simp_rw [hP_eval]
          -- Reindex `{q | goodSec q}` via `mkQ`!
          have hmkQ_inj : Function.Injective (fun ab : (((i : Fin p) → Fin (ni i (α i))) ×
              ((i : Fin p) → Fin (mi i (α i)))) => mkQ ab.1 ab.2) := by
            intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
            have ha : a₁ = a₂ := funext fun i => by
              have h := congrFun heq i
              simp only [mkQ, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at h
              exact h.1
            have hb : b₁ = b₂ := funext fun i => by
              have h := congrFun heq i
              simp only [mkQ, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at h
              exact h.2
            exact Prod.ext ha hb
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun ab :
              (((i : Fin p) → Fin (ni i (α i))) × ((i : Fin p) → Fin (mi i (α i)))) => mkQ ab.1 ab.2))]
          · rw [Finset.sum_image (fun x _ y _ h => hmkQ_inj h), Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro ξ _
            have hgood : goodSec (mkQ a b) := fun _ => rfl
            rw [if_pos hgood]
            rfl
          · intro q _ hnot
            apply Finset.sum_eq_zero; intro ξ _
            have hng : ¬ goodSec q := by
              intro hg; apply hnot
              refine Finset.mem_image.mpr ⟨(fun i => hg i ▸ (q i).2.1, fun i => hg i ▸ (q i).2.2),
                Finset.mem_univ _, ?_⟩
              funext i
              have haux_q : ∀ (x : Σ β : Fin (ki i), Fin (ni i β) × Fin (mi i β)) (hx : x.1 = α i),
                  ⟨α i, (hx ▸ x.2.1, hx ▸ x.2.2)⟩ = x := by
                rintro ⟨β, a, b⟩ hx; dsimp only at hx; subst hx; rfl
              exact haux_q (q i) (hg i)
            rw [if_neg hng]
        rw [hsum_restrict]
        -- NOW THE MAGIC STEP: Evaluate `((∏_i Ã_i) * R̃) (merge σ_K (mkDK a b ξ)) (merge τ_K (mkDK a b ξ))`!
        have hterm_fac : ∀ (a : (i : Fin p) → Fin (ni i (α i)))
            (b : (i : Fin p) → Fin (mi i (α i))) (ξ : SpinBasis E_rem d),
            (((List.finRange p).foldr (fun i acc => (U_emb * A i * U_embᴴ) * acc) 1) *
             (U_emb * R * U_embᴴ))
              (mergeSpin σ_K (mkDK a b ξ))
              (mergeSpin τ_K (mkDK a b ξ)) =
            (∏ i : Fin p, MA i (restrictSpin (hKsub i) σ_K) (restrictSpin (hKsub i) τ_K) (α i) (a i) (a i)) *
              R_diagT b ξ := by
          intro a b ξ
          -- First compute `(List.finRange p).foldr (fun i acc => (U_emb * A i * U_embᴴ) * acc) 1`
          -- from `mergeSpin σ_K (mkDK a b ξ)` to ANY `γ : SpinBasis D d`!
          -- Better: compute `((∏_i Ã_i) * R̃)` directly via `Matrix.mul_apply`!
          rw [Matrix.mul_apply]
          -- Note `U_emb * R * U_embᴴ = embedSpinOp Finset.sdiff_subset (UN_DK * R_loc * UN_DKᴴ)`!
          have hUR_emb : U_emb * R * U_embᴴ = embedSpinOp Finset.sdiff_subset (UN_DK * R_loc * UN_DKᴴ) := by
            rw [← embedSpinOp_restrictSpinOp hd Finset.sdiff_subset hR_supp]
            simp only [U_emb, embedSpinOp_conjTranspose, ← embedSpinOp_mul, R_loc]
          -- Helper for extracting `(a i, b i)` after `ei i`:
          have hcast_ei : ∀ (i : Fin p) (η : SpinBasis (N i) d) (ai : Fin (ni i (α i))) (bi : Fin (mi i (α i)))
              (hη : η = (ei i).symm ⟨α i, (ai, bi)⟩) (hsec : (ei i η).1 = α i),
              (hsec ▸ (ei i η).2.1 = ai) ∧ (hsec ▸ (ei i η).2.2 = bi) := by
            intro i η ai bi hη hsec; subst hη
            have h1 := (ei i).apply_symm_apply ⟨α i, (ai, bi)⟩
            revert hsec; rw [h1]; intro hsec; exact ⟨rfl, rfl⟩
          have hcast_eq_ei : ∀ (k : Fin p) (u v : SpinBasis (N k) d) (huv : u = v)
              (hu : (ei k u).1 = α k) (hv : (ei k v).1 = α k),
              (hu ▸ (ei k u).2.1 = hv ▸ (ei k v).2.1) ∧ (hu ▸ (ei k u).2.2 = hv ▸ (ei k v).2.2) := by
            intro k u _ rfl hu hv; exact ⟨rfl, rfl⟩
          -- Also `∏_i (U_emb * A i * U_embᴴ)` is supported on `⋃_i cell i`, and preserves `(b, ξ)` on sector `α`!
          let γ₀ : SpinBasis D d := mergeSpin τ_K (mkDK a b ξ)
          have hA_prod_entry : ∀ (γ : SpinBasis D d)
              (hγ : ∀ i : Fin p, (ei i (restrictSpin (hNiD i) γ)).1 = α i),
              ((List.finRange p).foldr (fun i acc => (U_emb * A i * U_embᴴ) * acc) 1)
                (mergeSpin σ_K (mkDK a b ξ)) γ =
              if (∀ x : D, (x : Site) ∈ E_rem → mergeSpin σ_K (mkDK a b ξ) x = γ x) ∧
                 (∀ i : Fin p, (b i : Fin (mi i (α i))) =
                   hγ i ▸ (ei i (restrictSpin (hNiD i) γ)).2.2) then
                ∏ i : Fin p, MA i (restrictSpin (hKsub i) σ_K)
                  (restrictSpin (Finset.Subset.trans (hKiCell i) (hCellD i)) γ)
                  (α i) (a i) (hγ i ▸ (ei i (restrictSpin (hNiD i) γ)).2.1)
              else 0 := by
            -- Prove by induction on `l : List (Fin p)` for `s, t` in sector `α`!
            suffices hgen : ∀ (l : List (Fin p)), l.Nodup → ∀ (s t : SpinBasis D d)
                (hs : ∀ i ∈ l, (ei i (restrictSpin (hNiD i) s)).1 = α i)
                (ht : ∀ i ∈ l, (ei i (restrictSpin (hNiD i) t)).1 = α i),
                (l.foldr (fun i acc => (U_emb * A i * U_embᴴ) * acc) 1) s t =
                  if (∀ x : D, (∀ i ∈ l, (x : Site) ∉ cell i) → s x = t x) ∧
                     (∀ i (hi : i ∈ l), (hs i hi ▸ (ei i (restrictSpin (hNiD i) s)).2.2) =
                       (ht i hi ▸ (ei i (restrictSpin (hNiD i) t)).2.2)) then
                    (l.attach.map fun ⟨i, hi⟩ =>
                      MA i (restrictSpin (Finset.Subset.trans (hKiCell i) (hCellD i)) s)
                           (restrictSpin (Finset.Subset.trans (hKiCell i) (hCellD i)) t)
                           (α i) (hs i hi ▸ (ei i (restrictSpin (hNiD i) s)).2.1)
                           (ht i hi ▸ (ei i (restrictSpin (hNiD i) t)).2.1)).prod
                  else 0 by
              intro γ hγ
              have hs_sec : ∀ i ∈ List.finRange p,
                  (ei i (restrictSpin (hNiD i) (mergeSpin σ_K (mkDK a b ξ)))).1 = α i := by
                intro i _
                have hr : restrictSpin (hNiD i) (mergeSpin σ_K (mkDK a b ξ)) = (ei i).symm ⟨α i, (a i, b i)⟩ := by
                  have h1 : restrictSpin (hNiD i) (mergeSpin σ_K (mkDK a b ξ)) =
                      restrictSpin (hNiDK i) (mkDK a b ξ) := by
                    funext ⟨z, hz⟩; have hzNK : z ∉ K := (Finset.mem_sdiff.mp (hNiDK i hz)).2
                    simp [restrictSpin, mergeSpin, hzNK]
                  rw [h1]
                  exact congrFun (congrArg Prod.fst (eDK.apply_symm_apply _)) i
                simp [hr]
              have hres := hgen (List.finRange p) (List.nodup_finRange p)
                (mergeSpin σ_K (mkDK a b ξ)) γ hs_sec (fun i _ => hγ i)
              rw [hres]
              have hhr_a : ∀ i : Fin p,
                  (hs_sec i (List.mem_finRange i) ▸
                    (ei i (restrictSpin (hNiD i) (mergeSpin σ_K (mkDK a b ξ)))).2.1) = a i := by
                intro i
                have hr : restrictSpin (hNiD i) (mergeSpin σ_K (mkDK a b ξ)) = (ei i).symm ⟨α i, (a i, b i)⟩ := by
                  have h1 : restrictSpin (hNiD i) (mergeSpin σ_K (mkDK a b ξ)) =
                      restrictSpin (hNiDK i) (mkDK a b ξ) := by
                    funext ⟨z, hz⟩; have hzNK : z ∉ K := (Finset.mem_sdiff.mp (hNiDK i hz)).2
                    simp [restrictSpin, mergeSpin, hzNK]
                  rw [h1]
                  exact congrFun (congrArg Prod.fst (eDK.apply_symm_apply _)) i
                exact (hcast_ei i _ (a i) (b i) hr _).1
              have hhr_b : ∀ i : Fin p,
                  (hs_sec i (List.mem_finRange i) ▸
                    (ei i (restrictSpin (hNiD i) (mergeSpin σ_K (mkDK a b ξ)))).2.2) = b i := by
                intro i
                have hr : restrictSpin (hNiD i) (mergeSpin σ_K (mkDK a b ξ)) = (ei i).symm ⟨α i, (a i, b i)⟩ := by
                  have h1 : restrictSpin (hNiD i) (mergeSpin σ_K (mkDK a b ξ)) =
                      restrictSpin (hNiDK i) (mkDK a b ξ) := by
                    funext ⟨z, hz⟩; have hzNK : z ∉ K := (Finset.mem_sdiff.mp (hNiDK i hz)).2
                    simp [restrictSpin, mergeSpin, hzNK]
                  rw [h1]
                  exact congrFun (congrArg Prod.fst (eDK.apply_symm_apply _)) i
                exact (hcast_ei i _ (a i) (b i) hr _).2
              have hErem_iff : (∀ x : D, (∀ i ∈ List.finRange p, (x : Site) ∉ cell i) →
                  mergeSpin σ_K (mkDK a b ξ) x = γ x) ↔
                  (∀ x : D, (x : Site) ∈ E_rem → mergeSpin σ_K (mkDK a b ξ) x = γ x) := by
                constructor
                · intro h x hxE
                  apply h x; intro i _ hxC
                  obtain ⟨hxDK, hxNN⟩ := Finset.mem_sdiff.mp hxE
                  have hxNK : (x : Site) ∉ K := (Finset.mem_sdiff.mp hxDK).2
                  have hxNKi : (x : Site) ∉ Ki i := fun h => hxNK (hKsub i h)
                  exact hxNN (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_sdiff.mpr ⟨hxC, hxNKi⟩⟩)
                · intro h x hno
                  apply h x
                  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨x.2, ?_⟩, ?_⟩
                  · intro hxK; obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxK
                    exact hno i (List.mem_finRange i) (hKiCell i hxi)
                  · intro hxN; obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxN
                    exact hno i (List.mem_finRange i) (hNiSubCell i hxi)
              have hcond_iff : ((∀ x : D, (∀ i ∈ List.finRange p, (x : Site) ∉ cell i) →
                    mergeSpin σ_K (mkDK a b ξ) x = γ x) ∧
                    ∀ i (hi : i ∈ List.finRange p),
                      (hs_sec i hi ▸ (ei i (restrictSpin (hNiD i) (mergeSpin σ_K (mkDK a b ξ)))).2.2) =
                        (hγ i ▸ (ei i (restrictSpin (hNiD i) γ)).2.2)) ↔
                  ((∀ x : D, (x : Site) ∈ E_rem → mergeSpin σ_K (mkDK a b ξ) x = γ x) ∧
                    ∀ i : Fin p, b i = hγ i ▸ (ei i (restrictSpin (hNiD i) γ)).2.2) := by
                rw [hErem_iff]
                constructor
                · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => by rw [← hhr_b i]; exact h2 i (List.mem_finRange i)⟩
                · rintro ⟨h1, h2⟩; exact ⟨h1, fun i _ => by rw [hhr_b i]; exact h2 i⟩
              by_cases hc : (∀ x : D, (x : Site) ∈ E_rem → mergeSpin σ_K (mkDK a b ξ) x = γ x) ∧
                  ∀ i : Fin p, b i = hγ i ▸ (ei i (restrictSpin (hNiD i) γ)).2.2
              · rw [if_pos (hcond_iff.mpr hc), if_pos hc]
                have hprod : ((List.finRange p).attach.map fun ⟨i, hi⟩ =>
                    MA i (restrictSpin (Finset.Subset.trans (hKiCell i) (hCellD i)) (mergeSpin σ_K (mkDK a b ξ)))
                         (restrictSpin (Finset.Subset.trans (hKiCell i) (hCellD i)) γ)
                         (α i) (hs_sec i hi ▸ (ei i (restrictSpin (hNiD i) (mergeSpin σ_K (mkDK a b ξ)))).2.1)
                         (hγ i ▸ (ei i (restrictSpin (hNiD i) γ)).2.1)).prod =
                    ((List.finRange p).map fun i =>
                      MA i (restrictSpin (hKsub i) σ_K)
                           (restrictSpin (Finset.Subset.trans (hKiCell i) (hCellD i)) γ)
                           (α i) (a i) (hγ i ▸ (ei i (restrictSpin (hNiD i) γ)).2.1)).prod := by
                  have hmap : ((List.finRange p).map fun i =>
                      MA i (restrictSpin (hKsub i) σ_K)
                           (restrictSpin (Finset.Subset.trans (hKiCell i) (hCellD i)) γ)
                           (α i) (a i) (hγ i ▸ (ei i (restrictSpin (hNiD i) γ)).2.1)) =
                      ((List.finRange p).attach.map fun ⟨i, hi⟩ =>
                        MA i (restrictSpin (Finset.Subset.trans (hKiCell i) (hCellD i)) (mergeSpin σ_K (mkDK a b ξ)))
                             (restrictSpin (Finset.Subset.trans (hKiCell i) (hCellD i)) γ)
                             (α i) (hs_sec i hi ▸ (ei i (restrictSpin (hNiD i) (mergeSpin σ_K (mkDK a b ξ)))).2.1)
                             (hγ i ▸ (ei i (restrictSpin (hNiD i) γ)).2.1)) := by
                    conv_lhs => rw [← List.attach_map_val]
                    apply List.map_congr_left
                    intro ⟨i, hi⟩ _
                    simp only [hhr_a i]
                    have hrK : restrictSpin (Finset.Subset.trans (hKiCell i) (hCellD i)) (mergeSpin σ_K (mkDK a b ξ)) =
                        restrictSpin (hKsub i) σ_K := by
                      funext ⟨z, hz⟩; simp [restrictSpin, mergeSpin, hKsub i hz]
                    rw [hrK]
                  rw [← hmap]
                rw [hprod, ← Fin.prod_univ_def]
              · rw [if_neg (mt hcond_iff.mp hc), if_neg hc]
            -- Inductive proof of `hgen`:
            intro l
            induction l with
            | nil =>
              intro _ s t _ _
              simp only [List.foldr_nil, List.attach_nil, List.map_nil, List.prod_nil,
                List.not_mem_nil, IsEmpty.forall_iff, implies_true, forall_const, and_true,
                Matrix.one_apply]
              by_cases hst : s = t
              · subst hst; simp
              · have hnot : ¬ ∀ x : D, s x = t x := fun hall => hst (funext hall)
                rw [if_neg hst, if_neg hnot]
            | cons i xs ih =>
              intro hnod s t hs ht
              obtain ⟨hi_not, hxs⟩ := List.nodup_cons.mp hnod
              rw [List.foldr_cons, Matrix.mul_apply]
              -- Only `z` agreeing with `t` on `cell i` and with `s` outside `cell i` can contribute!
              let z₀ : SpinBasis D d := fun x => if (x : Site) ∈ cell i then t x else s x
              have hz₀_Ni : restrictSpin (hNiD i) z₀ = restrictSpin (hNiD i) t := by
                funext ⟨x, hx⟩; simp [restrictSpin, z₀, hNiSubCell i hx]
              have hz₀_Nj : ∀ j ∈ xs, restrictSpin (hNiD j) z₀ = restrictSpin (hNiD j) s := by
                intro j hj; funext ⟨x, hx⟩
                have hxNC : x ∉ cell i := Finset.disjoint_right.mp (hCellDisj i j (fun h => hi_not (h ▸ hj)))
                  (hNiSubCell j hx)
                simp [restrictSpin, z₀, hxNC]
              rw [Finset.sum_eq_single z₀]
              · have hz₀_sec_i : (ei i (restrictSpin (hNiD i) z₀)).1 = α i := by
                  rw [hz₀_Ni]; exact ht i (List.mem_cons_self ..)
                have hz₀_sec_xs : ∀ j ∈ xs, (ei j (restrictSpin (hNiD j) z₀)).1 = α j :=
                  fun j hj => by rw [hz₀_Nj j hj]; exact hs j (List.mem_cons_of_mem i hj)
                have hA1 := hA_entry i s z₀ (hs i (List.mem_cons_self ..)) hz₀_sec_i
                have hA2 := ih hxs z₀ t hz₀_sec_xs (fun j hj => ht j (List.mem_cons_of_mem i hj))
                rw [hA1, hA2]
                have hOut_sz : ∀ x : D, (x : Site) ∉ cell i → s x = z₀ x := fun x hx => by simp [z₀, hx]
                have hOut_iff : (∀ x : D, (∀ j ∈ xs, (x : Site) ∉ cell j) → z₀ x = t x) ↔
                    (∀ x : D, (∀ j ∈ i :: xs, (x : Site) ∉ cell j) → s x = t x) := by
                  constructor
                  · intro h x hall
                    have hxNC : (x : Site) ∉ cell i := hall i (List.mem_cons_self ..)
                    have h1 := h x (fun j hj => hall j (List.mem_cons_of_mem i hj))
                    simpa [z₀, hxNC] using h1
                  · intro h x hall
                    by_cases hxC : (x : Site) ∈ cell i
                    · simp [z₀, hxC]
                    · simp only [z₀, hxC, ↓reduceIte]
                      exact h x fun j hj => by
                        rcases List.mem_cons.mp hj with rfl | hj'
                        · exact hxC
                        · exact hall j hj'
                have hb_i_eq : ((ei i (restrictSpin (hNiD i) s)).2.2 =
                    (hs i (List.mem_cons_self ..)) ▸
                      (hz₀_sec_i ▸ (ei i (restrictSpin (hNiD i) z₀)).2.2)) ↔
                    ((hs i (List.mem_cons_self ..) ▸ (ei i (restrictSpin (hNiD i) s)).2.2) =
                      (ht i (List.mem_cons_self ..) ▸ (ei i (restrictSpin (hNiD i) t)).2.2)) := by
                  rw [(hcast_eq_ei i _ _ hz₀_Ni hz₀_sec_i (ht i (List.mem_cons_self ..))).2]
                  have haux_b2 : ∀ (x y : Σ β : Fin (ki i), Fin (ni i β) × Fin (mi i β))
                      (hx : x.1 = α i) (hy : y.1 = α i),
                      (x.2.2 = hx ▸ (hy ▸ y.2.2)) ↔ ((hx ▸ x.2.2) = (hy ▸ y.2.2)) := by
                    rintro ⟨β₁, a₁', b₁'⟩ ⟨β₂, a₂', b₂'⟩ hx hy
                    dsimp only at hx hy; subst hx; subst hy; rfl
                  exact haux_b2 _ _ (hs i (List.mem_cons_self ..)) (ht i (List.mem_cons_self ..))
                have hb_xs_eq : (∀ j (hj : j ∈ xs),
                    (hz₀_sec_xs j hj ▸ (ei j (restrictSpin (hNiD j) z₀)).2.2) =
                      (ht j (List.mem_cons_of_mem i hj) ▸ (ei j (restrictSpin (hNiD j) t)).2.2)) ↔
                    (∀ j (hj : j ∈ xs),
                      (hs j (List.mem_cons_of_mem i hj) ▸ (ei j (restrictSpin (hNiD j) s)).2.2) =
                        (ht j (List.mem_cons_of_mem i hj) ▸ (ei j (restrictSpin (hNiD j) t)).2.2)) := by
                  constructor <;> intro h j hj <;> specialize h j hj
                  · rw [← (hcast_eq_ei j _ _ (hz₀_Nj j hj) (hz₀_sec_xs j hj) (hs j (List.mem_cons_of_mem i hj))).2]; exact h
                  · rw [(hcast_eq_ei j _ _ (hz₀_Nj j hj) (hz₀_sec_xs j hj) (hs j (List.mem_cons_of_mem i hj))).2]; exact h
                by_cases hcond : (∀ x : D, (∀ j ∈ i :: xs, (x : Site) ∉ cell j) → s x = t x) ∧
                    ∀ j (hj : j ∈ i :: xs),
                      (hs j hj ▸ (ei j (restrictSpin (hNiD j) s)).2.2) =
                        (ht j hj ▸ (ei j (restrictSpin (hNiD j) t)).2.2)
                · rw [if_pos hcond]
                  rw [if_pos ⟨hOut_sz, hb_i_eq.mpr (hcond.2 i (List.mem_cons_self ..))⟩]
                  rw [if_pos ⟨hOut_iff.mpr hcond.1, hb_xs_eq.mpr (fun j hj => hcond.2 j (List.mem_cons_of_mem i hj))⟩]
                  simp only [List.attach_cons, List.map_cons, List.prod_cons, List.map_map]
                  congr 1
                  · have hr_z : restrictSpin (Finset.Subset.trans (hKiCell i) (hCellD i)) z₀ =
                        restrictSpin (Finset.Subset.trans (hKiCell i) (hCellD i)) t := by
                      funext ⟨x, hx⟩; simp [restrictSpin, z₀, hKiCell i hx]
                    rw [hr_z]
                    congr 1
                    exact (hcast_eq_ei i _ _ hz₀_Ni hz₀_sec_i (ht i (List.mem_cons_self ..))).1
                  · congr 1
                    apply List.map_congr_left
                    intro ⟨j, hj⟩ _
                    simp only [Function.comp_apply]
                    have hr_zj : restrictSpin (Finset.Subset.trans (hKiCell j) (hCellD j)) z₀ =
                        restrictSpin (Finset.Subset.trans (hKiCell j) (hCellD j)) s := by
                      funext ⟨x, hx⟩
                      have hxNC : x ∉ cell i := Finset.disjoint_right.mp
                        (hCellDisj i j (fun h => hi_not (h ▸ hj))) (hKiCell j hx)
                      simp [restrictSpin, z₀, hxNC]
                    rw [hr_zj]
                    congr 1
                    exact (hcast_eq_ei j _ _ (hz₀_Nj j hj) (hz₀_sec_xs j hj) (hs j (List.mem_cons_of_mem i hj))).1
                · rw [if_neg hcond]
                  by_cases h1 : (∀ x : D, (x : Site) ∉ cell i → s x = z₀ x) ∧
                      (ei i (restrictSpin (hNiD i) s)).2.2 =
                        (hs i (List.mem_cons_self ..)) ▸
                          (hz₀_sec_i ▸ (ei i (restrictSpin (hNiD i) z₀)).2.2)
                  · rw [if_pos h1]
                    have h2 : ¬ ((∀ x : D, (∀ j ∈ xs, (x : Site) ∉ cell j) → z₀ x = t x) ∧
                        ∀ j (hj : j ∈ xs),
                          (hz₀_sec_xs j hj ▸ (ei j (restrictSpin (hNiD j) z₀)).2.2) =
                            (ht j (List.mem_cons_of_mem i hj) ▸ (ei j (restrictSpin (hNiD j) t)).2.2)) := by
                      rintro ⟨ha, hb⟩; apply hcond
                      refine ⟨hOut_iff.mp ha, fun j hj => ?_⟩
                      rcases List.mem_cons.mp hj with rfl | hj'
                      · exact hb_i_eq.mp h1.2
                      · exact hb_xs_eq.mp hb j hj'
                    rw [if_neg h2, mul_zero]
                  · rw [if_neg h1, zero_mul]
              · intro z _ hne
                have hex : ∃ x : D, z x ≠ z₀ x := by
                  by_contra h; push Not at h; exact hne (funext h)
                obtain ⟨x, hx⟩ := hex
                by_cases hxC : (x : Site) ∈ cell i
                · -- `x ∈ cell i`, so `x ∉ cell j` for all `j ∈ xs`, and `z x ≠ t x`!
                  have hxs_supp : SpinSupportedOn (xs.toFinset.biUnion cell)
                      (xs.foldr (fun j acc => (U_emb * A j * U_embᴴ) * acc) 1) := by
                    apply spinSupportedOn_foldr_b1
                    intro j hj
                    rw [hU_A_local j]
                    apply spinSupportedOn_mono' (Finset.subset_biUnion_of_mem cell (List.mem_toFinset.mpr hj))
                    exact spinSupportedOn_mul_b1 (spinSupportedOn_mul_b1
                      (spinSupportedOn_mono' (hNiSubCell j) (embedSpinOp_supported (hNiD j) _)) (hA_supp j))
                      (spinSupportedOn_conjTranspose_b1 (spinSupportedOn_mono' (hNiSubCell j)
                        (embedSpinOp_supported (hNiD j) _)))
                  have hxnot : (x : Site) ∉ xs.toFinset.biUnion cell := by
                    intro hbi
                    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hbi
                    have hij : i ≠ j := fun h => hi_not (h ▸ List.mem_toFinset.mp hj)
                    exact (Finset.disjoint_left.mp (hCellDisj i j hij)) hxC hxj
                  have hzx : z x ≠ t x := by simpa [z₀, hxC] using hx
                  rw [hxs_supp.1 z t ⟨x, hxnot, hzx⟩, mul_zero]
                · -- `x ∉ cell i`, and `s x ≠ z x`!
                  have hAi_supp : SpinSupportedOn (cell i) (U_emb * A i * U_embᴴ) := by
                    rw [hU_A_local i]
                    exact spinSupportedOn_mul_b1 (spinSupportedOn_mul_b1
                      (spinSupportedOn_mono' (hNiSubCell i) (embedSpinOp_supported (hNiD i) _)) (hA_supp i))
                      (spinSupportedOn_conjTranspose_b1 (spinSupportedOn_mono' (hNiSubCell i)
                        (embedSpinOp_supported (hNiD i) _)))
                  have hsz : s x ≠ z x := by simpa [z₀, hxC] using hx.symm
                  rw [hAi_supp.1 s z ⟨x, hxC, hsz⟩, zero_mul]
              · intro h; exact False.elim (h (Finset.mem_univ _))
          -- Now show that in `∑ γ, (∏ Ã_i) (merge σ_K (mkDK a b ξ)) γ * (U_emb R U_embᴴ) γ (merge τ_K (mkDK a b ξ))`,
          -- ONLY `γ = γ₀` survives!
          rw [Finset.sum_eq_single γ₀]
          · -- Evaluate the surviving term `γ = γ₀ = mergeSpin τ_K (mkDK a b ξ)`!
            have hγ₀_sec : ∀ i : Fin p, (ei i (restrictSpin (hNiD i) γ₀)).1 = α i := by
              intro i
              have hr : restrictSpin (hNiD i) γ₀ = (ei i).symm ⟨α i, (a i, b i)⟩ := by
                have h1 : restrictSpin (hNiD i) γ₀ = restrictSpin (hNiDK i) (mkDK a b ξ) := by
                  funext ⟨z, hz⟩; have hzNK : z ∉ K := (Finset.mem_sdiff.mp (hNiDK i hz)).2
                  simp [γ₀, restrictSpin, mergeSpin, hzNK]
                rw [h1]; exact congrFun (congrArg Prod.fst (eDK.apply_symm_apply _)) i
              simp [hr]
            rw [hA_prod_entry γ₀ hγ₀_sec]
            have hc1 : ∀ x : D, (x : Site) ∈ E_rem → mergeSpin σ_K (mkDK a b ξ) x = γ₀ x := by
              intro x hxE
              have hxNK : (x : Site) ∉ K := (Finset.mem_sdiff.mp (hEremSub hxE)).2
              simp [γ₀, mergeSpin, hxNK]
            have hc2 : ∀ i : Fin p, b i = hγ₀_sec i ▸ (ei i (restrictSpin (hNiD i) γ₀)).2.2 := by
              intro i
              have hr : restrictSpin (hNiD i) γ₀ = (ei i).symm ⟨α i, (a i, b i)⟩ := by
                have h1 : restrictSpin (hNiD i) γ₀ = restrictSpin (hNiDK i) (mkDK a b ξ) := by
                  funext ⟨z, hz⟩; have hzNK : z ∉ K := (Finset.mem_sdiff.mp (hNiDK i hz)).2
                  simp [γ₀, restrictSpin, mergeSpin, hzNK]
                rw [h1]; exact congrFun (congrArg Prod.fst (eDK.apply_symm_apply _)) i
              exact (hcast_ei i _ (a i) (b i) hr _).2.symm
            rw [if_pos ⟨hc1, hc2⟩]
            congr 1
            · apply Finset.prod_congr rfl; intro i _
              have hrK : restrictSpin (Finset.Subset.trans (hKiCell i) (hCellD i)) γ₀ =
                  restrictSpin (hKsub i) τ_K := by
                funext ⟨z, hz⟩; simp [γ₀, restrictSpin, mergeSpin, hKsub i hz]
              have hrA : hγ₀_sec i ▸ (ei i (restrictSpin (hNiD i) γ₀)).2.1 = a i := by
                have hr : restrictSpin (hNiD i) γ₀ = (ei i).symm ⟨α i, (a i, b i)⟩ := by
                  have h1 : restrictSpin (hNiD i) γ₀ = restrictSpin (hNiDK i) (mkDK a b ξ) := by
                    funext ⟨z, hz⟩; have hzNK : z ∉ K := (Finset.mem_sdiff.mp (hNiDK i hz)).2
                    simp [γ₀, restrictSpin, mergeSpin, hzNK]
                  rw [h1]; exact congrFun (congrArg Prod.fst (eDK.apply_symm_apply _)) i
                exact (hcast_ei i _ (a i) (b i) hr _).1
              rw [hrK, hrA]
            · rw [hUR_emb]
              have hOut : ∀ x : D, (x : Site) ∉ D \ K → γ₀ x = mergeSpin τ_K (mkDK a b ξ) x := fun _ _ => rfl
              have hr1 : restrictSpin Finset.sdiff_subset γ₀ = mkDK a b ξ := by
                funext ⟨z, hz⟩; have hzNK : z ∉ K := (Finset.mem_sdiff.mp hz).2
                simp [γ₀, restrictSpin, mergeSpin, hzNK]
              rw [embedSpinOp, if_pos hOut, hr1]
              exact hR_indep_a a b ξ
          · -- Show every `γ ≠ γ₀` contributes `0`!
            intro γ _ hne
            -- First: if `γ` disagrees with `τ_K` on `K`, `(U_emb * R * U_embᴴ) γ γ₀ = 0`!
            by_cases hγK : restrictSpin hKD γ = τ_K
            · -- Next: if `γ` is NOT in sector `α`, `(U_emb * R * U_embᴴ) γ γ₀ = 0` (since `R` commutes with `P_tot α`)!
              have hUR_P : (U_emb * P_tot α * U_embᴴ) * (U_emb * R * U_embᴴ) =
                  (U_emb * R * U_embᴴ) * (U_emb * P_tot α * U_embᴴ) := by
                have hcomm : P_tot α * R = R * P_tot α :=
                  (foldr_mul_comm_left_b1 (fun i => P i (α i)) (List.finRange p) R
                    (fun i _ => (hP_comm_R i (α i)).symm)).symm
                calc (U_emb * P_tot α * U_embᴴ) * (U_emb * R * U_embᴴ)
                    = U_emb * P_tot α * (U_embᴴ * U_emb) * R * U_embᴴ := by simp only [Matrix.mul_assoc]
                  _ = U_emb * (P_tot α * R) * U_embᴴ := by rw [hU_emb_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                  _ = U_emb * (R * P_tot α) * U_embᴴ := by rw [hcomm]
                  _ = U_emb * R * (U_embᴴ * U_emb) * P_tot α * U_embᴴ := by
                        rw [hU_emb_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                  _ = (U_emb * R * U_embᴴ) * (U_emb * P_tot α * U_embᴴ) := by simp only [Matrix.mul_assoc]
              by_cases hγsec : ∀ i : Fin p, (ei i (restrictSpin (hNiD i) γ)).1 = α i
              · -- Now `γ` is in sector `α` and agrees with `τ_K` on `K`.
                -- If `γ` disagrees on `E_rem` or on any `b i`, then `(∏ Ã_i) s γ = 0` by `hA_prod_entry`!
                by_cases hEb : (∀ x : D, (x : Site) ∈ E_rem → mergeSpin σ_K (mkDK a b ξ) x = γ x) ∧
                    ∀ i : Fin p, b i = hγsec i ▸ (ei i (restrictSpin (hNiD i) γ)).2.2
                · -- Then `γ` MUST differ from `γ₀` in some `a i`!
                  -- Show `(U_emb * R * U_embᴴ) γ γ₀ = 0` when `a_i(γ) ≠ a i`!
                  have hdiff_a : ∃ i : Fin p, hγsec i ▸ (ei i (restrictSpin (hNiD i) γ)).2.1 ≠ a i := by
                    by_contra hall; push Not at hall
                    apply hne
                    funext x
                    by_cases hxK : (x : Site) ∈ K
                    · have h1 := congrFun hγK ⟨x.1, hxK⟩
                      simpa [γ₀, restrictSpin, mergeSpin, hxK] using h1
                    · have hxDK : (x : Site) ∈ D \ K := Finset.mem_sdiff.mpr ⟨x.2, hxK⟩
                      by_cases hxE : (x : Site) ∈ E_rem
                      · have h1 := hEb.1 x hxE
                        simpa [γ₀, mergeSpin, hxK] using h1.symm
                      · have hbi : (x : Site) ∈ Finset.univ.biUnion N := by
                          by_contra h; exact hxE (Finset.mem_sdiff.mpr ⟨hxDK, h⟩)
                        obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hbi
                        have heq_Ni : restrictSpin (hNiD i) γ = restrictSpin (hNiD i) γ₀ := by
                          apply (ei i).injective
                          have hr0 : restrictSpin (hNiD i) γ₀ = (ei i).symm ⟨α i, (a i, b i)⟩ := by
                            have h1 : restrictSpin (hNiD i) γ₀ = restrictSpin (hNiDK i) (mkDK a b ξ) := by
                              funext ⟨z, hz⟩; have hzNK : z ∉ K := (Finset.mem_sdiff.mp (hNiDK i hz)).2
                              simp [γ₀, restrictSpin, mergeSpin, hzNK]
                            rw [h1]; exact congrFun (congrArg Prod.fst (eDK.apply_symm_apply _)) i
                          rw [hr0, Equiv.apply_symm_apply]
                          have haux_eq : ∀ (x : Σ β : Fin (ki i), Fin (ni i β) × Fin (mi i β))
                              (hx : x.1 = α i), hx ▸ x.2.1 = a i → b i = hx ▸ x.2.2 → x = ⟨α i, (a i, b i)⟩ := by
                            rintro ⟨β, a', b'⟩ hx ha hb
                            dsimp only at hx; subst hx; dsimp only at ha hb; rw [ha, hb]
                          exact haux_eq _ (hγsec i) (hall i) (hEb.2 i)
                        have := congrFun heq_Ni ⟨x.1, hxi⟩
                        simpa [restrictSpin] using this
                  obtain ⟨i, hai_ne⟩ := hdiff_a
                  -- Show `(UN_DK * R_loc * UN_DKᴴ) (restrict γ) (mkDK a b ξ) = 0` using `hNR i`!
                  have hR0 : (U_emb * R * U_embᴴ) γ γ₀ = 0 := by
                    rw [hUR_emb]
                    have hOut : ∀ x : D, (x : Site) ∉ D \ K → γ x = γ₀ x := by
                      intro x hx
                      have hxK : (x : Site) ∈ K := by
                        by_contra hxNK; exact hx (Finset.mem_sdiff.mpr ⟨x.2, hxNK⟩)
                      have h1 := congrFun hγK ⟨x.1, hxK⟩
                      simpa [γ₀, restrictSpin, mergeSpin, hxK] using h1
                    rw [embedSpinOp, if_pos hOut]
                    -- Factor `UN_DK = V_other * embed (Ui i)` as in `hR_indep_a`!
                    let others := (List.finRange p).erase i
                    have hperm : (List.finRange p).Perm (i :: others) :=
                      List.perm_cons_erase (List.mem_finRange i)
                    have hcomm_DK : ∀ j₁ j₂ : Fin p, j₁ ≠ j₂ →
                        embedSpinOp (hNiDK j₁) (Ui j₁) * embedSpinOp (hNiDK j₂) (Ui j₂) =
                          embedSpinOp (hNiDK j₂) (Ui j₂) * embedSpinOp (hNiDK j₁) (Ui j₁) := fun j₁ j₂ h =>
                      spinSupportedOn_comm_b1 (embedSpinOp_supported _ _) (embedSpinOp_supported _ _)
                        (hNiDisj j₁ j₂ h)
                    let V_other : SpinOp (D \ K) d :=
                      others.foldr (fun j acc => embedSpinOp (hNiDK j) (Ui j) * acc) 1
                    have hUN_fac : UN_DK = V_other * embedSpinOp (hNiDK i) (Ui i) := by
                      have h1 : UN_DK = embedSpinOp (hNiDK i) (Ui i) * V_other := by
                        simp only [UN_DK]
                        rw [foldr_mul_perm_b1 (fun j => embedSpinOp (hNiDK j) (Ui j)) hperm]
                        · rfl
                        · intro j₁ _ j₂ _
                          by_cases h12 : j₁ = j₂
                          · subst h12; rfl
                          · exact hcomm_DK j₁ j₂ h12
                      rw [h1]
                      exact foldr_mul_comm_left_b1 _ others _ (fun j hj => by
                        have hnod := (hperm.nodup_iff.mp (List.nodup_finRange p))
                        have hji : i ≠ j := fun h => (List.nodup_cons.mp hnod).1 (h ▸ hj)
                        exact hcomm_DK i j hji)
                    have hV_supp : SpinSupportedOn ((D \ K) \ N i) V_other := by
                      apply spinSupportedOn_foldr_b1; intro j hj
                      have hnod := (hperm.nodup_iff.mp (List.nodup_finRange p))
                      have hji : j ≠ i := fun h => (List.nodup_cons.mp hnod).1 (h ▸ hj)
                      apply spinSupportedOn_mono' _ (embedSpinOp_supported (hNiDK j) (Ui j))
                      intro x hx
                      exact Finset.mem_sdiff.mpr ⟨hNiDK j hx, Finset.disjoint_left.mp (hNiDisj j i hji) hx⟩
                    -- Since `V_other` acts as identity on `N i`, `UN_DK * R_loc * UN_DKᴴ` preserves `a_i`!
                    rw [hUN_fac, Matrix.conjTranspose_mul]
                    have hM_eq : V_other * embedSpinOp (hNiDK i) (Ui i) * R_loc *
                        ((embedSpinOp (hNiDK i) (Ui i))ᴴ * V_otherᴴ) =
                        V_other * (embedSpinOp (hNiDK i) (Ui i) * R_loc * (embedSpinOp (hNiDK i) (Ui i))ᴴ) * V_otherᴴ := by
                      simp only [Matrix.mul_assoc]
                    rw [hM_eq]
                    set s_dk := restrictSpin Finset.sdiff_subset γ
                    set t_dk := restrictSpin Finset.sdiff_subset γ₀
                    rw [Matrix.mul_apply]
                    apply Finset.sum_eq_zero; intro y _
                    rw [Matrix.mul_apply, Finset.sum_mul]
                    apply Finset.sum_eq_zero; intro x _
                    -- If `V_other s_dk x ≠ 0` and `V_otherᴴ y t_dk ≠ 0`, then `x|_{N i} = s_dk|_{N i}` and `y|_{N i} = t_dk|_{N i}`!
                    by_cases hxN : restrictSpin (hNiDK i) x = restrictSpin (hNiDK i) s_dk
                    · by_cases hyN : restrictSpin (hNiDK i) y = restrictSpin (hNiDK i) t_dk
                      · -- Then `(embed Ui i * R_loc * embed Ui iᴴ) x y = 0` by `hNR i` since `a_i(s_dk) ≠ a_i(t_dk)`!
                        have hmid : (embedSpinOp (hNiDK i) (Ui i) * R_loc * (embedSpinOp (hNiDK i) (Ui i))ᴴ) x y = 0 := by
                          let ξ₁ : SpinBasis ((D \ K) \ N i) d := restrictSpin Finset.sdiff_subset x
                          let ξ₂ : SpinBasis ((D \ K) \ N i) d := restrictSpin Finset.sdiff_subset y
                          have hx_eq : x = mergeSpin (restrictSpin (hNiDK i) s_dk) ξ₁ := by
                            rw [← hxN]; exact (mergeSpin_restrict (hNiDK i) x).symm
                          have hy_eq : y = mergeSpin (restrictSpin (hNiDK i) t_dk) ξ₂ := by
                            rw [← hyN]; exact (mergeSpin_restrict (hNiDK i) y).symm
                          rw [hx_eq, hy_eq]
                          have hcalc : (embedSpinOp (hNiDK i) (Ui i) * R_loc * (embedSpinOp (hNiDK i) (Ui i))ᴴ)
                              (mergeSpin (restrictSpin (hNiDK i) s_dk) ξ₁)
                              (mergeSpin (restrictSpin (hNiDK i) t_dk) ξ₂) =
                              (Ui i * coeffR i ξ₁ ξ₂ * (Ui i)ᴴ)
                                (restrictSpin (hNiDK i) s_dk) (restrictSpin (hNiDK i) t_dk) := by
                            simp only [Matrix.mul_apply, embedSpinOp_conjTranspose]
                            rw [← Equiv.sum_comp (spinBasisSplitEquiv (hNiDK i)).symm, Fintype.sum_prod_type]
                            rw [Finset.sum_comm, Finset.sum_eq_single ξ₂]
                            · apply Finset.sum_congr rfl; intro η₂ _
                              congr 1
                              · rw [← Equiv.sum_comp (spinBasisSplitEquiv (hNiDK i)).symm, Fintype.sum_prod_type]
                                rw [Finset.sum_comm, Finset.sum_eq_single ξ₁]
                                · apply Finset.sum_congr rfl; intro η₁ _
                                  have hO : ∀ z : ↥(D \ K), (z : Site) ∉ N i →
                                      mergeSpin (restrictSpin (hNiDK i) s_dk) ξ₁ z = mergeSpin η₁ ξ₁ z := by
                                    intro z hz; simp [mergeSpin, hz]
                                  change embedSpinOp (hNiDK i) (Ui i) (mergeSpin (restrictSpin (hNiDK i) s_dk) ξ₁)
                                      (mergeSpin η₁ ξ₁) * R_loc (mergeSpin η₁ ξ₁) (mergeSpin η₂ ξ₂) = _
                                  rw [embedSpinOp, if_pos hO, restrictSpin_mergeSpin, restrictSpin_mergeSpin]
                                · intro ζ' _ hne'
                                  apply Finset.sum_eq_zero; intro η₁ _
                                  have hex : ∃ z : ↥((D \ K) \ N i), ξ₁ z ≠ ζ' z := by
                                    by_contra h; push Not at h; exact hne' (funext h).symm
                                  obtain ⟨⟨z, hz⟩, hze⟩ := hex
                                  have hzNN : z ∉ N i := (Finset.mem_sdiff.mp hz).2
                                  have hO : ¬ ∀ w : ↥(D \ K), (w : Site) ∉ N i →
                                      mergeSpin (restrictSpin (hNiDK i) s_dk) ξ₁ w = mergeSpin η₁ ζ' w := by
                                    intro hall; have := hall ⟨z, (Finset.mem_sdiff.mp hz).1⟩ hzNN
                                    simp only [mergeSpin, hzNN] at this; exact hze this
                                  change embedSpinOp (hNiDK i) (Ui i) (mergeSpin (restrictSpin (hNiDK i) s_dk) ξ₁)
                                      (mergeSpin η₁ ζ') * _ = 0
                                  rw [embedSpinOp, if_neg hO, zero_mul]
                                · intro h; exact False.elim (h (Finset.mem_univ _))
                              · have hO : ∀ z : ↥(D \ K), (z : Site) ∉ N i →
                                    mergeSpin η₂ ξ₂ z = mergeSpin (restrictSpin (hNiDK i) t_dk) ξ₂ z := by
                                  intro z hz; simp [mergeSpin, hz]
                                change embedSpinOp (hNiDK i) (Ui i)ᴴ (mergeSpin η₂ ξ₂)
                                    (mergeSpin (restrictSpin (hNiDK i) t_dk) ξ₂) = _
                                rw [embedSpinOp, if_pos hO, restrictSpin_mergeSpin, restrictSpin_mergeSpin]
                            · intro ζ' _ hne'
                              apply Finset.sum_eq_zero; intro η₂ _
                              have hex : ∃ z : ↥((D \ K) \ N i), ζ' z ≠ ξ₂ z := by
                                by_contra h; push Not at h; exact hne' (funext h)
                              obtain ⟨⟨z, hz⟩, hze⟩ := hex
                              have hzNN : z ∉ N i := (Finset.mem_sdiff.mp hz).2
                              have hO : ¬ ∀ w : ↥(D \ K), (w : Site) ∉ N i →
                                  mergeSpin η₂ ζ' w = mergeSpin (restrictSpin (hNiDK i) t_dk) ξ₂ w := by
                                intro hall; have := hall ⟨z, (Finset.mem_sdiff.mp hz).1⟩ hzNN
                                simp only [mergeSpin, hzNN] at this; exact hze this
                              change _ * embedSpinOp (hNiDK i) (Ui i)ᴴ (mergeSpin η₂ ζ')
                                  (mergeSpin (restrictSpin (hNiDK i) t_dk) ξ₂) = 0
                              rw [embedSpinOp, if_neg hO, mul_zero]
                            · intro h; exact False.elim (h (Finset.mem_univ _))
                          rw [hcalc]
                          have hs_eq : restrictSpin (hNiDK i) s_dk =
                              (ei i).symm ⟨α i, (hγsec i ▸ (ei i (restrictSpin (hNiD i) γ)).2.1,
                                hγsec i ▸ (ei i (restrictSpin (hNiD i) γ)).2.2)⟩ := by
                            apply (ei i).injective; rw [Equiv.apply_symm_apply]
                            have hsame : restrictSpin (hNiDK i) s_dk = restrictSpin (hNiD i) γ := rfl
                            rw [hsame]
                            have haux_s : ∀ (x : Σ β : Fin (ki i), Fin (ni i β) × Fin (mi i β)) (hx : x.1 = α i),
                                x = ⟨α i, (hx ▸ x.2.1, hx ▸ x.2.2)⟩ := by
                              rintro ⟨β, a', b'⟩ hx; dsimp only at hx; subst hx; rfl
                            exact haux_s _ (hγsec i)
                          have ht_eq : restrictSpin (hNiDK i) t_dk = (ei i).symm ⟨α i, (a i, b i)⟩ := by
                            have h1 : t_dk = mkDK a b ξ := by
                              funext ⟨z, hz⟩; have hzNK : z ∉ K := (Finset.mem_sdiff.mp hz).2
                              simp [t_dk, γ₀, restrictSpin, mergeSpin, hzNK]
                            rw [h1]; exact congrFun (congrArg Prod.fst (eDK.apply_symm_apply _)) i
                          rw [hs_eq, ht_eq, hNR i ξ₁ ξ₂ (α i) (α i)]
                          simp [hai_ne]
                        rw [hmid, mul_zero, zero_mul]
                      · have hex : ∃ z : N i, y ⟨z.1, hNiDK i z.2⟩ ≠ t_dk ⟨z.1, hNiDK i z.2⟩ := by
                          by_contra h; push Not at h; exact hyN (funext h)
                        obtain ⟨⟨z, hzN⟩, hze⟩ := hex
                        have hznot : z ∉ (D \ K) \ N i := fun h => (Finset.mem_sdiff.mp h).2 hzN
                        rw [(spinSupportedOn_conjTranspose_b1 hV_supp).1 y t_dk ⟨⟨z, hNiDK i hzN⟩, hznot, hze⟩, mul_zero]
                    · have hex : ∃ z : N i, s_dk ⟨z.1, hNiDK i z.2⟩ ≠ x ⟨z.1, hNiDK i z.2⟩ := by
                        by_contra h; push Not at h; exact hxN (funext h).symm
                      obtain ⟨⟨z, hzN⟩, hze⟩ := hex
                      have hznot : z ∉ (D \ K) \ N i := fun h => (Finset.mem_sdiff.mp h).2 hzN
                      rw [hV_supp.1 s_dk x ⟨⟨z, hNiDK i hzN⟩, hznot, hze⟩, zero_mul, zero_mul]
                  rw [hR0, mul_zero]
                · rw [hA_prod_entry γ hγsec, if_neg hEb, zero_mul]
              · -- `γ` is NOT in sector `α`, so `(U_emb * R * U_embᴴ) γ γ₀ = 0`!
                have hR0 : (U_emb * R * U_embᴴ) γ γ₀ = 0 := by
                  have h1 := congrFun (congrFun hUR_P γ) γ₀
                  rw [Matrix.mul_apply, Matrix.mul_apply] at h1
                  simp_rw [hP_diag_entry] at h1
                  rw [Finset.sum_eq_single γ, Finset.sum_eq_single γ₀] at h1
                  · have hγ₀_sec : ∀ i : Fin p, (ei i (restrictSpin (hNiD i) γ₀)).1 = α i := by
                      intro i
                      have hr : restrictSpin (hNiD i) γ₀ = (ei i).symm ⟨α i, (a i, b i)⟩ := by
                        have h2 : restrictSpin (hNiD i) γ₀ = restrictSpin (hNiDK i) (mkDK a b ξ) := by
                          funext ⟨z, hz⟩; have hzNK : z ∉ K := (Finset.mem_sdiff.mp (hNiDK i hz)).2
                          simp [γ₀, restrictSpin, mergeSpin, hzNK]
                        rw [h2]; exact congrFun (congrArg Prod.fst (eDK.apply_symm_apply _)) i
                      simp [hr]
                    simp [hγsec, hγ₀_sec] at h1
                    exact h1.symm
                  · intro x _ hne'; simp [hne']
                  · intro h; exact False.elim (h (Finset.mem_univ _))
                  · intro x _ hne'; simp [Ne.symm hne']
                  · intro h; exact False.elim (h (Finset.mem_univ _))
                rw [hR0, mul_zero]
            · -- `γ` disagrees with `τ_K` on `K`, so `(U_emb * R * U_embᴴ) γ γ₀ = 0`!
              have hUR_supp : SpinSupportedOn (D \ K) (U_emb * R * U_embᴴ) := by
                rw [hUR_emb]; exact embedSpinOp_supported Finset.sdiff_subset _
              have hex : ∃ z : K, γ ⟨z.1, hKD z.2⟩ ≠ τ_K z := by
                by_contra h; push Not at h; exact hγK (funext h)
              obtain ⟨⟨z, hzK⟩, hze⟩ := hex
              have hzNDK : z ∉ D \ K := fun h => (Finset.mem_sdiff.mp h).2 hzK
              have hne_z : γ ⟨z, hKD hzK⟩ ≠ γ₀ ⟨z, hKD hzK⟩ := by
                simpa [γ₀, mergeSpin, hzK] using hze
              rw [hUR_supp.1 γ γ₀ ⟨⟨z, hKD hzK⟩, hzNDK, hne_z⟩, mul_zero]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        simp_rw [hterm_fac]
        -- Factor `∑ a, ∑ b, ∑ ξ, (∏ i, MA i ... (a i) (a i)) * R_diagT b ξ`!
        have hsum_fac :
            ∑ a : (i : Fin p) → Fin (ni i (α i)),
              ∑ b : (i : Fin p) → Fin (mi i (α i)),
                ∑ ξ : SpinBasis E_rem d,
                  (∏ i : Fin p, MA i (restrictSpin (hKsub i) σ_K) (restrictSpin (hKsub i) τ_K) (α i) (a i) (a i)) *
                    R_diagT b ξ =
            c_α_c * ∏ i : Fin p, sigmaT i (restrictSpin (hKsub i) σ_K) (restrictSpin (hKsub i) τ_K) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          rw [mul_comm]
          congr 1
          exact (Fintype.prod_sum fun i a_i =>
            MA i (restrictSpin (hKsub i) σ_K) (restrictSpin (hKsub i) τ_K) (α i) a_i a_i).symm
        rw [hsum_fac]
        have hc_eq : c_α_c = (c_α_c.re : ℂ) := Complex.ext rfl hc_α_nn.2
        rw [hc_eq]
        -- Pull `(c_α_c.re : ℂ)` into the `i0`-th factor of `∏ i, σ i ...`!
        have hprod_σ : ∏ i : Fin p, σ i (restrictSpin (hKsub i) σ_K) (restrictSpin (hKsub i) τ_K) =
            (c_α_c.re : ℂ) * ∏ i : Fin p, sigmaT i (restrictSpin (hKsub i) σ_K) (restrictSpin (hKsub i) τ_K) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun i => σ i (restrictSpin (hKsub i) σ_K) (restrictSpin (hKsub i) τ_K))
            (Finset.mem_univ i0)]
          rw [← Finset.mul_prod_erase Finset.univ (fun i => sigmaT i (restrictSpin (hKsub i) σ_K) (restrictSpin (hKsub i) τ_K))
            (Finset.mem_univ i0)]
          simp only [σ, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, mul_assoc]
          congr 2
          apply Finset.prod_congr rfl; intro i hi
          have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
          simp [hne]
        rw [hprod_σ]
    · -- Some `ni i (α i) = 0` or `mi i (α i) = 0`, so `P_tot α = 0`, hence `wα α = 0`!
      have hP0 : P_tot α = 0 := by
        have hex : ∃ i : Fin p, diagProj i (α i) = 0 := by
          by_cases h1 : ∀ i : Fin p, 0 < ni i (α i)
          · have h2 : ∃ i : Fin p, ¬ 0 < mi i (α i) := by
              by_contra h; push Not at h; exact hpos_dim ⟨h1, h⟩
            obtain ⟨i, hi⟩ := h2
            refine ⟨i, ?_⟩
            ext η₁ η₂
            simp only [diagProj, Matrix.diagonal_apply, Matrix.zero_apply]
            split_ifs with h12 hα
            · exfalso
              rcases h : ei i η₁ with ⟨β, a, b⟩
              rw [h] at hα; dsimp only at hα; subst hα
              have := b.isLt; omega
            · rfl
            · rfl
          · push Not at h1
            obtain ⟨i, hi⟩ := h1
            refine ⟨i, ?_⟩
            ext η₁ η₂
            simp only [diagProj, Matrix.diagonal_apply, Matrix.zero_apply]
            split_ifs with h12 hα
            · exfalso
              rcases h : ei i η₁ with ⟨β, a, b⟩
              rw [h] at hα; dsimp only at hα; subst hα
              have := a.isLt; omega
            · rfl
            · rfl
        obtain ⟨i, hi0⟩ := hex
        have hprojN0 : projN i (α i) = 0 := by simp [projN, hi0]
        have hPi0 : P i (α i) = 0 := by ext s t; simp [P, embedSpinOp, hprojN0]
        let others := (List.finRange p).erase i
        have hperm : (List.finRange p).Perm (i :: others) :=
          List.perm_cons_erase (List.mem_finRange i)
        have hfac : P_tot α = P i (α i) * others.foldr (fun j acc => P j (α j) * acc) 1 := by
          simp only [P_tot]
          rw [foldr_mul_perm_b1 (fun j => P j (α j)) hperm]
          · rfl
          · intro j₁ _ j₂ _
            by_cases h12 : j₁ = j₂
            · subst h12; rfl
            · exact hP_comm_P j₁ j₂ (α j₁) (α j₂) h12
        rw [hfac, hPi0, Matrix.zero_mul]
      refine ⟨fun _ => 0, fun _ => Matrix.PosSemidef.zero, ?_⟩
      have hw0 : wα α = 0 := by simp [wα, hP0]
      rw [hw0]
      ext σ_K τ_K
      rw [prodSpinContacts_apply_of_partition hKsub rfl hKiDisj]
      simp only [partialTraceSpin, Matrix.zero_apply, Finset.sum_const_zero]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hp⟩ : Fin p)) rfl
  -- Step 7: Reindex `Alpha` to `Fin m`!
  let m : ℕ := Fintype.card Alpha
  let eAlpha : Alpha ≃ Fin m := Fintype.equivFin Alpha
  refine ⟨m, fun u => wα (eAlpha.symm u), fun u => hwα_pos (eAlpha.symm u), ?_, fun u => hfactor (eAlpha.symm u)⟩
  change ω = _
  rw [hwα_sum, ← Equiv.sum_comp eAlpha.symm]

/-! ## 3. Main proof of Theorem B1, Part (b) (`theorem_B1_part_b_proof`) -/

/-- Distance in `ℓ∞` from site `x` to a nonempty finite set `S`. -/
private def distInfTo (S : Finset Site) (hS : S.Nonempty) (x : Site) : ℕ :=
  (S.image fun y => linfDist x y).min' (hS.image _)

private lemma distInfTo_le {S : Finset Site} (hS : S.Nonempty) (x : Site) {y : Site} (hy : y ∈ S) :
    distInfTo S hS x ≤ linfDist x y :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)

private lemma exists_mem_distInfTo {S : Finset Site} (hS : S.Nonempty) (x : Site) :
    ∃ y ∈ S, linfDist x y = distInfTo S hS x := by
  have hmem := Finset.min'_mem (S.image fun y => linfDist x y) (hS.image _)
  obtain ⟨y, hy, hEq⟩ := Finset.mem_image.mp hmem
  exact ⟨y, hy, hEq⟩

set_option maxHeartbeats 800000 in
/-- Proof of Theorem B1 (Theorem 5.1), Part (b) (`theorem_B1_part_b`), with `c_R` and `g₀`
depending only on `R` and `C_pref` depending only on `(R, C_K, C_asp)`. -/
theorem theorem_B1_part_b_proof
    (hBV : BravyiVyalyi2005Structure)
    (R : ℕ) (hR : 1 ≤ R) :
    ∃ (c_R : ℝ) (g₀ : ℕ), 0 < c_R ∧
      ∀ (C_K C_asp : ℝ), 0 < C_K → 1 ≤ C_asp →
        ∃ (C_pref : ℝ), 0 < C_pref ∧
          ∀ (Lx Ly g d : ℕ) (H_side β J lam : ℝ)
            (C : SideAnchoredContacts Lx Ly g H_side C_K C_asp)
            (D : Finset Site) (hD : D ⊆ openRect Lx Ly)
            (hKi : ∀ i : Fin C.p, C.K i ⊆ D)
            (sys : CommutingPerturbedSpinHam (openRect Lx Ly) d R J lam),
            g₀ ≤ g → 0 < β → lam ≤ b1Lambda0 β J R →
            SatisfiesSpinCornerOrder hKi (C_pref * Real.exp (-c_R * (g : ℝ)))
              (gibbsUnnorm β (sys.HCore D)) := by
  classical
  let c_R : ℝ := ((24 * R : ℕ) : ℝ)⁻¹
  let g₀ : ℕ := 24 * R
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  refine ⟨c_R, g₀, by positivity, ?_⟩
  intro C_K C_asp hCK hCasp
  obtain ⟨C_geom, hCgeom_pos, hCorner⟩ := goI_lemma_2_6_corner_count_proof C_K C_asp hCK hCasp
  let C_pref : ℝ := 2 * (900 * (R : ℝ) ^ 2 * C_geom)
  refine ⟨C_pref, by positivity, ?_⟩
  intro Lx Ly g d H_side β J lam C D hD hKi sys hg hβ hlam
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one sys.hd
  -- Step 1: Pass to `sysD : CommutingPerturbedSpinHam D d R J lam` with `sysD.H = sys.HCore D`.
  let sysD : CommutingPerturbedSpinHam D d R J lam := restrictCommutingSpinHam sys hD
  have hH_eq : sysD.H = sys.HCore D := restrictCommutingSpinHam_H_eq sys hD
  rw [← hH_eq]
  -- Step 2: Run the commuting-factor polymer decomposition on `D`.
  set valid : Finset (Finset (Finset Site)) := D.powerset.powerset.filter (IsB1ValidFamily R D)
  let L2 : Finset Site → Finset Site := fun P => P.biUnion fun x => linfBall D (2 * R) x
  let L3 : Finset Site → Finset Site := fun P => P.biUnion fun x => linfBall D (3 * R) x
  let unassigned : Finset (Finset Site) → Finset (Finset Site) :=
    fun ℱ => D.powerset.filter fun Y => sysD.h Y ≠ 0 ∧ ∀ P ∈ ℱ, Disjoint Y (L2 P)
  set ν : ℝ := 3 * Real.exp 1 * b1ParamA R / 2
  obtain ⟨CP, w_scalar, ω, hw_pos, hCP_spec, hCP_comm, hCY_comm, hh_comm, hω_eq, hω_pos, hgibbs, htail⟩ :=
    b1_commuting_factor_decomposition sysD hβ hlam
  -- Step 3: Strict `ℓ∞`-Voronoi cells around each `C.K i`.
  let cell : Fin C.p → Finset Site := fun i =>
    D.filter fun x => ∀ j : Fin C.p, j ≠ i →
      distInfTo (C.K i) (C.hNonempty i) x < distInfTo (C.K j) (C.hNonempty j) x
  have hCellD : ∀ i : Fin C.p, cell i ⊆ D := fun _ => Finset.filter_subset _ _
  have hKiCell : ∀ i : Fin C.p, C.K i ⊆ cell i := by
    intro i x hx
    refine Finset.mem_filter.mpr ⟨hKi i hx, fun j hji => ?_⟩
    have h0 : distInfTo (C.K i) (C.hNonempty i) x = 0 :=
      Nat.eq_zero_of_le_zero (le_trans (distInfTo_le (C.hNonempty i) x hx) (by simp [linfDist_self_b1]))
    obtain ⟨y, hy, hdist⟩ := exists_mem_distInfTo (C.hNonempty j) x
    have hsep : g ≤ l1Dist x y := C.hSep i j hji.symm x hx y hy
    have h2 : l1Dist x y ≤ 2 * linfDist x y := l1Dist_le_two_mul_linfDist x y
    have hpos : 0 < g := C.hg
    omega
  have hCellDisj : ∀ i j : Fin C.p, i ≠ j → Disjoint (cell i) (cell j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have h1 := (Finset.mem_filter.mp hxi).2 j hij.symm
    have h2 := (Finset.mem_filter.mp hxj).2 i hij
    omega
  -- Every background term `Y ⊆ D` with `sysD.h Y ≠ 0` touching `C.K i` stays inside `cell i` (since `g ≥ 24 R`).
  have hbg_stay : ∀ (Y : Finset Site) (i : Fin C.p),
      Y ⊆ D → sysD.h Y ≠ 0 → ¬ Disjoint Y (C.K i) → Y ⊆ cell i := by
    intro Y i hYD hhne hnd v hvY
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨u, huY, huKi⟩ := hnd
    refine Finset.mem_filter.mpr ⟨hYD hvY, fun j hji => ?_⟩
    have huv : linfDist u v ≤ R := le_trans (linfDist_le_linfDiam huY hvY) (sysD.h_diam Y hhne)
    have hdi : distInfTo (C.K i) (C.hNonempty i) v ≤ R := by
      calc distInfTo (C.K i) (C.hNonempty i) v ≤ linfDist v u := distInfTo_le (C.hNonempty i) v huKi
        _ = linfDist u v := linfDist_symm_b1 v u
        _ ≤ R := huv
    obtain ⟨w, hwKj, hvw⟩ := exists_mem_distInfTo (C.hNonempty j) v
    have hsep : g ≤ l1Dist u w := C.hSep i j hji.symm u huKi w hwKj
    have h2 : l1Dist u w ≤ 2 * linfDist u w := l1Dist_le_two_mul_linfDist u w
    have htri : linfDist u w ≤ linfDist u v + linfDist v w := linfDist_triangle_b1 u v w
    omega
  -- Step 4: Define bad polymers and bad families.
  let isBadPoly : Finset Site → Prop := fun P =>
    ∃ i : Fin C.p, ¬ Disjoint (L3 P) (C.K i) ∧ ¬ (L3 P ⊆ cell i)
  let goodFams : Finset (Finset (Finset Site)) :=
    valid.filter fun ℱ => ∀ P ∈ ℱ, ¬ isBadPoly P
  let badFams : Finset (Finset (Finset Site)) :=
    valid.filter fun ℱ => ∃ P ∈ ℱ, isBadPoly P
  -- Step 5: Bound `∑ ℱ ∈ badFams, ω ℱ ≤ₗ (C_pref * exp (-c_R * g)) • gibbsUnnorm β sysD.H`.
  have hbad_bound :
      loewnerLe (∑ ℱ ∈ badFams, ω ℱ)
        (((C_pref * Real.exp (-c_R * (g : ℝ)) : ℝ) : ℂ) • gibbsUnnorm β sysD.H) := by
    let badPolys : Finset (Finset Site) :=
      D.powerset.filter fun P => IsB1Connected R P ∧ isBadPoly P
    -- Every bad `ℱ` contains some `P ∈ badPolys`, so `∑_{badFams} ω ℱ ≤ₗ ∑_{P ∈ badPolys} ∑_{ℱ ∋ P} ω ℱ`.
    have hcover : loewnerLe (∑ ℱ ∈ badFams, ω ℱ)
        (∑ P ∈ badPolys, ∑ ℱ ∈ valid.filter (fun ℱ => ({P} : Finset (Finset Site)) ⊆ ℱ), ω ℱ) := by
      -- For each `ℱ ∈ badFams`, `ω ℱ ≤ₗ ∑_{P ∈ badPolys} (if P ∈ ℱ then ω ℱ else 0)`.
      have hswap : ∑ P ∈ badPolys, ∑ ℱ ∈ valid.filter (fun ℱ => ({P} : Finset (Finset Site)) ⊆ ℱ), ω ℱ =
          ∑ ℱ ∈ valid, ∑ P ∈ badPolys, if P ∈ ℱ then ω ℱ else 0 := by
        simp_rw [Finset.sum_filter, Finset.singleton_subset_iff]
        rw [Finset.sum_comm]
      rw [hswap]
      have hsub : badFams ⊆ valid := Finset.filter_subset _ _
      refine loewnerLe_trans ?_ (loewnerLe_sub_sum_subset hsub
        (fun ℱ => ∑ P ∈ badPolys, if P ∈ ℱ then ω ℱ else 0)
        (fun ℱ hℱ => posSemidef_sum_b1 _ _ fun P _ => by
          split_ifs
          · exact hω_pos ℱ hℱ
          · exact Matrix.PosSemidef.zero))
      apply loewnerLe_sum; intro ℱ hℱ
      obtain ⟨hℱv, P, hPℱ, hPbad⟩ := Finset.mem_filter.mp hℱ
      have hPmem : P ∈ badPolys := by
        have hval := (Finset.mem_filter.mp hℱv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hval.1 P hPℱ).1, (hval.1 P hPℱ).2, hPbad⟩
      have hsingle : ω ℱ = ∑ Q ∈ ({P} : Finset (Finset Site)), if Q ∈ ℱ then ω ℱ else 0 := by
        rw [Finset.sum_singleton, if_pos hPℱ]
      conv_lhs => rw [hsingle]
      exact loewnerLe_sub_sum_subset (Finset.singleton_subset_iff.mpr hPmem) _ fun Q _ => by
        split_ifs
        · exact hω_pos ℱ hℱv
        · exact Matrix.PosSemidef.zero
    -- By tail bound `(5.2)`, each `P ∈ badPolys` contributes `≤ₗ ν^|P| • W`.
    have htail_sum :
        loewnerLe (∑ P ∈ badPolys, ∑ ℱ ∈ valid.filter (fun ℱ => ({P} : Finset (Finset Site)) ⊆ ℱ), ω ℱ)
          (((∑ P ∈ badPolys, ν ^ P.card : ℝ) : ℂ) • gibbsUnnorm β sysD.H) := by
      rw [Complex.ofReal_sum, Finset.sum_smul]
      apply loewnerLe_sum; intro P hP
      obtain ⟨hPD, hPconn, _⟩ := Finset.mem_filter.mp hP
      have hsing_val : ({P} : Finset (Finset Site)) ∈ valid := by
        simp only [valid, Finset.mem_filter, Finset.mem_powerset, IsB1ValidFamily]
        refine ⟨fun Q hQ => by rw [Finset.mem_singleton.mp hQ]; exact hPD,
          ⟨fun Q hQ => by rw [Finset.mem_singleton.mp hQ]; exact ⟨Finset.mem_powerset.mp hPD, hPconn⟩,
           fun Q₁ hQ₁ Q₂ hQ₂ hne => absurd ((Finset.mem_singleton.mp hQ₁).trans
             (Finset.mem_singleton.mp hQ₂).symm) hne⟩⟩
      have h1 := htail {P} hsing_val
      rw [Finset.sum_singleton] at h1
      exact h1
    -- Now bound the scalar sum `∑ P ∈ badPolys, ν ^ P.card ≤ C_pref * exp (-c_R * g)`!
    have hW_pos : (gibbsUnnorm β sysD.H).PosSemidef := by
      rw [hgibbs]; exact posSemidef_sum_b1 _ _ hω_pos
    suffices hscalar : ∑ P ∈ badPolys, ν ^ P.card ≤ C_pref * Real.exp (-c_R * (g : ℝ)) by
      exact loewnerLe_trans (loewnerLe_trans hcover htail_sum) (loewnerLe_smul_mono hW_pos hscalar)
    -- Every `P ∈ badPolys` has `24 * R * P.card ≥ g` and some root `x ∈ P` within `ℓ¹`-distance `30 * R * P.card` of 2 contacts!
    have hbad_geom : ∀ P ∈ badPolys,
        g ≤ 24 * R * P.card ∧
        ∃ x ∈ P, ∃ i j : Fin C.p, i ≠ j ∧
          (∃ y ∈ C.K i, l1Dist x y ≤ 30 * R * P.card) ∧
          (∃ z ∈ C.K j, l1Dist x z ≤ 30 * R * P.card) := by
      intro P hP
      obtain ⟨hPD, hPconn, i, hnd, hnotSub⟩ := Finset.mem_filter.mp hP
      have hs_pos : 1 ≤ P.card := Finset.card_pos.mpr hPconn.1
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨u, huL3, huKi⟩ := hnd
      have hv_ex : ∃ v ∈ L3 P, v ∉ cell i := by
        by_contra hall; push Not at hall; exact hnotSub hall
      obtain ⟨v, hvL3, hvnot⟩ := hv_ex
      have hvD : v ∈ D := by
        obtain ⟨x, _, hxb⟩ := Finset.mem_biUnion.mp hvL3
        exact (Finset.mem_filter.mp hxb).1
      have hj_ex : ∃ j : Fin C.p, j ≠ i ∧
          distInfTo (C.K j) (C.hNonempty j) v ≤ distInfTo (C.K i) (C.hNonempty i) v := by
        by_contra hall; push Not at hall
        exact hvnot (Finset.mem_filter.mpr ⟨hvD, fun j hji => by have := hall j hji; omega⟩)
      obtain ⟨j, hji, hdj_le⟩ := hj_ex
      obtain ⟨w, hwKj, hvw⟩ := exists_mem_distInfTo (C.hNonempty j) v
      have hdiam : linfDiam (L3 P) ≤ 6 * R * P.card := linfDiam_ball3_le D hPconn
      have huv : linfDist u v ≤ 6 * R * P.card := le_trans (linfDist_le_linfDiam huL3 hvL3) hdiam
      have hdi_v : distInfTo (C.K i) (C.hNonempty i) v ≤ 6 * R * P.card := by
        calc distInfTo (C.K i) (C.hNonempty i) v ≤ linfDist v u := distInfTo_le (C.hNonempty i) v huKi
          _ = linfDist u v := linfDist_symm_b1 v u
          _ ≤ 6 * R * P.card := huv
      have hvw_le : linfDist v w ≤ 6 * R * P.card := by omega
      have huw : linfDist u w ≤ 12 * R * P.card :=
        le_trans (linfDist_triangle_b1 u v w) (by nlinarith)
      have hsep : g ≤ l1Dist u w := C.hSep i j hji.symm u huKi w hwKj
      have h2uw : l1Dist u w ≤ 2 * linfDist u w := l1Dist_le_two_mul_linfDist u w
      have hg_le : g ≤ 24 * R * P.card := by nlinarith
      -- Root `x ∈ P` with `linfDist x u ≤ 3 * R` (from `u ∈ L3 P`).
      obtain ⟨x, hxP, hxu_b⟩ := Finset.mem_biUnion.mp huL3
      have hxu : linfDist x u ≤ 3 * R := (Finset.mem_filter.mp hxu_b).2
      have hxw : linfDist x w ≤ 15 * R * P.card :=
        le_trans (linfDist_triangle_b1 x u w) (by nlinarith)
      refine ⟨hg_le, x, hxP, i, j, hji.symm, ⟨u, huKi, ?_⟩, ⟨w, hwKj, ?_⟩⟩
      · have := l1Dist_le_two_mul_linfDist x u; nlinarith
      · have := l1Dist_le_two_mul_linfDist x w; nlinarith
    -- Group `badPolys` by size `s ∈ Finset.Icc s_min D.card`, where `s_min := (g + 24 * R - 1) / (24 * R)`.
    let s_min : ℕ := (g + 24 * R - 1) / (24 * R)
    have hs_min_ge : g ≤ 24 * R * s_min := by
      dsimp only [s_min]
      have hpos : 0 < 24 * R := by omega
      have hmod := Nat.div_add_mod (g + 24 * R - 1) (24 * R)
      have hlt := Nat.mod_lt (g + 24 * R - 1) hpos
      omega
    have hs_min_le_s : ∀ P ∈ badPolys, s_min ≤ P.card := by
      intro P hP
      dsimp only [s_min]
      have h1 := (hbad_geom P hP).1
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      exact le_trans (by omega : g + 24 * R - 1 ≤ g + (24 * R - 1))
        (Nat.add_le_add_right h1 (24 * R - 1))
    have hs_min_pos : 1 ≤ s_min := by
      dsimp only [s_min]
      exact Nat.div_pos (by dsimp only [g₀] at hg; omega) (by omega)
    let badOfSize : ℕ → Finset (Finset Site) := fun s => badPolys.filter fun P => P.card = s
    have hsplit_s : ∑ P ∈ badPolys, ν ^ P.card =
        ∑ s ∈ Finset.Icc s_min D.card, ∑ P ∈ badOfSize s, ν ^ P.card := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext P
        simp only [Finset.mem_biUnion, Finset.mem_Icc, badOfSize, Finset.mem_filter]
        constructor
        · intro hP
          have hPD : P ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
          exact ⟨P.card, ⟨hs_min_le_s P hP, Finset.card_le_card hPD⟩, hP, rfl⟩
        · rintro ⟨_, _, hP, _⟩; exact hP
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro P h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    -- Bound `(badOfSize s).card` using `hCorner.2.2` and `card_connected_rooted_le`!
    set D_deg : ℕ := (12 * R + 1) ^ 2
    have hcard_size : ∀ s ∈ Finset.Icc s_min D.card,
        ((badOfSize s).card : ℝ) ≤ (900 * (R : ℝ) ^ 2 * C_geom) * (s : ℝ) ^ 2 * ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) := by
      intro s hs
      have hs1 : 1 ≤ s := le_trans hs_min_pos (Finset.mem_Icc.mp hs).1
      let roots := (openRect Lx Ly).filter fun x =>
        ∃ i j : Fin C.p, i ≠ j ∧
          (∃ y ∈ C.K i, l1Dist x y ≤ 30 * R * s) ∧
          (∃ z ∈ C.K j, l1Dist x z ≤ 30 * R * s)
      have hsub : badOfSize s ⊆ (roots ∩ D).biUnion fun x =>
          D.powerset.filter fun P => x ∈ P ∧ P.card = s ∧ IsB1Connected R P := by
        intro P hP
        obtain ⟨hPbad, hPcard⟩ := Finset.mem_filter.mp hP
        obtain ⟨hPD, hPconn, _⟩ := Finset.mem_filter.mp hPbad
        obtain ⟨_, x, hxP, i, j, hij, hy, hz⟩ := hbad_geom P hPbad
        rw [hPcard] at hy hz
        have hxD : x ∈ D := Finset.mem_powerset.mp hPD hxP
        refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨hD hxD, i, j, hij, hy, hz⟩, hxD⟩,
          Finset.mem_filter.mpr ⟨hPD, hxP, hPcard, hPconn⟩⟩
      have hcard1 : ((badOfSize s).card : ℝ) ≤
          ∑ x ∈ roots ∩ D,
            (((D.powerset.filter fun P => x ∈ P ∧ P.card = s ∧ IsB1Connected R P).card : ℕ) : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      have hcard2 : ∑ x ∈ roots ∩ D,
            (((D.powerset.filter fun P => x ∈ P ∧ P.card = s ∧ IsB1Connected R P).card : ℕ) : ℝ) ≤
          ((roots ∩ D).card : ℝ) * ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) := by
        calc _ ≤ ∑ _x ∈ roots ∩ D, ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) := by
              apply Finset.sum_le_sum; intro x hx
              exact card_connected_rooted_le D R s x hR hs1 (Finset.mem_inter.mp hx).2
          _ = ((roots ∩ D).card : ℝ) * ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) := by simp
      have hroots_le : ((roots ∩ D).card : ℝ) ≤ C_geom * ((30 * R * s : ℕ) : ℝ) ^ 2 := by
        have h1 : ((roots ∩ D).card : ℝ) ≤ (roots.card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.inter_subset_left
        have h2r : g ≤ 2 * (30 * R * s) := by
          have := (Finset.mem_Icc.mp hs).1; nlinarith
        exact le_trans h1 ((hCorner Lx Ly g H_side C).2.2 (30 * R * s) h2r)
      have h30 : C_geom * ((30 * R * s : ℕ) : ℝ) ^ 2 = (900 * (R : ℝ) ^ 2 * C_geom) * (s : ℝ) ^ 2 := by
        push_cast; ring
      calc ((badOfSize s).card : ℝ)
          ≤ ((roots ∩ D).card : ℝ) * ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) := le_trans hcard1 hcard2
        _ ≤ (C_geom * ((30 * R * s : ℕ) : ℝ) ^ 2) * ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) :=
            mul_le_mul_of_nonneg_right hroots_le (by positivity)
        _ = (900 * (R : ℝ) ^ 2 * C_geom) * (s : ℝ) ^ 2 * ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) := by rw [h30]
    -- Geometric series bound using `4 * (4 * D_deg * ν) ≤ exp (-1)`!
    have hν_pos : 0 < ν := by have := b1ParamA_pos_b1 R; positivity
    have hstep_r : 4 * (((4 * D_deg : ℕ) : ℝ) * ν) ≤ Real.exp (-1) := by
      have hDa : (D_deg : ℝ) * b1ParamA R = (10 : ℝ) ^ (-12 : ℤ) := by
        simpa [D_deg] using b1ParamA_mul_D_b1 R
      have he_le : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hprod : 4 * (((4 * D_deg : ℕ) : ℝ) * ν) = 24 * Real.exp 1 * (10 : ℝ) ^ (-12 : ℤ) := by
        simp only [ν]; push_cast
        calc 4 * (4 * (D_deg : ℝ) * (3 * Real.exp 1 * b1ParamA R / 2))
            = 24 * Real.exp 1 * ((D_deg : ℝ) * b1ParamA R) := by ring
          _ = 24 * Real.exp 1 * (10 : ℝ) ^ (-12 : ℤ) := by rw [hDa]
      rw [hprod]
      have hexp_ge : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) he_le
      have h1 : 24 * Real.exp 1 * (10 : ℝ) ^ (-12 : ℤ) ≤ 24 * 3 * (10 : ℝ) ^ (-12 : ℤ) := by
        gcongr
      have h2 : (24 : ℝ) * 3 * (10 : ℝ) ^ (-12 : ℤ) ≤ 1 / 3 := by norm_num
      exact le_trans h1 (le_trans h2 hexp_ge)
    have hD_ge1 : (1 : ℝ) ≤ ((4 * D_deg : ℕ) : ℝ) := by
      have : 1 ≤ 4 * D_deg := by simp only [D_deg]; nlinarith
      exact_mod_cast this
    have hterm_le : ∀ s ∈ Finset.Icc s_min D.card,
        ∑ P ∈ badOfSize s, ν ^ P.card ≤ (900 * (R : ℝ) ^ 2 * C_geom) * (Real.exp (-1)) ^ s := by
      intro s hs
      have hs1 : 1 ≤ s := le_trans hs_min_pos (Finset.mem_Icc.mp hs).1
      have hsum_eq : ∑ P ∈ badOfSize s, ν ^ P.card = ((badOfSize s).card : ℝ) * ν ^ s := by
        rw [Finset.sum_congr rfl (fun P hP => by rw [(Finset.mem_filter.mp hP).2])]
        simp
      rw [hsum_eq]
      have hpow_le : ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) ≤ ((4 * D_deg : ℕ) : ℝ) ^ s :=
        pow_le_pow_right₀ hD_ge1 (Nat.sub_le s 1)
      have h1 : ((badOfSize s).card : ℝ) * ν ^ s ≤
          (900 * (R : ℝ) ^ 2 * C_geom) * ((s : ℝ) ^ 2 * (((4 * D_deg : ℕ) : ℝ) * ν) ^ s) := by
        calc ((badOfSize s).card : ℝ) * ν ^ s
            ≤ ((900 * (R : ℝ) ^ 2 * C_geom) * (s : ℝ) ^ 2 * ((4 * D_deg : ℕ) : ℝ) ^ (s - 1)) * ν ^ s :=
              mul_le_mul_of_nonneg_right (hcard_size s hs) (by positivity)
          _ ≤ ((900 * (R : ℝ) ^ 2 * C_geom) * (s : ℝ) ^ 2 * ((4 * D_deg : ℕ) : ℝ) ^ s) * ν ^ s := by
              gcongr
          _ = (900 * (R : ℝ) ^ 2 * C_geom) * ((s : ℝ) ^ 2 * (((4 * D_deg : ℕ) : ℝ) * ν) ^ s) := by
              rw [mul_pow]; ring
      have h2 : (s : ℝ) ^ 2 * (((4 * D_deg : ℕ) : ℝ) * ν) ^ s ≤ (Real.exp (-1)) ^ s := by
        calc (s : ℝ) ^ 2 * (((4 * D_deg : ℕ) : ℝ) * ν) ^ s
            ≤ (4 : ℝ) ^ s * (((4 * D_deg : ℕ) : ℝ) * ν) ^ s :=
              mul_le_mul_of_nonneg_right (nat_sq_le_four_pow s) (by positivity)
          _ = (4 * (((4 * D_deg : ℕ) : ℝ) * ν)) ^ s := (mul_pow _ _ _).symm
          _ ≤ (Real.exp (-1)) ^ s := pow_le_pow_left₀ (by positivity) hstep_r s
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    -- Sum the finite geometric series `∑_{s ∈ Icc s_min D.card} (exp (-1)) ^ s ≤ 2 * (exp (-1)) ^ s_min`!
    have hgeom : ∑ s ∈ Finset.Icc s_min D.card, (Real.exp (-1)) ^ s ≤ 2 * (Real.exp (-1)) ^ s_min := by
      by_cases hle : s_min ≤ D.card
      · let r : ℝ := Real.exp (-1)
        have hr0 : 0 ≤ r := (Real.exp_pos _).le
        have hr_le : r ≤ (1 : ℝ) / 2 := by
          have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          simp only [r, Real.exp_neg]
          rw [inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) he2
        have hr_lt1 : r < 1 := by linarith
        have hshift : ∑ s ∈ Finset.Icc s_min D.card, r ^ s =
            r ^ s_min * ∑ k ∈ Finset.range (D.card + 1 - s_min), r ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun s _ => s - s_min) ?_ ?_ ?_ ?_
          · intro s hs; simp only [Finset.mem_Icc] at hs; simp only [Finset.mem_range]; omega
          · intro s₁ hs₁ s₂ hs₂ heq; simp only [Finset.mem_Icc] at hs₁ hs₂; omega
          · intro k hk; simp only [Finset.mem_range] at hk
            refine ⟨s_min + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro s hs; simp only [Finset.mem_Icc] at hs
            rw [← pow_add, Nat.add_sub_of_le hs.1]
        rw [hshift, geom_sum_eq hr_lt1.ne]
        have h1 : (r ^ (D.card + 1 - s_min) - 1) / (r - 1) ≤ 2 := by
          have hden : 1 - r ≥ (1 : ℝ) / 2 := by linarith
          have hnum : 1 - r ^ (D.card + 1 - s_min) ≤ 1 := by
            have : 0 ≤ r ^ (D.card + 1 - s_min) := pow_nonneg hr0 _
            linarith
          have hneg : (r ^ (D.card + 1 - s_min) - 1) / (r - 1) = (1 - r ^ (D.card + 1 - s_min)) / (1 - r) := by
            rw [← neg_div_neg_eq]; congr 1 <;> ring
          rw [hneg, div_le_iff₀ (by linarith)]
          linarith
        calc r ^ s_min * ((r ^ (D.card + 1 - s_min) - 1) / (r - 1))
            ≤ r ^ s_min * 2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hr0 _)
          _ = 2 * r ^ s_min := by ring
      · have hemp : Finset.Icc s_min D.card = ∅ := Finset.Icc_eq_empty hle
        rw [hemp, Finset.sum_empty]; positivity
    have hexp_smin : (Real.exp (-1)) ^ s_min ≤ Real.exp (-c_R * (g : ℝ)) := by
      rw [← Real.exp_natCast_mul]
      apply Real.exp_le_exp.mpr
      have hg_r : (g : ℝ) ≤ ((24 * R : ℕ) : ℝ) * (s_min : ℝ) := by exact_mod_cast hs_min_ge
      have h24 : (0 : ℝ) < ((24 * R : ℕ) : ℝ) := by positivity
      have hdiv : (g : ℝ) / ((24 * R : ℕ) : ℝ) ≤ (s_min : ℝ) := (div_le_iff₀ h24).mpr (by linarith)
      simp only [c_R]
      rw [div_eq_mul_inv] at hdiv
      linarith
    calc ∑ P ∈ badPolys, ν ^ P.card
        = ∑ s ∈ Finset.Icc s_min D.card, ∑ P ∈ badOfSize s, ν ^ P.card := hsplit_s
      _ ≤ ∑ s ∈ Finset.Icc s_min D.card, (900 * (R : ℝ) ^ 2 * C_geom) * (Real.exp (-1)) ^ s :=
          Finset.sum_le_sum hterm_le
      _ = (900 * (R : ℝ) ^ 2 * C_geom) * ∑ s ∈ Finset.Icc s_min D.card, (Real.exp (-1)) ^ s :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (900 * (R : ℝ) ^ 2 * C_geom) * (2 * (Real.exp (-1)) ^ s_min) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ (900 * (R : ℝ) ^ 2 * C_geom) * (2 * Real.exp (-c_R * (g : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_smin (by norm_num)) (by positivity)
      _ = C_pref * Real.exp (-c_R * (g : ℝ)) := by simp only [C_pref]; ring
  -- Step 6: On each good family `ℱ ∈ goodFams`, apply `b1_partB_bv05_contact_split`!
  let K : Finset Site := Finset.univ.biUnion C.K
  have hKsub : ∀ i : Fin C.p, C.K i ⊆ K := fun i _ hx =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
  have hKD : K ⊆ D := Finset.biUnion_subset.mpr fun i _ => hKi i
  have hgood_split : ∀ ℱ ∈ goodFams,
      ∃ (mℱ : ℕ) (wℱ : Fin mℱ → SpinOp D d),
        (∀ u : Fin mℱ, (wℱ u).PosSemidef) ∧
        ω ℱ = ∑ u : Fin mℱ, wℱ u ∧
        (∀ u : Fin mℱ, ∃ σ : (i : Fin C.p) → SpinOp (C.K i) d,
          (∀ i : Fin C.p, (σ i).PosSemidef) ∧
          partialTraceSpin (Λ := D) (S := K) (wℱ u) = prodSpinContacts hKsub σ) := by
    intro ℱ hℱg
    obtain ⟨hℱv, hgoodP⟩ := Finset.mem_filter.mp hℱg
    have hval := (Finset.mem_filter.mp hℱv).2
    -- Partition polymers `P ∈ ℱ` and `Y ∈ unassigned ℱ` into those touching `C.K i` (`i : Fin C.p`) and the rest!
    let P_touch : Fin C.p → Finset (Finset Site) := fun i =>
      ℱ.filter fun P => ¬ Disjoint (L3 P) (C.K i)
    let P_rem : Finset (Finset Site) :=
      ℱ.filter fun P => ∀ i : Fin C.p, Disjoint (L3 P) (C.K i)
    let Y_touch : Fin C.p → Finset (Finset Site) := fun i =>
      (unassigned ℱ).filter fun Y => ¬ Disjoint Y (C.K i)
    let Y_rem : Finset (Finset Site) :=
      (unassigned ℱ).filter fun Y => ∀ i : Fin C.p, Disjoint Y (C.K i)
    -- Every `P ∈ P_touch i` has `L3 P ⊆ cell i`, and every `Y ∈ Y_touch i` has `Y ⊆ cell i`!
    have hPt_sub : ∀ (i : Fin C.p), ∀ P ∈ P_touch i, L3 P ⊆ cell i := by
      intro i P hP
      obtain ⟨hPℱ, hnd⟩ := Finset.mem_filter.mp hP
      by_contra hnot
      exact hgoodP P hPℱ ⟨i, hnd, hnot⟩
    have hYt_sub : ∀ (i : Fin C.p), ∀ Y ∈ Y_touch i, Y ⊆ cell i := by
      intro i Y hY
      obtain ⟨hYu, hnd⟩ := Finset.mem_filter.mp hY
      obtain ⟨hYD, hhne, _⟩ := Finset.mem_filter.mp hYu
      exact hbg_stay Y i (Finset.mem_powerset.mp hYD) hhne hnd
    -- Therefore `P_touch i` are pairwise disjoint across `i`, and disjoint from `P_rem`!
    have hPt_disj : ∀ i j : Fin C.p, i ≠ j → Disjoint (P_touch i) (P_touch j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro P hPi hPj
      have hnd := (Finset.mem_filter.mp hPi).2
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨x, hxL, hxKi⟩ := hnd
      exact (Finset.disjoint_left.mp (hCellDisj i j hij)) (hKiCell i hxKi) (hPt_sub j P hPj hxL)
    have hYt_disj : ∀ i j : Fin C.p, i ≠ j → Disjoint (Y_touch i) (Y_touch j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro Y hYi hYj
      have hnd := (Finset.mem_filter.mp hYi).2
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨x, hxY, hxKi⟩ := hnd
      exact (Finset.disjoint_left.mp (hCellDisj i j hij)) (hKiCell i hxKi) (hYt_sub j Y hYj hxY)
    -- Define `A i` (supported on `cell i`) and `R_op` (supported on `D \ K`)!
    let A : Fin C.p → SpinOp D d := fun i =>
      ((P_touch i).toList.foldr (fun P acc => CP P * acc) 1) *
      ((Y_touch i).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1)
    let R_op : SpinOp D d :=
      (w_scalar ℱ : ℂ) •
        ((P_rem.toList.foldr (fun P acc => CP P * acc) 1) *
         (Y_rem.toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1))
    have hA_supp : ∀ i : Fin C.p, SpinSupportedOn (cell i) (A i) := by
      intro i
      apply spinSupportedOn_mul_b1
      · apply spinSupportedOn_foldr_b1; intro P hP
        have hPm := Finset.mem_toList.mp hP
        have hPℱ := (Finset.mem_filter.mp hPm).1
        exact spinSupportedOn_mono' (hPt_sub i P hPm) (hCP_spec P (hval.1 P hPℱ).2).2
      · apply spinSupportedOn_foldr_b1; intro Y hY
        have hYm := Finset.mem_toList.mp hY
        exact spinSupportedOn_mono' (hYt_sub i Y hYm)
          (spinSupportedOn_matExp_b1 (spinSupportedOn_smul_b1 _ (sysD.h_supp Y)))
    have hR_supp : SpinSupportedOn (D \ K) R_op := by
      apply spinSupportedOn_smul_b1
      apply spinSupportedOn_mul_b1
      · apply spinSupportedOn_foldr_b1; intro P hP
        have hPm := Finset.mem_toList.mp hP
        obtain ⟨hPℱ, hdisj⟩ := Finset.mem_filter.mp hPm
        apply spinSupportedOn_mono' _ (hCP_spec P (hval.1 P hPℱ).2).2
        intro x hxL
        have hxD : x ∈ D := by
          obtain ⟨y, _, hyb⟩ := Finset.mem_biUnion.mp hxL
          exact (Finset.mem_filter.mp hyb).1
        refine Finset.mem_sdiff.mpr ⟨hxD, fun hxK => ?_⟩
        obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxK
        exact (Finset.disjoint_left.mp (hdisj i)) hxL hxi
      · apply spinSupportedOn_foldr_b1; intro Y hY
        have hYm := Finset.mem_toList.mp hY
        obtain ⟨hYu, hdisj⟩ := Finset.mem_filter.mp hYm
        have hYD : Y ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hYu).1
        apply spinSupportedOn_mono' _ (spinSupportedOn_matExp_b1 (spinSupportedOn_smul_b1 _ (sysD.h_supp Y)))
        intro x hxY
        refine Finset.mem_sdiff.mpr ⟨hYD hxY, fun hxK => ?_⟩
        obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxK
        exact (Finset.disjoint_left.mp (hdisj i)) hxY hxi
    have hCP_comm_ℱ : ∀ P ∈ ℱ, ∀ Q ∈ ℱ, CP P * CP Q = CP Q * CP P := by
      intro P hP Q hQ
      by_cases hPQ : P = Q
      · subst hPQ; rfl
      · exact hCP_comm P Q (hval.2 P hP Q hQ hPQ)
    have hA_pos : ∀ i : Fin C.p, (A i).PosSemidef := by
      intro i
      have h1 : ((P_touch i).toList.foldr (fun P acc => CP P * acc) 1).PosSemidef :=
        posSemidef_foldr_mul_b1 CP _
          (fun P hP => (hCP_spec P (hval.1 P (Finset.mem_filter.mp (Finset.mem_toList.mp hP)).1).2).1)
          (fun P hP Q hQ => hCP_comm_ℱ P (Finset.mem_filter.mp (Finset.mem_toList.mp hP)).1
            Q (Finset.mem_filter.mp (Finset.mem_toList.mp hQ)).1)
      have h2 : ((Y_touch i).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1).PosSemidef :=
        posSemidef_foldr_mul_b1 (fun Y => matExp ((-β : ℂ) • sysD.h Y)) _
          (fun Y _ => by simpa [Complex.ofReal_neg] using matExp_real_smul_posSemidef (sysD.h_herm Y) (-β))
          (fun Y₁ _ Y₂ _ => hh_comm Y₁ Y₂)
      have hc : ((P_touch i).toList.foldr (fun P acc => CP P * acc) 1) *
          ((Y_touch i).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1) =
          ((Y_touch i).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1) *
          ((P_touch i).toList.foldr (fun P acc => CP P * acc) 1) := by
        apply foldr_mul_comm_left_b1; intro Y hY; symm
        apply foldr_mul_comm_left_b1; intro P hP
        exact (hCY_comm ℱ hℱv P (Finset.mem_filter.mp (Finset.mem_toList.mp hP)).1
          Y (Finset.mem_filter.mp (Finset.mem_toList.mp hY)).1).symm
      exact posSemidef_mul_comm_b1 h1 h2 hc
    have hR_pos : R_op.PosSemidef := by
      have h1 : (P_rem.toList.foldr (fun P acc => CP P * acc) 1).PosSemidef :=
        posSemidef_foldr_mul_b1 CP _
          (fun P hP => (hCP_spec P (hval.1 P (Finset.mem_filter.mp (Finset.mem_toList.mp hP)).1).2).1)
          (fun P hP Q hQ => hCP_comm_ℱ P (Finset.mem_filter.mp (Finset.mem_toList.mp hP)).1
            Q (Finset.mem_filter.mp (Finset.mem_toList.mp hQ)).1)
      have h2 : (Y_rem.toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1).PosSemidef :=
        posSemidef_foldr_mul_b1 (fun Y => matExp ((-β : ℂ) • sysD.h Y)) _
          (fun Y _ => by simpa [Complex.ofReal_neg] using matExp_real_smul_posSemidef (sysD.h_herm Y) (-β))
          (fun Y₁ _ Y₂ _ => hh_comm Y₁ Y₂)
      have hc : (P_rem.toList.foldr (fun P acc => CP P * acc) 1) *
          (Y_rem.toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1) =
          (Y_rem.toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1) *
          (P_rem.toList.foldr (fun P acc => CP P * acc) 1) := by
        apply foldr_mul_comm_left_b1; intro Y hY; symm
        apply foldr_mul_comm_left_b1; intro P hP
        exact (hCY_comm ℱ hℱv P (Finset.mem_filter.mp (Finset.mem_toList.mp hP)).1
          Y (Finset.mem_filter.mp (Finset.mem_toList.mp hY)).1).symm
      exact (posSemidef_mul_comm_b1 h1 h2 hc).smul (complex_ofReal_nonneg_b1 (hw_pos ℱ hℱv).le)
    have hAR_comm : ∀ i : Fin C.p, A i * R_op = R_op * A i := by
      intro i
      -- Every factor in `A i` commutes with every factor in `R_op`!
      have hcPP : (P_touch i).toList.foldr (fun P acc => CP P * acc) 1 *
          (P_rem.toList.foldr (fun P acc => CP P * acc) 1) =
          (P_rem.toList.foldr (fun P acc => CP P * acc) 1) *
          (P_touch i).toList.foldr (fun P acc => CP P * acc) 1 := by
        apply foldr_mul_comm_left_b1; intro Q hQ; symm
        apply foldr_mul_comm_left_b1; intro P hP
        exact (hCP_comm_ℱ P (Finset.mem_filter.mp (Finset.mem_toList.mp hP)).1
          Q (Finset.mem_filter.mp (Finset.mem_toList.mp hQ)).1).symm
      have hcPY : (P_touch i).toList.foldr (fun P acc => CP P * acc) 1 *
          (Y_rem.toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1) =
          (Y_rem.toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1) *
          (P_touch i).toList.foldr (fun P acc => CP P * acc) 1 := by
        apply foldr_mul_comm_left_b1; intro Y hY; symm
        apply foldr_mul_comm_left_b1; intro P hP
        exact (hCY_comm ℱ hℱv P (Finset.mem_filter.mp (Finset.mem_toList.mp hP)).1
          Y (Finset.mem_filter.mp (Finset.mem_toList.mp hY)).1).symm
      have hcYP : (Y_touch i).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1 *
          (P_rem.toList.foldr (fun P acc => CP P * acc) 1) =
          (P_rem.toList.foldr (fun P acc => CP P * acc) 1) *
          (Y_touch i).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1 := by
        apply foldr_mul_comm_left_b1; intro P hP; symm
        apply foldr_mul_comm_left_b1; intro Y hY
        exact hCY_comm ℱ hℱv P (Finset.mem_filter.mp (Finset.mem_toList.mp hP)).1
          Y (Finset.mem_filter.mp (Finset.mem_toList.mp hY)).1
      have hcYY : (Y_touch i).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1 *
          (Y_rem.toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1) =
          (Y_rem.toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1) *
          (Y_touch i).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1 := by
        apply foldr_mul_comm_left_b1; intro Y₂ _; symm
        apply foldr_mul_comm_left_b1; intro Y₁ _
        exact hh_comm Y₂ Y₁
      simp only [A, R_op, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      set P1 := (P_touch i).toList.foldr (fun P acc => CP P * acc) 1
      set Y1 := (Y_touch i).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1
      set P2 := P_rem.toList.foldr (fun P acc => CP P * acc) 1
      set Y2 := Y_rem.toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1
      calc (P1 * Y1) * (P2 * Y2) = P1 * (Y1 * P2) * Y2 := by simp only [Matrix.mul_assoc]
        _ = (P1 * P2) * (Y1 * Y2) := by rw [hcYP]; simp only [Matrix.mul_assoc]
        _ = (P2 * P1) * (Y2 * Y1) := by rw [hcPP, hcYY]
        _ = P2 * (P1 * Y2) * Y1 := by simp only [Matrix.mul_assoc]
        _ = (P2 * Y2) * (P1 * Y1) := by rw [hcPY]; simp only [Matrix.mul_assoc]
    -- Show `ω ℱ = ((List.finRange C.p).foldr (fun i acc => A i * acc) 1) * R_op`!
    have hω_fac : ω ℱ = ((List.finRange C.p).foldr (fun i acc => A i * acc) 1) * R_op := by
      rw [hω_eq ℱ hℱv]
      have hℱ_part : ℱ = (Finset.univ.biUnion P_touch) ∪ P_rem := by
        ext P; simp only [Finset.mem_union, Finset.mem_biUnion, P_touch, P_rem, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hP
          by_cases h : ∃ i : Fin C.p, ¬ Disjoint (L3 P) (C.K i)
          · obtain ⟨i, hi⟩ := h; exact Or.inl ⟨i, hP, hi⟩
          · push Not at h; exact Or.inr ⟨hP, h⟩
        · rintro (⟨_, hP, _⟩ | ⟨hP, _⟩) <;> exact hP
      have hℱ_disj : Disjoint (Finset.univ.biUnion P_touch) P_rem := by
        rw [Finset.disjoint_left]
        intro P h1 h2
        obtain ⟨i, _, hPi⟩ := Finset.mem_biUnion.mp h1
        exact (Finset.mem_filter.mp hPi).2 ((Finset.mem_filter.mp h2).2 i)
      have hU_part : unassigned ℱ = (Finset.univ.biUnion Y_touch) ∪ Y_rem := by
        ext Y; simp only [Finset.mem_union, Finset.mem_biUnion, Y_touch, Y_rem, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hY
          by_cases h : ∃ i : Fin C.p, ¬ Disjoint Y (C.K i)
          · obtain ⟨i, hi⟩ := h; exact Or.inl ⟨i, hY, hi⟩
          · push Not at h; exact Or.inr ⟨hY, h⟩
        · rintro (⟨_, hY, _⟩ | ⟨hY, _⟩) <;> exact hY
      have hU_disj : Disjoint (Finset.univ.biUnion Y_touch) Y_rem := by
        rw [Finset.disjoint_left]
        intro Y h1 h2
        obtain ⟨i, _, hYi⟩ := Finset.mem_biUnion.mp h1
        exact (Finset.mem_filter.mp hYi).2 ((Finset.mem_filter.mp h2).2 i)
      have hP_split : ℱ.toList.foldr (fun P acc => CP P * acc) 1 =
          ((List.finRange C.p).foldr (fun i acc => ((P_touch i).toList.foldr (fun P acc' => CP P * acc') 1) * acc) 1) *
          (P_rem.toList.foldr (fun P acc => CP P * acc) 1) := by
        conv_lhs => rw [hℱ_part]
        rw [finset_foldr_union_b1 CP hℱ_disj (fun P hP Q hQ => hCP_comm_ℱ P (hℱ_part.symm ▸ hP) Q (hℱ_part.symm ▸ hQ))]
        congr 1
        rw [finset_foldr_biUnion_b1 CP Finset.univ P_touch (fun i _ j _ hij => hPt_disj i j hij)
          (fun P hP Q hQ => hCP_comm_ℱ P (hℱ_part.symm ▸ Finset.mem_union_left _ hP)
            Q (hℱ_part.symm ▸ Finset.mem_union_left _ hQ))]
        apply foldr_mul_perm_b1 (fun i => (P_touch i).toList.foldr (fun P acc' => CP P * acc') 1)
        · exact (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange C.p)).mpr
            (fun i => by simp)
        · intro i _ j _
          apply foldr_mul_comm_left_b1; intro Q hQ; symm
          apply foldr_mul_comm_left_b1; intro P hP
          exact (hCP_comm_ℱ P (Finset.mem_filter.mp (Finset.mem_toList.mp hP)).1
            Q (Finset.mem_filter.mp (Finset.mem_toList.mp hQ)).1).symm
      have hY_split : (unassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1 =
          ((List.finRange C.p).foldr (fun i acc =>
            ((Y_touch i).toList.foldr (fun Y acc' => matExp ((-β : ℂ) • sysD.h Y) * acc') 1) * acc) 1) *
          (Y_rem.toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1) := by
        conv_lhs => rw [hU_part]
        rw [finset_foldr_union_b1 (fun Y => matExp ((-β : ℂ) • sysD.h Y)) hU_disj (fun Y₁ _ Y₂ _ => hh_comm Y₁ Y₂)]
        congr 1
        rw [finset_foldr_biUnion_b1 (fun Y => matExp ((-β : ℂ) • sysD.h Y)) Finset.univ Y_touch
          (fun i _ j _ hij => hYt_disj i j hij) (fun Y₁ _ Y₂ _ => hh_comm Y₁ Y₂)]
        apply foldr_mul_perm_b1 (fun i => (Y_touch i).toList.foldr (fun Y acc' => matExp ((-β : ℂ) • sysD.h Y) * acc') 1)
        · exact (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange C.p)).mpr
            (fun i => by simp)
        · intro i _ j _
          apply foldr_mul_comm_left_b1; intro Y₂ _; symm
          apply foldr_mul_comm_left_b1; intro Y₁ _; exact hh_comm Y₂ Y₁
      -- Merge `(∏_i P_i) * (∏_i Y_i) = ∏_i (P_i * Y_i) = ∏_i A i`!
      have hmerge_A : ∀ l : List (Fin C.p),
          (l.foldr (fun i acc => ((P_touch i).toList.foldr (fun P acc' => CP P * acc') 1) * acc) 1) *
          (l.foldr (fun i acc => ((Y_touch i).toList.foldr (fun Y acc' => matExp ((-β : ℂ) • sysD.h Y) * acc') 1) * acc) 1) =
          l.foldr (fun i acc => A i * acc) 1 := by
        intro l; induction l with
        | nil => simp
        | cons i xs ih =>
          simp only [List.foldr_cons, ← ih, A]
          have hc : (xs.foldr (fun j acc => ((P_touch j).toList.foldr (fun P acc' => CP P * acc') 1) * acc) 1) *
              ((Y_touch i).toList.foldr (fun Y acc' => matExp ((-β : ℂ) • sysD.h Y) * acc') 1) =
              ((Y_touch i).toList.foldr (fun Y acc' => matExp ((-β : ℂ) • sysD.h Y) * acc') 1) *
              (xs.foldr (fun j acc => ((P_touch j).toList.foldr (fun P acc' => CP P * acc') 1) * acc) 1) := by
            symm
            apply foldr_mul_comm_left_b1; intro j _
            apply foldr_mul_comm_left_b1; intro P hP; symm
            apply foldr_mul_comm_left_b1; intro Y hY
            exact hCY_comm ℱ hℱv P (Finset.mem_filter.mp (Finset.mem_toList.mp hP)).1
              Y (Finset.mem_filter.mp (Finset.mem_toList.mp hY)).1
          calc ((P_touch i).toList.foldr (fun P acc' => CP P * acc') 1 *
                xs.foldr (fun j acc => ((P_touch j).toList.foldr (fun P acc' => CP P * acc') 1) * acc) 1) *
               ((Y_touch i).toList.foldr (fun Y acc' => matExp ((-β : ℂ) • sysD.h Y) * acc') 1 *
                xs.foldr (fun j acc => ((Y_touch j).toList.foldr (fun Y acc' => matExp ((-β : ℂ) • sysD.h Y) * acc') 1) * acc) 1)
              = (P_touch i).toList.foldr (fun P acc' => CP P * acc') 1 *
                (xs.foldr (fun j acc => ((P_touch j).toList.foldr (fun P acc' => CP P * acc') 1) * acc) 1 *
                 (Y_touch i).toList.foldr (fun Y acc' => matExp ((-β : ℂ) • sysD.h Y) * acc') 1) *
                xs.foldr (fun j acc => ((Y_touch j).toList.foldr (fun Y acc' => matExp ((-β : ℂ) • sysD.h Y) * acc') 1) * acc) 1 := by
                  simp only [Matrix.mul_assoc]
            _ = _ := by rw [hc]; simp only [Matrix.mul_assoc]
      rw [hP_split, hY_split]
      simp only [R_op, Matrix.mul_smul]
      congr 1
      have hcPR : (P_rem.toList.foldr (fun P acc => CP P * acc) 1) *
          ((List.finRange C.p).foldr (fun i acc => ((Y_touch i).toList.foldr (fun Y acc' => matExp ((-β : ℂ) • sysD.h Y) * acc') 1) * acc) 1) =
          ((List.finRange C.p).foldr (fun i acc => ((Y_touch i).toList.foldr (fun Y acc' => matExp ((-β : ℂ) • sysD.h Y) * acc') 1) * acc) 1) *
          (P_rem.toList.foldr (fun P acc => CP P * acc) 1) := by
        apply foldr_mul_comm_left_b1; intro i _
        apply foldr_mul_comm_left_b1; intro Y hY; symm
        apply foldr_mul_comm_left_b1; intro P hP
        exact (hCY_comm ℱ hℱv P (Finset.mem_filter.mp (Finset.mem_toList.mp hP)).1
          Y (Finset.mem_filter.mp (Finset.mem_toList.mp hY)).1).symm
      rw [← hmerge_A (List.finRange C.p)]
      calc (((List.finRange C.p).foldr (fun i acc => ((P_touch i).toList.foldr (fun P acc' => CP P * acc') 1) * acc) 1) *
            (P_rem.toList.foldr (fun P acc => CP P * acc) 1)) *
           (((List.finRange C.p).foldr (fun i acc => ((Y_touch i).toList.foldr (fun Y acc' => matExp ((-β : ℂ) • sysD.h Y) * acc') 1) * acc) 1) *
            (Y_rem.toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1))
          = ((List.finRange C.p).foldr (fun i acc => ((P_touch i).toList.foldr (fun P acc' => CP P * acc') 1) * acc) 1) *
            ((P_rem.toList.foldr (fun P acc => CP P * acc) 1) *
             ((List.finRange C.p).foldr (fun i acc => ((Y_touch i).toList.foldr (fun Y acc' => matExp ((-β : ℂ) • sysD.h Y) * acc') 1) * acc) 1)) *
            (Y_rem.toList.foldr (fun Y acc => matExp ((-β : ℂ) • sysD.h Y) * acc) 1) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hcPR]; simp only [Matrix.mul_assoc]
    rw [hω_fac]
    exact b1_partB_bv05_contact_split hBV hd_pos C.hp_pos hKiCell hCellD hCellDisj A hA_pos hA_supp
      R_op hR_pos hR_supp hAR_comm
  -- Step 7: Assemble the disjoint union `(Σ ℱ : goodFams, Fin (mℱ ℱ)) ⊕ badFams` into `SatisfiesSpinCornerOrder`!
  have hgood_ex : ∀ ℱ : {ℱ // ℱ ∈ goodFams},
      ∃ (mℱ : ℕ) (wℱ : Fin mℱ → SpinOp D d),
        (∀ u : Fin mℱ, (wℱ u).PosSemidef) ∧
        ω ℱ.1 = ∑ u : Fin mℱ, wℱ u ∧
        (∀ u : Fin mℱ, ∃ σ : (i : Fin C.p) → SpinOp (C.K i) d,
          (∀ i : Fin C.p, (σ i).PosSemidef) ∧
          partialTraceSpin (Λ := D) (S := K) (wℱ u) = prodSpinContacts hKsub σ) :=
    fun ℱ => hgood_split ℱ.1 ℱ.2
  choose mℱ wℱ hwℱ_pos hwℱ_sum hwℱ_fac using hgood_ex
  let IdxType := (Σ ℱ : {ℱ // ℱ ∈ goodFams}, Fin (mℱ ℱ)) ⊕ {ℱ // ℱ ∈ badFams}
  let mTot : ℕ := Fintype.card IdxType
  let eIdx : IdxType ≃ Fin mTot := Fintype.equivFin IdxType
  let wTot : Fin mTot → SpinOp D d := fun u =>
    match eIdx.symm u with
    | Sum.inl ⟨ℱ, k⟩ => wℱ ℱ k
    | Sum.inr ℱ => ω ℱ.1
  let goodIdx : Finset (Fin mTot) :=
    Finset.univ.filter fun u => (eIdx.symm u).isLeft
  refine ⟨mTot, wTot, goodIdx, ?_, ?_, ?_, ?_⟩
  · intro u
    simp only [wTot]
    rcases eIdx.symm u with ⟨ℱ, k⟩ | ℱ
    · exact hwℱ_pos ℱ k
    · exact hω_pos ℱ.1 (Finset.mem_filter.mp ℱ.2).1
  · -- `gibbsUnnorm β sysD.H = ∑ u : Fin mTot, wTot u`
    rw [hgibbs]
    have hpart : valid = goodFams ∪ badFams := by
      ext ℱ
      simp only [goodFams, badFams, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hℱ
        by_cases h : ∃ P ∈ ℱ, isBadPoly P
        · exact Or.inr ⟨hℱ, h⟩
        · push Not at h; exact Or.inl ⟨hℱ, h⟩
      · rintro (⟨hℱ, _⟩ | ⟨hℱ, _⟩) <;> exact hℱ
    have hdisj : Disjoint goodFams badFams := by
      rw [Finset.disjoint_left]
      intro ℱ h1 h2
      obtain ⟨_, P, hP, hbad⟩ := Finset.mem_filter.mp h2
      exact (Finset.mem_filter.mp h1).2 P hP hbad
    change ∑ ℱ ∈ valid, ω ℱ = ∑ u, wTot u
    rw [hpart, Finset.sum_union hdisj]
    rw [← Equiv.sum_comp eIdx, Fintype.sum_sum_type]
    congr 1
    · rw [Fintype.sum_sigma, ← Finset.sum_coe_sort goodFams]
      apply Finset.sum_congr rfl; intro ℱ _
      simpa [wTot] using hwℱ_sum ℱ
    · rw [← Finset.sum_coe_sort badFams]
      apply Finset.sum_congr rfl; intro ℱ _
      simp [wTot]
  · -- Product contact marginal on every `u ∈ goodIdx`
    intro u hu
    have hisL : (eIdx.symm u).isLeft = true := (Finset.mem_filter.mp hu).2
    rcases he : eIdx.symm u with ⟨ℱ, k⟩ | ℱ
    · simpa [wTot, he] using hwℱ_fac ℱ k
    · simp [he] at hisL
  · -- Bad-part Loewner bound after `partialTraceSpin`!
    have hbad_sum : ∑ u ∈ goodIdxᶜ, wTot u = ∑ ℱ ∈ badFams, ω ℱ := by
      rw [← Finset.sum_coe_sort badFams]
      symm
      refine Finset.sum_bij (fun ℱ _ => eIdx (Sum.inr ℱ)) ?_ ?_ ?_ ?_
      · intro ℱ _
        simp [goodIdx]
      · intro ℱ₁ _ ℱ₂ _ heq
        exact Sum.inr.inj (eIdx.injective heq)
      · intro u hu
        have hnotL : ¬ (eIdx.symm u).isLeft = true := by
          simpa [goodIdx] using hu
        rcases he : eIdx.symm u with ⟨ℱ, k⟩ | ℱ
        · simp [he] at hnotL
        · exact ⟨ℱ, Finset.mem_univ _, by rw [← he, eIdx.apply_symm_apply]⟩
      · intro ℱ _; simp [wTot]
    rw [hbad_sum]
    have hpt := partialTraceSpin_loewnerLe hKD hbad_bound
    simpa only [partialTraceSpin_smul] using hpt

end PerturbedThermalTriviality
