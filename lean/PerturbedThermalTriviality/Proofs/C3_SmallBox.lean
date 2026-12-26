-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_WordMixture

/-!
# Exact single-region branch for a small box

If the diameter fits in the allowed range, one purified resource covers
the lattice. No contact or tiling hypothesis is needed.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

variable {Λ : Finset Site} {k₀ : ℕ}

lemma fermSupportedOn_entire (X : ClOp Λ k₀) : IsFermSupportedOn Λ X := by
  have hm : modesOf Λ k₀ Λ = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => i.1.1.2)
  unfold IsFermSupportedOn
  rw [hm, clOp_monomial_expansion X]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun I hI => ?_)
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hI))

lemma local_gibbs_density {r : ℕ} {J : ℝ} (sys : LocalEvenFermHam Λ k₀ r J) (β : ℝ) :
    IsDensityMat (gibbsState β sys.H) ∧ IsParityEven (gibbsState β sys.H) := by
  have hh : sys.H.IsHermitian := by
    simp only [LocalEvenFermHam.H, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun X _ => (sys.h_herm X).eq
  have he : IsParityEven sys.H := isParityEven_sum _ _ fun X _ => sys.h_even X
  have hG : (gibbsUnnorm β sys.H).PosDef := by
    simpa only [gibbsUnnorm, Complex.ofReal_neg] using matExp_real_smul_posDef hh (-β)
  have ht := posDef_trace_re_pos hG
  have hre := posSemidef_trace_eq_ofReal hG.posSemidef
  have hn : (gibbsUnnorm β sys.H).trace ≠ 0 := by
    rw [hre]; exact Complex.ofReal_ne_zero.mpr ht.ne'
  refine ⟨⟨?_, ?_⟩, isParityEven_smul _ (commute_matExp_of_commute (isParityEven_smul _ he))⟩
  · rw [gibbsState, hre, ← Complex.ofReal_inv]
    exact hG.posSemidef.smul (complex_ofReal_nonneg_b1 (inv_nonneg.mpr ht.le))
  · rw [gibbsState, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hn]

noncomputable def singleResource (ψ : ClOp Λ k₀) (hd : IsDensityMat ψ)
    (he : IsParityEven ψ) (hi : ψ * ψ = ψ) : RetainedPercolationWord Λ k₀ where
  numResources := 1
  resRegion := fun _ => Λ
  resProj := fun _ => ψ
  hResSub := fun _ => Finset.Subset.refl _
  hResDisj := fun _ _ h => False.elim (h (Subsingleton.elim _ _))
  hResCover := by simp
  hResSupp := fun _ => fermSupportedOn_entire ψ
  hResEven := fun _ => he
  hResHerm := fun _ => hd.1.isHermitian
  hResIdem := fun _ => hi
  hResRankOne := fun _ => by simp [hd.2]
  numTiles := 0
  tileRegion := Fin.elim0
  tileFilter := Fin.elim0
  hTileSub := fun i => Fin.elim0 i
  hTileDisj := fun i => Fin.elim0 i
  hTileSupp := fun i => Fin.elim0 i
  hTileEven := fun i => Fin.elim0 i
  epsLoc := 0
  hEpsLoc_nonneg := le_rfl
  hEpsLoc_lt_one := zero_lt_one
  hTileClose := fun i => Fin.elim0 i
  maxDeg := 0
  hIncidence := fun _ => by simp
  hTileIncidence := fun i => Fin.elim0 i
  diamBound := l1Diam Λ
  hResDiam := fun _ => le_rfl
  hTileDiam := fun i => Fin.elim0 i

lemma singleResource_init {ψ : ClOp Λ k₀} (hd : IsDensityMat ψ) (he : IsParityEven ψ)
    (hi : ψ * ψ = ψ) : wordInitPureState (singleResource ψ hd he hi) = ψ := by
  change ((List.finRange 1).foldr (fun _ acc => ψ * acc) 1) = ψ
  simp [List.finRange_succ]

theorem small_box_branch {ρ : ClOp Λ k₀} (hd : IsDensityMat ρ) (he : IsParityEven ρ)
    {B : ℝ} (hb : (l1Diam Λ : ℝ) ≤ B) :
    ∃ v : WordBranch Λ k₀ B, v.target = ρ := by
  obtain ⟨ψ, hψ, hψe, hi, ht⟩ := lemma_C_4_part3_even_purification ρ hd he
  let w := singleResource ψ hψ hψe hi
  have h0 : (0 : ℝ) ≤ B := le_trans (Nat.cast_nonneg _) hb
  let v : WordBranch Λ k₀ B :=
    { anc := k₀
      word := w
      post := []
      small := by change ((0 : ℕ) : ℝ) ^ 3 * 0 ≤ (1 : ℝ) / 100; norm_num
      diam := hb
      postRange := by simpa [fermCircuitRange] using h0 }
  have hs : parentPathSim w 1 = 1 := rfl
  have hw : wordInitPureState w = ψ := singleResource_init hψ hψe hi
  refine ⟨v, ?_⟩
  change wordPostTarget w (anc := k₀) [] = ρ
  simpa only [wordPostTarget, wordFilteredState, fermCircuitUnitary, List.foldr_nil, hs, hw,
    Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, hψ.2, inv_one, one_smul] using ht

theorem small_box_trivial {ρ : ClOp Λ k₀} (hd : IsDensityMat ρ) (he : IsParityEven ρ)
    {B ε : ℝ} (hb : (l1Diam Λ : ℝ) ≤ B) (hε : 0 ≤ ε) :
    IsFermThermallyTrivial Λ k₀ B ε ρ := by
  obtain ⟨ψ, hψ, hψe, hi, ht⟩ := lemma_C_4_part3_even_purification ρ hd he
  obtain ⟨loc, layer, hl, hr, hp⟩ := wordInitPureState_circuit_prep (singleResource ψ hψ hψe hi)
  rw [singleResource_init] at hp
  refine ⟨1, fun _ => 1, fun _ => k₀, fun _ => loc, fun _ => [layer],
    fun _ => zero_le_one, by simp, fun _ => hl, fun _ => ?_, ?_⟩
  · simp only [fermCircuitRange, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, hr]
    exact hb
  · simp only [Finset.univ_unique, Finset.sum_singleton, Complex.ofReal_one, one_smul,
      fermCircuitUnitary, List.foldr_cons, List.foldr_nil, Matrix.mul_one, hp, ht,
      sub_self, traceNorm_zero_b1]
    exact hε

lemma openSquare_diam_le (L : ℕ) : l1Diam (openSquare L) ≤ 2 * L := by
  rw [l1Diam_le_iff]
  intro x hx y hy
  simp only [openSquare, openRect, Finset.mem_product, Finset.mem_Icc] at hx hy
  unfold l1Dist; omega

theorem small_square_gibbs {L r : ℕ} {J : ℝ}
    (sys : LocalEvenFermHam (openSquare L) k₀ r J) (β : ℝ)
    {B ε : ℝ} (hb : 2 * (L : ℝ) ≤ B) (hε : 0 ≤ ε) :
    IsFermThermallyTrivial (openSquare L) k₀ B ε (gibbsState β sys.H) := by
  obtain ⟨hd, he⟩ := local_gibbs_density sys β
  exact small_box_trivial hd he (le_trans (by exact_mod_cast openSquare_diam_le L) hb) hε

/-- The tile logarithm can be absorbed uniformly into the range logarithm. -/
lemma tile_log_comparison {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ Real.log (100 * x) ∧ Real.log (100 * x) ≤ 8 * Real.log x := by
  have hpos : 0 < x := by linarith
  constructor
  · rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  · have h7 : (100 : ℝ) ≤ x ^ 7 :=
      le_trans (by norm_num : (100 : ℝ) ≤ 2 ^ 7) (pow_le_pow_left₀ zero_le_two hx _)
    have h8 : 100 * x ≤ x ^ 8 := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right h7 hpos.le
    have h := Real.log_le_log (by positivity) h8
    simpa only [Real.log_pow, Nat.cast_ofNat] using h

/-- At side below four tile widths, choose a single region. The prefactor
depends only on the chosen tile power, not on the square or error. -/
theorem small_square_polylog {L r : ℕ} {J ε : ℝ}
    (sys : LocalEvenFermHam (openSquare L) k₀ r J) (β : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (hε' : ε < 1 / 2) (d : ℕ)
    (hside : L ≤ 4 * ⌈Real.log (100 * ((openSquare L).card : ℝ) / ε) ^ d⌉₊) :
    IsFermThermallyTrivial (openSquare L) k₀
      ((16 * (8 : ℝ) ^ d) * Real.log (((openSquare L).card : ℝ) / ε) ^ d)
      ε (gibbsState β sys.H) := by
  let x := ((openSquare L).card : ℝ) / ε
  have hne : (openSquare L).Nonempty := by
    refine ⟨(1, 1), ?_⟩
    simp only [openSquare, openRect, Finset.mem_product, Finset.mem_Icc]
    omega
  have hn : 1 ≤ ((openSquare L).card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr hne
  have hx : 2 ≤ x := by unfold x; rw [le_div_iff₀ hε]; linarith
  obtain ⟨hlo, hhi⟩ := tile_log_comparison hx
  let ℓ := Real.log (100 * x)
  have hn' : 1 ≤ ℓ ^ d := one_le_pow₀ hlo
  have hlt : (⌈ℓ ^ d⌉₊ : ℝ) < ℓ ^ d + 1 := Nat.ceil_lt_add_one (by linarith)
  have hpow := pow_le_pow_left₀ (zero_le_one.trans hlo) hhi d
  rw [mul_pow] at hpow
  rw [mul_div_assoc] at hside
  have hL' : (L : ℝ) ≤ 4 * (⌈ℓ ^ d⌉₊ : ℝ) := by
    change L ≤ 4 * ⌈ℓ ^ d⌉₊ at hside
    exact_mod_cast hside
  refine small_square_gibbs sys β ?_ hε.le
  change 2 * (L : ℝ) ≤ (16 * (8 : ℝ) ^ d) * Real.log x ^ d
  change ℓ ^ d ≤ _ at hpow
  linarith only [hpow, hL', hlt, hn']

end PerturbedThermalTriviality
