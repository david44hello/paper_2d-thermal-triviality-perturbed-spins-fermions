-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_SmallBox
public import PerturbedThermalTriviality.Proofs.C3_TileHypothesis

/-!
# From a local construction on large squares to the graded reduction

The geometric input supplies a positive trial tree and local realizations of
its surviving leaves. The cutoff, normalization, preparation, and treatment
of all bounded sizes are proved here or in imported modules.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-- Radius four permits adjacency out to 24 coarse steps. At a tile the
six incident pairs, one interior trial and one final outcome give eight
possible charges. The rate includes both the instrument and thinning. -/
def TileResolution {Λ : Finset Site} {k : ℕ}
    (ρ : ClOp Λ k) (ε p B : ℝ) : Prop :=
  ∃ (tiles : Finset Site) (t : DefectTree (ClOp Λ k)) (X : ClOp Λ k),
    tiles.card ≤ Λ.card ∧
    (∀ x ∈ tiles, t.attempts x ≤ 8) ∧
    DefectTree.Resolves p t X ∧ 0 < X.trace.re ∧
    traceNorm (ρ - X.trace⁻¹ • X) ≤ 12 * ε / 25 ∧
    DefectTree.Covered (WordBranch.target (bound := B)) t
      (fun U => ¬ DefectTree.largeCluster tiles 4 (DefectTree.cutoff Λ.card ε) U)

/-- A single resource gives an exact tree with no charges. -/
lemma single_tile_resolution {Λ : Finset Site} {k : ℕ} {ρ : ClOp Λ k}
    (hd : IsDensityMat ρ) (he : IsParityEven ρ) {ε p B : ℝ}
    (hε : 0 ≤ ε) (hb : (l1Diam Λ : ℝ) ≤ B) : TileResolution ρ ε p B := by
  obtain ⟨v, hv⟩ := small_box_branch hd he hb
  refine ⟨∅, .leaf ρ ρ.trace.re, ρ, by simp, by simp, .leaf hd.1, by simp [hd.2], ?_, ?_⟩
  · rw [hd.2, inv_one, one_smul, sub_self, traceNorm_zero_b1]
    positivity
  · intro _ _
    exact ⟨v, by simp [hv, hd.2]⟩

/-- A fixed numerical threshold suffices for the component cutoff. -/
lemma trial_smallness {ℓ q : ℝ} (hℓ : 32 ≤ ℓ) (hq : q ≤ 1 / 307328) :
    (DefectTree.branching 4 : ℝ) * ((8 : ℕ) * (2 * max q (ℓ ^ 4)⁻¹)) ≤ 1 / 2 := by
  have h : (32 : ℝ) ^ 4 ≤ ℓ ^ 4 := pow_le_pow_left₀ (by norm_num) hℓ _
  have h' : (ℓ ^ 4)⁻¹ ≤ 1 / 307328 :=
    by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 307328)
        ((by norm_num : (307328 : ℝ) ≤ 32 ^ 4).trans h)
  have hm := max_le hq h'
  norm_num [DefectTree.branching]
  linarith

/-- Intermediate large-square assertion of Appendix C. The vertical
construction reduces this assertion to horizontal continuations on
accepted outcomes. The small-size and bounded-scale cases are separate. -/
def LargeTileConstruction : Prop :=
  ∀ (k₀ r : ℕ) (β J : ℝ), 1 ≤ k₀ → 0 < β → 0 ≤ J →
    ∃ a₀ cMax qMax : ℝ, 0 < a₀ ∧ 0 < cMax ∧ 0 < qMax ∧
    ∀ a c₀ q : ℝ, a₀ ≤ a → 0 < c₀ → c₀ ≤ cMax → 0 ≤ q → q ≤ qMax → q ≤ 1 / 307328 →
      ∃ (d e : ℕ) (C ℓ₀ : ℝ), 0 < d ∧ 0 < C ∧
        ∀ (L : ℕ) (ε : ℝ) (sys : LocalEvenFermHam (openSquare L) k₀ r J),
          0 < L → 0 < ε → ε < 1 / 2 → TileContactInput sys β a c₀ q ε d →
          let ℓ := Real.log (100 * ((openSquare L).card : ℝ) / ε)
          max 32 ℓ₀ ≤ ℓ → 4 * ⌈ℓ ^ d⌉₊ < L →
          TileResolution (gibbsState β sys.H) ε (2 * max q (ℓ ^ 4)⁻¹) (C * ℓ ^ e)

/-- One bound for the tile range, the small-square gate and the bounded
scale regime. The scale threshold may depend on the local parameters. -/
private lemma uniform_word_bound {C ℓ₀ x : ℝ} (hC : 0 < C) (hx : 2 ≤ x) (d e : ℕ) :
    let ℓ := Real.log (100 * x)
    let B := (max C (max 16 (2 * Real.exp (max 32 ℓ₀))) * 8 ^ (max d e)) * Real.log x ^ (max d e)
    C * ℓ ^ e ≤ B ∧ 8 * (⌈ℓ ^ d⌉₊ : ℝ) ≤ B ∧ 2 * Real.exp (max 32 ℓ₀) ≤ B := by
  intro ℓ B
  obtain ⟨hℓ, hlog⟩ := tile_log_comparison hx
  let A := max C (max 16 (2 * Real.exp (max 32 ℓ₀)))
  have hA : 0 < A := hC.trans_le (le_max_left _ _)
  have hle : A * ℓ ^ (max d e) ≤ B := by
    have hpow := pow_le_pow_left₀ (zero_le_one.trans hℓ) hlog (max d e)
    rw [mul_pow] at hpow
    unfold B
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow hA.le
  have hd : ℓ ^ d ≤ ℓ ^ (max d e) := pow_le_pow_right₀ hℓ (le_max_left _ _)
  have he : ℓ ^ e ≤ ℓ ^ (max d e) := pow_le_pow_right₀ hℓ (le_max_right _ _)
  have hd' : 1 ≤ ℓ ^ d := one_le_pow₀ hℓ
  have hhigh : (⌈ℓ ^ d⌉₊ : ℝ) < ℓ ^ d + 1 := Nat.ceil_lt_add_one (by linarith)
  have h16 : 16 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hE : 2 * Real.exp (max 32 ℓ₀) ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have h0 : 0 ≤ ℓ := zero_le_one.trans hℓ
  refine ⟨(mul_le_mul (le_max_left _ _) he (pow_nonneg h0 _) hA.le).trans hle, ?_, ?_⟩
  · exact le_trans (by linarith only [hhigh, hd'] : 8 * (⌈ℓ ^ d⌉₊ : ℝ) ≤ 16 * ℓ ^ d)
      ((mul_le_mul h16 hd (pow_nonneg h0 _) hA.le).trans hle)
  · exact hE.trans ((le_mul_of_one_le_right hA.le (one_le_pow₀ hℓ)).trans hle)

private lemma square_size {L : ℕ} {ε : ℝ} (hL : 0 < L) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    1 ≤ (openSquare L).card ∧ 2 ≤ ((openSquare L).card : ℝ) / ε ∧
      (L : ℝ) ≤ 100 * (((openSquare L).card : ℝ) / ε) := by
  have hcard : (openSquare L).card = L * L := by
    have hi : (Finset.Icc (1 : ℤ) (L : ℤ)).card = L := by rw [Int.card_Icc]; omega
    rw [openSquare, openRect, Finset.card_product, hi]
  have hsize : L ≤ (openSquare L).card := by rw [hcard]; exact Nat.le_mul_of_pos_right _ hL
  have hn : 1 ≤ (openSquare L).card := hL.trans_le hsize
  have hn' : 1 ≤ ((openSquare L).card : ℝ) := by exact_mod_cast hn
  have hx : ((openSquare L).card : ℝ) ≤ ((openSquare L).card : ℝ) / ε := by
    rw [le_div_iff₀ hε]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨hn, ?_, ?_⟩
  · rw [le_div_iff₀ hε]; linarith
  · have hle : (L : ℝ) ≤ ((openSquare L).card : ℝ) := by exact_mod_cast hsize
    linarith

/-- Convert the large-square construction into positive trees with a
common polynomial range for all sizes. -/
theorem resolution_all_sizes (hCuts : LargeTileConstruction)
    (k₀ r : ℕ) (β J : ℝ) (hk₀ : 1 ≤ k₀) (hβ : 0 < β) (hJ : 0 ≤ J) :
    ∃ a₀ cMax qMax : ℝ, 0 < a₀ ∧ 0 < cMax ∧ 0 < qMax ∧
    ∀ a c₀ q : ℝ, a₀ ≤ a → 0 < c₀ → c₀ ≤ cMax → 0 ≤ q → q ≤ qMax →
      ∃ (d : ℕ) (C : ℝ) (e : ℕ), 0 < d ∧ 0 < C ∧
        ∀ (L : ℕ) (ε : ℝ) (sys : LocalEvenFermHam (openSquare L) k₀ r J),
          0 < L → 0 < ε → ε < 1 / 2 → TileContactInput sys β a c₀ q ε d →
          ∃ p B : ℝ, 0 ≤ p ∧ (DefectTree.branching 4 : ℝ) * ((8 : ℕ) * p) ≤ 1 / 2 ∧
            B ≤ C * Real.log (((openSquare L).card : ℝ) / ε) ^ e ∧
            TileResolution (gibbsState β sys.H) ε p B := by
  obtain ⟨a₀, cMax, qMax, ha₀, hcMax, hqMax, hlarge⟩ := hCuts k₀ r β J hk₀ hβ hJ
  refine ⟨a₀, cMax, min qMax (1 / 307328), ha₀, hcMax, lt_min hqMax (by norm_num), ?_⟩
  intro a c₀ q ha hc₀ hc hq0 hq
  obtain ⟨hq1, hq2⟩ := le_min_iff.mp hq
  obtain ⟨d, e, C, ℓ₀, hd, hC, hbig⟩ := hlarge a c₀ q ha hc₀ hc hq0 hq1 hq2
  let A := max C (max 16 (2 * Real.exp (max 32 ℓ₀))) * 8 ^ (max d e)
  refine ⟨d, A, max d e, hd, by unfold A; positivity, ?_⟩
  intro L ε sys hL hε hε' hcontact
  let x := ((openSquare L).card : ℝ) / ε
  let ℓ := Real.log (100 * x)
  let B := A * Real.log x ^ (max d e)
  obtain ⟨_, hx, hsize⟩ := square_size hL hε hε'
  obtain ⟨hB1, hB2, hB3⟩ := uniform_word_bound (ℓ₀ := ℓ₀) hC hx d e
  have fallback (hsmall : 2 * (L : ℝ) ≤ B) :
      TileResolution (gibbsState β sys.H) ε 0 B := by
    obtain ⟨hdens, heven⟩ := local_gibbs_density sys β
    exact single_tile_resolution hdens heven hε.le
      (le_trans (by exact_mod_cast openSquare_diam_le L) hsmall)
  by_cases hs : L ≤ 4 * ⌈ℓ ^ d⌉₊
  · have h : (L : ℝ) ≤ 4 * (⌈ℓ ^ d⌉₊ : ℝ) := by exact_mod_cast hs
    refine ⟨0, B, le_rfl, by norm_num, le_rfl, fallback ?_⟩
    exact (show 2 * (L : ℝ) ≤ 8 * (⌈ℓ ^ d⌉₊ : ℝ) by linarith).trans hB2
  by_cases hℓ : max 32 ℓ₀ ≤ ℓ
  · have h := hbig L ε sys hL hε hε' hcontact
    rw [mul_div_assoc] at h
    exact ⟨2 * max q (ℓ ^ 4)⁻¹, C * ℓ ^ e, by positivity,
      trial_smallness ((le_max_left _ _).trans hℓ) hq2, hB1, h hℓ (lt_of_not_ge hs)⟩
  · have hexp : (L : ℝ) ≤ Real.exp (max 32 ℓ₀) := by
      have h : Real.exp ℓ ≤ Real.exp (max 32 ℓ₀) := Real.exp_le_exp.mpr (le_of_not_ge hℓ)
      rw [show ℓ = Real.log (100 * x) from rfl, Real.exp_log (by unfold x; positivity)] at h
      exact hsize.trans h
    exact ⟨0, B, le_rfl, by norm_num, le_rfl,
      fallback ((mul_le_mul_of_nonneg_left hexp zero_le_two).trans hB3)⟩

/-- Conditional assembly of Theorem C.1. The percolation estimate applies
before choosing the normalized words and proving the spectral gap for each. -/
theorem theorem_C1_proof (hCuts : LargeTileConstruction) : GradedReduction := by
  intro k₀ r β J hk₀ hβ hJ
  obtain ⟨a₀, cMax, qMax, ha₀, hcMax, hqMax, hcuts⟩ :=
    resolution_all_sizes hCuts k₀ r β J hk₀ hβ hJ
  refine ⟨a₀, cMax, qMax, ha₀, hcMax, hqMax, ?_⟩
  intro a c₀ q ha hc₀ hc hq₀ hq
  obtain ⟨d, C_diam, deg_diam, hd, hCdiam, hcuts_all⟩ := hcuts a c₀ q ha hc₀ hc hq₀ hq
  obtain ⟨C_poly, deg, hCpoly, hflow_all⟩ :=
    goI_prop317_spectral_flow_blocking_proof k₀ C_diam deg_diam hk₀ hCdiam
  refine ⟨d, C_poly, deg, hd, hCpoly, ?_⟩
  intro L ε sys hL hε0 hε1 hLoewner
  obtain ⟨p, B, hp, hprob, hB, tiles, t, X, hcard, hm, ht, hpos, hstart, hcovered⟩ :=
    hcuts_all L ε sys hL hε0 hε1 hLoewner
  have hn := (square_size hL hε0 hε1).1
  obtain ⟨m, wProb, anc, words, postLayers, hw0, hw1, hsmall, hdiam, hpost, htrpos, herr⟩ :=
    retained_word_ensemble ht hp hpos tiles (by decide : 1 ≤ 4) hn hcard hm hprob hε0
      (by linarith) hcovered (gibbsState β sys.H) hstart
  have htriv_each : ∀ α : Fin m,
      IsFermThermallyTrivial (openSquare L) k₀
        (C_poly * (Real.log (((openSquare L).card : ℝ) / ε)) ^ deg)
        (ε / 2) (wordPostTarget (words α) (postLayers α)) := by
    intro α
    have hQ : ∀ i : Fin (words α).numResources,
        IsParityEven (wordResourceProj (words α) i) ∧
        IsFermSupportedOn ((words α).resRegion i) (wordResourceProj (words α) i) ∧
        (wordResourceProj (words α) i).IsHermitian ∧
        wordResourceProj (words α) i * wordResourceProj (words α) i =
          wordResourceProj (words α) i := by
      intro i
      refine ⟨isParityEven_sub isParityEven_one ((words α).hResEven i),
        Submodule.sub_mem _ (isFermSupportedOn_one _) ((words α).hResSupp i), ?_, ?_⟩
      · simp only [wordResourceProj, Matrix.IsHermitian, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_one, ((words α).hResHerm i).eq]
      · simp only [wordResourceProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
          Matrix.mul_one, (words α).hResIdem i]
        abel
    have hgap := fun s hs0 hs1 =>
      lemma_C_5_parent_path_gap_proof (words α) (wordResourceProj (words α))
        (hsmall α) hQ s hs0 hs1
    exact hflow_all L (anc α) ε (words α) (postLayers α) hL hε0 hε1 (hsmall α)
      ((hdiam α).trans hB) ((hpost α).trans hB)
      (htrpos α) (fun s hs0 hs1 => (hgap s hs0 hs1).1)
      (fun s hs0 hs1 => ⟨(hgap s hs0 hs1).2.1, (hgap s hs0 hs1).2.2.1, (hgap s hs0 hs1).2.2.2⟩)
  have hmix := isFermThermallyTrivial_convex_mix hw0 hw1 herr htriv_each
  rwa [add_halves] at hmix

end PerturbedThermalTriviality
