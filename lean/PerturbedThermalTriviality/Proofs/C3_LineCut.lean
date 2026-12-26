-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_GaussianQBP
public import PerturbedThermalTriviality.Proofs.C3_ManhattanLines
public import PerturbedThermalTriviality.Proofs.C3_LineEvolution

/-!
# Gaussian cuts along finitely many lines

A shell weight is the maximum of its norm over the actual interpolation.
The same weights work for all rates. In particular, choosing a higher moment
does not change the zeroth moment used in the conjugation estimate.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-- Continuous Hamiltonian path with finite-range bounds on the unit interval,
and local even seeds whose centers lie on finitely many horizontal or vertical lines. -/
structure GaussianLineData (Λ : Finset Site) (k₀ r : ℕ) (J : ℝ) (α : Type*) where
  H : ℝ → ClOp Λ k₀
  cont : Continuous H
  herm : ∀ t, (H t).IsHermitian
  even : ∀ t, IsParityEven (H t)
  localHam : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ K : LocalEvenFermHam Λ k₀ r J, H t = K.H
  seeds : Finset α
  center : α → Site
  V : α → ClOp Λ k₀
  region : α → Finset Site
  near : ∀ i ∈ seeds, region i ⊆ l1Ball Λ r (center i)
  diam : ∀ i ∈ seeds, l1Diam (region i) ≤ r
  supp : ∀ i ∈ seeds, IsFermSupportedOn (region i) (V i)
  seed_even : ∀ i ∈ seeds, IsParityEven (V i)
  lines : Finset (Bool × ℤ)
  on_line : ∀ i ∈ seeds, ∃ l ∈ lines, onCutLine l (center i)
  strength : ℝ
  nonneg : 0 ≤ strength
  site : ∀ x, ∑ i ∈ seeds.filter (fun i => center i = x), opNorm (V i) ≤ strength

namespace GaussianLineData

variable {Λ : Finset Site} {k₀ r : ℕ} {J : ℝ} {α : Type*} (A : GaussianLineData Λ k₀ r J α)

noncomputable def shell (z : ℝ) (i : α) (j : ℕ) (t : ℝ) :=
  qbpShell (A.center i) r (qbpGenerator z (A.H t) (A.V i)) j

lemma shell_continuous (z : ℝ) (i : α) (j : ℕ) : Continuous (A.shell z i j) :=
  continuous_qbpShell ((continuous_qbpAverage z A.cont A.herm (A.V i)).const_smul Complex.I) _ _ _

lemma peak_exists (z : ℝ) (i : α) (j : ℕ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖A.shell z i j u‖ ≤ ‖A.shell z i j t‖ := by
  obtain ⟨t, ht, h⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (A.shell_continuous z i j).norm.continuousOn
  exact ⟨t, ht, fun _ hu => h hu⟩

noncomputable def peak (z : ℝ) (i : α) (j : ℕ) :=
  ‖A.shell z i j (A.peak_exists z i j).choose‖

lemma peak_bound (z : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (i : α) (hi : i ∈ A.seeds) (j : ℕ) :
    A.peak z i j ≤ qbpShellCost r J z lam * opNorm (A.V i) * Real.exp (-lam * (j : ℝ)) := by
  obtain ⟨K, hk⟩ := A.localHam _ (A.peak_exists z i j).choose_spec.1
  have h := qbpShell_bound K (A.near i hi) (A.diam i hi) (A.supp i hi) (A.seed_even i hi) z hlam j
  rw [← hk] at h
  exact h

noncomputable def levelTerms (c : Site) (z : ℝ) (js : Finset ℕ) : LevelTerms Λ k₀ (ℕ × α) where
  c := c
  labels := js ×ˢ A.seeds
  term := fun p => A.shell z p.2 p.1
  lo := fun p => l1Dist c (A.center p.2) - (r + p.1 * (r + 1))
  hi := fun p => l1Dist c (A.center p.2) + (r + p.1 * (r + 1))
  w := fun p => A.peak z p.2 p.1
  range := fun p => qbpBall Λ (A.center p.2) r p.1
  ordered := fun _ _ => (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
  band := fun _ _ _ hx => ⟨(Finset.mem_filter.mp hx).1, mem_shellLevels_of_ball hx⟩
  cont := fun p _ => A.shell_continuous z p.2 p.1
  supp := fun p hp t => (qbpShell_properties _ _ (qbpGenerator_isParityEven z
    (A.herm t) (A.even t) (A.seed_even p.2 (Finset.mem_product.mp hp).2)) _).2
  even := fun p hp t => (qbpShell_properties _ _ (qbpGenerator_isParityEven z
    (A.herm t) (A.even t) (A.seed_even p.2 (Finset.mem_product.mp hp).2)) _).1
  nonneg := fun _ _ => norm_nonneg _
  bound := fun p _ t ht => (A.peak_exists z p.2 p.1).choose_spec.2 t ht

noncomputable def intervalCost (z ξ : ℝ) :=
  lineMomentBound r ξ (2 * A.lines.card * A.strength) (qbpShellCost r J z (lineMomentRate r ξ))

lemma intervalCost_nonneg (z ξ : ℝ) : 0 ≤ A.intervalCost z ξ := by
  have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hC : 0 ≤ qbpShellCost r J z (lineMomentRate r ξ) :=
    add_nonneg (qbpMoment_nonneg z 0) (mul_nonneg (by norm_num) (qbpMoment_nonneg _ _))
  have h := A.nonneg
  have ht := sub_nonneg.mpr he.le
  unfold intervalCost lineMomentBound
  positivity

theorem interval_moment (c : Site) (z : ℝ) (js : Finset ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (A.levelTerms c z js).moment ξ (A.intervalCost z ξ) := by
  intro y
  have hm := line_level_weight A.seeds A.center (fun i => opNorm (A.V i)) A.lines A.on_line
    A.nonneg (fun i _ => opNorm_nonneg _) A.site c
  have hC : 0 ≤ qbpShellCost r J z (lineMomentRate r ξ) :=
    add_nonneg (qbpMoment_nonneg z 0) (mul_nonneg (by norm_num) (qbpMoment_nonneg _ _))
  have hrate : 0 ≤ lineMomentRate r ξ := by unfold lineMomentRate; positivity
  have h := line_interval_moment A.seeds A.center (fun i => opNorm (A.V i)) c
    (mul_nonneg (by positivity) A.nonneg) hC hξ (fun i _ => opNorm_nonneg _) hm
    r (A.peak z) (A.peak_bound z hrate) y js
  rw [Finset.sum_filter, show (A.levelTerms c z js).labels = js ×ˢ A.seeds from rfl,
    Finset.sum_product]
  simp_rw [Finset.sum_filter] at h
  exact h

noncomputable def truncated (z : ℝ) (N : ℕ) (t : ℝ) :=
  ∑ i ∈ A.seeds, carCondExp (qbpBall Λ (A.center i) r N) (qbpGenerator z (A.H t) (A.V i))

lemma levelTerms_full (c : Site) (z : ℝ) (N : ℕ) :
    (A.levelTerms c z (Finset.range (N + 1))).full = A.truncated z N := by
  funext t
  simp only [LevelTerms.full, levelTerms, Finset.sum_product, shell, truncated]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => qbpShell_sum _ _ _ _

lemma truncated_full (z : ℝ) (N : ℕ)
    (hN : ∀ i ∈ A.seeds, ∀ y ∈ Λ, l1Dist (A.center i) y ≤ N) :
    A.truncated z N = fun t => qbpGenerator z (A.H t) (∑ i ∈ A.seeds, A.V i) := by
  funext t
  rw [qbpGenerator_sum z (A.herm t)]
  apply Finset.sum_congr rfl
  intro i hi
  have hall : qbpBall Λ (A.center i) r N = Λ := by
    refine Finset.Subset.antisymm (Finset.filter_subset _ _) ?_
    intro y hy
    refine Finset.mem_filter.mpr ⟨hy, (hN i hi y hy).trans ?_⟩
    rw [Nat.mul_succ]; omega
  rw [hall]
  simp [carCondExp, modesOf, majoranaMonomial, majoranaOrderedList]

theorem truncated_conjugation_tail (z : ℝ) (N : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {c : Site} {X : ClOp Λ k₀} (hs : IsFermSupportedOn (l1Ball Λ n c) X) (he : IsParityEven X)
    (j : ℕ) :
    let M := A.intervalCost z 0
    let W := A.intervalCost z (2 * M + ξ)
    let Y := lineConjugate (A.truncated z N) a b X
    ‖Y - carCondExp (l1Ball Λ (n + j) c) Y‖ ≤
      2 * Real.exp ((2 * ((n : ℝ) + 1) * M + 2 * W) * (b - a) - ξ * j) * ‖X‖ := by
  let js := Finset.range (N + 1)
  have hM := A.intervalCost_nonneg z 0
  have h := (A.levelTerms c z js).line_conjugation_tail hM hξ
    (A.interval_moment c z js le_rfl)
    (A.interval_moment c z js (add_nonneg (mul_nonneg zero_le_two hM) hξ))
    ha hab hb hs he j
  unfold js at h
  rw [levelTerms_full] at h
  exact h

end GaussianLineData

namespace GaussianLineData

variable {Λ : Finset Site} {k₀ r : ℕ} {J : ℝ} {α : Type*} (A : GaussianLineData Λ k₀ r J α)

noncomputable def generator (z t : ℝ) :=
  qbpGenerator z (A.H t) (∑ i ∈ A.seeds, A.V i)

lemma continuous_generator (z : ℝ) : Continuous (A.generator z) :=
  (continuous_qbpAverage z A.cont A.herm _).const_smul Complex.I

lemma continuous_truncated (z : ℝ) (N : ℕ) : Continuous (A.truncated z N) := by
  rw [← A.levelTerms_full (0, 0)]
  exact LevelTerms.full_continuous _

/-- A finite tail, with no boundary assumption on the location of the centers. -/
lemma tail_decomposition (z : ℝ) (N : ℕ) (s : ℝ) :
    ∃ js : Finset ℕ, (∀ j ∈ js, N < j) ∧
      A.generator z s - A.truncated z N s = ∑ i ∈ A.seeds, ∑ j ∈ js, A.shell z i j s := by
  let R := max N (A.seeds.sup (fun i => Λ.sup (l1Dist (A.center i))))
  have hr : ∀ i ∈ A.seeds, ∀ y ∈ Λ, l1Dist (A.center i) y ≤ R := by
    intro i hi y hy
    exact (Finset.le_sup (f := l1Dist (A.center i)) hy).trans
      ((Finset.le_sup (f := fun i => Λ.sup (l1Dist (A.center i))) hi).trans (le_max_right _ _))
  refine ⟨Finset.range (R + 1) \ Finset.range (N + 1), ?_, ?_⟩
  · intro j hj
    exact Nat.lt_of_succ_le (not_lt.mp (fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_range.mpr h)))
  have he : A.generator z s = A.truncated z R s := (congrFun (A.truncated_full z R hr) s).symm
  rw [he, truncated, truncated, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  have hsub : Finset.range (N + 1) ⊆ Finset.range (R + 1) :=
    Finset.range_mono (Nat.succ_le_succ (le_max_left _ _))
  rw [Finset.sum_sdiff_eq_sub hsub]
  simp only [shell, qbpShell_sum]

/-- An outer linear observation has an exponential insertion cost on balls. The
identity, further line evolutions, and sparse products can be handled by this form. -/
def BallBound (Λ : Finset Site) (k₀ : ℕ) (R : ClOp Λ k₀ →L[ℝ] ClOp Λ k₀) (K ξ : ℝ) : Prop :=
  ∀ c n X, IsFermSupportedOn (l1Ball Λ n c) X → IsParityEven X →
    ‖R X‖ ≤ K * Real.exp (ξ * n) * ‖X‖

lemma observed_truncated (z : ℝ) (N : ℕ) {K ξ : ℝ} (hK : 0 ≤ K) (hξ : 0 ≤ ξ)
    (R : ClOp Λ k₀ →L[ℝ] ClOp Λ k₀) (hR : BallBound Λ k₀ R K ξ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {c : Site} {n : ℕ} {X : ClOp Λ k₀}
    (hsupp : IsFermSupportedOn (l1Ball Λ n c) X) (he : IsParityEven X) :
    let M := A.intervalCost z 0
    let W := A.intervalCost z (2 * M + ξ)
    ‖R (lineConjugate (A.truncated z N) s 1 X)‖ ≤
      K * Real.exp ((2 * M + ξ) * n + 2 * M + 2 * W) * ‖X‖ := by
  intro M W
  let js := Finset.range (N + 1)
  have hM : 0 ≤ M := A.intervalCost_nonneg _ _
  have hW : 0 ≤ W := A.intervalCost_nonneg _ _
  have h := (A.levelTerms c z js).line_weighted_bound hK hξ R (hR c)
    hM (A.interval_moment c z js le_rfl)
    (A.interval_moment c z js (add_nonneg (mul_nonneg zero_le_two hM) hξ))
    hs.1 hs.2 le_rfl hsupp he
  unfold js at h
  rw [levelTerms_full] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg X))
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.exp_le_exp.mpr
  have ht := mul_le_of_le_one_right
    (show 0 ≤ 2 * ((n : ℝ) + 1) * M + 2 * W by positivity)
    (show 1 - s ≤ 1 by linarith [hs.1])
  change ξ * n + (2 * ((n : ℝ) + 1) * M + 2 * W) * (1 - s) ≤ _
  linarith only [ht]

noncomputable def deletionRate (z ξ lam : ℝ) :=
  (2 * A.intervalCost z 0 + ξ) * ((r : ℝ) + 1) + lam + 1

noncomputable def shellPrefactor (z K ξ lam : ℝ) :=
  let M := A.intervalCost z 0
  let W := A.intervalCost z (2 * M + ξ)
  K * Real.exp ((2 * M + ξ) * r + 2 * M + 2 * W) * qbpShellCost r J z (A.deletionRate z ξ lam)

lemma shellPrefactor_nonneg (z : ℝ) {K : ℝ} (hK : 0 ≤ K) (ξ lam : ℝ) :
    0 ≤ A.shellPrefactor z K ξ lam :=
  mul_nonneg (mul_nonneg hK (Real.exp_pos _).le) (add_nonneg (qbpMoment_nonneg _ _)
    (mul_nonneg (by norm_num) (qbpMoment_nonneg _ _)))

lemma observed_shell (z : ℝ) {N : ℕ} {K ξ lam : ℝ} (hK : 0 ≤ K) (hξ : 0 ≤ ξ)
    (hlam : 0 ≤ lam) (R : ClOp Λ k₀ →L[ℝ] ClOp Λ k₀) (hR : BallBound Λ k₀ R K ξ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (i : α) (hi : i ∈ A.seeds)
    {j : ℕ} (hj : N < j) :
    ‖R (lineConjugate (A.truncated z N) s 1 (A.shell z i j s))‖ ≤
      A.shellPrefactor z K ξ lam * opNorm (A.V i) * Real.exp (-lam * N) * Real.exp (-1) ^ j := by
  let M := A.intervalCost z 0
  let W := A.intervalCost z (2 * M + ξ)
  have hM : 0 ≤ M := A.intervalCost_nonneg _ _
  have hrate : 0 ≤ A.deletionRate z ξ lam := by
    change 0 ≤ (2 * M + ξ) * ((r : ℝ) + 1) + lam + 1
    positivity
  have hnorm : ‖A.shell z i j s‖ ≤ qbpShellCost r J z (A.deletionRate z ξ lam) *
      opNorm (A.V i) * Real.exp (-A.deletionRate z ξ lam * j) :=
    ((A.peak_exists z i j).choose_spec.2 s hs).trans (A.peak_bound z hrate i hi j)
  have hprop := qbpShell_properties (A.center i) r (qbpGenerator_isParityEven z
    (A.herm s) (A.even s) (A.seed_even i hi)) j
  have h := A.observed_truncated z N hK hξ R hR hs hprop.2 hprop.1
  dsimp only at h
  refine h.trans ((mul_le_mul_of_nonneg_left hnorm (mul_nonneg hK (Real.exp_pos _).le)).trans ?_)
  let C := qbpShellCost r J z (A.deletionRate z ξ lam)
  have hC : 0 ≤ C := add_nonneg (qbpMoment_nonneg _ _) (mul_nonneg (by norm_num) (qbpMoment_nonneg _ _))
  have hE : Real.exp ((2 * M + ξ) * ((r + j * (r + 1) : ℕ) : ℝ) + 2 * M + 2 * W) *
      Real.exp (-A.deletionRate z ξ lam * j) ≤
      Real.exp ((2 * M + ξ) * r + 2 * M + 2 * W) * Real.exp (-lam * N) * Real.exp (-1) ^ j := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hj' : (N : ℝ) ≤ j := by exact_mod_cast hj.le
    change _ + (-((2 * M + ξ) * ((r : ℝ) + 1) + lam + 1)) * (j : ℝ) ≤ _
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hj' hlam]
  have hmul := mul_le_mul_of_nonneg_left hE (mul_nonneg (mul_nonneg hK hC) (opNorm_nonneg (A.V i)))
  unfold shellPrefactor
  dsimp only
  unfold C W M at hmul
  linarith only [hmul]

end GaussianLineData

namespace GaussianLineData

variable {Λ : Finset Site} {k₀ r : ℕ} {J : ℝ} {α : Type*} (A : GaussianLineData Λ k₀ r J α)

noncomputable def totalStrength := ∑ i ∈ A.seeds, opNorm (A.V i)

noncomputable def deletionCost (z K ξ lam : ℝ) :=
  A.shellPrefactor z K ξ lam * (1 - Real.exp (-1))⁻¹

lemma deletionCost_nonneg (z : ℝ) {K : ℝ} (hK : 0 ≤ K) (ξ lam : ℝ) :
    0 ≤ A.deletionCost z K ξ lam :=
  mul_nonneg (A.shellPrefactor_nonneg z hK ξ lam)
    (inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))))

theorem observed_deletion (z : ℝ) (N : ℕ) {K ξ lam : ℝ} (hK : 0 ≤ K)
    (hξ : 0 ≤ ξ) (hlam : 0 ≤ lam)
    (R : ClOp Λ k₀ →L[ℝ] ClOp Λ k₀) (hR : BallBound Λ k₀ R K ξ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖R (lineConjugate (A.truncated z N) s 1 (A.generator z s - A.truncated z N s))‖ ≤
      A.deletionCost z K ξ lam * A.totalStrength * Real.exp (-lam * N) := by
  obtain ⟨js, hjs, hsum⟩ := A.tail_decomposition z N s
  let Q := fun i j => R (lineConjugate (A.truncated z N) s 1 (A.shell z i j s))
  have hgeom := hasSum_geometric_of_lt_one (Real.exp_pos (-1)).le
    (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))
  have hi (i : α) (hi : i ∈ A.seeds) : ‖∑ j ∈ js, Q i j‖ ≤
      (A.deletionCost z K ξ lam * Real.exp (-lam * N)) * opNorm (A.V i) := by
    let c := A.shellPrefactor z K ξ lam * opNorm (A.V i) * Real.exp (-lam * N)
    have hc : 0 ≤ c := mul_nonneg (mul_nonneg (A.shellPrefactor_nonneg z hK ξ lam)
      (opNorm_nonneg _)) (Real.exp_pos _).le
    calc
      _ ≤ ∑ j ∈ js, ‖Q i j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ js, c * Real.exp (-1) ^ j :=
        Finset.sum_le_sum fun j hj => A.observed_shell z hK hξ hlam R hR hs i hi (hjs j hj)
      _ ≤ c * (1 - Real.exp (-1))⁻¹ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((hgeom.summable.sum_le_tsum js (fun j _ => pow_nonneg (Real.exp_pos _).le j)).trans_eq
            hgeom.tsum_eq) hc
      _ = _ := by unfold c deletionCost; ring
  have hsumeq : R (lineConjugate (A.truncated z N) s 1 (A.generator z s - A.truncated z N s)) =
      ∑ i ∈ A.seeds, ∑ j ∈ js, Q i j := by
    simp only [hsum, lineConjugate, Finset.mul_sum, Finset.sum_mul, map_sum, Q]
  rw [hsumeq]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hi).trans_eq ?_)
  rw [← Finset.mul_sum, totalStrength, mul_right_comm]

/-- Two-sided relative error after a fixed outer similarity. It suffices to
bound that similarity on even operators supported in balls. -/
theorem gaussian_line_ratio (z : ℝ) (N : ℕ) {K ξ lam : ℝ} (hK : 0 ≤ K)
    (hξ : 0 ≤ ξ) (hlam : 0 ≤ lam) {B C : ClOp Λ k₀}
    (hBC : B * C = 1) (hCB : C * B = 1)
    (hB : ∀ c n X, IsFermSupportedOn (l1Ball Λ n c) X → IsParityEven X →
      ‖B * X * C‖ ≤ K * Real.exp (ξ * n) * ‖X‖) :
    let P := A.truncated z N
    let F := A.generator z
    let err := Real.exp (A.deletionCost z K ξ lam * A.totalStrength * Real.exp (-lam * N)) - 1
    ‖B * (timeOrderedExp P 0 1 * timeOrderedExp F 1 0) * C - 1‖ ≤ err ∧
    ‖B * (timeOrderedExp F 0 1 * timeOrderedExp P 1 0) * C - 1‖ ≤ err := by
  let R : ClOp Λ k₀ →L[ℝ] ClOp Λ k₀ :=
    { toFun := fun X => B * X * C
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun t X => by simp
      cont := (continuous_const.mul continuous_id).mul continuous_const }
  let M := A.deletionCost z K ξ lam * A.totalStrength * Real.exp (-lam * N)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (A.deletionCost_nonneg z hK ξ lam)
    (Finset.sum_nonneg fun i _ => opNorm_nonneg _)) (Real.exp_pos _).le
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      ‖restrictedDifference (A.truncated z N) (A.generator z) B C 1 s‖ ≤ M := by
    rw [Set.uIcc_of_le zero_le_one]
    exact fun _ hs => A.observed_deletion z N hK hξ hlam R hB hs
  simpa only [sub_zero, abs_one, mul_one, M] using
    timeOrderedExp_ratio_bound (A.continuous_truncated z N) (A.continuous_generator z)
      hBC hCB hM hd

/-- In the original frame the constant depends only on the uniform local bounds,
the line count, the shift and the chosen rate. -/
theorem gaussian_line_ratio_plain (z : ℝ) (N : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    let P := A.truncated z N
    let F := A.generator z
    let err := Real.exp (A.deletionCost z 1 0 lam * A.totalStrength * Real.exp (-lam * N)) - 1
    ‖timeOrderedExp P 0 1 * timeOrderedExp F 1 0 - 1‖ ≤ err ∧
    ‖timeOrderedExp F 0 1 * timeOrderedExp P 1 0 - 1‖ ≤ err := by
  simpa using A.gaussian_line_ratio z N (K := 1) (ξ := 0) zero_le_one le_rfl hlam
    (B := 1) (C := 1) (Matrix.one_mul _) (Matrix.one_mul _) (by intros; simp)

end GaussianLineData

section WholeTerms

variable {Λ : Finset Site} {k₀ r : ℕ} {J : ℝ}
    (K : LocalEvenFermHam Λ k₀ r J) (s : Finset (Finset Site))

/-- Interpolate only the selected whole terms. -/
noncomputable def restoreTerm (X : Finset Site) (t : ℝ) :=
  if X ∈ s then (t : ℂ) • K.h X else K.h X

lemma restoreTerm_hermitian (X : Finset Site) (t : ℝ) :
    (restoreTerm K s X t).IsHermitian := by
  unfold restoreTerm
  split
  · simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, (K.h_herm X).eq]
  · exact K.h_herm X

lemma restoreTerm_even (X : Finset Site) (t : ℝ) : IsParityEven (restoreTerm K s X t) := by
  unfold restoreTerm
  split
  · exact isParityEven_smul _ (K.h_even X)
  · exact K.h_even X

lemma restoreTerm_bound (X : Finset Site) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    opNorm (restoreTerm K s X t) ≤ opNorm (K.h X) := by
  unfold restoreTerm opNorm
  split
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  · exact le_rfl

noncomputable def restoredHam (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    LocalEvenFermHam Λ k₀ r J where
  hk₀ := K.hk₀
  hJ := K.hJ
  h := fun X => restoreTerm K s X t
  h_supp := fun X => by
    unfold restoreTerm; split
    · exact isFermSupportedOn_smul _ (K.h_supp X)
    · exact K.h_supp X
  h_sub := fun X hx => K.h_sub X (fun h => hx (by simp [restoreTerm, h]))
  h_diam := fun X hx => K.h_diam X (fun h => hx (by simp [restoreTerm, h]))
  h_herm := fun X => restoreTerm_hermitian K s X t
  h_even := fun X => restoreTerm_even K s X t
  h_bound := fun x hx => (Finset.sum_le_sum (fun X _ => restoreTerm_bound K s X ht)).trans
    (K.h_bound x hx)

variable (hs : s ⊆ Λ.powerset) (hnz : ∀ X ∈ s, K.h X ≠ 0)
    (center : Finset Site → Site) (hcenter : ∀ X ∈ s, center X ∈ X)
    (lines : Finset (Bool × ℤ)) (hline : ∀ X ∈ s, ∃ l ∈ lines, onCutLine l (center X))

/-- The shell estimates apply to any selection of nonzero terms with a declared
center on a cut line. The strength bound is inherited from the input Hamiltonian. -/
noncomputable def wholeTermCut (hs : s ⊆ Λ.powerset) (hnz : ∀ X ∈ s, K.h X ≠ 0)
    (center : Finset Site → Site) (hcenter : ∀ X ∈ s, center X ∈ X)
    (lines : Finset (Bool × ℤ)) (hline : ∀ X ∈ s, ∃ l ∈ lines, onCutLine l (center X)) :
    GaussianLineData Λ k₀ r J (Finset Site) where
  H := fun t => ∑ X ∈ Λ.powerset, restoreTerm K s X t
  cont := by
    apply continuous_finsetSum; intro X _
    change Continuous (fun t => restoreTerm K s X t)
    by_cases hx : X ∈ s <;> simp only [restoreTerm, hx, ↓reduceIte] <;> fun_prop
  herm := fun t => by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun X _ => (restoreTerm_hermitian K s X t).eq
  even := fun t => isParityEven_sum _ _ fun X _ => restoreTerm_even K s X t
  localHam := fun t ht => ⟨restoredHam K s t ht, rfl⟩
  seeds := s
  center := center
  V := K.h
  region := id
  near := fun X hx y hy => Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mp (hs hx) hy,
     (l1Dist_le_l1Diam (hcenter X hx) hy).trans (K.h_diam X (hnz X hx))⟩
  diam := fun X hx => K.h_diam X (hnz X hx)
  supp := fun X _ => K.h_supp X
  seed_even := fun X _ => K.h_even X
  lines := lines
  on_line := hline
  strength := J
  nonneg := K.hJ
  site := fun x => by
    by_cases hx : x ∈ Λ
    · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun X _ _ => opNorm_nonneg (K.h X))) (K.h_bound x hx)
      intro X hX
      obtain ⟨hmem, hcx⟩ := Finset.mem_filter.mp hX
      exact Finset.mem_filter.mpr ⟨hs hmem, hcx ▸ hcenter X hmem⟩
    · have hempty : s.filter (fun X => center X = x) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro X hX
        obtain ⟨hmem, hcx⟩ := Finset.mem_filter.mp hX
        exact hx (Finset.mem_powerset.mp (hs hmem) (hcx ▸ hcenter X hmem))
      rw [hempty, Finset.sum_empty]
      exact K.hJ

lemma wholeTermCut_path (t : ℝ) :
    (wholeTermCut K s hs hnz center hcenter lines hline).H t =
      qbpPath (∑ X ∈ Λ.powerset \ s, K.h X) (∑ X ∈ s, K.h X) t := by
  change ∑ X ∈ Λ.powerset, restoreTerm K s X t = _
  rw [← Finset.sum_sdiff hs, qbpPath, Finset.smul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun X hX => by simp [restoreTerm, (Finset.mem_sdiff.mp hX).2]
  · exact Finset.sum_congr rfl fun X hX => by simp [restoreTerm, hX]

theorem wholeTermCut_thermal :
    let A := wholeTermCut K s hs hnz center hcenter lines hline
    let F := timeOrderedExp (A.generator (1 / 2)) 0 1
    let U := timeOrderedExp (A.generator 0) 0 1
    let Ω := fun H : ClOp Λ k₀ => matExp ((-(1 / 2 : ℝ) : ℂ) • H)
    let H₀ := ∑ X ∈ Λ.powerset \ s, K.h X
    IsUnitaryMat U ∧ IsUnit F.det ∧ IsParityEven U ∧ IsParityEven F ∧
      Ω K.H = F * Ω H₀ * Uᴴ ∧ Ω K.H = U * Ω H₀ * Fᴴ := by
  intro A F U Ω H₀
  let V := ∑ X ∈ s, K.h X
  have hherm (T : Finset (Finset Site)) : (∑ X ∈ T, K.h X).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun X _ => (K.h_herm X).eq
  have h0 : H₀.IsHermitian := hherm _
  have hV : V.IsHermitian := hherm _
  have he0 : IsParityEven H₀ := isParityEven_sum _ _ fun X _ => K.h_even X
  have heV : IsParityEven V := isParityEven_sum _ _ fun X _ => K.h_even X
  have hgen (z : ℝ) : A.generator z = fun t => qbpGenerator z (qbpPath H₀ V t) V := by
    funext t
    change qbpGenerator z (A.H t) V = _
    rw [show A.H t = qbpPath H₀ V t from wholeTermCut_path K s hs hnz center hcenter lines hline t]
  have hevol (z : ℝ) : timeOrderedExp (A.generator z) 0 1 = qbpEvolution z H₀ V 1 := by
    rw [hgen]; rfl
  have heq : K.H = H₀ + V := (Finset.sum_sdiff hs).symm
  unfold F U
  rw [hevol, hevol, heq]
  obtain ⟨hu, hf, hleft, hright⟩ := gaussian_thermal_cut h0 hV
  exact ⟨hu, hf, qbpEvolution_even h0 hV he0 heV _ _, qbpEvolution_even h0 hV he0 heV _ _,
    hleft, hright⟩

end WholeTerms

end PerturbedThermalTriviality
