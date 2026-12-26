-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_GapRatio

/-!
# Binary trials for a vertical Gaussian cut

The supports are labelled by the seed and shell radius. A successful
trial removes every interval of rows meeting its prescribed gap. The
row projections ensure later deletions have unchanged local ratios.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace LevelTerms

variable {Λ : Finset Site} {k : ℕ} {α : Type*}

/-- Charge each interval to its first level. -/
lemma initial_moment (L : LevelTerms Λ k α) {ξ M : ℝ} (hm : L.moment ξ M)
    (s : Finset α) (hs : s ⊆ L.labels) (b : ℕ) (hb : ∀ i ∈ s, L.lo i ≤ b) :
    ∑ i ∈ s, Real.exp (ξ * ((Finset.Icc (L.lo i) (L.hi i)).card : ℝ)) * L.w i ≤
      ((b : ℝ) + 1) * M := by
  have hmap (i : α) (hi : i ∈ s) : L.lo i ∈ Finset.range (b+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hb i hi))
  rw [← Finset.sum_fiberwise_of_maps_to (g := L.lo) hmap]
  refine le_trans (b := ∑ _j ∈ Finset.range (b+1), M) ?_ (by simp)
  refine Finset.sum_le_sum fun j _ => le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun i hi _ => mul_nonneg (Real.exp_pos _).le (L.nonneg i (Finset.mem_filter.mp hi).1))) (hm j)
  intro i hi
  obtain ⟨hi, hj⟩ := Finset.mem_filter.mp hi
  rw [← hj]
  exact Finset.mem_filter.mpr ⟨hs hi, Finset.mem_Icc.mpr ⟨le_rfl, L.ordered i (hs hi)⟩⟩

end LevelTerms

/-- Layout on a single seam. Each mark is the first row of a b-row
gap. The width accounts for the distance of the seed centers from the seam. -/
structure VerticalSeam (Λ : Finset Site) (k r : ℕ) (J : ℝ) (α β : Type*) where
  G : GaussianLineData Λ k r J α
  z : ℝ
  mark : β → Site
  width : ℕ
  b : ℕ
  N : ℕ
  m : ℕ
  positive : 0 < b
  along : ∀ i, ∀ q ∈ G.seeds, ((mark i).1 - (G.center q).1).natAbs ≤ width
  fits : width + b + 2 * (r + N * (r + 1)) ≤ m
  apart : ∀ i j, i ≠ j → (mark i).2 + m < (mark j).2 - m ∨
    (mark j).2 + m < (mark i).2 - m

namespace VerticalSeam

variable {Λ : Finset Site} {k r : ℕ} {J : ℝ} {α β : Type*}
  (S : VerticalSeam Λ k r J α β)

def radius (r j : ℕ) := r + j * (r+1)
def reach := S.width + S.b + 2 * radius r S.N
def labels := Finset.range (S.N+1) ×ˢ S.G.seeds

def hit (i : β) (p : ℕ × α) : Prop :=
  (S.G.center p.2).2 - radius r p.1 ≤ (S.mark i).2 + S.b - 1 ∧
  (S.mark i).2 ≤ (S.G.center p.2).2 + radius r p.1

open Classical
noncomputable def removed (i : β) := S.labels.filter (S.hit i)

noncomputable def live (s : Finset β) := S.labels.filter fun p => ∀ i ∈ s, ¬ S.hit i p

lemma removed_sub (i : β) : S.removed i ⊆ S.labels := Finset.filter_subset _ _
lemma live_sub (s : Finset β) : S.live s ⊆ S.labels := Finset.filter_subset _ _

noncomputable def levels (c : Site) :=
  S.G.levelTerms c S.z (Finset.range (S.N+1))

noncomputable def kept (s : Finset β) (c : Site) :=
  (S.levels c).keep (S.live s) (S.live_sub s)

noncomputable def generator (s : Finset β) (t : ℝ) :=
  ∑ p ∈ S.live s, S.G.shell S.z p.2 p.1 t

noncomputable def deletion (i : β) (t : ℝ) :=
  ∑ p ∈ S.removed i, S.G.shell S.z p.2 p.1 t

noncomputable def propagator (s : Finset β) :=
  timeOrderedExp (S.generator s) 0 1

lemma generator_continuous (s : Finset β) : Continuous (S.generator s) :=
  (S.kept s (0, 0)).full_continuous

lemma original : S.generator ∅ = S.G.truncated S.z S.N := by
  have h : S.live ∅ = S.labels := by simp [live]
  rw [← S.G.levelTerms_full (0, 0) S.z S.N]
  unfold generator
  rw [h]
  rfl

lemma levels_low {i : β} {p : ℕ × α} (hp : p ∈ S.removed i) :
    (S.levels (S.mark i)).lo p ≤ S.width + S.b := by
  obtain ⟨hp, hhit⟩ := Finset.mem_filter.mp hp
  have hx := S.along i p.2 (Finset.mem_product.mp hp).2
  change l1Dist (S.mark i) (S.G.center p.2) - radius r p.1 ≤ _
  unfold hit at hhit
  unfold l1Dist
  omega

lemma levels_high {i : β} {p : ℕ × α} (hp : p ∈ S.removed i) :
    (S.levels (S.mark i)).hi p ≤ S.reach := by
  have h := S.levels_low hp
  change l1Dist (S.mark i) (S.G.center p.2) - radius r p.1 ≤ _ at h
  have hj : p.1 ≤ S.N := Nat.le_of_lt_succ
    (Finset.mem_range.mp (Finset.mem_product.mp (S.removed_sub i hp)).1)
  have hr : radius r p.1 ≤ radius r S.N :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
  change l1Dist (S.mark i) (S.G.center p.2) + radius r p.1 ≤ _
  unfold reach; omega

lemma unique_mark {i j : β} {p : ℕ × α}
    (hp : p ∈ S.removed i) (hj : (S.levels (S.mark j)).hi p ≤ S.m) : i = j := by
  have hi := (S.levels_high hp).trans S.fits
  change l1Dist (S.mark i) (S.G.center p.2) + radius r p.1 ≤ S.m at hi
  change l1Dist (S.mark j) (S.G.center p.2) + radius r p.1 ≤ S.m at hj
  unfold l1Dist at hi hj
  by_contra h
  have := S.apart i j h
  omega

lemma in_live {s : Finset β} {i : β} (hi : i ∉ s) {p : ℕ × α} (hp : p ∈ S.labels)
    (hh : (S.levels (S.mark i)).hi p ≤ S.m) : p ∈ S.live s := by
  refine Finset.mem_filter.mpr ⟨hp, ?_⟩
  intro j hj hj'
  have he : j = i := S.unique_mark (Finset.mem_filter.mpr ⟨hp, hj'⟩) hh
  exact hi (he ▸ hj)

variable [DecidableEq β]

lemma step {i : β} {s : Finset β} (hi : i ∉ s) :
    S.generator s = S.generator (insert i s) + S.deletion i := by
  classical
  have hu : S.live s = S.live (insert i s) ∪ S.removed i := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp, hh⟩ := Finset.mem_filter.mp hp
      by_cases h : S.hit i p
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, by simpa using And.intro h hh⟩)
    · intro hp
      rcases Finset.mem_union.mp hp with hp | hp
      · obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨h₁, fun j hj => h₂ j (Finset.mem_insert_of_mem hj)⟩
      · exact S.in_live hi (S.removed_sub i hp) ((S.levels_high hp).trans S.fits)
  have hd : Disjoint (S.live (insert i s)) (S.removed i) :=
    Finset.disjoint_left.mpr fun _ hx hy =>
      (Finset.mem_filter.mp hx).2 i (Finset.mem_insert_self _ _) (Finset.mem_filter.mp hy).2
  funext t
  rw [Pi.add_apply, generator, hu, Finset.sum_union hd]
  rfl

noncomputable def after (s : Finset β) (i : β) :=
  S.kept (insert i s) (S.mark i)

lemma fresh {i : β} {s : Finset β} (hi : i ∉ s) :
    (S.after s i).inside S.m = (S.after ∅ i).inside S.m := by
  have heq : (S.live (insert i s)).filter (fun p => (S.levels (S.mark i)).hi p ≤ S.m) =
      (S.live (insert i ∅)).filter (fun p => (S.levels (S.mark i)).hi p ≤ S.m) := by
    ext p
    simp only [live, Finset.mem_filter, Finset.forall_mem_insert]
    constructor
    · exact fun h => ⟨⟨h.1.1, h.1.2.1, by simp⟩, h.2⟩
    · exact fun h => ⟨⟨h.1.1, h.1.2.1, (Finset.mem_filter.mp (S.in_live hi h.1.1 h.2)).2⟩, h.2⟩
  funext t
  exact Finset.sum_congr heq (fun _ _ => rfl)

section Bounds

omit [DecidableEq β]

noncomputable def moment (ξ : ℝ) := S.G.intervalCost S.z ξ

lemma moment_nonneg (ξ : ℝ) : 0 ≤ S.moment ξ := S.G.intervalCost_nonneg S.z ξ

lemma kept_moment (s : Finset β) (c : Site) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (S.kept s c).moment ξ (S.moment ξ) :=
  (S.levels c).keep_moment (S.live_sub s) (S.G.interval_moment _ _ _ hξ)

lemma deletion_cont (i : β) : Continuous (S.deletion i) :=
  continuous_finsetSum _ fun _ _ => S.G.shell_continuous _ _ _

lemma deletion_even (i : β) (u : ℝ) : IsParityEven (S.deletion i u) :=
  isParityEven_sum _ _ fun p hp => (S.levels (S.mark i)).even p (S.removed_sub i hp) u

lemma deletion_supp (i : β) (u : ℝ) :
    IsFermSupportedOn (l1Ball Λ S.reach (S.mark i)) (S.deletion i u) :=
  Submodule.sum_mem _ fun p hp => (S.levels (S.mark i)).term_supp_ball p
    (S.removed_sub i hp) (S.levels_high hp) u

noncomputable def deletedMass (ξ : ℝ) := (((S.width + S.b : ℕ) : ℝ) + 1) * S.moment ξ

lemma mass_bound (i : β) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    let L := S.levels (S.mark i)
    ∑ p ∈ S.removed i, Real.exp (ξ * ((Finset.Icc (L.lo p) (L.hi p)).card : ℝ)) * L.w p ≤
      S.deletedMass ξ :=
  (S.levels (S.mark i)).initial_moment (S.G.interval_moment _ _ _ hξ)
    (S.removed i) (S.removed_sub i) (S.width + S.b) (fun _ hp => S.levels_low hp)

lemma deletion_norm (i : β) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖S.deletion i u‖ ≤ S.deletedMass 0 := by
  have h := S.mass_bound i (le_refl (0 : ℝ))
  simp only [zero_mul, Real.exp_zero, one_mul] at h
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p hp =>
    (S.levels (S.mark i)).bound p (S.removed_sub i hp) u hu).trans h)

noncomputable def responseCost :=
  Real.exp (2 * S.moment 0 + 2 * S.moment (2 * S.moment 0)) * S.deletedMass (2 * S.moment 0)

lemma responseCost_nonneg : 0 ≤ S.responseCost := by
  unfold responseCost deletedMass
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (S.moment_nonneg _))

/-- Conjugate a shell at its own center before charging it to a level at
the gap. Its growth is paid by the length of its level interval. -/
lemma shell_response (s : Finset β) (c : Site) {p : ℕ × α} (hp : p ∈ S.labels)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let L := S.levels c
    let M := S.moment 0
    let W := S.moment (2*M)
    ‖lineConjugate (S.generator s) u 1 (L.term p u)‖ ≤
      Real.exp (2*M + 2*W) * (Real.exp (2*M * ((Finset.Icc (L.lo p) (L.hi p)).card : ℝ)) * L.w p) := by
  intro L M W
  let n := radius r p.1
  have hM : 0 ≤ M := S.moment_nonneg _
  have hW : 0 ≤ W := S.moment_nonneg _
  have hcard : (n : ℝ) ≤ (Finset.Icc (L.lo p) (L.hi p)).card := by
    have h : n ≤ (Finset.Icc (L.lo p) (L.hi p)).card := by
      change n ≤ (Finset.Icc (l1Dist c (S.G.center p.2) - n)
        (l1Dist c (S.G.center p.2) + n)).card
      rw [Nat.card_Icc]; omega
    exact_mod_cast h
  let K := S.kept s (S.G.center p.2)
  have hs : IsFermSupportedOn (l1Ball Λ n K.c) (L.term p u) := L.supp p hp u
  have h := K.line_conjugation_bound hM (S.kept_moment _ _ le_rfl)
    (S.kept_moment _ _ (show 0 ≤ 2*M by positivity)) hu.1 hu.2 le_rfl hs (L.even p hp u)
  rw [← mul_assoc, ← Real.exp_add]
  refine h.trans (mul_le_mul (Real.exp_le_exp.mpr ?_) (L.bound p hp u hu)
    (norm_nonneg _) (Real.exp_pos _).le)
  have hh := mul_le_of_le_one_right
    (show 0 ≤ 2 * ((n : ℝ)+1) * M + 2 * W by positivity) (show 1-u ≤ 1 by linarith [hu.1])
  change (2 * ((n : ℝ)+1) * M + 2*W) * (1-u) ≤ _
  linarith only [hh, mul_le_mul_of_nonneg_left hcard hM]

theorem response_bound (s : Finset β) (i : β) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖GapTrial.response (S.generator s) (S.deletion i) u‖ ≤ S.responseCost := by
  let L := S.levels (S.mark i)
  let M := S.moment 0
  let W := S.moment (2*M)
  have hM : 0 ≤ M := S.moment_nonneg _
  have he : GapTrial.response (S.generator s) (S.deletion i) u =
      ∑ p ∈ S.removed i, lineConjugate (S.generator s) u 1 (L.term p u) := by
    simp only [GapTrial.response, lineConjugate, deletion, Finset.mul_sum, Finset.sum_mul]
    rfl
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p hp =>
    S.shell_response s (S.mark i) (S.removed_sub i hp) u hu).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (S.mass_bound i (by positivity : 0 ≤ 2*M)) (Real.exp_pos _).le

end Bounds

omit [DecidableEq β] in
noncomputable def frameError (μ : ℝ) :=
  let M := S.moment 0
  LevelTerms.boundaryCost M (S.moment (2*M)) (S.moment (2*M+(2*M+μ))) μ S.reach S.m *
    S.deletedMass 0 * S.moment (2*M+μ)

omit [DecidableEq β] in
lemma frameError_nonneg (μ : ℝ) : 0 ≤ S.frameError μ := by
  have h := S.moment_nonneg 0
  exact mul_nonneg (mul_nonneg (by unfold LevelTerms.boundaryCost; positivity)
    (mul_nonneg (by positivity) h)) (S.moment_nonneg _)

theorem local_deletion (s : Finset β) (i : β) {μ : ℝ} (hμ : 3 ≤ μ)
    (hE : S.frameError μ ≤ 1) :
    let M := S.moment 0
    GapTrial.LocalDeletion (S.after s i) (S.deletion i) S.reach S.m M
      (S.moment (2*M)) (S.moment (2*M+μ)) (S.moment (2*M+(2*M+μ)))
      S.responseCost (S.frameError μ) μ := by
  intro M
  have hM := S.moment_nonneg 0
  have hμ' : 0 ≤ μ := by linarith
  refine ⟨S.fits, hM, S.moment_nonneg _, S.moment_nonneg _, S.moment_nonneg _,
    S.responseCost_nonneg, hμ, S.frameError_nonneg μ, hE,
    S.kept_moment _ _ le_rfl, S.kept_moment _ _ (by positivity),
    S.kept_moment _ _ (by positivity), S.kept_moment _ _ (by positivity),
    S.deletion_cont i, S.deletion_supp i, S.deletion_even i, S.response_bound _ i, ?_⟩
  intro u hu
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (S.deletion_norm i u hu)
    (by unfold LevelTerms.boundaryCost; positivity)) (S.moment_nonneg _)

noncomputable def ratio (i : β) :=
  GapTrial.localRatio (S.after ∅ i) (S.deletion i) S.m

omit [DecidableEq β] in
noncomputable def D := Real.exp (S.responseCost + 1)

/-- The binary family is built from the actual retained shell labels.
The remaining inequalities are numerical choices of cutoffs. -/
theorem gap_family {μ Δ : ℝ} (hμ : 3 ≤ μ) (hE : S.frameError μ ≤ 1)
    (hloss : 16 * (S.D * S.frameError μ) ≤ Δ) (hsmall : Δ ≤ 1 / (2 * S.D)) :
    GapTrial.Family (GapTrial.word S.D Δ S.ratio S.propagator)
      (1 / (32 * S.D ^ 4)) (4 * Δ) := by
  refine GapTrial.deletion_family S.propagator
    (fun s => timeOrderedExp_isUnit_det (S.generator_continuous s) 0 1)
    S.after S.deletion S.mark (fun _ _ => rfl) (fun i j => S.apart i j)
    (fun s i _ => S.local_deletion s i hμ hE) (fun _ _ hi => S.fresh hi) ?_
    S.responseCost_nonneg (S.frameError_nonneg μ) hloss hsmall
  intro s i hi
  exact ⟨rfl, congrArg (fun f => timeOrderedExp f 0 1) (S.step hi)⟩

end VerticalSeam

end PerturbedThermalTriviality
