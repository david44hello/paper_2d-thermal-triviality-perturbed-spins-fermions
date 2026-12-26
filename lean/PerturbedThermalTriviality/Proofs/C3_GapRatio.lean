-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_GapFrame
public import PerturbedThermalTriviality.Proofs.C3_InsideEvolution

/-!
# Ratios for local deletions

Write a deletion ratio as evolution driven by the removed terms conjugated
by the remaining generator. Duhamel compares this evolution with the one
in a larger and larger ball. The norm cost is set by the removed terms.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace GapTrial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma norm_propagator {D : ℝ → Matrix ι ι ℂ}
    (hc : Continuous D) {M : ℝ} (hM : 0 ≤ M)
    (hh : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖D u‖ ≤ M)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ‖timeOrderedExp D a b‖ ≤ Real.exp (M * |b-a|) := by
  have hi : Set.uIcc a b ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc (le_min ha.1 hb.1) (max_le ha.2 hb.2)
  have h := norm_timeOrderedExp_sub_one_le hc hM (fun t ht => hh t (hi ht))
  have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := opNorm_one_le
  have ht := norm_add_le (timeOrderedExp D a b - 1) (1 : Matrix ι ι ℂ)
  rw [sub_add_cancel] at ht
  linarith

lemma compare_propagators {D P : ℝ → Matrix ι ι ℂ}
    (hd : Continuous D) (hp : Continuous P) {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hD : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖D u‖ ≤ M)
    (hP : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖P u‖ ≤ M)
    (herr : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖D u - P u‖ ≤ E) :
    ‖timeOrderedExp D 1 0 - timeOrderedExp P 1 0‖ ≤ Real.exp M * E := by
  rw [timeOrderedExp_sub_duhamel hd hp]
  have h (u : ℝ) (hu : u ∈ Set.uIoc (1 : ℝ) 0) :
      ‖timeOrderedExp D u 0 * (D u - P u) * timeOrderedExp P 1 u‖ ≤ Real.exp M * E := by
    have hu' := Set.uIoc_subset_uIcc hu
    rw [Set.uIcc_comm, Set.uIcc_of_le zero_le_one] at hu'
    have hb := norm_propagator hd hM hD hu' (Set.left_mem_Icc.mpr zero_le_one)
    have hc := norm_propagator hp hM hP (Set.right_mem_Icc.mpr zero_le_one) hu'
    refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hb (herr u hu') (norm_nonneg _) (Real.exp_pos _).le)) hc
      (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [mul_right_comm, ← Real.exp_add, zero_sub, abs_neg, abs_of_nonneg hu'.1,
      abs_of_nonpos (sub_nonpos.mpr hu'.2)]
    congr 2
    ring
  simpa only [zero_sub, abs_neg, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const h

noncomputable def response (P X : ℝ → Matrix ι ι ℂ) (u : ℝ) :=
  lineConjugate P u 1 (X u)

lemma response_cont {P X : ℝ → Matrix ι ι ℂ} (hp : Continuous P) (hx : Continuous X) :
    Continuous (response P X) :=
  ((continuous_timeOrderedExp_base hp 1).mul hx).mul (continuous_timeOrderedExp hp 1)

/-- The remaining generator P and the deleted interaction X have no
commutation hypothesis. -/
lemma deletion_eq {P X : ℝ → Matrix ι ι ℂ} (hp : Continuous P) (hx : Continuous X) :
    timeOrderedExp P 0 1 * (timeOrderedExp (P + X) 0 1)⁻¹ =
      timeOrderedExp (response P X) 1 0 := by
  rw [timeOrderedExp_inv_eq (hp.add hx)]
  have h := timeOrderedExp_ratio hp (hp.add hx) (Matrix.one_mul 1) (Matrix.one_mul 1) 0 1
  have he : restrictedDifference P (P + X) 1 1 1 = response P X := by
    funext u
    simp only [restrictedDifference, response, lineConjugate, Pi.add_apply, add_sub_cancel_left,
      Matrix.one_mul, Matrix.mul_one]
  change 1 * (timeOrderedExp P 0 1 * timeOrderedExp (P + X) 1 0) * 1 =
    timeOrderedExp (restrictedDifference P (P + X) 1 1 1) 1 0 at h
  rwa [he, Matrix.one_mul, Matrix.mul_one] at h

variable {Λ : Finset Site} {k : ℕ} {α : Type*}

/-- The unadjusted deletion ratio in the ball of radius m. -/
noncomputable def localRatio (L : LevelTerms Λ k α) (X : ℝ → ClOp Λ k) (m : ℕ) :=
  timeOrderedExp (response (L.inside m) X) 1 0

lemma local_props (L : LevelTerms Λ k α) {X : ℝ → ClOp Λ k}
    (hx : Continuous X) {n m : ℕ} (hn : n ≤ m)
    (hs : ∀ u, IsFermSupportedOn (l1Ball Λ n L.c) (X u)) (he : ∀ u, IsParityEven (X u)) :
    IsFermSupportedOn (l1Ball Λ m L.c) (localRatio L X m) ∧ IsParityEven (localRatio L X m) := by
  have hc := response_cont (L.inside_continuous m) hx
  have hp := timeOrderedExp_isFermSupportedOn (L.inside_continuous m)
    (L.inside_supp m) (L.inside_even m)
  have hpe := timeOrderedExp_isParityEven (L.inside_continuous m) (L.inside_even m)
  have hsub : l1Ball Λ n L.c ⊆ l1Ball Λ m L.c :=
    fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.trans hn⟩
  have hs' : ∀ u, IsFermSupportedOn (l1Ball Λ m L.c) (response (L.inside m) X u) :=
    fun u => isFermSupportedOn_mul_cg (isFermSupportedOn_mul_cg (hp u 1)
      (isFermSupportedOn_mono_cg hsub (hs u))) (hp 1 u)
  have he' : ∀ u, IsParityEven (response (L.inside m) X u) :=
    fun u => isParityEven_mul (isParityEven_mul (hpe u 1) (he u)) (hpe 1 u)
  exact ⟨timeOrderedExp_isFermSupportedOn hc hs' he' 1 0, timeOrderedExp_isParityEven hc he' 1 0⟩

lemma local_exact (L : LevelTerms Λ k α) (X : ℝ → ClOp Λ k) (m : ℕ)
    (hm : L.labels.sup L.hi ≤ m) :
    localRatio L X m = timeOrderedExp (response L.full X) 1 0 := by
  have hf : L.inside m = L.full := by
    funext u
    unfold LevelTerms.inside LevelTerms.full
    rw [Finset.filter_true_of_mem (fun i hi => (Finset.le_sup (f := L.hi) hi).trans hm)]
  rw [localRatio, hf]

variable {M W₀ V W H E μ : ℝ}

/-- Explicit bounds before compensation. M and its higher moments describe
the remaining terms, while H bounds the total response of the deleted terms.
The prefactor E bounds the generator error at the first clearance. -/
structure LocalDeletion (L : LevelTerms Λ k α) (X : ℝ → ClOp Λ k)
    (n m : ℕ) (M W₀ V W H E μ : ℝ) : Prop where
  size : n ≤ m
  base : 0 ≤ M
  low : 0 ≤ W₀
  mid : 0 ≤ V
  high : 0 ≤ W
  cost : 0 ≤ H
  rate : 3 ≤ μ
  err : 0 ≤ E
  small : E ≤ 1
  moment : L.moment 0 M
  moment₀ : L.moment (2*M) W₀
  moment₁ : L.moment (2*M+μ) V
  moment₂ : L.moment (2*M+(2*M+μ)) W
  cont : Continuous X
  supp : ∀ u, IsFermSupportedOn (l1Ball Λ n L.c) (X u)
  even : ∀ u, IsParityEven (X u)
  bound : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖response L.full X u‖ ≤ H
  initial : ∀ u ∈ Set.Icc (0 : ℝ) 1, LevelTerms.boundaryCost M W₀ W μ n m * ‖X u‖ * V ≤ E

namespace LocalDeletion

variable {L : LevelTerms Λ k α} {X : ℝ → ClOp Λ k} {n m : ℕ}
    (h : LocalDeletion L X n m M W₀ V W H E μ)
include h

lemma response_error (j : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖response (L.inside (m+j)) X u - response L.full X u‖ ≤ E * (1 / 8) ^ j := by
  have hr := h.rate
  have ht : 0 ≤ μ := by linarith
  have hdecay : Real.exp (-μ) ≤ 1 / 8 := by
    have h₁ : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h₂ : (8 : ℝ) ≤ Real.exp μ := by
      calc
        _ = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        _ ≤ Real.exp 1 ^ (3 : ℕ) := pow_le_pow_left₀ zero_le_two h₁ _
        _ ≤ _ := by rw [← Real.exp_natCast_mul, Real.exp_le_exp]; norm_num; exact hr
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h₂
  have heq : LevelTerms.boundaryCost M W₀ W μ n (m+j) =
      LevelTerms.boundaryCost M W₀ W μ n m * Real.exp (-μ) ^ j := by
    unfold LevelTerms.boundaryCost
    rw [← Real.exp_natCast_mul, mul_assoc (2 : ℝ) (Real.exp _) _, ← Real.exp_add]
    push_cast
    congr 2
    ring
  rw [norm_sub_rev]
  refine (L.compare_inside h.base h.low h.high ht h.moment h.moment₀ h.moment₁ h.moment₂
    (h.size.trans (Nat.le_add_right m j)) hu.1 hu.2 le_rfl (h.supp u) (h.even u)).trans ?_
  rw [heq, mul_right_comm _ (Real.exp (-μ) ^ j), mul_right_comm _ (Real.exp (-μ) ^ j)]
  exact mul_le_mul (h.initial u hu) (pow_le_pow_left₀ (Real.exp_pos _).le hdecay j)
    (by positivity) h.err

lemma local_bound (j : ℕ) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖response (L.inside (m+j)) X u‖ ≤ H+1 := by
  have he := (h.response_error j hu).trans
    (mul_le_of_le_one_right h.err (pow_le_one₀ (by norm_num) (by norm_num)))
  have htri := norm_add_le (response (L.inside (m+j)) X u - response L.full X u)
    (response L.full X u)
  rw [sub_add_cancel] at htri
  linarith only [htri, h.small, he, h.bound u hu]

theorem ratio_error (j : ℕ) :
    ‖localRatio L X (m+j) - timeOrderedExp L.full 0 1 * (timeOrderedExp (L.full + X) 0 1)⁻¹‖ ≤
      (Real.exp (H+1) * E) * (1 / 8) ^ j := by
  rw [deletion_eq L.full_continuous h.cont, mul_assoc]
  have hH := h.cost
  have hE := h.err
  exact compare_propagators (response_cont (L.inside_continuous _) h.cont)
    (response_cont L.full_continuous h.cont) (by positivity) (by positivity) (h.local_bound j)
    (fun u hu => (h.bound u hu).trans (le_add_of_nonneg_right zero_le_one))
    (fun _ hu => h.response_error j hu)

lemma conditioned :
    opNorm (localRatio L X m) ≤ Real.exp (H+1) ∧
    ∃ B : ClOp Λ k, B * localRatio L X m = 1 ∧ opNorm B ≤ Real.exp (H+1) := by
  let F := response (L.inside m) X
  have hc : Continuous F := response_cont (L.inside_continuous m) h.cont
  have hH := h.cost
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, timeOrderedExp F 0 1, timeOrderedExp_inv_mul hc 1 0, ?_⟩
  · simpa [opNorm, localRatio, F] using norm_propagator hc (by positivity) (h.local_bound 0) h1 h0
  · simpa [opNorm, localRatio, F] using norm_propagator hc (by positivity) (h.local_bound 0) h0 h1

end LocalDeletion

variable {β : Type*} [DecidableEq β]

/-- A ratio localized at a fresh gap is independent of all old
deletions if they leave the inner generator unchanged. -/
theorem deletion_family {n m : ℕ} {Δ : ℝ}
    (P : Finset β → ClOp Λ k) (hP : ∀ S, IsUnit (P S).det)
    (L : Finset β → β → LevelTerms Λ k α) (X : β → ℝ → ClOp Λ k)
    (c : β → Site) (hc : ∀ S i, (L S i).c = c i)
    (hrow : ∀ i j, i ≠ j → (c i).2 + m < (c j).2 - m ∨ (c j).2 + m < (c i).2 - m)
    (hdel : ∀ S i, i ∉ S → LocalDeletion (L S i) (X i) n m M W₀ V W H E μ)
    (hfresh : ∀ S i, i ∉ S → (L S i).inside m = (L ∅ i).inside m)
    (hnext : ∀ S i, i ∉ S → P (insert i S) = timeOrderedExp (L S i).full 0 1 ∧
      P S = timeOrderedExp ((L S i).full + X i) 0 1)
    (hH : 0 ≤ H) (hE : 0 ≤ E)
    (hloss : 16 * (Real.exp (H+1) * E) ≤ Δ) (hsmall : Δ ≤ 1 / (2 * Real.exp (H+1))) :
    Family (word (Real.exp (H+1)) Δ (fun i => localRatio (L ∅ i) (X i) m) P)
      (1 / (32 * Real.exp (H+1) ^ 4)) (4 * Δ) := by
  let a := fun i => (c i).2 - m
  let b := fun i => (c i).2 + m
  let box := fun i => LocalRatios.band Λ (a i) (b i) 0
  let A := fun i => localRatio (L ∅ i) (X i) m
  have hsub (S : Finset β) (i : β) (j : ℕ) :
      l1Ball Λ (m+j) (L S i).c ⊆ LocalRatios.band Λ (a i) (b i) j := by
    rw [hc]
    intro x hx
    obtain ⟨hx, hd⟩ := Finset.mem_filter.mp hx
    unfold l1Dist at hd
    exact Finset.mem_filter.mpr ⟨hx, by unfold a; omega, by unfold b; omega⟩
  have h₀ (i : β) := hdel ∅ i (Finset.notMem_empty _)
  have hp (i : β) := local_props (L ∅ i) (h₀ i).cont (h₀ i).size (h₀ i).supp (h₀ i).even
  have ha : LocalRatios (Real.exp (H+1)) box A := by
    refine ⟨Real.one_le_exp_iff.mpr (by positivity), ?_, fun i =>
      isFermSupportedOn_mono (hsub ∅ i 0) (hp i).1, fun i => (hp i).2,
      fun i => (h₀ i).conditioned.1, fun i => (h₀ i).conditioned.2⟩
    intro i j hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hz'
    obtain ⟨_, hx1, hx2⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hy1, hy2⟩ := Finset.mem_filter.mp hy
    unfold a at hx1 hy1
    unfold b at hx2 hy2
    have := hrow i j hne
    omega
  apply ha.family (by positivity) hloss hsmall P hP a b (fun _ => Finset.Subset.refl _)
  intro S i hi
  have h := hdel S i hi
  obtain ⟨h₁, h₂⟩ := hnext S i hi
  refine ⟨fun j => localRatio (L S i) (X i) (m+j), (L S i).labels.sup (L S i).hi,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [A, Nat.add_zero, localRatio, hfresh S i hi]
  · rw [h₁, h₂, deletion_eq (L S i).full_continuous h.cont]
    exact local_exact _ _ _ (Nat.le_add_left _ _)
  · intro j
    exact isFermSupportedOn_mono (hsub S i j)
      (local_props (L S i) h.cont (h.size.trans (Nat.le_add_right _ j)) h.supp h.even).1
  · intro j
    exact (local_props (L S i) h.cont (h.size.trans (Nat.le_add_right _ j)) h.supp h.even).2
  · intro j
    rw [h₁, h₂]
    exact h.ratio_error j

end GapTrial

end PerturbedThermalTriviality
