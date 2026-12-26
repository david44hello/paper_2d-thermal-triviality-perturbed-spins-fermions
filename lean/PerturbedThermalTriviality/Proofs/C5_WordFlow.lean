-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.MatrixBasics
public import PerturbedThermalTriviality.Proofs.MajoranaCAR
public import PerturbedThermalTriviality.Proofs.C_FilterAndPurify
public import PerturbedThermalTriviality.Proofs.C_GradedEngine
public import PerturbedThermalTriviality.Proofs.C_MatrixODE
public import PerturbedThermalTriviality.Proofs.C2_TimeDepLR
public import PerturbedThermalTriviality.Proofs.C5_SpectralFlow

/-!
# Appendix C, Lemma C.5(2): Smooth Parent-Path Flow & CAR Spatial Localization (`C5_WordFlow.lean`)

Builds the spatially localized Hastings--Wen spectral-flow generator for an arbitrary
`RetainedPercolationWord Λ k₀` satisfying `(word.maxDeg : ℝ)^3 * word.epsLoc ≤ 1/100`:

1. **Lattice & trace helpers**: `l1Dist` triangle inequality, `l1Ball` cardinality
   `≤ (2r + 1)^2`, disjoint-support trace factorization `(A * B).trace * 2^(k₀|Λ|) = Tr(A) Tr(B)`,
   and `carCondExp` as a continuous `ℝ`-linear map.
2. **Continuously differentiable ground path**: for the initial unit vector `Φ₀`
   and invertible similarity, proves uniqueness for `parentPathHam word (wordResourceProj word) s` and builds
   `ψ(s) = exp(-i θ(s)) S(s) Φ₀ / ‖S(s) Φ₀‖` with `⟨ψ, ψ'⟩ = 0` and `ℋ(s) ψ'(s) = -ℋ'(s) ψ(s)`.
3. **Local decomposition & derivative bounds**: `parentPathHam = ∑_i H_i(s)` and
   `parentPathHamDeriv = ∑_i H_i'(s)` with `supp(H_i), supp(H_i') ⊆ suppD i`,
   `l1Diam (suppD i) ≤ 3 * diamBound`, `opNorm (H_i s) ≤ 4`, `opNorm (H_i' s) ≤ 16`,
   empty `resRegion i` contributing `0`, and site-incidence `≤ 1 + (2 * diamBound + 1)^2`.
4. **CAR spatial localization (`word_localized_spectral_flow_approx`)**: packages the
   `carCondExp`-truncated Hastings--Wen generator into `G_loc : TimeDepEvenFermGen Λ k₀`
   of diameter `≤ (2 * l_loc + 1) * (3 * diamBound)` and proves the explicit trace-norm
   state-preparation bound
   `traceNorm (U_loc * wordInitPureState word * U_locᴴ - wordFilteredState word) ≤ 32 |Λ| (2 e^{-σ²/8} + σ√(2/π) e^{-T²/(2σ²)} + 2 T e^{2 e χ_H T - l_loc})`.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-! ## 1. Lattice geometry, disjoint-support trace factorization, and `carCondExp` linearity -/

lemma l1Dist_self (x : Site) : l1Dist x x = 0 := by
  simp [l1Dist]

lemma l1Dist_symm (x y : Site) : l1Dist x y = l1Dist y x := by
  unfold l1Dist
  rw [← Int.natAbs_neg (x.1 - y.1), neg_sub, ← Int.natAbs_neg (x.2 - y.2), neg_sub]

lemma l1Dist_triangle (x y z : Site) : l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  unfold l1Dist
  have h1 : (x.1 - z.1).natAbs ≤ (x.1 - y.1).natAbs + (y.1 - z.1).natAbs := by
    have : x.1 - z.1 = (x.1 - y.1) + (y.1 - z.1) := by ring
    rw [this]; exact Int.natAbs_add_le _ _
  have h2 : (x.2 - z.2).natAbs ≤ (x.2 - y.2).natAbs + (y.2 - z.2).natAbs := by
    have : x.2 - z.2 = (x.2 - y.2) + (y.2 - z.2) := by ring
    rw [this]; exact Int.natAbs_add_le _ _
  omega

lemma l1Dist_le_l1Diam {Y : Finset Site} {x y : Site} (hx : x ∈ Y) (hy : y ∈ Y) :
    l1Dist x y ≤ l1Diam Y := by
  unfold l1Diam
  exact le_trans (Finset.le_sup (f := fun z => l1Dist x z) hy)
    (Finset.le_sup (f := fun w => Y.sup fun z => l1Dist w z) hx)

lemma l1Diam_le_iff {Y : Finset Site} {d : ℕ} :
    l1Diam Y ≤ d ↔ ∀ x ∈ Y, ∀ y ∈ Y, l1Dist x y ≤ d := by
  unfold l1Diam
  simp only [Finset.sup_le_iff]

lemma card_l1Ball_le (Λ : Finset Site) (r : ℕ) (x : Site) :
    (l1Ball Λ r x).card ≤ (2 * r + 1) ^ 2 := by
  let box : Finset Site :=
    Finset.Icc (x.1 - (r : ℤ)) (x.1 + (r : ℤ)) ×ˢ Finset.Icc (x.2 - (r : ℤ)) (x.2 + (r : ℤ))
  have hsub : l1Ball Λ r x ⊆ box := by
    intro y hy
    have hd : l1Dist x y ≤ r := (Finset.mem_filter.mp hy).2
    unfold l1Dist at hd
    have h1 : (x.1 - y.1).natAbs ≤ r := by omega
    have h2 : (x.2 - y.2).natAbs ≤ r := by omega
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have h1' : -(r : ℤ) ≤ x.1 - y.1 ∧ x.1 - y.1 ≤ (r : ℤ) := by omega
    have h2' : -(r : ℤ) ≤ x.2 - y.2 ∧ x.2 - y.2 ≤ (r : ℤ) := by omega
    omega
  have hcard : box.card = (2 * r + 1) ^ 2 := by
    simp only [box, Finset.card_product, Int.card_Icc]
    have heq1 : (x.1 + (r : ℤ) + 1 - (x.1 - (r : ℤ))).toNat = 2 * r + 1 := by omega
    have heq2 : (x.2 + (r : ℤ) + 1 - (x.2 - (r : ℤ))).toNat = 2 * r + 1 := by omega
    rw [heq1, heq2, sq]
  exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)

lemma card_le_of_l1Diam {Y : Finset Site} {d : ℕ} (hd : l1Diam Y ≤ d) :
    Y.card ≤ (2 * d + 1) ^ 2 := by
  by_cases hne : Y.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hsub : Y ⊆ l1Ball Y d x := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨hy, le_trans (l1Dist_le_l1Diam hx hy) hd⟩
    exact le_trans (Finset.card_le_card hsub) (card_l1Ball_le Y d x)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Every Majorana monomial satisfies `(majoranaMonomial I)ᴴ = ± majoranaMonomial I`. -/
lemma majoranaMonomial_conjTranspose_eq_sign {Λ : Finset Site} {k₀ : ℕ}
    (I : Finset (MajoranaIdx Λ k₀)) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ (majoranaMonomial I)ᴴ = s • majoranaMonomial I := by
  have hlist : ∀ l : List (MajoranaIdx Λ k₀), l.Nodup →
      ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
        (l.foldr (fun a acc => majorana a * acc) 1)ᴴ =
        s • (l.foldr (fun a acc => majorana a * acc) 1) := by
    intro l hnd
    induction l with
    | nil => exact ⟨1, Or.inl rfl, by simp⟩
    | cons a tl ih =>
      obtain ⟨ha_tl, hnd_tl⟩ := List.nodup_cons.mp hnd
      obtain ⟨s, hs, htl⟩ := ih hnd_tl
      -- γ_a anticommutes with every element of tl
      have hcomm : ∀ m : List (MajoranaIdx Λ k₀), a ∉ m →
          m.foldr (fun b acc => majorana b * acc) 1 * majorana a =
          ((-1 : ℂ) ^ m.length) • (majorana a * m.foldr (fun b acc => majorana b * acc) 1) := by
        intro m hm
        induction m with
        | nil => simp
        | cons b ms ihm =>
          simp only [List.foldr_cons, List.length_cons, pow_succ']
          have hba : b ≠ a := fun h => hm (h ▸ List.mem_cons_self)
          have hanti : majorana b * majorana a = -(majorana a * majorana b) := by
            have h := majorana_anticomm b a
            simp only [hba, ↓reduceIte] at h
            exact eq_neg_of_add_eq_zero_left h
          rw [Matrix.mul_assoc, ihm (fun h => hm (List.mem_cons_of_mem _ h)),
            Matrix.mul_smul, ← Matrix.mul_assoc, hanti, Matrix.neg_mul, smul_neg,
            ← neg_one_smul ℂ, smul_smul, Matrix.mul_assoc]
      refine ⟨s * (-1 : ℂ) ^ tl.length, ?_, ?_⟩
      · have hp : (-1 : ℂ) ^ tl.length = 1 ∨ (-1 : ℂ) ^ tl.length = -1 := by
          rcases Nat.even_or_odd tl.length with ⟨m, hm⟩ | ⟨m, hm⟩
          · left; rw [hm, ← two_mul, pow_mul]; norm_num
          · right; rw [hm, pow_succ, pow_mul]; norm_num
        rcases hs with rfl | rfl <;> rcases hp with h | h <;> simp [h]
      · simp only [List.foldr_cons, Matrix.conjTranspose_mul, (majorana_isHermitian a).eq, htl,
          Matrix.smul_mul, hcomm tl ha_tl, smul_smul]
  unfold majoranaMonomial
  exact hlist (majoranaOrderedList I)
    (((List.mergeSort_perm I.toList _).nodup_iff).mpr (Finset.nodup_toList I))

/-- Trace factorization for operators with disjoint fermionic supports:
`Tr(A * B) * 2^(k₀ * |Λ|) = Tr(A) * Tr(B)`. -/
lemma trace_mul_disjoint_supp {Λ : Finset Site} {k₀ : ℕ} {S₁ S₂ : Finset Site}
    (hDisj : Disjoint S₁ S₂) {A B : ClOp Λ k₀}
    (hA : IsFermSupportedOn S₁ A) (hB : IsFermSupportedOn S₂ B) :
    (A * B).trace * (2 : ℂ) ^ (k₀ * Λ.card) = A.trace * B.trace := by
  have htr_mono : ∀ I ∈ (modesOf Λ k₀ S₁).powerset, ∀ J ∈ (modesOf Λ k₀ S₂).powerset,
      (majoranaMonomial I * majoranaMonomial J).trace * (2 : ℂ) ^ (k₀ * Λ.card) =
      (majoranaMonomial I).trace * (majoranaMonomial J).trace := by
    intro I hI J hJ
    obtain ⟨s, hs, hIconj⟩ := majoranaMonomial_conjTranspose_eq_sign I
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hIeq : majoranaMonomial I = s • (majoranaMonomial I)ᴴ := by
      rw [hIconj, smul_smul, hs2, one_smul]
    have hIJ_disj : I = J ↔ I = ∅ ∧ J = ∅ := by
      constructor
      · rintro rfl
        have hsub1 := Finset.mem_powerset.mp hI
        have hsub2 := Finset.mem_powerset.mp hJ
        have hemp : I = ∅ := by
          ext a; simp only [Finset.notMem_empty, iff_false]
          intro ha
          have h1 : (a.1.1 : Site) ∈ S₁ := (Finset.mem_filter.mp (hsub1 ha)).2
          have h2 : (a.1.1 : Site) ∈ S₂ := (Finset.mem_filter.mp (hsub2 ha)).2
          exact Finset.disjoint_left.mp hDisj h1 h2
        exact ⟨hemp, hemp⟩
      · rintro ⟨rfl, rfl⟩; rfl
    have htr1 : (majoranaMonomial I).trace =
        if I = ∅ then (2 : ℂ) ^ (k₀ * Λ.card) else 0 := by
      have h := majoranaMonomial_trace_ortho (Λ := Λ) (k₀ := k₀) ∅ I
      have h1 : majoranaMonomial (Λ := Λ) (k₀ := k₀) ∅ = 1 := by
        simp [majoranaMonomial, majoranaOrderedList]
      rw [h1, Matrix.conjTranspose_one, Matrix.one_mul] at h
      by_cases h0 : I = ∅ <;> simp [h0, eq_comm] at h ⊢ <;> exact h
    have htr2 : (majoranaMonomial J).trace =
        if J = ∅ then (2 : ℂ) ^ (k₀ * Λ.card) else 0 := by
      have h := majoranaMonomial_trace_ortho (Λ := Λ) (k₀ := k₀) ∅ J
      have h1 : majoranaMonomial (Λ := Λ) (k₀ := k₀) ∅ = 1 := by
        simp [majoranaMonomial, majoranaOrderedList]
      rw [h1, Matrix.conjTranspose_one, Matrix.one_mul] at h
      by_cases h0 : J = ∅ <;> simp [h0, eq_comm] at h ⊢ <;> exact h
    conv_lhs => rw [hIeq]
    rw [Matrix.smul_mul, Matrix.trace_smul, majoranaMonomial_trace_ortho]
    by_cases hIJ : I = J
    · obtain ⟨rfl, rfl⟩ := hIJ_disj.mp hIJ
      have h1 : majoranaMonomial (Λ := Λ) (k₀ := k₀) ∅ = 1 := by
        simp [majoranaMonomial, majoranaOrderedList]
      rw [h1, Matrix.conjTranspose_one] at hIconj
      have hs1 : s = 1 := by
        have htr := congrArg Matrix.trace hIconj
        simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_pi, Fintype.card_bool,
          Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
          Fintype.card_fin, smul_eq_mul, mul_comm Λ.card k₀] at htr
        have hne : ((2 : ℕ) ^ (k₀ * Λ.card) : ℂ) ≠ 0 := by positivity
        push_cast at htr
        exact mul_right_cancel₀ hne (by simpa [mul_comm] using htr.symm)
      simp [hs1, htr1]
    · simp only [hIJ, ↓reduceIte, smul_zero, zero_mul]
      by_cases hI0 : I = ∅ <;> by_cases hJ0 : J = ∅
      · exact absurd (hIJ_disj.mpr ⟨hI0, hJ0⟩) hIJ
      · rw [htr2]; simp [hJ0]
      · rw [htr1]; simp [hI0]
      · rw [htr1, htr2]; simp [hI0, hJ0]
  -- Bilinear induction on hA and hB
  induction hA using Submodule.span_induction with
  | mem x hx =>
    rw [Finset.mem_coe, Finset.mem_image] at hx
    rcases hx with ⟨I, hI, rfl⟩
    induction hB using Submodule.span_induction with
    | mem y hy =>
      rw [Finset.mem_coe, Finset.mem_image] at hy
      rcases hy with ⟨J, hJ, rfl⟩
      exact htr_mono I hI J hJ
    | zero => simp
    | add y₁ y₂ _ _ ih1 ih2 =>
      rw [Matrix.mul_add, Matrix.trace_add, add_mul, ih1, ih2, Matrix.trace_add, mul_add]
    | smul c y _ ih =>
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_assoc, ih,
        Matrix.trace_smul, smul_eq_mul]; ring
  | zero => simp
  | add x₁ x₂ _ _ ih1 ih2 =>
    rw [Matrix.add_mul, Matrix.trace_add, add_mul, ih1, ih2, Matrix.trace_add, add_mul]
  | smul c x _ ih =>
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_assoc, ih,
      Matrix.trace_smul, smul_eq_mul]; ring

lemma carCondExp_add {Λ : Finset Site} {k₀ : ℕ} (S : Finset Site) (X Y : ClOp Λ k₀) :
    carCondExp S (X + Y) = carCondExp S X + carCondExp S Y :=
  (carCondExpCLM Λ k₀ S).map_add X Y

lemma carCondExp_sub {Λ : Finset Site} {k₀ : ℕ} (S : Finset Site) (X Y : ClOp Λ k₀) :
    carCondExp S (X - Y) = carCondExp S X - carCondExp S Y :=
  (carCondExpCLM Λ k₀ S).map_sub X Y

lemma carCondExp_smul_complex {Λ : Finset Site} {k₀ : ℕ} (S : Finset Site) (c : ℂ) (X : ClOp Λ k₀) :
    carCondExp S (c • X) = c • carCondExp S X := by
  unfold carCondExp
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
  rw [smul_comm]

lemma carCondExp_sum {Λ : Finset Site} {k₀ : ℕ} {α : Type*} (S : Finset Site)
    (s : Finset α) (f : α → ClOp Λ k₀) :
    carCondExp S (∑ i ∈ s, f i) = ∑ i ∈ s, carCondExp S (f i) :=
  map_sum (carCondExpCLM Λ k₀ S) f s

/-- Helper: continuity of a finite sum of continuous functions. -/
lemma my_continuous_finset_sum {X E α : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset α) (f : α → X → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Helper: `ContinuousOn` of a finite sum of `ContinuousOn` functions. -/
lemma my_continuousOn_finset_sum {X E α : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {S : Set X} (s : Finset α) (f : α → X → E)
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) : ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ## 2. `wordInitPureState` properties and rank-1 ket-bra extraction -/

lemma word_resProj_comm {Λ : Finset Site} {k₀ : ℕ} (word : RetainedPercolationWord Λ k₀)
    (e₁ e₂ : Fin word.numResources) :
    word.resProj e₁ * word.resProj e₂ = word.resProj e₂ * word.resProj e₁ := by
  by_cases h : e₁ = e₂
  · subst h; rfl
  · exact lemma_C_2_part1_disjoint_even_comm _ _ _ _
      (word.hResDisj e₁ e₂ h) (word.hResSupp e₁) (word.hResEven e₁)
      (word.hResSupp e₂) (word.hResEven e₂)

lemma wordInitPureState_props {Λ : Finset Site} {k₀ : ℕ} (word : RetainedPercolationWord Λ k₀) :
    IsParityEven (wordInitPureState word) ∧
    (wordInitPureState word).IsHermitian ∧
    wordInitPureState word * wordInitPureState word = wordInitPureState word ∧
    (wordInitPureState word).trace = 1 ∧
    (∀ e : Fin word.numResources, word.resProj e * wordInitPureState word = wordInitPureState word) := by
  have hcomm_fold : ∀ (l : List (Fin word.numResources)) (e : Fin word.numResources),
      word.resProj e * l.foldr (fun i acc => word.resProj i * acc) 1 =
      l.foldr (fun i acc => word.resProj i * acc) 1 * word.resProj e := by
    intro l e
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.foldr_cons, ← Matrix.mul_assoc, word_resProj_comm word e a]
      rw [Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have hfold_even : ∀ l : List (Fin word.numResources),
      IsParityEven (l.foldr (fun i acc => word.resProj i * acc) 1) := by
    intro l
    induction l with
    | nil => exact isParityEven_one
    | cons a tl ih => exact isParityEven_mul (word.hResEven a) ih
  have hfold_herm : ∀ l : List (Fin word.numResources),
      (l.foldr (fun i acc => word.resProj i * acc) 1).IsHermitian := by
    intro l
    induction l with
    | nil => exact Matrix.isHermitian_one
    | cons a tl ih =>
      simp only [List.foldr_cons, Matrix.IsHermitian, Matrix.conjTranspose_mul,
        (word.hResHerm a).eq, ih.eq]
      exact (hcomm_fold tl a).symm
  have hfold_idem : ∀ l : List (Fin word.numResources),
      l.foldr (fun i acc => word.resProj i * acc) 1 *
      l.foldr (fun i acc => word.resProj i * acc) 1 =
      l.foldr (fun i acc => word.resProj i * acc) 1 := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.foldr_cons]
      let P := tl.foldr (fun i acc => word.resProj i * acc) 1
      calc word.resProj a * P * (word.resProj a * P)
          = word.resProj a * (P * word.resProj a) * P := by simp only [Matrix.mul_assoc]
        _ = word.resProj a * (word.resProj a * P) * P := by rw [← hcomm_fold tl a]
        _ = (word.resProj a * word.resProj a) * (P * P) := by simp only [Matrix.mul_assoc]
        _ = word.resProj a * P := by rw [word.hResIdem a, ih]
  have hfold_absorb : ∀ (l : List (Fin word.numResources)) (e : Fin word.numResources),
      e ∈ l →
      word.resProj e * l.foldr (fun i acc => word.resProj i * acc) 1 =
      l.foldr (fun i acc => word.resProj i * acc) 1 := by
    intro l e he
    induction l with
    | nil => simp at he
    | cons a tl ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp he with rfl | htl
      · rw [← Matrix.mul_assoc, word.hResIdem e]
      · rw [← Matrix.mul_assoc, word_resProj_comm word e a, Matrix.mul_assoc, ih htl]
  have hfold_supp : ∀ l : List (Fin word.numResources),
      IsFermSupportedOn (l.toFinset.biUnion word.resRegion)
        (l.foldr (fun i acc => word.resProj i * acc) 1) := by
    intro l
    induction l with
    | nil => simpa using isFermSupportedOn_one ∅
    | cons a tl ih =>
      simp only [List.foldr_cons, List.toFinset_cons, Finset.biUnion_insert]
      exact isFermSupportedOn_mul_cg
        (isFermSupportedOn_mono_cg Finset.subset_union_left (word.hResSupp a))
        (isFermSupportedOn_mono_cg Finset.subset_union_right ih)
  have hfold_trace : ∀ l : List (Fin word.numResources), l.Nodup →
      (l.foldr (fun i acc => word.resProj i * acc) 1).trace =
        (2 : ℂ) ^ (k₀ * (Λ \ l.toFinset.biUnion word.resRegion).card) := by
    intro l hnd
    induction l with
    | nil =>
      simp only [List.foldr_nil, List.toFinset_nil, Finset.biUnion_empty, Finset.sdiff_empty,
        Matrix.trace_one, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      rw [mul_comm Λ.card k₀]; push_cast; rfl
    | cons a tl ih =>
      obtain ⟨ha_tl, hnd_tl⟩ := List.nodup_cons.mp hnd
      simp only [List.foldr_cons, List.toFinset_cons, Finset.biUnion_insert]
      have hdisj : Disjoint (word.resRegion a) (tl.toFinset.biUnion word.resRegion) := by
        rw [Finset.disjoint_biUnion_right]
        intro b hb
        have hne : a ≠ b := fun h => ha_tl (h ▸ List.mem_toFinset.mp hb)
        exact word.hResDisj a b hne
      have hfac := trace_mul_disjoint_supp hdisj (word.hResSupp a) (hfold_supp tl)
      rw [word.hResRankOne a, ih hnd_tl] at hfac
      have hsub1 : word.resRegion a ⊆ Λ := word.hResSub a
      have hsub2 : tl.toFinset.biUnion word.resRegion ⊆ Λ :=
        Finset.biUnion_subset.mpr fun b _ => word.hResSub b
      have hsub12 : word.resRegion a ∪ tl.toFinset.biUnion word.resRegion ⊆ Λ :=
        Finset.union_subset hsub1 hsub2
      have hcard_eq :
          (Λ \ word.resRegion a).card + (Λ \ tl.toFinset.biUnion word.resRegion).card =
          Λ.card + (Λ \ (word.resRegion a ∪ tl.toFinset.biUnion word.resRegion)).card := by
        have h1 := Finset.card_sdiff_add_card_eq_card hsub1
        have h2 := Finset.card_sdiff_add_card_eq_card hsub2
        have h3 := Finset.card_sdiff_add_card_eq_card hsub12
        have h4 := Finset.card_union_of_disjoint hdisj
        omega
      have hpow_eq :
          (2 : ℂ) ^ (k₀ * (Λ \ word.resRegion a).card) *
          (2 : ℂ) ^ (k₀ * (Λ \ tl.toFinset.biUnion word.resRegion).card) =
          (2 : ℂ) ^ (k₀ * (Λ \ (word.resRegion a ∪ tl.toFinset.biUnion word.resRegion)).card) *
          (2 : ℂ) ^ (k₀ * Λ.card) := by
        rw [← pow_add, ← pow_add, ← mul_add, hcard_eq, mul_add, add_comm]
      rw [hpow_eq] at hfac
      have hne : (2 : ℂ) ^ (k₀ * Λ.card) ≠ 0 := by positivity
      exact mul_right_cancel₀ hne hfac
  refine ⟨hfold_even _, hfold_herm _, hfold_idem _, ?_, ?_⟩
  · unfold wordInitPureState
    rw [hfold_trace (List.finRange word.numResources) (List.nodup_finRange _)]
    have hfin : (List.finRange word.numResources).toFinset = Finset.univ := by
      ext i; simp
    rw [hfin, word.hResCover, Finset.sdiff_self, Finset.card_empty, mul_zero, pow_zero]
  · intro e
    exact hfold_absorb (List.finRange word.numResources) e (List.mem_finRange e)

/-- Any Hermitian idempotent matrix with trace `1` equals `ketBra Φ₀ Φ₀` for a unit vector `Φ₀`. -/
lemma exists_unitVec_ketBra_of_rank1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hHerm : P.IsHermitian) (hIdem : P * P = P) (hTr : P.trace = 1) :
    ∃ Φ₀ : ι → ℂ, vecNorm Φ₀ = 1 ∧ P = ketBra Φ₀ Φ₀ := by
  let U : Matrix ι ι ℂ := hHerm.eigenvectorUnitary.val
  have hU : IsUnitaryMat U := Matrix.mem_unitaryGroup_iff'.mp hHerm.eigenvectorUnitary.prop
  have hUU' : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  let ev : ι → ℝ := hHerm.eigenvalues
  have hspec : P = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
    have h := hHerm.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h; exact h
  have hev_01 : ∀ k : ι, ev k = 0 ∨ ev k = 1 := by
    intro k
    have hsq : Uᴴ * (P * P) * U = Uᴴ * P * U := by rw [hIdem]
    have hD : Uᴴ * P * U = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
      conv_lhs => rw [hspec]
      calc Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ ev) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (RCLike.ofReal ∘ ev) := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    have hD2 : Uᴴ * (P * P) * U =
        Matrix.diagonal (RCLike.ofReal ∘ ev) * Matrix.diagonal (RCLike.ofReal ∘ ev) := by
      calc Uᴴ * (P * P) * U = (Uᴴ * P * U) * (Uᴴ * P * U) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U Uᴴ, hUU', Matrix.one_mul]
        _ = _ := by rw [hD]
    rw [hD2, hD, Matrix.diagonal_mul_diagonal] at hsq
    have hk := congrFun (congrFun hsq k) k
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal] at hk
    have hre := congrArg Complex.re hk
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    have hfac : ev k * (ev k - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · left; exact h0
    · right; linarith
  have hsum : ∑ k : ι, ev k = 1 := by
    have h1 : P.trace = ∑ k : ι, (ev k : ℂ) := by
      conv_lhs => rw [hspec]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal]
      rfl
    rw [hTr] at h1
    have hre := congrArg Complex.re h1
    rw [Complex.one_re, Complex.re_sum] at hre
    simpa [Complex.ofReal_re] using hre.symm
  -- Find the unique k₀ with ev k₀ = 1
  have hex : ∃ k₀ : ι, ev k₀ = 1 := by
    by_contra hall
    push Not at hall
    have h0 : ∀ k : ι, ev k = 0 := fun k => (hev_01 k).resolve_right (hall k)
    simp [h0] at hsum
  obtain ⟨k₀, hk₀⟩ := hex
  have huniq : ∀ k : ι, k ≠ k₀ → ev k = 0 := by
    intro k hne
    rcases hev_01 k with h0 | h1
    · exact h0
    · exfalso
      have hge : 2 ≤ ∑ j : ι, ev j := by
        have hnonneg : ∀ j : ι, 0 ≤ ev j := fun j => by
          rcases hev_01 j with h | h <;> linarith
        have hsub : ({k₀, k} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hnonneg j
        rw [Finset.sum_pair hne.symm, hk₀, h1] at hle
        linarith
      linarith
  let Φ₀ : ι → ℂ := U *ᵥ Pi.single k₀ 1
  have hnorm : vecNorm Φ₀ = 1 := by
    have hsq : vecNorm Φ₀ ^ 2 = 1 := by
      rw [vecNorm_sq, ← re_star_dotProduct_self]
      have hd : star Φ₀ ⬝ᵥ Φ₀ = 1 := by
        simp only [Φ₀]
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
          Matrix.vecMul_one, dotProduct]
        simp [Pi.single_apply]
      rw [hd]; simp
    nlinarith [vecNorm_nonneg Φ₀]
  refine ⟨Φ₀, hnorm, ?_⟩
  rw [hspec]
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    ketBra, Φ₀, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal, RCLike.star_def]
  rw [Finset.sum_eq_single k₀]
  · simp [hk₀]
  · intro l _ hl
    simp [huniq l hl]
  · intro h; exact absurd (Finset.mem_univ k₀) h

lemma ketBra_mulVec {ι : Type*} [Fintype ι] (u v w : ι → ℂ) :
    ketBra u v *ᵥ w = (star v ⬝ᵥ w) • u := by
  ext i
  simp only [ketBra, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
    Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  ring

lemma mat_mul_ketBra_mul_conj {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u v : ι → ℂ) :
    A * ketBra u v * Aᴴ = ketBra (A *ᵥ u) (A *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ketBra, Matrix.mulVec, dotProduct,
    star_sum, star_mul', RCLike.star_def, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

lemma trace_ketBra {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    (ketBra u v).trace = star v ⬝ᵥ u := by
  simp only [Matrix.trace, Matrix.diag, ketBra, dotProduct, Pi.star_apply, RCLike.star_def]
  apply Finset.sum_congr rfl; intro i _; ring

/-- Extract unit vector `Φ₀` with `wordInitPureState word = ketBra Φ₀ Φ₀` and
`wordResourceProj word i *ᵥ Φ₀ = 0` for all `i`. -/
lemma wordInitPureState_eq_ketBra {Λ : Finset Site} {k₀ : ℕ}
    (word : RetainedPercolationWord Λ k₀) :
    ∃ Φ₀ : FockBasis Λ k₀ → ℂ,
      vecNorm Φ₀ = 1 ∧
      wordInitPureState word = ketBra Φ₀ Φ₀ ∧
      (∀ i : Fin word.numResources, wordResourceProj word i *ᵥ Φ₀ = 0) := by
  obtain ⟨_, hHerm, hIdem, hTr, hAbs⟩ := wordInitPureState_props word
  obtain ⟨Φ₀, hnorm, hket⟩ := exists_unitVec_ketBra_of_rank1 hHerm hIdem hTr
  have hdot1 : star Φ₀ ⬝ᵥ Φ₀ = 1 := by
    have hre : (star Φ₀ ⬝ᵥ Φ₀).re = 1 := by
      rw [re_star_dotProduct_self, ← vecNorm_sq, hnorm]; norm_num
    have him : (star Φ₀ ⬝ᵥ Φ₀).im = 0 := by
      have h : star Φ₀ ⬝ᵥ Φ₀ = ∑ i, ((‖Φ₀ i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def]
        apply Finset.sum_congr rfl; intro i _
        rw [Complex.conj_mul']; push_cast; rfl
      rw [h, Complex.im_sum]; exact Finset.sum_eq_zero fun i _ => Complex.ofReal_im _
    exact Complex.ext hre him
  refine ⟨Φ₀, hnorm, hket, fun i => ?_⟩
  have hres : word.resProj i *ᵥ Φ₀ = Φ₀ := by
    have h1 := congrArg (fun M => M *ᵥ Φ₀) (hAbs i)
    simp only [hket, ← Matrix.mulVec_mulVec, ketBra_mulVec, hdot1, one_smul] at h1
    exact h1
  simp only [wordResourceProj, Matrix.sub_mulVec, Matrix.one_mulVec, hres, sub_self]

/-- Ground-state uniqueness for `parentPathHam word (wordResourceProj word) s` at any `s` where
`parentPathSim word s` is invertible. -/
lemma parentPathHam_ground_unique {Λ : Finset Site} {k₀ : ℕ}
    (word : RetainedPercolationWord Λ k₀) {Φ₀ : FockBasis Λ k₀ → ℂ}
    (hket : wordInitPureState word = ketBra Φ₀ Φ₀)
    (hQ0 : ∀ i : Fin word.numResources, wordResourceProj word i *ᵥ Φ₀ = 0)
    {s : ℝ} (hUnit : IsUnit (parentPathSim word s).det) :
    let S := parentPathSim word s
    let H := parentPathHam word (wordResourceProj word) s
    H *ᵥ (S *ᵥ Φ₀) = 0 ∧
    (∀ w : FockBasis Λ k₀ → ℂ, H *ᵥ w = 0 → ∃ c : ℂ, w = c • (S *ᵥ Φ₀)) := by
  intro S H
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hUnit
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hUnit
  constructor
  · simp only [H, parentPathHam, Matrix.sum_mulVec]
    apply Finset.sum_eq_zero; intro i _
    calc ((S * wordResourceProj word i * S⁻¹)ᴴ * (S * wordResourceProj word i * S⁻¹)) *ᵥ (S *ᵥ Φ₀)
        = (S * wordResourceProj word i * S⁻¹)ᴴ *ᵥ
            (S *ᵥ (wordResourceProj word i *ᵥ ((S⁻¹ * S) *ᵥ Φ₀))) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [hSinvS, Matrix.one_mulVec, hQ0 i, Matrix.mulVec_zero, Matrix.mulVec_zero]
  · intro w hw
    have hsum0 : ∑ i : Fin word.numResources,
        vecNorm ((S * wordResourceProj word i * S⁻¹) *ᵥ w) ^ 2 = 0 := by
      have hdot : (star w ⬝ᵥ (H *ᵥ w)).re = 0 := by rw [hw, dotProduct_zero, Complex.zero_re]
      rw [← hdot]
      simp only [H, parentPathHam, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [vecNorm_sq, ← re_star_dotProduct_self]
      congr 1
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec]
    have hDi0 : ∀ i : Fin word.numResources, (S * wordResourceProj word i * S⁻¹) *ᵥ w = 0 := by
      intro i
      have hle : vecNorm ((S * wordResourceProj word i * S⁻¹) *ᵥ w) ^ 2 ≤ 0 := by
        rw [← hsum0]
        exact Finset.single_le_sum (f := fun j => vecNorm ((S * wordResourceProj word j * S⁻¹) *ᵥ w) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have hsq0 : ∑ σ : FockBasis Λ k₀, ‖((S * wordResourceProj word i * S⁻¹) *ᵥ w) σ‖ ^ 2 = 0 := by
        rw [← vecNorm_sq]; exact le_antisymm hle (sq_nonneg _)
      ext σ
      have hleσ : ‖((S * wordResourceProj word i * S⁻¹) *ᵥ w) σ‖ ^ 2 ≤ 0 := by
        rw [← hsq0]
        exact Finset.single_le_sum (f := fun τ => ‖((S * wordResourceProj word i * S⁻¹) *ᵥ w) τ‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ σ)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hleσ (sq_nonneg _)))
    let u := S⁻¹ *ᵥ w
    have hres_u : ∀ i : Fin word.numResources, word.resProj i *ᵥ u = u := by
      intro i
      have h1 : S *ᵥ (wordResourceProj word i *ᵥ u) = 0 := by
        simpa [u, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hDi0 i
      have h2 : wordResourceProj word i *ᵥ u = 0 := by
        have := congrArg (S⁻¹ *ᵥ ·) h1
        rw [Matrix.mulVec_mulVec, hSinvS, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      simp only [wordResourceProj, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h2
      exact h2.symm
    have hfold_u : ∀ l : List (Fin word.numResources),
        l.foldr (fun i acc => word.resProj i * acc) 1 *ᵥ u = u := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.foldr_cons, ← Matrix.mulVec_mulVec, ih, hres_u a]
    have hPu : wordInitPureState word *ᵥ u = u := hfold_u _
    rw [hket, ketBra_mulVec] at hPu
    refine ⟨star Φ₀ ⬝ᵥ u, ?_⟩
    calc w = (S * S⁻¹) *ᵥ w := by rw [hSSinv, Matrix.one_mulVec]
      _ = S *ᵥ u := by rw [← Matrix.mulVec_mulVec]
      _ = S *ᵥ ((star Φ₀ ⬝ᵥ u) • Φ₀) := by conv_lhs => rw [← hPu]
      _ = (star Φ₀ ⬝ᵥ u) • (S *ᵥ Φ₀) := Matrix.mulVec_smul _ _ _

/-! ## 3. Local decomposition, derivatives, and bounds for `parentPathHam` -/

/-- If `word.resRegion i = ∅`, then `wordResourceProj word i = 0`. -/
lemma wordResourceProj_eq_zero_of_empty {Λ : Finset Site} {k₀ : ℕ}
    (word : RetainedPercolationWord Λ k₀) {i : Fin word.numResources}
    (hemp : word.resRegion i = ∅) :
    wordResourceProj word i = 0 := by
  let Q := wordResourceProj word i
  have hQ_herm : Q.IsHermitian := by
    simp only [Q, wordResourceProj, Matrix.IsHermitian, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, (word.hResHerm i).eq]
  have hQ_idem : Q * Q = Q := by
    simp only [Q, wordResourceProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, word.hResIdem i]; abel
  have hQ_psd : Q.PosSemidef := by
    have : Q = Qᴴ * Q := by rw [hQ_herm.eq, hQ_idem]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self Q
  have hQ_tr : Q.trace = 0 := by
    have h1 : (1 : ClOp Λ k₀).trace = (2 : ℂ) ^ (k₀ * Λ.card) := by
      simp only [Matrix.trace_one, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
        Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      rw [mul_comm Λ.card k₀]; push_cast; rfl
    have h2 : (word.resProj i).trace = (2 : ℂ) ^ (k₀ * Λ.card) := by
      rw [word.hResRankOne i, hemp, Finset.sdiff_empty]
    simp only [Q, wordResourceProj, Matrix.trace_sub, h1, h2, sub_self]
  -- PSD with trace 0 implies Q = 0 (since Q = Qᴴ * Q and Tr(Qᴴ Q) = ∑ |Q_{ab}|² = 0)
  have hsum0 : ∑ σ : FockBasis Λ k₀, ∑ τ : FockBasis Λ k₀, ‖Q σ τ‖ ^ 2 = 0 := by
    have htr : (Qᴴ * Q).trace.re = 0 := by rw [hQ_herm.eq, hQ_idem, hQ_tr, Complex.zero_re]
    rw [← htr]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro σ _
    apply Finset.sum_congr rfl; intro τ _
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  ext σ τ
  have hle : ‖Q σ τ‖ ^ 2 ≤ 0 := by
    rw [← hsum0]
    have h1 : ‖Q σ τ‖ ^ 2 ≤ ∑ τ' : FockBasis Λ k₀, ‖Q σ τ'‖ ^ 2 :=
      Finset.single_le_sum (f := fun τ' => ‖Q σ τ'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ τ)
    have h2 : (∑ τ' : FockBasis Λ k₀, ‖Q σ τ'‖ ^ 2) ≤
        ∑ σ' : FockBasis Λ k₀, ∑ τ' : FockBasis Λ k₀, ‖Q σ' τ'‖ ^ 2 :=
      Finset.single_le_sum (f := fun σ' => ∑ τ' : FockBasis Λ k₀, ‖Q σ' τ'‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ σ)
    exact le_trans h1 h2
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

/-- Support `resRegion i ∪ ⋃_{v touching resRegion i} tileRegion v` of the `i`-th parent term. -/
def wordSuppD {Λ : Finset Site} {k₀ : ℕ} (word : RetainedPercolationWord Λ k₀)
    (i : Fin word.numResources) : Finset Site :=
  word.resRegion i ∪ (Finset.univ.filter fun v : Fin word.numTiles =>
    ¬ Disjoint (word.resRegion i) (word.tileRegion v)).biUnion word.tileRegion

/-- Tiles touching `resRegion i`. -/
def wordNbrTiles {Λ : Finset Site} {k₀ : ℕ} (word : RetainedPercolationWord Λ k₀)
    (i : Fin word.numResources) : List (Fin word.numTiles) :=
  (List.finRange word.numTiles).filter fun v =>
    decide (¬ Disjoint (word.resRegion i) (word.tileRegion v))

/-- Local similarity factor `S_i(s) = ∏_{v ∈ nbrTiles i} (1 + s (T_v - 1))`. -/
def wordSi {Λ : Finset Site} {k₀ : ℕ} (word : RetainedPercolationWord Λ k₀)
    (i : Fin word.numResources) (s : ℝ) : ClOp Λ k₀ :=
  (wordNbrTiles word i).foldr (fun v acc => (1 + (s : ℂ) • (word.tileFilter v - 1)) * acc) 1

/-- Local commuting idempotent `D_i(s) = S_i(s) Q_i S_i(s)⁻¹`. -/
noncomputable def wordD {Λ : Finset Site} {k₀ : ℕ} (word : RetainedPercolationWord Λ k₀)
    (i : Fin word.numResources) (s : ℝ) : ClOp Λ k₀ :=
  wordSi word i s * wordResourceProj word i * (wordSi word i s)⁻¹

/-- Logarithmic derivative `A_i(s) = ∑_{v ∈ nbrTiles i} (T_v - 1) (1 + s (T_v - 1))⁻¹`. -/
noncomputable def wordA {Λ : Finset Site} {k₀ : ℕ} (word : RetainedPercolationWord Λ k₀)
    (i : Fin word.numResources) (s : ℝ) : ClOp Λ k₀ :=
  (wordNbrTiles word i).foldr
    (fun v acc => (word.tileFilter v - 1) * (1 + (s : ℂ) • (word.tileFilter v - 1))⁻¹ + acc) 0

/-- Derivative `D_i'(s) = [A_i(s), D_i(s)]`. -/
noncomputable def wordD' {Λ : Finset Site} {k₀ : ℕ} (word : RetainedPercolationWord Λ k₀)
    (i : Fin word.numResources) (s : ℝ) : ClOp Λ k₀ :=
  wordA word i s * wordD word i s - wordD word i s * wordA word i s

/-- `i`-th term `H_i(s) = D_i(s)ᴴ D_i(s)` of `parentPathHam`. -/
noncomputable def wordTermH {Λ : Finset Site} {k₀ : ℕ} (word : RetainedPercolationWord Λ k₀)
    (i : Fin word.numResources) (s : ℝ) : ClOp Λ k₀ :=
  (wordD word i s)ᴴ * wordD word i s

/-- Derivative `H_i'(s) = D_i'(s)ᴴ D_i(s) + D_i(s)ᴴ D_i'(s)`. -/
noncomputable def wordTermH' {Λ : Finset Site} {k₀ : ℕ} (word : RetainedPercolationWord Λ k₀)
    (i : Fin word.numResources) (s : ℝ) : ClOp Λ k₀ :=
  (wordD' word i s)ᴴ * wordD word i s + (wordD word i s)ᴴ * wordD' word i s

/-- Total derivative `ℋ'(s) = ∑_i H_i'(s)` of `parentPathHam`. -/
noncomputable def parentPathHamDeriv {Λ : Finset Site} {k₀ : ℕ}
    (word : RetainedPercolationWord Λ k₀) (s : ℝ) : ClOp Λ k₀ :=
  ∑ i : Fin word.numResources, wordTermH' word i s

/-- Support `wordSuppD word i` lies in `Λ` and has `l1Diam ≤ 3 * word.diamBound`. -/
lemma wordSuppD_sub_and_diam {Λ : Finset Site} {k₀ : ℕ} (word : RetainedPercolationWord Λ k₀)
    (i : Fin word.numResources) :
    wordSuppD word i ⊆ Λ ∧ l1Diam (wordSuppD word i) ≤ 3 * word.diamBound := by
  constructor
  · exact Finset.union_subset (word.hResSub i)
      (Finset.biUnion_subset.mpr fun v _ => word.hTileSub v)
  · rw [l1Diam_le_iff]
    intro x hx y hy
    have hnear : ∀ z ∈ wordSuppD word i, ∃ a ∈ word.resRegion i, l1Dist z a ≤ word.diamBound := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzr | hzt
      · exact ⟨z, hzr, by rw [l1Dist_self]; exact Nat.zero_le _⟩
      · obtain ⟨v, hv, hzv⟩ := Finset.mem_biUnion.mp hzt
        have hnd := (Finset.mem_filter.mp hv).2
        obtain ⟨a, ha_r, ha_v⟩ := Finset.not_disjoint_iff.mp hnd
        exact ⟨a, ha_r, le_trans (l1Dist_le_l1Diam hzv ha_v) (word.hTileDiam v)⟩
    obtain ⟨a, ha, hxa⟩ := hnear x hx
    obtain ⟨b, hb, hyb⟩ := hnear y hy
    have hab : l1Dist a b ≤ word.diamBound := le_trans (l1Dist_le_l1Diam ha hb) (word.hResDiam i)
    have hby : l1Dist b y ≤ word.diamBound := by rwa [l1Dist_symm]
    calc l1Dist x y ≤ l1Dist x a + l1Dist a y := l1Dist_triangle x a y
      _ ≤ l1Dist x a + (l1Dist a b + l1Dist b y) := Nat.add_le_add_left (l1Dist_triangle a b y) _
      _ ≤ word.diamBound + (word.diamBound + word.diamBound) := by omega
      _ = 3 * word.diamBound := by omega

/-- At most `Λ.card` resources have nonempty `resRegion i`. -/
lemma card_active_resources_le {Λ : Finset Site} {k₀ : ℕ} (word : RetainedPercolationWord Λ k₀) :
    (Finset.univ.filter fun i : Fin word.numResources => (word.resRegion i).Nonempty).card ≤ Λ.card := by
  let S := Finset.univ.filter fun i : Fin word.numResources => (word.resRegion i).Nonempty
  choose f hf using fun i : {i : Fin word.numResources // i ∈ S} => (Finset.mem_filter.mp i.2).2
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    exact Finset.disjoint_left.mp (word.hResDisj a.1 b.1 hne') (hf a) (hab ▸ hf b)
  have hmap : S.card = (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  rw [hmap]
  exact Finset.card_le_card fun x hx => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact word.hResSub a.1 (hf a)

/-- For every site `x ∈ Λ`, at most `1 + (2 * diamBound + 1)^2` resources have `x ∈ wordSuppD word i`. -/
lemma card_wordSuppD_contains_le {Λ : Finset Site} {k₀ : ℕ} (word : RetainedPercolationWord Λ k₀)
    (x : Site) :
    (Finset.univ.filter fun i : Fin word.numResources => x ∈ wordSuppD word i).card ≤
      1 + (2 * word.diamBound + 1) ^ 2 := by
  let A := Finset.univ.filter fun i : Fin word.numResources => x ∈ word.resRegion i
  let B := Finset.univ.filter fun i : Fin word.numResources =>
    ∃ v : Fin word.numTiles, ¬ Disjoint (word.resRegion i) (word.tileRegion v) ∧ x ∈ word.tileRegion v
  have hsub : (Finset.univ.filter fun i : Fin word.numResources => x ∈ wordSuppD word i) ⊆ A ∪ B := by
    intro i hi
    have hx := (Finset.mem_filter.mp hi).2
    rcases Finset.mem_union.mp hx with hr | ht
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
    · obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp ht
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, (Finset.mem_filter.mp hv).2, hxv⟩)
  have hA : A.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    by_contra hne
    exact Finset.disjoint_left.mp (word.hResDisj i j hne)
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hB : B.card ≤ (2 * word.diamBound + 1) ^ 2 := by
    by_cases hne : B.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      obtain ⟨v₀, _, hxv₀⟩ := (Finset.mem_filter.mp hi₀).2
      -- Every i ∈ B must touch this unique tile v₀!
      have huniq_v : ∀ i ∈ B, ¬ Disjoint (word.resRegion i) (word.tileRegion v₀) := by
        intro i hi
        obtain ⟨v, hnd, hxv⟩ := (Finset.mem_filter.mp hi).2
        have hv : v = v₀ := by
          by_contra hvne
          exact Finset.disjoint_left.mp (word.hTileDisj v v₀ hvne) hxv hxv₀
        rwa [← hv]
      choose g hg using fun i : {i : Fin word.numResources // i ∈ B} =>
        Finset.not_disjoint_iff.mp (huniq_v i.1 i.2)
      have hinj : Function.Injective g := by
        intro a b hab
        by_contra hne_ab
        have hne' : a.1 ≠ b.1 := fun h => hne_ab (Subtype.ext h)
        exact Finset.disjoint_left.mp (word.hResDisj a.1 b.1 hne') (hg a).1 (hab ▸ (hg b).1)
      have hcardB : B.card = (Finset.univ.image g).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
      rw [hcardB]
      have hsub_v : Finset.univ.image g ⊆ word.tileRegion v₀ := by
        intro z hz
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
        exact (hg a).2
      exact le_trans (Finset.card_le_card hsub_v) (card_le_of_l1Diam (word.hTileDiam v₀))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le A B) (Nat.add_le_add hA hB))

/-- Invertibility and inverse Lipschitz bound in a neighborhood of an invertible point. -/
lemma mat_inv_eventually_of_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} {l : Filter α} {f : α → Matrix ι ι ℂ} {A : Matrix ι ι ℂ}
    (hf : Filter.Tendsto f l (nhds A)) (hUnit : IsUnit A.det) :
    ∀ᶠ r in l, IsUnit (f r).det ∧
      ‖(f r)⁻¹ - A⁻¹‖ ≤ 2 * opNorm A⁻¹ ^ 2 * ‖f r - A‖ := by
  let c : ℝ := opNorm A⁻¹ + 1
  have hc : 0 < c := by have := opNorm_nonneg A⁻¹; positivity
  have hnear : ∀ᶠ r in l, ‖f r - A‖ < (2 * c)⁻¹ := by
    filter_upwards [(Metric.tendsto_nhds.mp hf) ((2 * c)⁻¹) (by positivity)] with r hr
    rwa [dist_eq_norm] at hr
  filter_upwards [hnear] with r hr
  let E : Matrix ι ι ℂ := A⁻¹ * (f r - A)
  have hE_lt : opNorm E < 1 / 2 := by
    have h1 : opNorm E ≤ opNorm A⁻¹ * ‖f r - A‖ := opNorm_mul_le _ _
    have h2 : opNorm A⁻¹ * ‖f r - A‖ ≤ opNorm A⁻¹ * (2 * c)⁻¹ :=
      mul_le_mul_of_nonneg_left (le_of_lt hr) (opNorm_nonneg _)
    have h3 : opNorm A⁻¹ * (2 * c)⁻¹ < 1 / 2 := by
      rw [← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) zero_lt_two]
      simp only [c]; linarith [opNorm_nonneg A⁻¹]
    linarith
  have hE1 : opNorm E < 1 := by linarith
  obtain ⟨hEdet, hEinv⟩ := isUnit_and_inv_sub_one_le hE1
  have hfac : f r = A * (1 + E) := by
    simp only [E, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A hUnit, Matrix.one_mul]
    abel
  have hfr_unit : IsUnit (f r).det := by
    rw [hfac, Matrix.det_mul]; exact hUnit.mul hEdet
  have hfr_inv : (f r)⁻¹ = (1 + E)⁻¹ * A⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [hfac]
    calc (1 + E)⁻¹ * A⁻¹ * (A * (1 + E))
        = (1 + E)⁻¹ * (A⁻¹ * A) * (1 + E) := by simp only [Matrix.mul_assoc]
      _ = (1 + E)⁻¹ * (1 + E) := by rw [Matrix.nonsing_inv_mul A hUnit, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul (1 + E) hEdet
  refine ⟨hfr_unit, ?_⟩
  have hdiff : (f r)⁻¹ - A⁻¹ = ((1 + E)⁻¹ - 1) * A⁻¹ := by
    rw [hfr_inv, Matrix.sub_mul, Matrix.one_mul]
  rw [hdiff]
  have hden : 1 / 2 ≤ 1 - opNorm E := by linarith
  have hEinv' : opNorm ((1 + E)⁻¹ - 1) ≤ 2 * opNorm E := by
    refine le_trans hEinv ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [opNorm_nonneg E]
  calc ‖((1 + E)⁻¹ - 1) * A⁻¹‖ ≤ opNorm ((1 + E)⁻¹ - 1) * opNorm A⁻¹ := opNorm_mul_le _ _
    _ ≤ (2 * opNorm E) * opNorm A⁻¹ := mul_le_mul_of_nonneg_right hEinv' (opNorm_nonneg _)
    _ ≤ (2 * (opNorm A⁻¹ * opNorm (f r - A))) * opNorm A⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (opNorm_mul_le A⁻¹ (f r - A)) zero_le_two) (opNorm_nonneg _)
    _ = 2 * opNorm A⁻¹ ^ 2 * ‖f r - A‖ := by change _ = 2 * opNorm A⁻¹ ^ 2 * opNorm (f r - A); ring

lemma isUnit_eventually_of_continuousAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → Matrix ι ι ℂ} {s : ℝ}
    (hf : ContinuousAt f s) (hUnit : IsUnit (f s).det) :
    ∀ᶠ r in nhds s, IsUnit (f r).det :=
  (mat_inv_eventually_of_tendsto hf.tendsto hUnit).mono fun _ h => h.1

/-- Continuity of `r ↦ (f r)⁻¹` on a set where `f` is continuous and invertible. -/
lemma continuousOn_mat_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → Matrix ι ι ℂ} {S : Set ℝ}
    (hf : ContinuousOn f S) (hUnit : ∀ s ∈ S, IsUnit (f s).det) :
    ContinuousOn (fun r => (f r)⁻¹) S := by
  intro s hs
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Filter.Tendsto (fun r => 2 * opNorm (f s)⁻¹ ^ 2 * ‖f r - f s‖)
      (nhdsWithin s S) (nhds 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (hf s hs).tendsto
    simpa using h1.const_mul (2 * opNorm (f s)⁻¹ ^ 2)
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    ((mat_inv_eventually_of_tendsto (hf s hs).tendsto (hUnit s hs)).mono fun _ h => h.2) hzero

/-- Matrix inverse derivative: if `HasDerivAt f f' s` and `IsUnit (f s).det`, then
`HasDerivAt (fun r => (f r)⁻¹) (-(f s)⁻¹ * f' * (f s)⁻¹) s`. -/
lemma hasDerivAt_mat_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → Matrix ι ι ℂ} {f' : Matrix ι ι ℂ} {s : ℝ}
    (hf : HasDerivAt f f' s) (hUnit : IsUnit (f s).det) :
    HasDerivAt (fun r => (f r)⁻¹) (-((f s)⁻¹ * f' * (f s)⁻¹)) s := by
  have hcont_f : ContinuousAt f s := hf.continuousAt
  have hcont_inv : ContinuousAt (fun r => (f r)⁻¹) s := by
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Filter.Tendsto (fun r => 2 * opNorm (f s)⁻¹ ^ 2 * ‖f r - f s‖)
        (nhds s) (nhds 0) := by
      have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hcont_f.tendsto
      simpa using h1.const_mul (2 * opNorm (f s)⁻¹ ^ 2)
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      ((mat_inv_eventually_of_tendsto hcont_f.tendsto hUnit).mono fun _ h => h.2) hzero
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hshift : Filter.Tendsto (fun t : ℝ => s + t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds s) := by
    have h0 : Filter.Tendsto (fun t : ℝ => s + t) (nhds 0) (nhds (s + 0)) :=
      (continuous_const.add continuous_id).continuousAt
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hinv_t : Filter.Tendsto (fun t : ℝ => (f (s + t))⁻¹) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (f s)⁻¹) :=
    hcont_inv.tendsto.comp hshift
  have hlim := ((tendsto_const_nhds (x := -(f s)⁻¹)).mul hf).mul hinv_t
  have hev_unit : ∀ᶠ t : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ, IsUnit (f (s + t)).det :=
    hshift.eventually (isUnit_eventually_of_continuousAt hcont_f hUnit)
  have hlim' : Filter.Tendsto (fun t : ℝ => t⁻¹ • ((f (s + t))⁻¹ - (f s)⁻¹))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-(f s)⁻¹ * f' * (f s)⁻¹)) := by
    refine hlim.congr' ?_
    filter_upwards [hev_unit] with t ht
    have hid : (f (s + t))⁻¹ - (f s)⁻¹ = -(f s)⁻¹ * (f (s + t) - f s) * (f (s + t))⁻¹ := by
      simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hUnit, Matrix.one_mul, Matrix.mul_nonsing_inv _ ht, Matrix.mul_one]
      abel
    rw [hid]
    simp only [mul_smul_comm, smul_mul_assoc]
  simpa [Matrix.neg_mul] using hlim'

/-- Conjugate-transpose preserves `HasDerivAt`. -/
lemma hasDerivAt_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → Matrix ι ι ℂ} {f' : Matrix ι ι ℂ} {s : ℝ}
    (hf : HasDerivAt f f' s) :
    HasDerivAt (fun r => (f r)ᴴ) f'ᴴ s := by
  let hstar : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := fun A B => Matrix.conjTranspose_add A B
      map_smul' := fun r A => by
        simp only [RingHom.id_apply, ← Complex.coe_smul, Matrix.conjTranspose_smul,
          Complex.star_def, Complex.conj_ofReal]
      cont := continuous_star }
  exact hstar.hasFDerivAt.comp_hasDerivAt s hf

/-- Clean local-term properties, derivatives, and uniform bounds for `parentPathHam` on `[0, 1]`. -/
lemma wordTermH_and_deriv_props {Λ : Finset Site} {k₀ : ℕ}
    (word : RetainedPercolationWord Λ k₀)
    (hSmall : (word.maxDeg : ℝ) ^ 3 * word.epsLoc ≤ (1 : ℝ) / 100) :
    (∀ s ∈ Set.uIcc (0 : ℝ) 1,
      parentPathHam word (wordResourceProj word) s = ∑ i : Fin word.numResources, wordTermH word i s) ∧
    (∀ i : Fin word.numResources, ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (wordTermH word i) (wordTermH' word i s) s) ∧
    (∀ i : Fin word.numResources, ContinuousOn (wordTermH word i) (Set.uIcc 0 1)) ∧
    (∀ i : Fin word.numResources, ContinuousOn (wordTermH' word i) (Set.uIcc 0 1)) ∧
    (∀ i : Fin word.numResources, ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      (wordTermH word i s).IsHermitian ∧ IsParityEven (wordTermH word i s) ∧
      IsFermSupportedOn (wordSuppD word i) (wordTermH word i s) ∧
      opNorm (wordTermH word i s) ≤ 4) ∧
    (∀ i : Fin word.numResources, ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      (wordTermH' word i s).IsHermitian ∧ IsParityEven (wordTermH' word i s) ∧
      IsFermSupportedOn (wordSuppD word i) (wordTermH' word i s) ∧
      opNorm (wordTermH' word i s) ≤ 16) ∧
    (∀ i : Fin word.numResources, word.resRegion i = ∅ →
      ∀ s : ℝ, wordTermH word i s = 0 ∧ wordTermH' word i s = 0) := by
  let Sv : Fin word.numTiles → ℝ → ClOp Λ k₀ :=
    fun v s => 1 + (s : ℂ) • (word.tileFilter v - 1)
  have hQ_props : ∀ i : Fin word.numResources,
      IsParityEven (wordResourceProj word i) ∧
      IsFermSupportedOn (word.resRegion i) (wordResourceProj word i) ∧
      (wordResourceProj word i).IsHermitian ∧
      wordResourceProj word i * wordResourceProj word i = wordResourceProj word i := by
    intro i
    refine ⟨isParityEven_sub isParityEven_one (word.hResEven i),
      isFermSupportedOn_sub (isFermSupportedOn_one _) (word.hResSupp i), ?_, ?_⟩
    · simp only [wordResourceProj, Matrix.IsHermitian, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, (word.hResHerm i).eq]
    · simp only [wordResourceProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, word.hResIdem i]; abel
  have hSv_even : ∀ v s, IsParityEven (Sv v s) := fun v s =>
    isParityEven_add isParityEven_one
      (isParityEven_smul _ (isParityEven_sub (word.hTileEven v) isParityEven_one))
  have hSv_supp : ∀ v s, IsFermSupportedOn (word.tileRegion v) (Sv v s) := fun v s =>
    isFermSupportedOn_add (isFermSupportedOn_one _)
      (isFermSupportedOn_smul _ (isFermSupportedOn_sub (word.hTileSupp v) (isFermSupportedOn_one _)))
  have hSv_comm : ∀ v₁ v₂ s₁ s₂, Sv v₁ s₁ * Sv v₂ s₂ = Sv v₂ s₂ * Sv v₁ s₁ := by
    intro v₁ v₂ s₁ s₂
    by_cases h : v₁ = v₂
    · subst h
      let Δ : ClOp Λ k₀ := word.tileFilter v₁ - 1
      change (1 + (s₁ : ℂ) • Δ) * (1 + (s₂ : ℂ) • Δ) = (1 + (s₂ : ℂ) • Δ) * (1 + (s₁ : ℂ) • Δ)
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
      rw [mul_comm (s₁ : ℂ) (s₂ : ℂ)]
      abel
    · exact lemma_C_2_part1_disjoint_even_comm _ _ _ _
        (word.hTileDisj v₁ v₂ h) (hSv_supp v₁ s₁) (hSv_even v₁ s₁)
        (hSv_supp v₂ s₂) (hSv_even v₂ s₂)
  have hEv_norm : ∀ v, ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      opNorm ((s : ℂ) • (word.tileFilter v - 1)) ≤ word.epsLoc := by
    intro v s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    change ‖(s : ℂ) • (word.tileFilter v - 1)‖ ≤ word.epsLoc
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc s * opNorm (word.tileFilter v - 1)
        ≤ 1 * word.epsLoc := mul_le_mul hs.2 (word.hTileClose v) (opNorm_nonneg _) zero_le_one
      _ = word.epsLoc := one_mul _
  have hSv_unit : ∀ v, ∀ s ∈ Set.uIcc (0 : ℝ) 1, IsUnit (Sv v s).det := fun v s hs =>
    (isUnit_and_inv_sub_one_le (lt_of_le_of_lt (hEv_norm v s hs) word.hEpsLoc_lt_one)).1
  have hfold_unit : ∀ (l : List (Fin word.numTiles)) (s : ℝ), s ∈ Set.uIcc (0 : ℝ) 1 →
      IsUnit (l.foldr (fun v acc => Sv v s * acc) 1).det := by
    intro l s hs
    induction l with
    | nil => simp
    | cons v tl ih => simp only [List.foldr_cons, Matrix.det_mul]; exact (hSv_unit v s hs).mul ih
  have hSv_deriv : ∀ v s, HasDerivAt (Sv v) (word.tileFilter v - 1) s := by
    intro v s
    let hlin : ClOp Λ k₀ := word.tileFilter v - 1
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) • hlin) hlin s := by
      have h := (hasDerivAt_id s).smul_const hlin
      simpa [Complex.real_smul] using h
    have h2 : HasDerivAt (fun r : ℝ => (1 : ClOp Λ k₀) + (r : ℂ) • hlin) (0 + hlin) s :=
      (hasDerivAt_const s (1 : ClOp Λ k₀)).add h1
    simpa [Sv, hlin] using h2
  -- Derivative of wordSi word i: HasDerivAt (wordSi word i) (wordA word i s * wordSi word i s) s
  have hSi_deriv : ∀ i : Fin word.numResources, ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (wordSi word i) (wordA word i s * wordSi word i s) s := by
    intro i s hs
    have hfold_d : ∀ l : List (Fin word.numTiles),
        HasDerivAt (fun r => l.foldr (fun v acc => Sv v r * acc) 1)
          ((l.foldr (fun v acc => (word.tileFilter v - 1) * (Sv v s)⁻¹ + acc) 0) *
            l.foldr (fun v acc => Sv v s * acc) 1) s := by
      intro l
      induction l with
      | nil => simpa using hasDerivAt_const s (1 : ClOp Λ k₀)
      | cons v tl ih =>
        simp only [List.foldr_cons]
        have hmul := hasDerivAt_mul_mat (hSv_deriv v s) ih
        convert hmul using 1
        let At := tl.foldr (fun w acc => (word.tileFilter w - 1) * (Sv w s)⁻¹ + acc) 0
        let Pt := tl.foldr (fun w acc => Sv w s * acc) 1
        have hSv_comm_At : Sv v s * At = At * Sv v s := by
          have hgen : ∀ m : List (Fin word.numTiles),
              Sv v s * m.foldr (fun w acc => (word.tileFilter w - 1) * (Sv w s)⁻¹ + acc) 0 =
              m.foldr (fun w acc => (word.tileFilter w - 1) * (Sv w s)⁻¹ + acc) 0 * Sv v s := by
            intro m
            induction m with
            | nil => simp
            | cons w ms ihm =>
              simp only [List.foldr_cons, Matrix.mul_add, Matrix.add_mul, ihm]
              congr 1
              have hcomm_d : Sv v s * (word.tileFilter w - 1) = (word.tileFilter w - 1) * Sv v s := by
                by_cases hvw : v = w
                · subst hvw
                  simp only [Sv, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
                    Matrix.smul_mul, Matrix.mul_smul]
                · exact lemma_C_2_part1_disjoint_even_comm _ _ _ _
                    (word.hTileDisj v w hvw) (hSv_supp v s) (hSv_even v s)
                    (isFermSupportedOn_sub (word.hTileSupp w) (isFermSupportedOn_one _))
                    (isParityEven_sub (word.hTileEven w) isParityEven_one)
              have hcomm_inv : Sv v s * (Sv w s)⁻¹ = (Sv w s)⁻¹ * Sv v s := by
                have hu := hSv_unit w s hs
                calc Sv v s * (Sv w s)⁻¹
                    = (Sv w s)⁻¹ * Sv w s * Sv v s * (Sv w s)⁻¹ := by
                        rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
                  _ = (Sv w s)⁻¹ * (Sv w s * Sv v s) * (Sv w s)⁻¹ := by simp only [Matrix.mul_assoc]
                  _ = (Sv w s)⁻¹ * (Sv v s * Sv w s) * (Sv w s)⁻¹ := by rw [hSv_comm w v s s]
                  _ = (Sv w s)⁻¹ * Sv v s * (Sv w s * (Sv w s)⁻¹) := by simp only [Matrix.mul_assoc]
                  _ = (Sv w s)⁻¹ * Sv v s := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
              calc Sv v s * ((word.tileFilter w - 1) * (Sv w s)⁻¹)
                  = (Sv v s * (word.tileFilter w - 1)) * (Sv w s)⁻¹ := (Matrix.mul_assoc _ _ _).symm
                _ = ((word.tileFilter w - 1) * Sv v s) * (Sv w s)⁻¹ := by rw [hcomm_d]
                _ = (word.tileFilter w - 1) * (Sv v s * (Sv w s)⁻¹) := Matrix.mul_assoc _ _ _
                _ = (word.tileFilter w - 1) * ((Sv w s)⁻¹ * Sv v s) := by rw [hcomm_inv]
                _ = ((word.tileFilter w - 1) * (Sv w s)⁻¹) * Sv v s := (Matrix.mul_assoc _ _ _).symm
          exact hgen tl
        have hv_inv : (Sv v s)⁻¹ * Sv v s = 1 := Matrix.nonsing_inv_mul _ (hSv_unit v s hs)
        calc ((word.tileFilter v - 1) * (Sv v s)⁻¹ + At) * (Sv v s * Pt)
            = (word.tileFilter v - 1) * ((Sv v s)⁻¹ * Sv v s) * Pt + (At * Sv v s) * Pt := by
                simp only [Matrix.add_mul, Matrix.mul_assoc]
          _ = (word.tileFilter v - 1) * Pt + Sv v s * (At * Pt) := by
                rw [hv_inv, Matrix.mul_one, ← hSv_comm_At, Matrix.mul_assoc]
    exact hfold_d (wordNbrTiles word i)
  -- Derivative of wordD word i and wordTermH word i
  have hD_deriv : ∀ i : Fin word.numResources, ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (wordD word i) (wordD' word i s) s := by
    intro i s hs
    have h1 := hSi_deriv i s hs
    have hu : IsUnit (wordSi word i s).det := hfold_unit (wordNbrTiles word i) s hs
    have hinv := hasDerivAt_mat_inv h1 hu
    have hmul1 : HasDerivAt (fun r => wordSi word i r * wordResourceProj word i)
        ((wordA word i s * wordSi word i s) * wordResourceProj word i) s := by
      simpa [Matrix.mul_zero, add_zero] using
        hasDerivAt_mul_mat h1 (hasDerivAt_const s (wordResourceProj word i))
    have hmul2 := hasDerivAt_mul_mat hmul1 hinv
    have hD_fn : wordD word i = fun r => (wordSi word i r * wordResourceProj word i) * (wordSi word i r)⁻¹ := rfl
    rw [hD_fn]
    convert hmul2 using 1
    have hSi_inv : wordSi word i s * (wordSi word i s)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
    simp only [wordD', wordD, Matrix.mul_neg, Matrix.mul_assoc]
    rw [hSi_inv, Matrix.mul_one]
    abel
  have hH_deriv : ∀ i : Fin word.numResources, ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (wordTermH word i) (wordTermH' word i s) s := by
    intro i s hs
    exact hasDerivAt_mul_mat (hasDerivAt_conjTranspose (hD_deriv i s hs)) (hD_deriv i s hs)
  -- Check wordD i s = parentPathSim word s * Q i * (parentPathSim word s)⁻¹ on [0, 1]
  have hD_eq_full : ∀ i : Fin word.numResources, ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      wordD word i s = parentPathSim word s * wordResourceProj word i * (parentPathSim word s)⁻¹ := by
    intro i s hs
    let p : Fin word.numTiles → Bool :=
      fun v => decide (¬ Disjoint (word.resRegion i) (word.tileRegion v))
    have hfold_split : ∀ l : List (Fin word.numTiles),
        l.foldr (fun v acc => Sv v s * acc) 1 =
        (l.filter p).foldr (fun v acc => Sv v s * acc) 1 *
        (l.filter fun v => !p v).foldr (fun v acc => Sv v s * acc) 1 := by
      intro l
      induction l with
      | nil => simp
      | cons v tl ih =>
        simp only [List.foldr_cons, List.filter_cons]
        cases hp : p v
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.foldr_cons, ih]
          have hcomm_p : ∀ m : List (Fin word.numTiles),
              Sv v s * m.foldr (fun w acc => Sv w s * acc) 1 =
              m.foldr (fun w acc => Sv w s * acc) 1 * Sv v s := by
            intro m
            induction m with
            | nil => simp
            | cons w ms ihm =>
              simp only [List.foldr_cons, ← Matrix.mul_assoc, hSv_comm v w s s]
              rw [Matrix.mul_assoc, ihm, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc, hcomm_p, Matrix.mul_assoc]
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.foldr_cons, ih, Matrix.mul_assoc]
    have hsplit := hfold_split (List.finRange word.numTiles)
    let Sout := ((List.finRange word.numTiles).filter fun v => !p v).foldr (fun v acc => Sv v s * acc) 1
    have hSi_u : IsUnit (wordSi word i s).det := hfold_unit _ s hs
    have hSout_u : IsUnit Sout.det := hfold_unit _ s hs
    have hSout_comm : Sout * wordResourceProj word i = wordResourceProj word i * Sout := by
      have hcomm_l : ∀ l : List (Fin word.numTiles),
          (∀ v ∈ l, Disjoint (word.resRegion i) (word.tileRegion v)) →
          l.foldr (fun v acc => Sv v s * acc) 1 * wordResourceProj word i =
          wordResourceProj word i * l.foldr (fun v acc => Sv v s * acc) 1 := by
        intro l hl
        induction l with
        | nil => simp
        | cons v tl ih =>
          simp only [List.foldr_cons]
          have hv := hl v List.mem_cons_self
          have hvQ := lemma_C_2_part1_disjoint_even_comm _ _ _ _ hv.symm
            (hSv_supp v s) (hSv_even v s) (hQ_props i).2.1 (hQ_props i).1
          rw [Matrix.mul_assoc, ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)),
            ← Matrix.mul_assoc, hvQ, Matrix.mul_assoc]
      apply hcomm_l
      intro v hv
      have hnv := (List.mem_filter.mp hv).2
      simp only [p, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hnv
      exact hnv
    have hS_eq : parentPathSim word s = wordSi word i s * Sout := hsplit
    have hSinv_eq : (parentPathSim word s)⁻¹ = Sout⁻¹ * (wordSi word i s)⁻¹ := by
      rw [hS_eq]
      exact Matrix.inv_eq_left_inv (by
        calc Sout⁻¹ * (wordSi word i s)⁻¹ * (wordSi word i s * Sout)
            = Sout⁻¹ * ((wordSi word i s)⁻¹ * wordSi word i s) * Sout := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [Matrix.nonsing_inv_mul _ hSi_u, Matrix.mul_one, Matrix.nonsing_inv_mul _ hSout_u])
    rw [hSinv_eq, hS_eq]
    calc wordSi word i s * wordResourceProj word i * (wordSi word i s)⁻¹
        = wordSi word i s * wordResourceProj word i * (Sout * Sout⁻¹) * (wordSi word i s)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hSout_u, Matrix.mul_one]
      _ = wordSi word i s * (wordResourceProj word i * Sout) * Sout⁻¹ * (wordSi word i s)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = wordSi word i s * (Sout * wordResourceProj word i) * Sout⁻¹ * (wordSi word i s)⁻¹ := by
            rw [hSout_comm]
      _ = wordSi word i s * Sout * wordResourceProj word i * (Sout⁻¹ * (wordSi word i s)⁻¹) := by
            simp only [Matrix.mul_assoc]
  -- Continuity of wordSi, wordA, wordD, wordD', wordTermH, wordTermH' on Set.uIcc 0 1
  have hSv_cont : ∀ v, Continuous (Sv v) := fun v =>
    continuous_iff_continuousAt.mpr fun s => (hSv_deriv v s).continuousAt
  have hSv_inv_cont : ∀ v, ContinuousOn (fun r => (Sv v r)⁻¹) (Set.uIcc 0 1) := fun v =>
    continuousOn_mat_inv (hSv_cont v).continuousOn (hSv_unit v)
  have hSi_cont : ∀ i, Continuous (wordSi word i) := by
    intro i
    have hfold_c : ∀ l : List (Fin word.numTiles),
        Continuous (fun r => l.foldr (fun v acc => Sv v r * acc) 1) := by
      intro l; induction l with
      | nil => exact continuous_const
      | cons v tl ih => exact (hSv_cont v).mul ih
    exact hfold_c (wordNbrTiles word i)
  have hA_cont : ∀ i, ContinuousOn (wordA word i) (Set.uIcc 0 1) := by
    intro i
    have hfold_c : ∀ l : List (Fin word.numTiles),
        ContinuousOn (fun r => l.foldr (fun v acc => (word.tileFilter v - 1) * (Sv v r)⁻¹ + acc) 0)
          (Set.uIcc 0 1) := by
      intro l; induction l with
      | nil => exact continuousOn_const
      | cons v tl ih => exact (continuousOn_const.mul (hSv_inv_cont v)).add ih
    exact hfold_c (wordNbrTiles word i)
  have hD_cont : ∀ i, ContinuousOn (wordD word i) (Set.uIcc 0 1) := fun i =>
    ((hSi_cont i).continuousOn.mul continuousOn_const).mul
      (continuousOn_mat_inv (hSi_cont i).continuousOn (fun s hs => hfold_unit _ s hs))
  have hD'_cont : ∀ i, ContinuousOn (wordD' word i) (Set.uIcc 0 1) := fun i =>
    ((hA_cont i).mul (hD_cont i)).sub ((hD_cont i).mul (hA_cont i))
  have hH_cont : ∀ i, ContinuousOn (wordTermH word i) (Set.uIcc 0 1) := fun i =>
    (continuous_star.comp_continuousOn (hD_cont i)).mul (hD_cont i)
  have hH'_cont : ∀ i, ContinuousOn (wordTermH' word i) (Set.uIcc 0 1) := fun i =>
    ((continuous_star.comp_continuousOn (hD'_cont i)).mul (hD_cont i)).add
      ((continuous_star.comp_continuousOn (hD_cont i)).mul (hD'_cont i))
  -- Support, parity-evenness, and norm bounds for wordD, wordA, wordD', wordTermH, wordTermH'
  have hSi_even : ∀ i s, IsParityEven (wordSi word i s) := by
    intro i s
    have hfold_e : ∀ l : List (Fin word.numTiles),
        IsParityEven (l.foldr (fun v acc => Sv v s * acc) 1) := by
      intro l; induction l with
      | nil => exact isParityEven_one
      | cons v tl ih => exact isParityEven_mul (hSv_even v s) ih
    exact hfold_e _
  have hSi_supp : ∀ i s, IsFermSupportedOn (wordSuppD word i) (wordSi word i s) := by
    intro i s
    have hfold_s : ∀ l : List (Fin word.numTiles),
        (∀ v ∈ l, word.tileRegion v ⊆ wordSuppD word i) →
        IsFermSupportedOn (wordSuppD word i) (l.foldr (fun v acc => Sv v s * acc) 1) := by
      intro l hl; induction l with
      | nil => exact isFermSupportedOn_one _
      | cons v tl ih =>
        exact isFermSupportedOn_mul_cg
          (isFermSupportedOn_mono_cg (hl v List.mem_cons_self) (hSv_supp v s))
          (ih fun w hw => hl w (List.mem_cons_of_mem _ hw))
    apply hfold_s; intro v hv x hx
    have hnd := of_decide_eq_true (List.mem_filter.mp hv).2
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩, hx⟩)
  have hSi_inv_supp : ∀ i, ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      IsFermSupportedOn (wordSuppD word i) (wordSi word i s)⁻¹ := by
    intro i s hs
    have hfold_is : ∀ l : List (Fin word.numTiles),
        (∀ v ∈ l, word.tileRegion v ⊆ wordSuppD word i) →
        IsFermSupportedOn (wordSuppD word i) (l.foldr (fun v acc => Sv v s * acc) 1)⁻¹ := by
      intro l hl; induction l with
      | nil => simpa using isFermSupportedOn_one _
      | cons v tl ih =>
        simp only [List.foldr_cons]
        have hinv : (Sv v s * tl.foldr (fun w acc => Sv w s * acc) 1)⁻¹ =
            (tl.foldr (fun w acc => Sv w s * acc) 1)⁻¹ * (Sv v s)⁻¹ := by
          apply Matrix.inv_eq_left_inv
          calc (tl.foldr (fun w acc => Sv w s * acc) 1)⁻¹ * (Sv v s)⁻¹ *
                (Sv v s * tl.foldr (fun w acc => Sv w s * acc) 1)
              = (tl.foldr (fun w acc => Sv w s * acc) 1)⁻¹ * ((Sv v s)⁻¹ * Sv v s) *
                tl.foldr (fun w acc => Sv w s * acc) 1 := by simp only [Matrix.mul_assoc]
            _ = 1 := by
                rw [Matrix.nonsing_inv_mul _ (hSv_unit v s hs), Matrix.mul_one,
                  Matrix.nonsing_inv_mul _ (hfold_unit tl s hs)]
        rw [hinv]
        exact isFermSupportedOn_mul_cg (ih fun w hw => hl w (List.mem_cons_of_mem _ hw))
          (isFermSupportedOn_mono_cg (hl v List.mem_cons_self)
            (isFermSupportedOn_inv_one_add
              (isFermSupportedOn_smul _ (isFermSupportedOn_sub (word.hTileSupp v) (isFermSupportedOn_one _)))
              (lt_of_le_of_lt (hEv_norm v s hs) word.hEpsLoc_lt_one)))
    apply hfold_is; intro v hv x hx
    have hnd := of_decide_eq_true (List.mem_filter.mp hv).2
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩, hx⟩)
  have hD_even : ∀ i, ∀ s ∈ Set.uIcc (0 : ℝ) 1, IsParityEven (wordD word i s) := fun i s hs =>
    isParityEven_mul (isParityEven_mul (hSi_even i s) (hQ_props i).1)
      (isParityEven_inv (hSi_even i s) (hfold_unit _ s hs))
  have hD_supp : ∀ i, ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      IsFermSupportedOn (wordSuppD word i) (wordD word i s) := fun i s hs =>
    isFermSupportedOn_mul_cg
      (isFermSupportedOn_mul_cg (hSi_supp i s)
        (isFermSupportedOn_mono_cg Finset.subset_union_left (hQ_props i).2.1))
      (hSi_inv_supp i s hs)
  have hA_even : ∀ i, ∀ s ∈ Set.uIcc (0 : ℝ) 1, IsParityEven (wordA word i s) := by
    intro i s hs
    have hfold_ae : ∀ l : List (Fin word.numTiles),
        IsParityEven (l.foldr (fun v acc => (word.tileFilter v - 1) * (Sv v s)⁻¹ + acc) 0) := by
      intro l; induction l with
      | nil => simp [IsParityEven]
      | cons v tl ih =>
        exact isParityEven_add
          (isParityEven_mul (isParityEven_sub (word.hTileEven v) isParityEven_one)
            (isParityEven_inv (hSv_even v s) (hSv_unit v s hs))) ih
    exact hfold_ae _
  have hA_supp : ∀ i, ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      IsFermSupportedOn (wordSuppD word i) (wordA word i s) := by
    intro i s hs
    have hfold_as : ∀ l : List (Fin word.numTiles),
        (∀ v ∈ l, word.tileRegion v ⊆ wordSuppD word i) →
        IsFermSupportedOn (wordSuppD word i)
          (l.foldr (fun v acc => (word.tileFilter v - 1) * (Sv v s)⁻¹ + acc) 0) := by
      intro l hl; induction l with
      | nil => exact Submodule.zero_mem _
      | cons v tl ih =>
        exact isFermSupportedOn_add
          (isFermSupportedOn_mul_cg
            (isFermSupportedOn_mono_cg (hl v List.mem_cons_self)
              (isFermSupportedOn_sub (word.hTileSupp v) (isFermSupportedOn_one _)))
            (isFermSupportedOn_mono_cg (hl v List.mem_cons_self)
              (isFermSupportedOn_inv_one_add
                (isFermSupportedOn_smul _ (isFermSupportedOn_sub (word.hTileSupp v) (isFermSupportedOn_one _)))
                (lt_of_le_of_lt (hEv_norm v s hs) word.hEpsLoc_lt_one))))
          (ih fun w hw => hl w (List.mem_cons_of_mem _ hw))
    apply hfold_as; intro v hv x hx
    have hnd := of_decide_eq_true (List.mem_filter.mp hv).2
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩, hx⟩)
  -- Norm bounds: opNorm (wordD i s) ≤ 2 and opNorm (wordA i s) ≤ 1
  have hQ_norm : ∀ i, opNorm (wordResourceProj word i) ≤ 1 := by
    intro i
    have hQ_psd : (wordResourceProj word i).PosSemidef := by
      have : wordResourceProj word i = (wordResourceProj word i)ᴴ * wordResourceProj word i := by
        rw [(hQ_props i).2.2.1.eq, (hQ_props i).2.2.2]
      rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self _
    have h1sub : ((1 : ClOp Λ k₀) - wordResourceProj word i).PosSemidef := by
      have h : (1 - wordResourceProj word i)ᴴ * (1 - wordResourceProj word i) =
          1 - wordResourceProj word i := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (hQ_props i).2.2.1.eq,
          Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, (hQ_props i).2.2.2]; abel
      rw [← h]; exact Matrix.posSemidef_conjTranspose_mul_self _
    apply opNorm_le_of_hermitian_loewner (hQ_props i).2.2.1 zero_le_one
    · unfold loewnerLe
      have heq : wordResourceProj word i - ((-1 : ℝ) : ℂ) • (1 : ClOp Λ k₀) =
          wordResourceProj word i + 1 := by simp [sub_eq_add_neg]
      rw [heq]; exact hQ_psd.add Matrix.PosSemidef.one
    · unfold loewnerLe; simpa using h1sub
  have hDA_norm : ∀ i, ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      opNorm (wordD word i s) ≤ 2 ∧ opNorm (wordA word i s) ≤ 1 := by
    intro i s hs
    by_cases hnbr : wordNbrTiles word i = []
    · have hD_eq : wordD word i s = wordResourceProj word i := by
        simp [wordD, wordSi, hnbr]
      have hA_eq : wordA word i s = 0 := by simp [wordA, hnbr]
      rw [hD_eq, hA_eq]
      exact ⟨le_trans (hQ_norm i) (by norm_num), by simp [opNorm]⟩
    · have hdeg_pos : 1 ≤ word.maxDeg := by
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hnbr
        have hnd := of_decide_eq_true (List.mem_filter.mp hv).2
        exact le_trans (Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩⟩)
          (word.hIncidence i)
      have hmax_pos : (1 : ℝ) ≤ (word.maxDeg : ℝ) := by exact_mod_cast hdeg_pos
      have hlen : (wordNbrTiles word i).length ≤ word.maxDeg := by
        have hnd : (wordNbrTiles word i).Nodup := (List.nodup_finRange _).filter _
        have hcard : (wordNbrTiles word i).length = (Finset.univ.filter fun v : Fin word.numTiles =>
            ¬ Disjoint (word.resRegion i) (word.tileRegion v)).card := by
          rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext v; simp [wordNbrTiles]
        rw [hcard]; exact word.hIncidence i
      have hε0 : 0 ≤ word.epsLoc := word.hEpsLoc_nonneg
      have h_he : (word.maxDeg : ℝ) * word.epsLoc ≤ (1 : ℝ) / 100 := by
        have hsq : (1 : ℝ) ≤ (word.maxDeg : ℝ) ^ 2 := by nlinarith
        have h1 : (word.maxDeg : ℝ) ≤ (word.maxDeg : ℝ) ^ 3 := by nlinarith
        nlinarith
      have hε_small : word.epsLoc ≤ (1 : ℝ) / 100 := by nlinarith
      have hSv_inv_norm : ∀ v, opNorm (Sv v s)⁻¹ ≤ 2 := by
        intro v
        have hsub := (isUnit_and_inv_sub_one_le (lt_of_le_of_lt (hEv_norm v s hs) word.hEpsLoc_lt_one)).2
        have h1 : opNorm ((s : ℂ) • (word.tileFilter v - 1)) ≤ (1 : ℝ) / 100 :=
          le_trans (hEv_norm v s hs) hε_small
        have h2 : opNorm ((Sv v s)⁻¹ - 1) ≤ 1 := by
          refine le_trans hsub ?_
          have h0 := opNorm_nonneg ((s : ℂ) • (word.tileFilter v - 1))
          rw [div_le_iff₀ (by linarith)]; linarith
        have h3 : (Sv v s)⁻¹ = 1 + ((Sv v s)⁻¹ - 1) := by abel
        calc opNorm (Sv v s)⁻¹ = opNorm (1 + ((Sv v s)⁻¹ - 1)) := by conv_lhs => rw [h3]
          _ ≤ opNorm (1 : ClOp Λ k₀) + opNorm ((Sv v s)⁻¹ - 1) := norm_add_le _ _
          _ ≤ 1 + 1 := add_le_add opNorm_one_le h2
          _ = 2 := by norm_num
      have hA_bd : opNorm (wordA word i s) ≤ 1 := by
        have hfold_an : ∀ l : List (Fin word.numTiles),
            opNorm (l.foldr (fun v acc => (word.tileFilter v - 1) * (Sv v s)⁻¹ + acc) 0) ≤
              (l.length : ℝ) * (2 * word.epsLoc) := by
          intro l; induction l with
          | nil => simp [opNorm]
          | cons v tl ih =>
            simp only [List.foldr_cons, List.length_cons, Nat.cast_succ]
            calc opNorm ((word.tileFilter v - 1) * (Sv v s)⁻¹ + _)
                ≤ opNorm ((word.tileFilter v - 1) * (Sv v s)⁻¹) + opNorm _ := norm_add_le _ _
              _ ≤ opNorm (word.tileFilter v - 1) * opNorm (Sv v s)⁻¹ +
                    (tl.length : ℝ) * (2 * word.epsLoc) := add_le_add (opNorm_mul_le _ _) ih
              _ ≤ word.epsLoc * 2 + (tl.length : ℝ) * (2 * word.epsLoc) :=
                    add_le_add (mul_le_mul (word.hTileClose v) (hSv_inv_norm v) (opNorm_nonneg _) hε0) le_rfl
              _ = ((tl.length : ℝ) + 1) * (2 * word.epsLoc) := by ring
        have hlenR : ((wordNbrTiles word i).length : ℝ) ≤ (word.maxDeg : ℝ) := by exact_mod_cast hlen
        calc opNorm (wordA word i s) ≤ ((wordNbrTiles word i).length : ℝ) * (2 * word.epsLoc) :=
              hfold_an (wordNbrTiles word i)
          _ ≤ (word.maxDeg : ℝ) * (2 * word.epsLoc) := by gcongr
          _ ≤ 1 := by linarith
      -- Bound opNorm (wordSi word i s) and opNorm (wordSi word i s)⁻¹
      have hpow_le : ∀ (m : ℕ) (x : ℝ), 0 ≤ x → (m : ℝ) * x ≤ (1 : ℝ) / 10 →
          (1 + x) ^ m ≤ (1 + 2 * (m : ℝ) * x) := by
        intro m x hx hmx
        have h1 : (1 + x) ^ m ≤ Real.exp ((m : ℝ) * x) := by
          calc (1 + x) ^ m ≤ (Real.exp x) ^ m := by gcongr; linarith [Real.add_one_le_exp x]
            _ = Real.exp ((m : ℝ) * x) := by rw [← Real.exp_natCast_mul]
        have h3 := Real.exp_bound (x := (m : ℝ) * x) (n := 2)
          (by rw [abs_of_nonneg (by positivity)]; linarith) (by omega)
        simp [Finset.sum_range_succ, Nat.factorial] at h3
        have h4 := (abs_le.mp h3).2
        rw [abs_of_nonneg hx] at h4
        have hmx0 : 0 ≤ (m : ℝ) * x := by positivity
        nlinarith
      have hSi_norm : opNorm (wordSi word i s) ≤ 1 + 2 * (word.maxDeg : ℝ) * word.epsLoc := by
        have hsub := foldr_one_add_sub_one_norm_le (wordNbrTiles word i)
          (fun v => (s : ℂ) • (word.tileFilter v - 1)) word.epsLoc hε0
          (fun v _ => hEv_norm v s hs)
        have hlenR : ((wordNbrTiles word i).length : ℝ) ≤ (word.maxDeg : ℝ) := by exact_mod_cast hlen
        have hp := hpow_le (wordNbrTiles word i).length word.epsLoc hε0 (by nlinarith)
        have hsplit : wordSi word i s = 1 + (wordSi word i s - 1) := by abel
        calc opNorm (wordSi word i s) = opNorm (1 + (wordSi word i s - 1)) := by conv_lhs => rw [hsplit]
          _ ≤ opNorm (1 : ClOp Λ k₀) + opNorm (wordSi word i s - 1) := norm_add_le _ _
          _ ≤ 1 + ((1 + word.epsLoc) ^ (wordNbrTiles word i).length - 1) := add_le_add opNorm_one_le hsub
          _ ≤ 1 + 2 * (word.maxDeg : ℝ) * word.epsLoc := by nlinarith
      have hSi_inv_norm : opNorm (wordSi word i s)⁻¹ ≤ 1 + 3 * (word.maxDeg : ℝ) * word.epsLoc := by
        have hrev : ∀ l : List (Fin word.numTiles),
            (l.foldr (fun v acc => Sv v s * acc) 1)⁻¹ =
            l.reverse.foldr (fun v acc => (1 + ((Sv v s)⁻¹ - 1)) * acc) 1 := by
          intro l; induction l with
          | nil => simp
          | cons v tl ih =>
            simp only [List.foldr_cons, List.reverse_cons, List.foldr_append, List.foldr_nil]
            have hinv : (Sv v s * tl.foldr (fun w acc => Sv w s * acc) 1)⁻¹ =
                (tl.foldr (fun w acc => Sv w s * acc) 1)⁻¹ * (Sv v s)⁻¹ := by
              apply Matrix.inv_eq_left_inv
              calc (tl.foldr (fun w acc => Sv w s * acc) 1)⁻¹ * (Sv v s)⁻¹ *
                    (Sv v s * tl.foldr (fun w acc => Sv w s * acc) 1)
                  = (tl.foldr (fun w acc => Sv w s * acc) 1)⁻¹ * ((Sv v s)⁻¹ * Sv v s) *
                    tl.foldr (fun w acc => Sv w s * acc) 1 := by simp only [Matrix.mul_assoc]
                _ = 1 := by rw [Matrix.nonsing_inv_mul _ (hSv_unit v s hs), Matrix.mul_one,
                    Matrix.nonsing_inv_mul _ (hfold_unit tl s hs)]
            rw [hinv, ih]
            have hfm : ∀ (m : List (Fin word.numTiles)) (B : ClOp Λ k₀),
                m.foldr (fun w acc => (1 + ((Sv w s)⁻¹ - 1)) * acc) B =
                m.foldr (fun w acc => (1 + ((Sv w s)⁻¹ - 1)) * acc) 1 * B := by
              intro m B; induction m with
              | nil => simp
              | cons w ms ihm => simp only [List.foldr_cons, ihm, Matrix.mul_assoc]
            rw [show (1 + ((Sv v s)⁻¹ - 1)) * (1 : ClOp Λ k₀) = (Sv v s)⁻¹ by
              rw [Matrix.mul_one, add_comm, sub_add_cancel]]
            exact (hfm tl.reverse (Sv v s)⁻¹).symm
        have hSv_sub : ∀ v, opNorm ((Sv v s)⁻¹ - 1) ≤ (100 / 99 : ℝ) * word.epsLoc := by
          intro v
          have h := (isUnit_and_inv_sub_one_le (lt_of_le_of_lt (hEv_norm v s hs) word.hEpsLoc_lt_one)).2
          have h1 := hEv_norm v s hs
          refine le_trans h ?_
          rw [show (100 / 99 : ℝ) * word.epsLoc = word.epsLoc / (99 / 100 : ℝ) by ring,
            div_le_div_iff₀ (by linarith) (by norm_num)]
          nlinarith
        have hsub := foldr_one_add_sub_one_norm_le (wordNbrTiles word i).reverse
          (fun v => (Sv v s)⁻¹ - 1) ((100 / 99 : ℝ) * word.epsLoc) (by positivity)
          (fun v _ => hSv_sub v)
        rw [← hrev (wordNbrTiles word i), List.length_reverse] at hsub
        have hlenR : ((wordNbrTiles word i).length : ℝ) ≤ (word.maxDeg : ℝ) := by exact_mod_cast hlen
        have hp := hpow_le (wordNbrTiles word i).length ((100 / 99 : ℝ) * word.epsLoc)
          (by positivity) (by nlinarith)
        have hsplit : (wordSi word i s)⁻¹ = 1 + ((wordSi word i s)⁻¹ - 1) := by abel
        calc opNorm (wordSi word i s)⁻¹ = opNorm (1 + ((wordSi word i s)⁻¹ - 1)) := by conv_lhs => rw [hsplit]
          _ ≤ opNorm (1 : ClOp Λ k₀) + opNorm ((wordSi word i s)⁻¹ - 1) := norm_add_le _ _
          _ ≤ 1 + ((1 + (100 / 99 : ℝ) * word.epsLoc) ^ (wordNbrTiles word i).length - 1) :=
                add_le_add opNorm_one_le hsub
          _ ≤ 1 + 3 * (word.maxDeg : ℝ) * word.epsLoc := by nlinarith
      have hD_bd : opNorm (wordD word i s) ≤ 2 := by
        calc opNorm (wordD word i s)
            ≤ opNorm (wordSi word i s * wordResourceProj word i) * opNorm (wordSi word i s)⁻¹ :=
              opNorm_mul_le _ _
          _ ≤ (opNorm (wordSi word i s) * opNorm (wordResourceProj word i)) * opNorm (wordSi word i s)⁻¹ :=
              mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
          _ ≤ ((1 + 2 * (word.maxDeg : ℝ) * word.epsLoc) * 1) * (1 + 3 * (word.maxDeg : ℝ) * word.epsLoc) := by
              have h1 := mul_le_mul hSi_norm (hQ_norm i) (opNorm_nonneg _) (by positivity)
              exact mul_le_mul h1 hSi_inv_norm (opNorm_nonneg _) (by positivity)
          _ ≤ 2 := by nlinarith
      exact ⟨hD_bd, hA_bd⟩
  refine ⟨?_, hH_deriv, hH_cont, hH'_cont, ?_, ?_, ?_⟩
  · intro s hs
    unfold parentPathHam
    exact Finset.sum_congr rfl fun i _ => by rw [← hD_eq_full i s hs]; rfl
  · intro i s hs
    have hD_bd := (hDA_norm i s hs).1
    refine ⟨?_, isParityEven_mul (isParityEven_conjTranspose (hD_even i s hs)) (hD_even i s hs),
      isFermSupportedOn_mul_cg (isFermSupportedOn_conjTranspose (hD_supp i s hs)) (hD_supp i s hs), ?_⟩
    · simp only [wordTermH, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    · calc opNorm ((wordD word i s)ᴴ * wordD word i s)
          ≤ opNorm (wordD word i s)ᴴ * opNorm (wordD word i s) := opNorm_mul_le _ _
        _ = opNorm (wordD word i s) * opNorm (wordD word i s) := by rw [opNorm_conjTranspose]
        _ ≤ 2 * 2 := mul_le_mul hD_bd hD_bd (opNorm_nonneg _) (by norm_num)
        _ = 4 := by norm_num
  · intro i s hs
    have ⟨hD_bd, hA_bd⟩ := hDA_norm i s hs
    have hD'_even : IsParityEven (wordD' word i s) :=
      isParityEven_sub (isParityEven_mul (hA_even i s hs) (hD_even i s hs))
        (isParityEven_mul (hD_even i s hs) (hA_even i s hs))
    have hD'_supp : IsFermSupportedOn (wordSuppD word i) (wordD' word i s) :=
      isFermSupportedOn_sub (isFermSupportedOn_mul_cg (hA_supp i s hs) (hD_supp i s hs))
        (isFermSupportedOn_mul_cg (hD_supp i s hs) (hA_supp i s hs))
    have hD'_bd : opNorm (wordD' word i s) ≤ 4 := by
      calc opNorm (wordA word i s * wordD word i s - wordD word i s * wordA word i s)
          ≤ opNorm (wordA word i s * wordD word i s) + opNorm (wordD word i s * wordA word i s) :=
            norm_sub_le _ _
        _ ≤ opNorm (wordA word i s) * opNorm (wordD word i s) +
              opNorm (wordD word i s) * opNorm (wordA word i s) :=
            add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
        _ ≤ 1 * 2 + 2 * 1 := add_le_add
            (mul_le_mul hA_bd hD_bd (opNorm_nonneg _) zero_le_one)
            (mul_le_mul hD_bd hA_bd (opNorm_nonneg _) (by norm_num))
        _ = 4 := by norm_num
    refine ⟨?_,
      isParityEven_add
        (isParityEven_mul (isParityEven_conjTranspose hD'_even) (hD_even i s hs))
        (isParityEven_mul (isParityEven_conjTranspose (hD_even i s hs)) hD'_even),
      isFermSupportedOn_add
        (isFermSupportedOn_mul_cg (isFermSupportedOn_conjTranspose hD'_supp) (hD_supp i s hs))
        (isFermSupportedOn_mul_cg (isFermSupportedOn_conjTranspose (hD_supp i s hs)) hD'_supp), ?_⟩
    · simp only [wordTermH', Matrix.IsHermitian, Matrix.conjTranspose_add,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      abel
    · calc opNorm ((wordD' word i s)ᴴ * wordD word i s + (wordD word i s)ᴴ * wordD' word i s)
          ≤ opNorm ((wordD' word i s)ᴴ * wordD word i s) +
              opNorm ((wordD word i s)ᴴ * wordD' word i s) := norm_add_le _ _
        _ ≤ opNorm (wordD' word i s)ᴴ * opNorm (wordD word i s) +
              opNorm (wordD word i s)ᴴ * opNorm (wordD' word i s) :=
            add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
        _ = opNorm (wordD' word i s) * opNorm (wordD word i s) +
              opNorm (wordD word i s) * opNorm (wordD' word i s) := by
            rw [opNorm_conjTranspose, opNorm_conjTranspose]
        _ ≤ 4 * 2 + 2 * 4 := add_le_add
            (mul_le_mul hD'_bd hD_bd (opNorm_nonneg _) (by norm_num))
            (mul_le_mul hD_bd hD'_bd (opNorm_nonneg _) (by norm_num))
        _ = 16 := by norm_num
  · intro i hemp s
    have hQ0 := wordResourceProj_eq_zero_of_empty word hemp
    have hD0 : wordD word i s = 0 := by simp [wordD, hQ0]
    have hD'0 : wordD' word i s = 0 := by simp [wordD', hD0]
    exact ⟨by simp [wordTermH, hD0], by simp [wordTermH', hD0, hD'0]⟩

/-! ## 4. Smooth parallel-transport ground path & unitary tracking on `[0, 1]` -/

/-- Continuous clamping onto `[0, 1]`. -/
def clamp01 (s : ℝ) : ℝ := max 0 (min 1 s)

lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

lemma clamp01_mem_uIcc (s : ℝ) : clamp01 s ∈ Set.uIcc (0 : ℝ) 1 := by
  rw [Set.uIcc_of_le zero_le_one]
  exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 s)⟩

lemma clamp01_eq_self {s : ℝ} (hs : s ∈ Set.uIcc (0 : ℝ) 1) : clamp01 s = s := by
  rw [Set.uIcc_of_le zero_le_one] at hs
  simp only [clamp01, min_eq_right hs.2, max_eq_right hs.1]

/-- Unitary tracking error bound on `[0, 1]`, requiring differentiability of `ψ` only on `[0, 1]`. -/
theorem vecNorm_unitary_track_Icc_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ℝ → Matrix ι ι ℂ} (hK : Continuous K) (hKherm : ∀ s, (K s).IsHermitian)
    {ψ ψ' : ℝ → (ι → ℂ)}
    (hψ_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' s) s)
    (hψ'_cont : ContinuousOn ψ' (Set.uIcc 0 1)) :
    let U := timeOrderedExp (fun s => Complex.I • K s) 0 1
    vecNorm (ψ 1 - U *ᵥ ψ 0) ≤
      ∫ s in (0 : ℝ)..1, vecNorm (ψ' s - (Complex.I • K s) *ᵥ ψ s) := by
  let D : ℝ → Matrix ι ι ℂ := fun s => Complex.I • K s
  have hD : Continuous D := by fun_prop
  let toE : (ι → ℂ) →L[ℝ] EuclideanSpace ℂ ι :=
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (WithLp.linearEquiv 2 ℝ (ι → ℂ)).symm.continuous_of_finiteDimensional }
  let g : ℝ → EuclideanSpace ℂ ι := fun s => WithLp.toLp 2 (timeOrderedExp D s 1 *ᵥ ψ s)
  let g' : ℝ → EuclideanSpace ℂ ι := fun s =>
    WithLp.toLp 2 (timeOrderedExp D s 1 *ᵥ (ψ' s - D s *ᵥ ψ s))
  have hderiv_raw : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r => timeOrderedExp D r 1 *ᵥ ψ r)
        (timeOrderedExp D s 1 *ᵥ (ψ' s - D s *ᵥ ψ s)) s := by
    intro s hs
    have h1 := hasDerivAt_timeOrderedExp_base hD 1 s
    have h2 := hψ_deriv s hs
    rw [hasDerivAt_pi]; intro i
    have hsum : (fun r => (timeOrderedExp D r 1 *ᵥ ψ r) i) =
        fun r => ∑ j : ι, timeOrderedExp D r 1 i j * ψ r j := by
      ext r; simp [Matrix.mulVec, dotProduct]
    rw [hsum]
    have hterm : ∀ j : ι, HasDerivAt (fun r => timeOrderedExp D r 1 i j * ψ r j)
        ((-(timeOrderedExp D s 1 * D s)) i j * ψ s j + timeOrderedExp D s 1 i j * ψ' s j) s := by
      intro j
      let eval_ij : Matrix ι ι ℂ →L[ℝ] ℂ :=
        { toFun := fun M => M i j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          cont := (continuous_apply j).comp (continuous_apply i) }
      exact (eval_ij.hasFDerivAt.comp_hasDerivAt s h1).mul ((hasDerivAt_pi.mp h2) j)
    convert HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j using 1
    simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.mul_apply, Pi.sub_apply,
      Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib,
      neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j k => timeOrderedExp D s 1 i k * D s k j * ψ s j)]
    simp only [mul_assoc]; abel
  have hderiv_g : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s hs =>
    toE.hasFDerivAt.comp_hasDerivAt s (hderiv_raw s hs)
  have hψ_cont : ContinuousOn ψ (Set.uIcc 0 1) := fun s hs =>
    (hψ_deriv s hs).continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn g' (Set.uIcc 0 1) := by
    have hbase : ContinuousOn (fun s => timeOrderedExp D s 1) (Set.uIcc 0 1) :=
      (continuous_timeOrderedExp_base hD 1).continuousOn
    have hcont_entry : ∀ a b : ι, Continuous (fun M : Matrix ι ι ℂ => M a b) := fun a b =>
      (continuous_apply b).comp (continuous_apply a : Continuous fun M : Matrix ι ι ℂ => M a)
    have hraw : ContinuousOn (fun s => timeOrderedExp D s 1 *ᵥ (ψ' s - D s *ᵥ ψ s)) (Set.uIcc 0 1) := by
      rw [continuousOn_pi]; intro i
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
      refine my_continuousOn_finset_sum _ _ fun j _ => ?_
      have h1 : ContinuousOn (fun s => timeOrderedExp D s 1 i j) (Set.uIcc 0 1) :=
        (hcont_entry i j).comp_continuousOn hbase
      have h2 : ContinuousOn (fun s => ψ' s j) (Set.uIcc 0 1) :=
        (continuous_apply j).comp_continuousOn hψ'_cont
      have h3 : ContinuousOn (fun s => ∑ k : ι, D s j k * ψ s k) (Set.uIcc 0 1) :=
        my_continuousOn_finset_sum _ _ fun k _ =>
          ((hcont_entry j k).comp hD).continuousOn.mul
            ((continuous_apply k).comp_continuousOn hψ_cont)
      exact h1.mul (h2.sub h3)
    exact toE.continuous.comp_continuousOn hraw
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_g
    (hg'_cont.intervalIntegrable)
  have hnorm_g' : ∀ s : ℝ, ‖g' s‖ = vecNorm (ψ' s - D s *ᵥ ψ s) := by
    intro s
    rw [← vecNorm_eq_euclidean]
    exact vecNorm_unitary_mulVec (timeOrderedExp_isUnitary hK hKherm s 1) _
  change vecNorm (ψ 1 - timeOrderedExp D 0 1 *ᵥ ψ 0) ≤ _
  have hdiff_eq : WithLp.toLp 2 (ψ 1 - timeOrderedExp D 0 1 *ᵥ ψ 0) = g 1 - g 0 := by
    simp only [g, timeOrderedExp_self, Matrix.one_mulVec]; rfl
  rw [vecNorm_eq_euclidean, hdiff_eq, ← hftc]
  calc ‖∫ s in (0 : ℝ)..1, g' s‖
      ≤ ∫ s in (0 : ℝ)..1, ‖g' s‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ = ∫ s in (0 : ℝ)..1, vecNorm (ψ' s - D s *ᵥ ψ s) :=
        intervalIntegral.integral_congr fun s _ => hnorm_g' s

/-- Explicit smooth parallel-transport ground path `ψ : ℝ → (FockBasis Λ k₀ → ℂ)` for
`parentPathHam word (wordResourceProj word) s` on `[0, 1]`. -/
lemma exists_word_smooth_ground_path {Λ : Finset Site} {k₀ : ℕ}
    (word : RetainedPercolationWord Λ k₀)
    (hSmall : (word.maxDeg : ℝ) ^ 3 * word.epsLoc ≤ (1 : ℝ) / 100) :
    ∃ ψ ψ' : ℝ → (FockBasis Λ k₀ → ℂ),
      ketBra (ψ 0) (ψ 0) = wordInitPureState word ∧
      ketBra (ψ 1) (ψ 1) = wordFilteredState word ∧
      (∀ s ∈ Set.uIcc (0 : ℝ) 1, vecNorm (ψ s) = 1) ∧
      (∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' s) s) ∧
      ContinuousOn ψ' (Set.uIcc 0 1) ∧
      (∀ s ∈ Set.uIcc (0 : ℝ) 1, star (ψ s) ⬝ᵥ ψ' s = 0) ∧
      (∀ s ∈ Set.uIcc (0 : ℝ) 1,
        parentPathHam word (wordResourceProj word) s *ᵥ ψ s = 0) ∧
      (∀ s ∈ Set.uIcc (0 : ℝ) 1, ∀ w : FockBasis Λ k₀ → ℂ,
        parentPathHam word (wordResourceProj word) s *ᵥ w = 0 → ∃ c : ℂ, w = c • ψ s) ∧
      (∀ s ∈ Set.uIcc (0 : ℝ) 1,
        parentPathHam word (wordResourceProj word) s *ᵥ ψ' s =
          -(parentPathHamDeriv word s *ᵥ ψ s)) := by
  obtain ⟨Φ₀, hΦ₀_norm, hket, hQ0⟩ := wordInitPureState_eq_ketBra word
  obtain ⟨hH_sum, hHi_deriv, _, hHi'_cont, _, _, _⟩ := wordTermH_and_deriv_props word hSmall
  have hQ_props : ∀ i : Fin word.numResources,
      IsParityEven (wordResourceProj word i) ∧
      IsFermSupportedOn (word.resRegion i) (wordResourceProj word i) ∧
      (wordResourceProj word i).IsHermitian ∧
      wordResourceProj word i * wordResourceProj word i = wordResourceProj word i := by
    intro i
    refine ⟨isParityEven_sub isParityEven_one (word.hResEven i),
      isFermSupportedOn_sub (isFermSupportedOn_one _) (word.hResSupp i), ?_, ?_⟩
    · simp only [wordResourceProj, Matrix.IsHermitian, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, (word.hResHerm i).eq]
    · simp only [wordResourceProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, word.hResIdem i]; abel
  have hS_unit : ∀ s ∈ Set.uIcc (0 : ℝ) 1, IsUnit (parentPathSim word s).det := by
    intro s hs; rw [Set.uIcc_of_le zero_le_one] at hs
    exact (lemma_C_5_parent_path_gap_proof word (wordResourceProj word) hSmall hQ_props s hs.1 hs.2).1
  -- Smooth polynomial vector v(s) = parentPathSim word s *ᵥ Φ₀
  have hS_deriv_ex : ∀ l : List (Fin word.numTiles),
      ∃ D' : ℝ → ClOp Λ k₀, Continuous D' ∧
        ∀ s : ℝ, HasDerivAt (fun (r : ℝ) => l.foldr (fun v acc => (1 + (r : ℂ) • (word.tileFilter v - 1)) * acc) 1) (D' s) s := by
    intro l
    induction l with
    | nil => exact ⟨fun _ => 0, continuous_const, fun s => hasDerivAt_const s (1 : ClOp Λ k₀)⟩
    | cons v tl ih =>
      obtain ⟨Dtl, hDtl_cont, hDtl⟩ := ih
      let Ptl : ℝ → ClOp Λ k₀ := fun r =>
        tl.foldr (fun w acc => (1 + (r : ℂ) • (word.tileFilter w - 1)) * acc) 1
      have hPtl_cont : Continuous Ptl := continuous_iff_continuousAt.mpr fun s => (hDtl s).continuousAt
      have hSv_d : ∀ s : ℝ, HasDerivAt (fun (r : ℝ) => (1 : ClOp Λ k₀) + (r : ℂ) • (word.tileFilter v - 1))
          (word.tileFilter v - 1) s := by
        intro s
        let hlin : ClOp Λ k₀ := word.tileFilter v - 1
        have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) • hlin) hlin s := by
          simpa [Complex.real_smul] using (hasDerivAt_id s).smul_const hlin
        have h2 : HasDerivAt (fun r : ℝ => (1 : ClOp Λ k₀) + (r : ℂ) • hlin) (0 + hlin) s :=
          (hasDerivAt_const s (1 : ClOp Λ k₀)).add h1
        simpa [hlin] using h2
      have hSv_cont : Continuous (fun r : ℝ => (1 : ClOp Λ k₀) + (r : ℂ) • (word.tileFilter v - 1)) :=
        continuous_iff_continuousAt.mpr fun s => (hSv_d s).continuousAt
      refine ⟨fun s => (word.tileFilter v - 1) * Ptl s + (1 + (s : ℂ) • (word.tileFilter v - 1)) * Dtl s,
        (continuous_const.mul hPtl_cont).add (hSv_cont.mul hDtl_cont), fun s => hasDerivAt_mul_mat (hSv_d s) (hDtl s)⟩
  obtain ⟨S', hS'_cont, hS_deriv⟩ := hS_deriv_ex (List.finRange word.numTiles)
  let evalΦ : ClOp Λ k₀ →L[ℝ] (FockBasis Λ k₀ → ℂ) :=
    { toFun := fun M => M *ᵥ Φ₀
      map_add' := fun A B => Matrix.add_mulVec A B Φ₀
      map_smul' := fun r A => by simp [← Complex.coe_smul, Matrix.smul_mulVec]
      cont := by
        rw [continuous_pi_iff]; intro σ
        simp only [Matrix.mulVec, dotProduct]
        refine my_continuous_finset_sum _ _ fun τ _ =>
          (((continuous_apply τ).comp (continuous_apply σ : Continuous fun M : ClOp Λ k₀ => M σ)).mul
            continuous_const) }
  let v : ℝ → (FockBasis Λ k₀ → ℂ) := fun s => parentPathSim word s *ᵥ Φ₀
  let v' : ℝ → (FockBasis Λ k₀ → ℂ) := fun s => S' s *ᵥ Φ₀
  have hv_deriv : ∀ s : ℝ, HasDerivAt v (v' s) s := fun s =>
    evalΦ.hasFDerivAt.comp_hasDerivAt s (hS_deriv s)
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun s => (hv_deriv s).continuousAt
  have hv'_cont : Continuous v' := evalΦ.continuous.comp hS'_cont
  -- v(s) ≠ 0 on [0, 1], so f(s) = vecNorm (v s) ^ 2 > 0
  have hv_pos : ∀ s ∈ Set.uIcc (0 : ℝ) 1, 0 < vecNorm (v s) := by
    intro s hs
    have hne : v s ≠ 0 := by
      intro h0
      have hΦ0 : Φ₀ = 0 := by
        have := congrArg ((parentPathSim word s)⁻¹ *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hS_unit s hs), Matrix.one_mulVec,
          Matrix.mulVec_zero] at this
        exact this
      have : vecNorm Φ₀ = 0 := by simp [hΦ0, vecNorm]
      linarith
    have hsq_pos : 0 < vecNorm (v s) ^ 2 := by
      rw [vecNorm_sq]
      by_contra hle; push Not at hle
      have h0 : ∑ σ, ‖v s σ‖ ^ 2 = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      apply hne; ext σ
      have hle' : ‖v s σ‖ ^ 2 ≤ 0 := by
        rw [← h0]; exact Finset.single_le_sum (f := fun τ => ‖v s τ‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ σ)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle' (sq_nonneg _)))
    exact lt_of_le_of_ne (vecNorm_nonneg _) fun h => by rw [← h] at hsq_pos; norm_num at hsq_pos
  -- Derivative of n2(s) = vecNorm (v s) ^ 2 = ∑ σ, ((v s σ).re ^ 2 + (v s σ).im ^ 2)
  let n2 : ℝ → ℝ := fun s => vecNorm (v s) ^ 2
  let n2' : ℝ → ℝ := fun s => 2 * (star (v s) ⬝ᵥ v' s).re
  have hn2_deriv : ∀ s : ℝ, HasDerivAt n2 (n2' s) s := by
    intro s
    have heq : n2 = fun r => ∑ σ : FockBasis Λ k₀, ((v r σ).re ^ 2 + (v r σ).im ^ 2) := by
      ext r; simp only [n2, vecNorm_sq]
      apply Finset.sum_congr rfl; intro σ _; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [heq]
    have hterm : ∀ σ : FockBasis Λ k₀,
        HasDerivAt (fun r => (v r σ).re ^ 2 + (v r σ).im ^ 2)
          (2 * (star (v s σ) * v' s σ).re) s := by
      intro σ
      have hσ : HasDerivAt (fun r => v r σ) (v' s σ) s := (hasDerivAt_pi.mp (hv_deriv s)) σ
      have hre : HasDerivAt (fun r => (v r σ).re) (v' s σ).re s :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hσ
      have him : HasDerivAt (fun r => (v r σ).im) (v' s σ).im s :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hσ
      have hadd := (hre.pow 2).add (him.pow 2)
      convert hadd using 1
      simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    convert HasDerivAt.fun_sum (u := Finset.univ) fun σ _ => hterm σ using 1
    simp only [n2', dotProduct, Pi.star_apply, Complex.re_sum, Finset.mul_sum]
  -- Derivative of invN(s) = (vecNorm (v s))⁻¹ on [0, 1]
  let invN : ℝ → ℝ := fun s => (vecNorm (v s))⁻¹
  let invN' : ℝ → ℝ := fun s => -(n2' s) / (2 * vecNorm (v s) ^ 3)
  have hinvN_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt invN (invN' s) s := by
    intro s hs
    have hpos : 0 < vecNorm (v s) := hv_pos s hs
    have hsq_pos : 0 < n2 s := by simp only [n2]; positivity
    have hsqrt : HasDerivAt (fun r => vecNorm (v r)) (n2' s / (2 * vecNorm (v s))) s := by
      have h1 : (fun r => vecNorm (v r)) = fun r => Real.sqrt (n2 r) := by
        ext r; simp only [n2]; rw [Real.sqrt_sq (vecNorm_nonneg _)]
      rw [h1]
      -- Self-contained derivative of Real.sqrt ∘ n2 at s where n2 s > 0
      have hd := hn2_deriv s
      have hcont_n2 : ContinuousAt n2 s := hd.continuousAt
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
      have hshift : Filter.Tendsto (fun t : ℝ => s + t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds s) := by
        have h0 : Filter.Tendsto (fun t : ℝ => s + t) (nhds 0) (nhds (s + 0)) :=
          (continuous_const.add continuous_id).continuousAt
        simpa using h0.mono_left nhdsWithin_le_nhds
      have hden_lim : Filter.Tendsto (fun t : ℝ => Real.sqrt (n2 (s + t)) + Real.sqrt (n2 s))
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (2 * vecNorm (v s))) := by
        have hsq_s : Real.sqrt (n2 s) = vecNorm (v s) := Real.sqrt_sq (vecNorm_nonneg _)
        have hcomp : Filter.Tendsto (fun t : ℝ => Real.sqrt (n2 (s + t)))
            (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (Real.sqrt (n2 s))) :=
          (Real.continuous_sqrt.continuousAt.comp hcont_n2).tendsto.comp hshift
        have hadd := hcomp.add (tendsto_const_nhds (x := Real.sqrt (n2 s)))
        have hlim_eq : Real.sqrt (n2 s) + Real.sqrt (n2 s) = 2 * vecNorm (v s) := by
          rw [hsq_s, two_mul]
        rwa [hlim_eq] at hadd
      have hlim := hd.div hden_lim (by positivity : 2 * vecNorm (v s) ≠ 0)
      refine hlim.congr' ?_
      have hev_pos : ∀ᶠ t : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ, 0 < n2 (s + t) :=
        hshift.eventually (hcont_n2.preimage_mem_nhds (isOpen_Ioi.mem_nhds hsq_pos))
      filter_upwards [hev_pos] with t ht
      have hne_sum : Real.sqrt (n2 (s + t)) + Real.sqrt (n2 s) ≠ 0 := by
        have h1' : 0 < Real.sqrt (n2 (s + t)) := Real.sqrt_pos.mpr ht
        have h2' : 0 < Real.sqrt (n2 s) := Real.sqrt_pos.mpr hsq_pos
        linarith
      simp only [Pi.div_apply, smul_eq_mul]
      rw [div_eq_iff hne_sum]
      calc t⁻¹ * (n2 (s + t) - n2 s)
          = t⁻¹ * (Real.sqrt (n2 (s + t)) ^ 2 - Real.sqrt (n2 s) ^ 2) := by
              rw [Real.sq_sqrt (le_of_lt ht), Real.sq_sqrt (le_of_lt hsq_pos)]
        _ = t⁻¹ * (Real.sqrt (n2 (s + t)) - Real.sqrt (n2 s)) *
              (Real.sqrt (n2 (s + t)) + Real.sqrt (n2 s)) := by ring
    have hinv := hsqrt.inv (ne_of_gt hpos)
    convert hinv using 1
    simp only [invN']
    have hne : vecNorm (v s) ≠ 0 := ne_of_gt hpos
    field_simp [hne]
  -- Raw normalized vector ψ_raw(s) = (invN s : ℂ) • v s
  let ψ_raw : ℝ → (FockBasis Λ k₀ → ℂ) := fun s => (invN s : ℂ) • v s
  let ψ_raw' : ℝ → (FockBasis Λ k₀ → ℂ) := fun s =>
    (invN' s : ℂ) • v s + (invN s : ℂ) • v' s
  have hψraw_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt ψ_raw (ψ_raw' s) s := by
    intro s hs
    rw [hasDerivAt_pi]; intro σ
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hinvN_deriv s hs)
    have h2 := (hasDerivAt_pi.mp (hv_deriv s)) σ
    exact h1.mul h2
  have hψraw_norm : ∀ s ∈ Set.uIcc (0 : ℝ) 1, vecNorm (ψ_raw s) = 1 := by
    intro s hs
    have hpos := hv_pos s hs
    have hsq : vecNorm (ψ_raw s) ^ 2 = 1 := by
      rw [vecNorm_sq]
      have hinv0 : 0 ≤ (vecNorm (v s))⁻¹ := inv_nonneg.mpr (vecNorm_nonneg _)
      simp only [ψ_raw, invN, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hinv0, mul_pow, ← Finset.mul_sum, ← vecNorm_sq]
      have hne : vecNorm (v s) ≠ 0 := ne_of_gt hpos
      field_simp [hne]
    nlinarith [vecNorm_nonneg (ψ_raw s)]
  have hψraw_dot1 : ∀ s ∈ Set.uIcc (0 : ℝ) 1, star (ψ_raw s) ⬝ᵥ ψ_raw s = 1 := by
    intro s hs
    have hre : (star (ψ_raw s) ⬝ᵥ ψ_raw s).re = 1 := by
      rw [re_star_dotProduct_self, ← vecNorm_sq, hψraw_norm s hs]; norm_num
    have him : (star (ψ_raw s) ⬝ᵥ ψ_raw s).im = 0 := by
      have h : star (ψ_raw s) ⬝ᵥ ψ_raw s = ∑ σ, ((‖ψ_raw s σ‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def]
        apply Finset.sum_congr rfl; intro σ _; rw [Complex.conj_mul']; push_cast; rfl
      rw [h, Complex.im_sum]; exact Finset.sum_eq_zero fun σ _ => Complex.ofReal_im _
    exact Complex.ext hre him
  have hψraw_re_orth : ∀ s ∈ Set.uIcc (0 : ℝ) 1, (star (ψ_raw s) ⬝ᵥ ψ_raw' s).re = 0 := by
    intro s hs
    have hpos := hv_pos s hs
    have hne : vecNorm (v s) ≠ 0 := ne_of_gt hpos
    simp only [ψ_raw, ψ_raw', star_smul, dotProduct_add, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, Complex.add_re, Complex.mul_re, RCLike.star_def, Complex.conj_ofReal,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_star_dotProduct_self, ← vecNorm_sq, invN, invN', n2']
    field_simp [hne]; ring
  have hψraw_cont : ContinuousOn ψ_raw (Set.uIcc 0 1) := fun s hs =>
    (hψraw_deriv s hs).continuousAt.continuousWithinAt
  have hψraw'_cont : ContinuousOn ψ_raw' (Set.uIcc 0 1) := by
    have hvn_cont : Continuous (fun r => vecNorm (v r)) := by
      have : (fun r => vecNorm (v r)) = fun r => Real.sqrt (n2 r) := by
        ext r; exact (Real.sqrt_sq (vecNorm_nonneg _)).symm
      rw [this]
      exact Real.continuous_sqrt.comp (continuous_iff_continuousAt.mpr fun s => (hn2_deriv s).continuousAt)
    have hn2'_cont : Continuous n2' := by
      simp only [n2', dotProduct, Pi.star_apply, Complex.re_sum]
      refine continuous_const.mul (my_continuous_finset_sum _ _ fun σ _ => ?_)
      have h1 : Continuous (fun r => star (v r σ)) := continuous_star.comp ((continuous_apply σ).comp hv_cont)
      have h2 : Continuous (fun r => v' r σ) := (continuous_apply σ).comp hv'_cont
      exact Complex.continuous_re.comp (h1.mul h2)
    have hinvN_cont : ContinuousOn invN (Set.uIcc 0 1) :=
      hvn_cont.continuousOn.inv₀ fun s hs => ne_of_gt (hv_pos s hs)
    have hinvN'_cont : ContinuousOn invN' (Set.uIcc 0 1) :=
      hn2'_cont.neg.continuousOn.div
        (continuousOn_const.mul (hvn_cont.continuousOn.pow 3))
        fun s hs => by have := hv_pos s hs; positivity
    exact ((Complex.continuous_ofReal.comp_continuousOn hinvN'_cont).smul hv_cont.continuousOn).add
      ((Complex.continuous_ofReal.comp_continuousOn hinvN_cont).smul hv'_cont.continuousOn)
  -- Parallel-transport phase θ(s) = ∫_0^s f_θ(u) du where f_θ is clamped continuous on ℝ
  let fθ : ℝ → ℝ := fun u => (star (ψ_raw (clamp01 u)) ⬝ᵥ ψ_raw' (clamp01 u)).im
  have hfθ_cont : Continuous fθ := by
    have hcomp1 : Continuous (fun u => ψ_raw (clamp01 u)) :=
      hψraw_cont.comp_continuous continuous_clamp01 clamp01_mem_uIcc
    have hcomp2 : Continuous (fun u => ψ_raw' (clamp01 u)) :=
      hψraw'_cont.comp_continuous continuous_clamp01 clamp01_mem_uIcc
    simp only [fθ, dotProduct, Pi.star_apply, Complex.im_sum]
    refine my_continuous_finset_sum _ _ fun σ _ => Complex.continuous_im.comp ?_
    exact (continuous_star.comp ((continuous_apply σ).comp hcomp1)).mul ((continuous_apply σ).comp hcomp2)
  let θ : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, fθ u
  have hθ_deriv : ∀ s : ℝ, HasDerivAt θ (fθ s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hfθ_cont.intervalIntegrable 0 s)
      (hfθ_cont.stronglyMeasurableAtFilter _ _) hfθ_cont.continuousAt
  let phase : ℝ → ℂ := fun s => Complex.exp (-(Complex.I * (θ s : ℂ)))
  let phase' : ℝ → ℂ := fun s => -(Complex.I * (fθ s : ℂ)) * phase s
  have hphase_deriv : ∀ s : ℝ, HasDerivAt phase (phase' s) s := by
    intro s
    have h1 : HasDerivAt (fun r => -(Complex.I * (θ r : ℂ))) (-(Complex.I * (fθ s : ℂ))) s := by
      have hθc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hθ_deriv s)
      exact (hθc.const_mul Complex.I).neg
    have h2 := h1.cexp
    convert h2 using 1
    simp only [phase', phase]; ring
  have hphase_norm : ∀ s : ℝ, ‖phase s‖ = 1 := by
    intro s
    simp only [phase, Complex.norm_exp]
    have hre : (-(Complex.I * (θ s : ℂ))).re = 0 := by simp
    rw [hre, Real.exp_zero]
  have hphase_star_mul : ∀ s : ℝ, star (phase s) * phase s = 1 := by
    intro s
    rw [RCLike.star_def, Complex.conj_mul', hphase_norm s]; norm_num
  -- Parallel-transport ground path ψ(s) = phase s • ψ_raw s
  let ψ : ℝ → (FockBasis Λ k₀ → ℂ) := fun s => phase s • ψ_raw s
  let ψ' : ℝ → (FockBasis Λ k₀ → ℂ) := fun s => phase' s • ψ_raw s + phase s • ψ_raw' s
  have hψ_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' s) s := by
    intro s hs
    rw [hasDerivAt_pi]; intro σ
    exact (hphase_deriv s).mul ((hasDerivAt_pi.mp (hψraw_deriv s hs)) σ)
  have hψ'_cont : ContinuousOn ψ' (Set.uIcc 0 1) := by
    have hp_cont : Continuous phase := continuous_iff_continuousAt.mpr fun s => (hphase_deriv s).continuousAt
    have hp'_cont : Continuous phase' :=
      ((continuous_const.mul (Complex.continuous_ofReal.comp hfθ_cont)).neg).mul hp_cont
    exact (hp'_cont.continuousOn.smul hψraw_cont).add (hp_cont.continuousOn.smul hψraw'_cont)
  have hψ_norm : ∀ s ∈ Set.uIcc (0 : ℝ) 1, vecNorm (ψ s) = 1 := by
    intro s hs
    have hsq : vecNorm (ψ s) ^ 2 = 1 := by
      rw [vecNorm_sq]
      simp only [ψ, Pi.smul_apply, smul_eq_mul, norm_mul, hphase_norm s, one_mul, ← vecNorm_sq]
      rw [hψraw_norm s hs]; norm_num
    nlinarith [vecNorm_nonneg (ψ s)]
  -- Parallel transport condition star (ψ s) ⬝ᵥ ψ' s = 0 on [0, 1]
  have hpt : ∀ s ∈ Set.uIcc (0 : ℝ) 1, star (ψ s) ⬝ᵥ ψ' s = 0 := by
    intro s hs
    have hcl : clamp01 s = s := clamp01_eq_self hs
    have hfθ_s : fθ s = (star (ψ_raw s) ⬝ᵥ ψ_raw' s).im := by simp [fθ, hcl]
    have hdot_raw : star (ψ_raw s) ⬝ᵥ ψ_raw' s = Complex.I * ((fθ s : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [hψraw_re_orth s hs]; simp
      · rw [hfθ_s]; simp
    simp only [ψ, ψ', phase', star_smul, dotProduct_add, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hψraw_dot1 s hs, mul_one, hdot_raw]
    ring
  -- Ground state and uniqueness on [0, 1]
  have hgs : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      parentPathHam word (wordResourceProj word) s *ᵥ ψ s = 0 := by
    intro s hs
    have h1 := (parentPathHam_ground_unique word hket hQ0 (hS_unit s hs)).1
    simp only [ψ, ψ_raw, Matrix.mulVec_smul]
    change (phase s) • ((invN s : ℂ) • (parentPathHam word (wordResourceProj word) s *ᵥ (parentPathSim word s *ᵥ Φ₀))) = 0
    rw [h1, smul_zero, smul_zero]
  have hunique : ∀ s ∈ Set.uIcc (0 : ℝ) 1, ∀ w : FockBasis Λ k₀ → ℂ,
      parentPathHam word (wordResourceProj word) s *ᵥ w = 0 → ∃ c : ℂ, w = c • ψ s := by
    intro s hs w hw
    obtain ⟨c, hc⟩ := (parentPathHam_ground_unique word hket hQ0 (hS_unit s hs)).2 w hw
    have hp_ne : phase s ≠ 0 := Complex.exp_ne_zero _
    have hn_ne : (invN s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt (hv_pos s hs)))
    refine ⟨c * (phase s * (invN s : ℂ))⁻¹, ?_⟩
    simp only [ψ, ψ_raw, smul_smul, hc]
    congr 1; field_simp [hp_ne, hn_ne]
  -- Differentiate H(r) *ᵥ ψ(r) = 0 on an open neighborhood of s ∈ [0, 1]!
  have hdiff_gs : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      parentPathHam word (wordResourceProj word) s *ᵥ ψ' s =
        -(parentPathHamDeriv word s *ᵥ ψ s) := by
    intro s hs
    -- Let H_loc(r) = ∑ i, wordTermH word i r. On an open ball around s, S(r) is invertible
    -- and H_loc(r) *ᵥ (S(r) *ᵥ Φ₀) = 0, hence H_loc(r) *ᵥ ψ(r) = 0!
    -- Even cleaner: differentiate r ↦ wordTermH word i r *ᵥ ψ r at s for each i, using
    -- wordTermH word i r *ᵥ ψ r = 0 on a neighborhood of s (where wordSi word i r is invertible)!
    have hHloc_deriv : HasDerivAt (fun r => ∑ i : Fin word.numResources, wordTermH word i r)
        (parentPathHamDeriv word s) s :=
      HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hHi_deriv i s hs
    -- Show ∀ᶠ r in nhds s, (∑ i, wordTermH word i r) *ᵥ ψ r = 0
    have hS_cont : Continuous (parentPathSim word) :=
      continuous_iff_continuousAt.mpr fun r => (hS_deriv r).continuousAt
    have hnbhd : ∀ᶠ r in nhds s, IsUnit (parentPathSim word r).det ∧
        ∀ i : Fin word.numResources, IsUnit (wordSi word i r).det := by
      have h1 : ∀ᶠ r in nhds s, IsUnit (parentPathSim word r).det :=
        isUnit_eventually_of_continuousAt hS_cont.continuousAt (hS_unit s hs)
      have h2 : ∀ i : Fin word.numResources, ∀ᶠ r in nhds s, IsUnit (wordSi word i r).det := by
        intro i
        have hSi_c : Continuous (wordSi word i) := by
          have hfc : ∀ l : List (Fin word.numTiles),
              Continuous (fun r : ℝ => l.foldr (fun v acc => (1 + (r : ℂ) • (word.tileFilter v - 1)) * acc) 1) := by
            intro l; induction l with
            | nil => exact continuous_const
            | cons v tl ih =>
              exact (continuous_const.add ((Complex.continuous_ofReal).smul continuous_const)).mul ih
          exact hfc _
        have hSi_u : IsUnit (wordSi word i s).det := by
          have hSv_u : ∀ v : Fin word.numTiles, IsUnit (1 + (s : ℂ) • (word.tileFilter v - 1)).det := by
            intro v
            rw [Set.uIcc_of_le zero_le_one] at hs
            have hnorm : opNorm ((s : ℂ) • (word.tileFilter v - 1)) < 1 := by
              change ‖(s : ℂ) • (word.tileFilter v - 1)‖ < 1
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
              calc s * opNorm (word.tileFilter v - 1)
                  ≤ 1 * word.epsLoc := mul_le_mul hs.2 (word.hTileClose v) (opNorm_nonneg _) zero_le_one
                _ < 1 := by linarith [word.hEpsLoc_lt_one]
            exact (isUnit_and_inv_sub_one_le hnorm).1
          have hfu : ∀ l : List (Fin word.numTiles),
              IsUnit (l.foldr (fun v acc => (1 + (s : ℂ) • (word.tileFilter v - 1)) * acc) 1).det := by
            intro l; induction l with
            | nil => simp
            | cons v tl ih => simp only [List.foldr_cons, Matrix.det_mul]; exact (hSv_u v).mul ih
          exact hfu _
        exact isUnit_eventually_of_continuousAt hSi_c.continuousAt hSi_u
      exact h1.and (Filter.eventually_all.mpr h2)
    -- At any r where all wordSi i r and parentPathSim r are invertible, wordD i r *ᵥ (parentPathSim r *ᵥ Φ₀) = 0
    have hzero_nbhd : ∀ᶠ r in nhds s, (∑ i : Fin word.numResources, wordTermH word i r) *ᵥ ψ r = 0 := by
      filter_upwards [hnbhd] with r ⟨_, hSi_u⟩
      simp only [ψ, ψ_raw, Matrix.mulVec_smul, Matrix.sum_mulVec]
      have hterm0 : ∀ i : Fin word.numResources, wordTermH word i r *ᵥ (parentPathSim word r *ᵥ Φ₀) = 0 := by
        intro i
        -- Split parentPathSim r = wordSi i r * Sout r where Sout r commutes with Q i
        let Sv_r : Fin word.numTiles → ClOp Λ k₀ := fun w => 1 + (r : ℂ) • (word.tileFilter w - 1)
        have hSv_e : ∀ w, IsParityEven (Sv_r w) := fun w =>
          isParityEven_add isParityEven_one (isParityEven_smul _ (isParityEven_sub (word.hTileEven w) isParityEven_one))
        have hSv_s : ∀ w, IsFermSupportedOn (word.tileRegion w) (Sv_r w) := fun w =>
          isFermSupportedOn_add (isFermSupportedOn_one _)
            (isFermSupportedOn_smul _ (isFermSupportedOn_sub (word.hTileSupp w) (isFermSupportedOn_one _)))
        have hSv_c : ∀ w₁ w₂, Sv_r w₁ * Sv_r w₂ = Sv_r w₂ * Sv_r w₁ := fun w₁ w₂ => by
          by_cases h : w₁ = w₂
          · subst h; rfl
          · exact lemma_C_2_part1_disjoint_even_comm _ _ _ _ (word.hTileDisj w₁ w₂ h)
              (hSv_s w₁) (hSv_e w₁) (hSv_s w₂) (hSv_e w₂)
        let p : Fin word.numTiles → Bool := fun w => decide (¬ Disjoint (word.resRegion i) (word.tileRegion w))
        have hsp : ∀ l : List (Fin word.numTiles),
            l.foldr (fun w acc => Sv_r w * acc) 1 =
            (l.filter p).foldr (fun w acc => Sv_r w * acc) 1 *
            (l.filter fun w => !p w).foldr (fun w acc => Sv_r w * acc) 1 := by
          intro l; induction l with
          | nil => simp
          | cons w tl ih =>
            simp only [List.foldr_cons, List.filter_cons]
            cases hp : p w
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.foldr_cons, ih]
              have hcp : ∀ m : List (Fin word.numTiles),
                  Sv_r w * m.foldr (fun u acc => Sv_r u * acc) 1 =
                  m.foldr (fun u acc => Sv_r u * acc) 1 * Sv_r w := by
                intro m; induction m with
                | nil => simp
                | cons u ms ihm =>
                  simp only [List.foldr_cons, ← Matrix.mul_assoc, hSv_c w u]; rw [Matrix.mul_assoc, ihm, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc, hcp, Matrix.mul_assoc]
            · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.foldr_cons, ih, Matrix.mul_assoc]
        let Sout := ((List.finRange word.numTiles).filter fun w => !p w).foldr (fun w acc => Sv_r w * acc) 1
        have hS_eq : parentPathSim word r = wordSi word i r * Sout := hsp _
        have hSout_comm : wordResourceProj word i * Sout = Sout * wordResourceProj word i := by
          have hcl : ∀ l : List (Fin word.numTiles),
              (∀ w ∈ l, Disjoint (word.resRegion i) (word.tileRegion w)) →
              wordResourceProj word i * l.foldr (fun w acc => Sv_r w * acc) 1 =
              l.foldr (fun w acc => Sv_r w * acc) 1 * wordResourceProj word i := by
            intro l hl; induction l with
            | nil => simp
            | cons w tl ih =>
              simp only [List.foldr_cons]
              have h1 := lemma_C_2_part1_disjoint_even_comm _ _ _ _ (hl w List.mem_cons_self)
                (hQ_props i).2.1 (hQ_props i).1 (hSv_s w) (hSv_e w)
              rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, ih fun u hu => hl u (List.mem_cons_of_mem _ hu),
                Matrix.mul_assoc]
          apply hcl; intro w hw
          have hnv := (List.mem_filter.mp hw).2
          simp only [p, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hnv; exact hnv
        have hDi0 : wordD word i r *ᵥ (parentPathSim word r *ᵥ Φ₀) = 0 := by
          rw [hS_eq]
          simp only [wordD, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (wordSi word i r)⁻¹ (wordSi word i r),
            Matrix.nonsing_inv_mul _ (hSi_u i), Matrix.one_mul, hSout_comm,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ0 i, Matrix.mulVec_zero,
            Matrix.mulVec_zero]
        simp only [wordTermH, ← Matrix.mulVec_mulVec, hDi0, Matrix.mulVec_zero]
      rw [Finset.sum_eq_zero fun i _ => hterm0 i, smul_zero, smul_zero]
    -- Product rule for H_loc(r) *ᵥ ψ(r) at s
    have hprod_deriv : HasDerivAt (fun r => (∑ i : Fin word.numResources, wordTermH word i r) *ᵥ ψ r)
        (parentPathHamDeriv word s *ᵥ ψ s +
          (∑ i : Fin word.numResources, wordTermH word i s) *ᵥ ψ' s) s := by
      rw [hasDerivAt_pi]; intro σ
      have hsum : (fun r => ((∑ i : Fin word.numResources, wordTermH word i r) *ᵥ ψ r) σ) =
          fun r => ∑ τ, (∑ i : Fin word.numResources, wordTermH word i r) σ τ * ψ r τ := by
        ext r; simp [Matrix.mulVec, dotProduct]
      rw [hsum]
      have hterm : ∀ τ, HasDerivAt
          (fun r => (∑ i : Fin word.numResources, wordTermH word i r) σ τ * ψ r τ)
          (parentPathHamDeriv word s σ τ * ψ s τ +
            (∑ i : Fin word.numResources, wordTermH word i s) σ τ * ψ' s τ) s := by
        intro τ
        let eval_στ : ClOp Λ k₀ →L[ℝ] ℂ :=
          { toFun := fun M => M σ τ
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            cont := (continuous_apply τ).comp (continuous_apply σ) }
        exact (eval_στ.hasFDerivAt.comp_hasDerivAt s hHloc_deriv).mul ((hasDerivAt_pi.mp (hψ_deriv s hs)) τ)
      convert HasDerivAt.fun_sum (u := Finset.univ) fun τ _ => hterm τ using 1
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
    have hzero_deriv : HasDerivAt (fun r => (∑ i : Fin word.numResources, wordTermH word i r) *ᵥ ψ r) 0 s :=
      (hasDerivAt_const s (0 : FockBasis Λ k₀ → ℂ)).congr_of_eventuallyEq hzero_nbhd
    have heq0 := hprod_deriv.unique hzero_deriv
    rw [← hH_sum s hs] at heq0
    exact eq_neg_of_add_eq_zero_right heq0
  -- Check endpoints ketBra (ψ 0) (ψ 0) = wordInitPureState word and ketBra (ψ 1) (ψ 1) = wordFilteredState word
  have hket0 : ketBra (ψ 0) (ψ 0) = wordInitPureState word := by
    have hS0 : parentPathSim word 0 = 1 := by
      have hf0 : ∀ l : List (Fin word.numTiles),
          l.foldr (fun v acc => (1 + ((0 : ℝ) : ℂ) • (word.tileFilter v - 1)) * acc) 1 = 1 := by
        intro l; induction l with
        | nil => rfl
        | cons v tl _ => simp
      exact hf0 _
    have hv0 : v 0 = Φ₀ := by simp [v, hS0]
    have hinvN0 : invN 0 = 1 := by simp [invN, hv0, hΦ₀_norm]
    have hθ0 : θ 0 = 0 := intervalIntegral.integral_same
    have hp0 : phase 0 = 1 := by simp [phase, hθ0]
    have hψ0 : ψ 0 = Φ₀ := by simp [ψ, ψ_raw, hp0, hinvN0, hv0]
    rw [hψ0, hket]
  have hket1 : ketBra (ψ 1) (ψ 1) = wordFilteredState word := by
    have h1_mem : (1 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := Set.right_mem_uIcc
    have hv1_pos := hv_pos 1 h1_mem
    have hS1 : parentPathSim word 1 * wordInitPureState word * (parentPathSim word 1)ᴴ =
        ketBra (v 1) (v 1) := by
      rw [hket, mat_mul_ketBra_mul_conj]
    have htr1 : (ketBra (v 1) (v 1)).trace = ((vecNorm (v 1) ^ 2 : ℝ) : ℂ) := by
      rw [trace_ketBra]
      have h : star (v 1) ⬝ᵥ v 1 = ∑ σ, ((‖v 1 σ‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def]
        apply Finset.sum_congr rfl; intro σ _; rw [Complex.conj_mul']; push_cast; rfl
      rw [h, ← Complex.ofReal_sum, ← vecNorm_sq]
    unfold wordFilteredState
    dsimp only
    rw [hS1, htr1]
    ext σ τ
    simp only [ketBra, ψ, ψ_raw, Pi.smul_apply, smul_eq_mul, map_mul, Matrix.smul_apply,
      invN, RCLike.star_def, Complex.conj_ofReal]
    have hp1 : phase 1 * (starRingEnd ℂ) (phase 1) = 1 := by
      rw [mul_comm]; simpa [RCLike.star_def] using hphase_star_mul 1
    have hinv2 : ((vecNorm (v 1))⁻¹ : ℂ) * ((vecNorm (v 1))⁻¹ : ℂ) = (((vecNorm (v 1) ^ 2 : ℝ) : ℂ))⁻¹ := by
      push_cast; rw [sq, mul_inv]
    have hrearr :
        phase 1 * (((vecNorm (v 1))⁻¹ : ℂ) * v 1 σ) *
          ((starRingEnd ℂ) (phase 1) * (((vecNorm (v 1))⁻¹ : ℂ) * (starRingEnd ℂ) (v 1 τ))) =
        (phase 1 * (starRingEnd ℂ) (phase 1)) * (((vecNorm (v 1))⁻¹ : ℂ) * ((vecNorm (v 1))⁻¹ : ℂ)) *
          (v 1 σ * (starRingEnd ℂ) (v 1 τ)) := by ring
    rw [Complex.ofReal_inv, hrearr, hp1, one_mul, hinv2]
  exact ⟨ψ, ψ', hket0, hket1, hψ_norm, hψ_deriv, hψ'_cont, hpt, hgs, hunique, hdiff_gs⟩

/-! ## 5. Packaging `parentPathHam` as `LocalEvenFermHam` and CAR-localized Spectral Flow -/

/-- Package `parentPathHam word (wordResourceProj word) s` (`s ∈ [0, 1]`) as a `LocalEvenFermHam`
with range `3 * word.diamBound` and site bound `4 * (1 + (2 * word.diamBound + 1)^2)`. -/
noncomputable def wordLocalHam {Λ : Finset Site} {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (word : RetainedPercolationWord Λ k₀)
    (hSmall : (word.maxDeg : ℝ) ^ 3 * word.epsLoc ≤ (1 : ℝ) / 100)
    (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
    LocalEvenFermHam Λ k₀ (3 * word.diamBound)
      (4 * (1 + (2 * (word.diamBound : ℝ) + 1) ^ 2)) :=
    { hk₀ := hk₀
      hJ := by positivity
      h := fun X => ∑ i ∈ Finset.univ.filter (fun i : Fin word.numResources => wordSuppD word i = X),
        wordTermH word i s
      h_supp := fun X => Submodule.sum_mem _ fun i hi => by
        rw [← (Finset.mem_filter.mp hi).2]
        exact ((wordTermH_and_deriv_props word hSmall).2.2.2.2.1 i s hs).2.2.1
      h_sub := fun X hX => by
        by_contra hns
        apply hX
        apply Finset.sum_eq_zero; intro i hi
        exact absurd ((Finset.mem_filter.mp hi).2 ▸ (wordSuppD_sub_and_diam word i).1) hns
      h_diam := fun X hX => by
        by_contra hnd
        apply hX
        apply Finset.sum_eq_zero; intro i hi
        exact absurd ((Finset.mem_filter.mp hi).2 ▸ (wordSuppD_sub_and_diam word i).2) hnd
      h_herm := fun X => by
        simp only [Matrix.IsHermitian, Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun i _ => ((wordTermH_and_deriv_props word hSmall).2.2.2.2.1 i s hs).1.eq
      h_even := fun X => isParityEven_sum _ _ fun i _ => ((wordTermH_and_deriv_props word hSmall).2.2.2.2.1 i s hs).2.1
      h_bound := fun x _ => by
        have hle1 : ∑ X ∈ Λ.powerset.filter (fun X => x ∈ X),
            opNorm (∑ i ∈ Finset.univ.filter (fun i => wordSuppD word i = X), wordTermH word i s) ≤
            ∑ X ∈ Λ.powerset.filter (fun X => x ∈ X),
              ∑ i ∈ Finset.univ.filter (fun i => wordSuppD word i = X), opNorm (wordTermH word i s) :=
          Finset.sum_le_sum fun X _ => norm_sum_le _ _
        have hfiber :
            ∑ X ∈ Λ.powerset.filter (fun X => x ∈ X),
              ∑ i ∈ Finset.univ.filter (fun i => wordSuppD word i = X), opNorm (wordTermH word i s) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin word.numResources => x ∈ wordSuppD word i),
              opNorm (wordTermH word i s) := by
          rw [← Finset.sum_biUnion]
          · congr 1; ext i
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨X, ⟨_, hxX⟩, rfl⟩; exact hxX
            · intro hxi; exact ⟨wordSuppD word i, ⟨(wordSuppD_sub_and_diam word i).1, hxi⟩, rfl⟩
          · intro X _ Y _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro i hiX hiY
            exact hne ((Finset.mem_filter.mp hiX).2.symm.trans (Finset.mem_filter.mp hiY).2)
        have hcard : ((Finset.univ.filter fun i : Fin word.numResources => x ∈ wordSuppD word i).card : ℝ) ≤
            1 + (2 * (word.diamBound : ℝ) + 1) ^ 2 := by
          exact_mod_cast card_wordSuppD_contains_le word x
        calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin word.numResources => x ∈ wordSuppD word i),
              opNorm (wordTermH word i s) := by rwa [← hfiber]
          _ ≤ ∑ _ ∈ Finset.univ.filter (fun i : Fin word.numResources => x ∈ wordSuppD word i), (4 : ℝ) :=
              Finset.sum_le_sum fun i _ => ((wordTermH_and_deriv_props word hSmall).2.2.2.2.1 i s hs).2.2.2
          _ = ((Finset.univ.filter fun i : Fin word.numResources => x ∈ wordSuppD word i).card : ℝ) * 4 := by
              simp
          _ ≤ (1 + (2 * (word.diamBound : ℝ) + 1) ^ 2) * 4 := by gcongr
          _ = 4 * (1 + (2 * (word.diamBound : ℝ) + 1) ^ 2) := by ring }

lemma wordLocalHam_H {Λ : Finset Site} {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (word : RetainedPercolationWord Λ k₀)
    (hSmall : (word.maxDeg : ℝ) ^ 3 * word.epsLoc ≤ (1 : ℝ) / 100)
    (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
    (wordLocalHam hk₀ word hSmall s hs).H = parentPathHam word (wordResourceProj word) s := by
  rw [(wordTermH_and_deriv_props word hSmall).1 s hs]
  unfold LocalEvenFermHam.H wordLocalHam
  dsimp only
  rw [← Finset.sum_biUnion]
  · congr 1; ext i
    simp only [Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact ⟨wordSuppD word i, (wordSuppD_sub_and_diam word i).1, rfl⟩
  · intro X _ Y _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro i hiX hiY
    exact hne ((Finset.mem_filter.mp hiX).2.symm.trans (Finset.mem_filter.mp hiY).2)

/-- Ball of radius `l_loc * (3 * diamBound)` around `wordSuppD word i` inside `Λ`. -/
def wordFlowBall {Λ : Finset Site} {k₀ : ℕ} (word : RetainedPercolationWord Λ k₀)
    (l_loc : ℕ) (i : Fin word.numResources) : Finset Site :=
  Λ.filter fun x => ∃ y ∈ wordSuppD word i, l1Dist x y ≤ l_loc * (3 * word.diamBound)

lemma wordFlowBall_sub_and_diam {Λ : Finset Site} {k₀ : ℕ} (word : RetainedPercolationWord Λ k₀)
    (l_loc : ℕ) (i : Fin word.numResources) :
    wordFlowBall word l_loc i ⊆ Λ ∧
    l1Diam (wordFlowBall word l_loc i) ≤ (2 * l_loc + 1) * (3 * word.diamBound) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  rw [l1Diam_le_iff]
  intro x hx y hy
  obtain ⟨a, ha, hxa⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨b, hb, hyb⟩ := (Finset.mem_filter.mp hy).2
  have hab : l1Dist a b ≤ 3 * word.diamBound :=
    le_trans (l1Dist_le_l1Diam ha hb) (wordSuppD_sub_and_diam word i).2
  have hby : l1Dist b y ≤ l_loc * (3 * word.diamBound) := by rwa [l1Dist_symm]
  calc l1Dist x y ≤ l1Dist x a + l1Dist a y := l1Dist_triangle x a y
    _ ≤ l1Dist x a + (l1Dist a b + l1Dist b y) := Nat.add_le_add_left (l1Dist_triangle a b y) _
    _ ≤ l_loc * (3 * word.diamBound) + (3 * word.diamBound + l_loc * (3 * word.diamBound)) := by omega
    _ = (2 * l_loc + 1) * (3 * word.diamBound) := by ring

lemma wordLocalHam_interact_dist {Λ : Finset Site} {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (word : RetainedPercolationWord Λ k₀)
    (hSmall : (word.maxDeg : ℝ) ^ 3 * word.epsLoc ≤ (1 : ℝ) / 100)
    (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) 1) (l_loc : ℕ) (i : Fin word.numResources) :
    ∀ k < l_loc, ∀ x ∈ Λ \ wordFlowBall word l_loc i,
      ¬ (wordLocalHam hk₀ word hSmall s hs).InteractReachable (wordSuppD word i) k x := by
  have hreach_dist : ∀ k x,
      (wordLocalHam hk₀ word hSmall s hs).InteractReachable (wordSuppD word i) k x →
      ∃ y ∈ wordSuppD word i, l1Dist x y ≤ k * (3 * word.diamBound) := by
    intro k x hr
    induction hr with
    | base hx => exact ⟨_, hx, by rw [l1Dist_self]; exact Nat.zero_le _⟩
    | @step k' x' y' X _ hX hxa hxb ih =>
      obtain ⟨y, hy, hdist⟩ := ih
      have hdx : l1Dist y' x' ≤ 3 * word.diamBound :=
        le_trans (l1Dist_le_l1Diam hxb hxa) ((wordLocalHam hk₀ word hSmall s hs).h_diam X hX)
      refine ⟨y, hy, le_trans (l1Dist_triangle y' x' y) ?_⟩
      calc l1Dist y' x' + l1Dist x' y ≤ 3 * word.diamBound + k' * (3 * word.diamBound) := Nat.add_le_add hdx hdist
        _ = (k' + 1) * (3 * word.diamBound) := by ring
  intro k hk x hx hr
  obtain ⟨hxΛ, hxnot⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨y, hy, hdist⟩ := hreach_dist k x hr
  apply hxnot
  exact Finset.mem_filter.mpr ⟨hxΛ, y, hy, le_trans hdist (Nat.mul_le_mul_right _ (le_of_lt hk))⟩

/-- For any site `x ∈ Λ`, at most `(6 * l_loc * diamBound + 1)^2 * (1 + (2 * diamBound + 1)^2)`
resources have `x ∈ wordFlowBall word l_loc i`. -/
lemma card_wordFlowBall_contains_le {Λ : Finset Site} {k₀ : ℕ}
    (word : RetainedPercolationWord Λ k₀) (l_loc : ℕ) (x : Site) :
    (Finset.univ.filter fun i : Fin word.numResources => x ∈ wordFlowBall word l_loc i).card ≤
      (2 * (l_loc * (3 * word.diamBound)) + 1) ^ 2 * (1 + (2 * word.diamBound + 1) ^ 2) := by
  let R := l_loc * (3 * word.diamBound)
  let ball := l1Ball Λ R x
  have hsub : (Finset.univ.filter fun i : Fin word.numResources => x ∈ wordFlowBall word l_loc i) ⊆
      ball.biUnion (fun y => Finset.univ.filter fun i : Fin word.numResources => y ∈ wordSuppD word i) := by
    intro i hi
    obtain ⟨_, y, hyD, hdist⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hi).2
    have hyΛ : y ∈ Λ := (wordSuppD_sub_and_diam word i).1 hyD
    exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨hyΛ, hdist⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyD⟩⟩
  calc _ ≤ (ball.biUnion fun y => Finset.univ.filter fun i => y ∈ wordSuppD word i).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ y ∈ ball, (Finset.univ.filter fun i : Fin word.numResources => y ∈ wordSuppD word i).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ ball, (1 + (2 * word.diamBound + 1) ^ 2) :=
        Finset.sum_le_sum fun y _ => card_wordSuppD_contains_le word y
    _ = ball.card * (1 + (2 * word.diamBound + 1) ^ 2) := by simp
    _ ≤ (2 * R + 1) ^ 2 * (1 + (2 * word.diamBound + 1) ^ 2) :=
        Nat.mul_le_mul_right _ (card_l1Ball_le Λ R x)

/-- Continuity of `x ↦ ∫ t in a..b, F (x, t)` for any continuous `F : X × ℝ → E` on a metric space `X`. -/
lemma continuous_parametric_int_fixed {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : X × ℝ → E} (hF : Continuous F) (a b : ℝ) :
    Continuous (fun x : X => ∫ t in a..b, F (x, t)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := |b - a| + 1
  have hM : 0 < M := by positivity
  -- Compact box: closedBall x₀ 1 × uIcc a b; actually use compactness of uIcc a b via Tube Lemma!
  have hcomp : IsCompact (Set.uIcc a b) := isCompact_uIcc
  have huc : ∀ t ∈ Set.uIcc a b, ∃ δ > 0, ∀ p : X × ℝ,
      dist p (x₀, t) < δ → ‖F p - F (x₀, t)‖ < ε / (2 * M) := by
    intro t _
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := (x₀, t)))
      (ε / (2 * M)) (by positivity)
    exact ⟨δ, hδ, fun p hp => by rw [← dist_eq_norm]; exact hball hp⟩
  -- Cover uIcc a b by finitely many open balls of radius δ_t / 2
  choose δ hδ_pos hδ_bd using fun t : Set.uIcc a b => huc t.1 t.2
  have hcover : Set.uIcc a b ⊆ ⋃ t : Set.uIcc a b, Metric.ball t.1 (δ t / 2) := fun t ht =>
    Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (by have := hδ_pos ⟨t, ht⟩; positivity)⟩
  obtain ⟨S, hScover⟩ := hcomp.elim_finite_subcover (fun t : Set.uIcc a b => Metric.ball t.1 (δ t / 2))
    (fun _ => Metric.isOpen_ball) hcover
  let δ₀ : ℝ := S.inf' (by
    by_contra hemp
    have h0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    rw [h0] at hScover
    have ha : a ∈ Set.uIcc a b := Set.left_mem_uIcc
    simpa using hScover ha) (fun t => δ t / 2)
  have hδ₀ : 0 < δ₀ := by
    rw [Finset.lt_inf'_iff]; intro t _; have := hδ_pos t; positivity
  refine ⟨δ₀, hδ₀, fun x hx => ?_⟩
  have hpt : ∀ t ∈ Set.uIcc a b, ‖F (x, t) - F (x₀, t)‖ ≤ ε / M := by
    intro t ht
    obtain ⟨u, huS, htu⟩ := Set.mem_iUnion₂.mp (hScover ht)
    have hδu : δ₀ ≤ δ u / 2 := Finset.inf'_le (fun t => δ t / 2) huS
    have hx_lt : dist x x₀ < δ u / 2 := lt_of_lt_of_le hx hδu
    have ht_lt : dist t u.1 < δ u / 2 := Metric.mem_ball.mp htu
    have h1 : ‖F (x, t) - F (x₀, u.1)‖ < ε / (2 * M) := by
      apply hδ_bd u (x, t)
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by linarith [hδ_pos u], by linarith [hδ_pos u]⟩
    have h2 : ‖F (x₀, t) - F (x₀, u.1)‖ < ε / (2 * M) := by
      apply hδ_bd u (x₀, t)
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by rw [dist_self]; exact hδ_pos u, by linarith [hδ_pos u]⟩
    have htri : ‖F (x, t) - F (x₀, t)‖ ≤ ‖F (x, t) - F (x₀, u.1)‖ + ‖F (x₀, t) - F (x₀, u.1)‖ := by
      have : F (x, t) - F (x₀, t) = (F (x, t) - F (x₀, u.1)) - (F (x₀, t) - F (x₀, u.1)) := by abel
      rw [this]; exact norm_sub_le _ _
    have hhalf : ε / (2 * M) + ε / (2 * M) = ε / M := by field_simp [ne_of_gt hM]; ring
    linarith
  have hint_x : IntervalIntegrable (fun t => F (x, t)) MeasureTheory.volume a b :=
    (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  have hint_x0 : IntervalIntegrable (fun t => F (x₀, t)) MeasureTheory.volume a b :=
    (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_x hint_x0]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / M) fun t ht =>
    hpt t (Set.uIoc_subset_uIcc ht)
  have hstrict : ε / M * |b - a| < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hM]
    have : |b - a| < M := by simp only [M]; linarith
    nlinarith
  exact lt_of_le_of_lt hbd hstrict

/-- Continuity of `s ↦ hwSpectralFlowTrunc σ T (H s) (H' s)` for continuous `H, H'`. -/
lemma continuous_hwSpectralFlowTrunc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ T : ℝ) {H H' : ℝ → Matrix ι ι ℂ} (hH : Continuous H) (hH' : Continuous H') :
    Continuous (fun s => hwSpectralFlowTrunc σ T (H s) (H' s)) := by
  have hmatExp : Continuous (fun p : ℝ × ℝ => matExp ((Complex.I * (p.2 : ℂ)) • H p.1)) := by
    have hlin : Continuous (fun p : ℝ × ℝ => (Complex.I * (p.2 : ℂ)) • H p.1) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).smul (hH.comp continuous_fst)
    have hexp_c : Continuous (matExp : Matrix ι ι ℂ → Matrix ι ι ℂ) := by
      rw [continuous_iff_continuousAt]
      intro A₀
      let R : ℝ := ‖A₀‖ + 1
      have hR : 0 ≤ R := by positivity
      have hball : Metric.ball A₀ 1 ∈ nhds A₀ := Metric.ball_mem_nhds A₀ zero_lt_one
      have hterm_c : ∀ k : ℕ, Continuous (fun A : Matrix ι ι ℂ => ((k.factorial : ℂ)⁻¹) • A ^ k) :=
        fun k => (continuous_pow k).const_smul ((k.factorial : ℂ)⁻¹)
      have htsum_eq : (matExp : Matrix ι ι ℂ → Matrix ι ι ℂ) =
          fun A => ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • A ^ k := by
        funext A
        unfold matExp
        rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      have hcont_on : ContinuousOn (fun A : Matrix ι ι ℂ => ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • A ^ k)
          (Metric.ball A₀ 1) := by
        refine continuousOn_tsum (u := fun k : ℕ => R ^ k / (k.factorial : ℝ))
          (fun k => (hterm_c k).continuousOn) (Real.summable_pow_div_factorial R) ?_
        intro k A hA
        have hAnorm : ‖A‖ ≤ R := by
          have h1 : ‖A - A₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hA
          have h2 : ‖A‖ ≤ ‖A - A₀‖ + ‖A₀‖ := by
            have := norm_add_le (A - A₀) A₀; simpa [sub_add_cancel] using this
          simp only [R]; linarith
        rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
        have hpow : ‖A ^ k‖ ≤ R ^ k := by
          induction k with
          | zero => rw [pow_zero, pow_zero]; exact opNorm_one_le (ι := ι)
          | succ m ih =>
            rw [pow_succ, pow_succ]
            exact le_trans (opNorm_mul_le _ _)
              (mul_le_mul ih hAnorm (norm_nonneg _) (pow_nonneg hR m))
        exact div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
      rw [htsum_eq]
      exact hcont_on.continuousAt hball
    exact hexp_c.comp hlin
  let G : (ℝ × ℝ) × ℝ → Matrix ι ι ℂ := fun q =>
    matExp ((Complex.I * ((q.1.2 * q.2 : ℝ) : ℂ)) • H q.1.1) * H' q.1.1 *
    (matExp ((Complex.I * ((q.1.2 * q.2 : ℝ) : ℂ)) • H q.1.1))ᴴ
  have hG : Continuous G := by
    have harg : Continuous (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2 * q.2)) :=
      (continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).mul continuous_snd)
    have ha : Continuous (fun q : (ℝ × ℝ) × ℝ => matExp ((Complex.I * ((q.1.2 * q.2 : ℝ) : ℂ)) • H q.1.1)) :=
      hmatExp.comp harg
    have hb : Continuous (fun q : (ℝ × ℝ) × ℝ => H' q.1.1) :=
      hH'.comp (continuous_fst.comp continuous_fst)
    exact (ha.mul hb).mul (continuous_star.comp ha)
  have hprim_unit : Continuous (fun p : ℝ × ℝ => ∫ v in (0 : ℝ)..1, G (p, v)) :=
    continuous_parametric_int_fixed hG 0 1
  have hprim : Continuous (fun p : ℝ × ℝ =>
      ∫ u in (0 : ℝ)..p.2, matExp ((Complex.I * (u : ℂ)) • H p.1) * H' p.1 *
        (matExp ((Complex.I * (u : ℂ)) • H p.1))ᴴ) := by
    have heq : (fun p : ℝ × ℝ => ∫ u in (0 : ℝ)..p.2,
        matExp ((Complex.I * (u : ℂ)) • H p.1) * H' p.1 *
        (matExp ((Complex.I * (u : ℂ)) • H p.1))ᴴ) =
        fun p : ℝ × ℝ => p.2 • ∫ v in (0 : ℝ)..1, G (p, v) := by
      ext p i j
      by_cases hp : p.2 = 0
      · simp [hp]
      · have hsub := intervalIntegral.integral_comp_mul_left
          (f := fun u : ℝ => matExp ((Complex.I * (u : ℂ)) • H p.1) * H' p.1 *
            (matExp ((Complex.I * (u : ℂ)) • H p.1))ᴴ) (a := (0 : ℝ)) (b := 1) hp
        simp only [mul_zero, mul_one] at hsub
        have hmul := congrArg (p.2 • ·) hsub
        rw [smul_smul, mul_inv_cancel₀ hp, one_smul] at hmul
        exact congrFun (congrFun hmul.symm i) j
    rw [heq]
    exact continuous_snd.smul hprim_unit
  have hout : Continuous (fun p : ℝ × ℝ =>
      (gaussianDensity σ p.2 : ℂ) •
        ∫ u in (0 : ℝ)..p.2, matExp ((Complex.I * (u : ℂ)) • H p.1) * H' p.1 *
          (matExp ((Complex.I * (u : ℂ)) • H p.1))ᴴ) :=
    (Complex.continuous_ofReal.comp ((continuous_gaussianDensity σ).comp continuous_snd)).smul hprim
  exact continuous_parametric_int_fixed hout (-T) T

/-- Linearity of `hwSpectralFlowTrunc` in `H'`. -/
lemma hwSpectralFlowTrunc_sum_right {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (σ T : ℝ) (H : Matrix ι ι ℂ) (s : Finset α) (f : α → Matrix ι ι ℂ) :
    hwSpectralFlowTrunc σ T H (∑ i ∈ s, f i) = ∑ i ∈ s, hwSpectralFlowTrunc σ T H (f i) := by
  classical
  have hUcont := continuous_matExp_i_smul H
  have hinner_c : ∀ A : Matrix ι ι ℂ, Continuous (fun u : ℝ =>
      matExp ((Complex.I * (u : ℂ)) • H) * A * (matExp ((Complex.I * (u : ℂ)) • H))ᴴ) :=
    fun A => (hUcont.mul continuous_const).mul (continuous_star.comp hUcont)
  have hout_c : ∀ A : Matrix ι ι ℂ, Continuous (fun t : ℝ => (gaussianDensity σ t : ℂ) •
      ∫ u in (0 : ℝ)..t, matExp ((Complex.I * (u : ℂ)) • H) * A *
        (matExp ((Complex.I * (u : ℂ)) • H))ᴴ) :=
    fun A => (Complex.continuous_ofReal.comp (continuous_gaussianDensity σ)).smul
      (intervalIntegral.continuous_primitive (fun a b => (hinner_c A).intervalIntegrable a b) 0)
  induction s using Finset.induction_on with
  | empty =>
    simp [hwSpectralFlowTrunc]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    unfold hwSpectralFlowTrunc
    rw [← intervalIntegral.integral_add ((hout_c (f a)).intervalIntegrable (-T) T)
      ((hout_c (∑ i ∈ t, f i)).intervalIntegrable (-T) T)]
    apply intervalIntegral.integral_congr; intro r _
    dsimp only
    rw [← smul_add, ← intervalIntegral.integral_add ((hinner_c (f a)).intervalIntegrable 0 r)
      ((hinner_c (∑ i ∈ t, f i)).intervalIntegrable 0 r)]
    congr 1; apply intervalIntegral.integral_congr; intro u _
    simp only [Matrix.mul_add, Matrix.add_mul]

/-- `hwSpectralFlowTrunc` preserves `IsParityEven` when `H` and `H'` are parity-even. -/
lemma hwSpectralFlowTrunc_isParityEven {Λ : Finset Site} {k₀ : ℕ}
    (σ T : ℝ) {H H' : ClOp Λ k₀} (hH : IsParityEven H) (hH' : IsParityEven H') :
    IsParityEven (hwSpectralFlowTrunc σ T H H') := by
  let L : ClOp Λ k₀ →L[ℝ] ClOp Λ k₀ :=
    { toFun := fun X => parityOp * X
      map_add' := fun A B => Matrix.mul_add _ A B
      map_smul' := fun r A => by simp
      cont := continuous_const.mul continuous_id }
  let R : ClOp Λ k₀ →L[ℝ] ClOp Λ k₀ :=
    { toFun := fun X => X * parityOp
      map_add' := fun A B => Matrix.add_mul A B _
      map_smul' := fun r A => by simp
      cont := continuous_id.mul continuous_const }
  have hUcont := continuous_matExp_i_smul H
  have hinner_c : Continuous (fun u : ℝ =>
      matExp ((Complex.I * (u : ℂ)) • H) * H' * (matExp ((Complex.I * (u : ℂ)) • H))ᴴ) :=
    (hUcont.mul continuous_const).mul (continuous_star.comp hUcont)
  have hout_c : Continuous (fun t : ℝ => (gaussianDensity σ t : ℂ) •
      ∫ u in (0 : ℝ)..t, matExp ((Complex.I * (u : ℂ)) • H) * H' *
        (matExp ((Complex.I * (u : ℂ)) • H))ᴴ) :=
    (Complex.continuous_ofReal.comp (continuous_gaussianDensity σ)).smul
      (intervalIntegral.continuous_primitive (fun a b => hinner_c.intervalIntegrable a b) 0)
  have hU_even : ∀ u : ℝ, IsParityEven (matExp ((Complex.I * (u : ℂ)) • H)) := fun u =>
    commute_matExp_of_commute (isParityEven_smul _ hH)
  change L (hwSpectralFlowTrunc σ T H H') = R (hwSpectralFlowTrunc σ T H H')
  unfold hwSpectralFlowTrunc
  rw [← L.intervalIntegral_comp_comm (hout_c.intervalIntegrable (-T) T),
    ← R.intervalIntegral_comp_comm (hout_c.intervalIntegrable (-T) T)]
  apply intervalIntegral.integral_congr; intro t _
  change parityOp * ((gaussianDensity σ t : ℂ) • _) = ((gaussianDensity σ t : ℂ) • _) * parityOp
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  change L (∫ u in (0 : ℝ)..t, _) = R (∫ u in (0 : ℝ)..t, _)
  rw [← L.intervalIntegral_comp_comm (hinner_c.intervalIntegrable 0 t),
    ← R.intervalIntegral_comp_comm (hinner_c.intervalIntegrable 0 t)]
  apply intervalIntegral.integral_congr; intro u _
  exact isParityEven_mul (isParityEven_mul (hU_even u) hH') (isParityEven_conjTranspose (hU_even u))

/-- Operator norm bound `opNorm (hwSpectralFlowTrunc σ T H H') ≤ T * opNorm H'`. -/
lemma opNorm_hwSpectralFlowTrunc_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ T : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (H' : Matrix ι ι ℂ) :
    opNorm (hwSpectralFlowTrunc σ T H H') ≤ T * opNorm H' := by
  unfold hwSpectralFlowTrunc
  have hle : (-T) ≤ T := by linarith
  have hUcont := continuous_matExp_i_smul H
  have hinner_c : Continuous (fun u : ℝ =>
      matExp ((Complex.I * (u : ℂ)) • H) * H' * (matExp ((Complex.I * (u : ℂ)) • H))ᴴ) :=
    (hUcont.mul continuous_const).mul (continuous_star.comp hUcont)
  have hprim : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t,
      matExp ((Complex.I * (u : ℂ)) • H) * H' * (matExp ((Complex.I * (u : ℂ)) • H))ᴴ) :=
    intervalIntegral.continuous_primitive (fun a b => hinner_c.intervalIntegrable a b) 0
  have h1 : ‖∫ t in (-T)..T, (gaussianDensity σ t : ℂ) • ∫ u in (0 : ℝ)..t,
      matExp ((Complex.I * (u : ℂ)) • H) * H' * (matExp ((Complex.I * (u : ℂ)) • H))ᴴ‖ ≤
      ∫ t in (-T)..T, ‖(gaussianDensity σ t : ℂ) • ∫ u in (0 : ℝ)..t,
        matExp ((Complex.I * (u : ℂ)) • H) * H' * (matExp ((Complex.I * (u : ℂ)) • H))ᴴ‖ :=
    intervalIntegral.norm_integral_le_integral_norm hle
  have h2 : ∫ t in (-T)..T, ‖(gaussianDensity σ t : ℂ) • ∫ u in (0 : ℝ)..t,
        matExp ((Complex.I * (u : ℂ)) • H) * H' * (matExp ((Complex.I * (u : ℂ)) • H))ᴴ‖ ≤
      ∫ t in (-T)..T, gaussianDensity σ t * (T * opNorm H') := by
    apply intervalIntegral.integral_mono_on hle
    · exact (continuous_norm.comp ((Complex.continuous_ofReal.comp (continuous_gaussianDensity σ)).smul hprim)).intervalIntegrable _ _
    · exact ((continuous_gaussianDensity σ).mul continuous_const).intervalIntegrable _ _
    · intro t ht
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (gaussianDensity_nonneg hσ t)]
      have ht_abs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
      calc gaussianDensity σ t * opNorm _
          ≤ gaussianDensity σ t * (opNorm H' * |t|) :=
            mul_le_mul_of_nonneg_left (opNorm_hw_inner_le hH H' t) (gaussianDensity_nonneg hσ t)
        _ ≤ gaussianDensity σ t * (T * opNorm H') := by
            have hgd := gaussianDensity_nonneg hσ t
            have hH' := opNorm_nonneg H'
            have hinner_le : opNorm H' * |t| ≤ T * opNorm H' := by
              rw [mul_comm T]; exact mul_le_mul_of_nonneg_left ht_abs hH'
            exact mul_le_mul_of_nonneg_left hinner_le hgd
  have hgauss_le : ∫ t in (-T)..T, gaussianDensity σ t ≤ 1 := by
    rw [intervalIntegral.integral_of_le hle, ← integral_gaussianDensity hσ]
    exact MeasureTheory.setIntegral_le_integral (integrable_gaussianDensity hσ)
      (Filter.Eventually.of_forall fun t => gaussianDensity_nonneg hσ t)
  calc opNorm (∫ t in (-T)..T, _) ≤ ∫ t in (-T)..T, gaussianDensity σ t * (T * opNorm H') :=
        le_trans h1 h2
    _ = (∫ t in (-T)..T, gaussianDensity σ t) * (T * opNorm H') :=
        intervalIntegral.integral_mul_const _ _
    _ ≤ 1 * (T * opNorm H') :=
        mul_le_mul_of_nonneg_right hgauss_le (mul_nonneg hT (opNorm_nonneg H'))
    _ = T * opNorm H' := one_mul _

/-- Overlap constant `χ_H` of `wordLocalHam` as a polynomial of degree `4` in `word.diamBound`. -/
def wordHamOverlap {Λ : Finset Site} {k₀ : ℕ} (word : RetainedPercolationWord Λ k₀) : ℝ :=
  (6 * (word.diamBound : ℝ) + 1) ^ 2 * (4 * (1 + (2 * (word.diamBound : ℝ) + 1) ^ 2))

set_option maxHeartbeats 400000 in
/-- **Main Theorem of `C5_WordFlow.lean` (Localized Hastings--Wen Spectral Flow):**
For any `word : RetainedPercolationWord Λ k₀` (`1 ≤ k₀`, `maxDeg^3 * epsLoc ≤ 1/100`) and any
parameters `σ > 0`, `T ≥ 0`, `l_loc : ℕ`, there exists a continuous time-dependent parity-even
generator `G_loc : TimeDepEvenFermGen Λ k₀` with static weight bounds `w_loc : Finset Site → ℝ`
such that:
1. Every active term support `X` has `X ⊆ Λ` and `l1Diam X ≤ (2 * l_loc + 1) * (3 * word.diamBound)`.
2. `0 ≤ w_loc X` and `∀ s : ℝ, opNorm (G_loc.h X s) ≤ w_loc X`.
3. Every site `x ∈ Λ` has incident weight sum
   `≤ 16 * T * ((2 * (l_loc * (3 * word.diamBound)) + 1)^2 * (1 + (2 * word.diamBound + 1)^2))`.
4. Total weight sum `∑ X ∈ Λ.powerset, w_loc X ≤ 16 * T * Λ.card`.
5. The parity-even unitary `U_loc = timeOrderedExp (fun s => I • G_loc.K s) 0 1` prepares
   `wordFilteredState word` from `wordInitPureState word` to trace-norm error
   `≤ 32 * Λ.card * (2 * exp (-σ^2 / 8) + σ * √(2/π) * exp (-T^2 / (2 σ^2)) + 2 * T * exp (2 * e * wordHamOverlap word * T - l_loc))`. -/
theorem word_localized_spectral_flow_approx
    {Λ : Finset Site} {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (word : RetainedPercolationWord Λ k₀)
    (hSmall : (word.maxDeg : ℝ) ^ 3 * word.epsLoc ≤ (1 : ℝ) / 100)
    {σ T : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T) (l_loc : ℕ) :
    ∃ (G_loc : TimeDepEvenFermGen Λ k₀) (w_loc : Finset Site → ℝ),
      (∀ X, G_loc.h_active X → X ⊆ Λ ∧ l1Diam X ≤ (2 * l_loc + 1) * (3 * word.diamBound)) ∧
      (∀ X, 0 ≤ w_loc X) ∧
      (∀ X ∈ Λ.powerset, ∀ s : ℝ, opNorm (G_loc.h X s) ≤ w_loc X) ∧
      (∀ x ∈ Λ, ∑ X ∈ Λ.powerset.filter (fun X => x ∈ X), w_loc X ≤
        16 * T * (((2 * (l_loc * (3 * word.diamBound)) + 1) ^ 2 *
          (1 + (2 * word.diamBound + 1) ^ 2) : ℕ) : ℝ)) ∧
      (∑ X ∈ Λ.powerset, w_loc X ≤ 16 * T * (Λ.card : ℝ)) ∧
      (let U_loc := timeOrderedExp (fun s => Complex.I • G_loc.K s) 0 1
       IsUnitaryMat U_loc ∧ IsParityEven U_loc ∧
       traceNorm (U_loc * wordInitPureState word * U_locᴴ - wordFilteredState word) ≤
         32 * (Λ.card : ℝ) *
           (2 * Real.exp (-(σ ^ 2 / 8)) +
            σ * Real.sqrt (2 / Real.pi) * Real.exp (-(T ^ 2 / (2 * σ ^ 2))) +
            2 * T * Real.exp (2 * Real.exp 1 * wordHamOverlap word * T - (l_loc : ℝ)))) := by
  have hprops := wordTermH_and_deriv_props word hSmall
  obtain ⟨hH_sum, _, hHi_cont, hHi'_cont, hHi_props, hHi'_props, hHi_empty⟩ := hprops
  -- Clamped continuous Hamiltonian and term derivatives on all of ℝ
  let H_cl : ℝ → ClOp Λ k₀ := fun s =>
    ∑ i : Fin word.numResources, wordTermH word i (clamp01 s)
  let Hi'_cl : Fin word.numResources → ℝ → ClOp Λ k₀ := fun i s =>
    wordTermH' word i (clamp01 s)
  have hH_cl_cont : Continuous H_cl :=
    my_continuous_finset_sum _ _ fun i _ =>
      (hHi_cont i).comp_continuous continuous_clamp01 clamp01_mem_uIcc
  have hHi'_cl_cont : ∀ i, Continuous (Hi'_cl i) := fun i =>
    (hHi'_cont i).comp_continuous continuous_clamp01 clamp01_mem_uIcc
  have hH_cl_eq : ∀ s : ℝ, H_cl s = parentPathHam word (wordResourceProj word) (clamp01 s) :=
    fun s => (hH_sum (clamp01 s) (clamp01_mem_uIcc s)).symm
  have hH_cl_herm : ∀ s : ℝ, (H_cl s).IsHermitian := fun s => by
    simp only [H_cl, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => (hHi_props i (clamp01 s) (clamp01_mem_uIcc s)).1.eq
  have hH_cl_even : ∀ s : ℝ, IsParityEven (H_cl s) := fun s =>
    isParityEven_sum _ _ fun i _ => (hHi_props i (clamp01 s) (clamp01_mem_uIcc s)).2.1
  -- Per-resource truncated & CAR-localized flow terms
  let k_trunc : Fin word.numResources → ℝ → ClOp Λ k₀ := fun i s =>
    hwSpectralFlowTrunc σ T (H_cl s) (Hi'_cl i s)
  let k_loc : Fin word.numResources → ℝ → ClOp Λ k₀ := fun i s =>
    carCondExp (wordFlowBall word l_loc i) (k_trunc i s)
  have hk_trunc_cont : ∀ i, Continuous (k_trunc i) := fun i =>
    continuous_hwSpectralFlowTrunc σ T hH_cl_cont (hHi'_cl_cont i)
  have hk_loc_cont : ∀ i, Continuous (k_loc i) := fun i =>
    (carCondExpCLM Λ k₀ (wordFlowBall word l_loc i)).continuous.comp (hk_trunc_cont i)
  have hk_trunc_even : ∀ i s, IsParityEven (k_trunc i s) := fun i s =>
    hwSpectralFlowTrunc_isParityEven σ T (hH_cl_even s)
      (hHi'_props i (clamp01 s) (clamp01_mem_uIcc s)).2.1
  have hk_trunc_herm : ∀ i s, (k_trunc i s).IsHermitian := fun i s =>
    hwSpectralFlowTrunc_isHermitian σ T (hH_cl_herm s)
      (hHi'_props i (clamp01 s) (clamp01_mem_uIcc s)).1
  have hk_loc_props : ∀ i s,
      IsParityEven (k_loc i s) ∧
      IsFermSupportedOn (wordFlowBall word l_loc i) (k_loc i s) ∧
      (k_loc i s).IsHermitian ∧
      opNorm (k_loc i s) ≤ 16 * T := by
    intro i s
    have hce := lemma_C_2_part2_carCondExp (wordFlowBall word l_loc i)
      (wordFlowBall word l_loc i) (wordFlowBall word l_loc i) (k_trunc i s) (hk_trunc_even i s)
    refine ⟨hce.2.1, hce.2.2.1, hce.2.2.2.1 (hk_trunc_herm i s), ?_⟩
    calc opNorm (k_loc i s) ≤ opNorm (k_trunc i s) := hce.2.2.2.2.1
      _ ≤ T * opNorm (Hi'_cl i s) := opNorm_hwSpectralFlowTrunc_le hσ hT (hH_cl_herm s) _
      _ ≤ T * 16 := mul_le_mul_of_nonneg_left (hHi'_props i (clamp01 s) (clamp01_mem_uIcc s)).2.2.2 hT
      _ = 16 * T := by ring
  have hk_empty : ∀ i, word.resRegion i = ∅ → ∀ s, k_trunc i s = 0 ∧ k_loc i s = 0 := by
    intro i hemp s
    have h0 : Hi'_cl i s = 0 := (hHi_empty i hemp (clamp01 s)).2
    have ht0 : k_trunc i s = 0 := by simp [k_trunc, h0, hwSpectralFlowTrunc]
    have hl0 : k_loc i s = 0 := by simp [k_loc, ht0, carCondExp]
    exact ⟨ht0, hl0⟩
  -- Build G_loc and w_loc grouped by X = wordFlowBall word l_loc i over nonempty resources
  let activeRes : Finset (Fin word.numResources) :=
    Finset.univ.filter fun i => (word.resRegion i).Nonempty
  let fiber : Finset Site → Finset (Fin word.numResources) := fun X =>
    activeRes.filter fun i => wordFlowBall word l_loc i = X
  let G_loc : TimeDepEvenFermGen Λ k₀ :=
    { h := fun X s => ∑ i ∈ fiber X, k_loc i s
      h_cont := fun X => my_continuous_finset_sum _ _ fun i _ => hk_loc_cont i
      h_supp := fun X s => Submodule.sum_mem _ fun i hi => by
        rw [← (Finset.mem_filter.mp hi).2]; exact (hk_loc_props i s).2.1
      h_herm := fun X s => by
        simp only [Matrix.IsHermitian, Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun i _ => (hk_loc_props i s).2.2.1.eq
      h_even := fun X s => isParityEven_sum _ _ fun i _ => (hk_loc_props i s).1
      h_active := fun X => (fiber X).Nonempty
      h_inactive := fun X hna s => by
        rw [Finset.not_nonempty_iff_eq_empty.mp hna, Finset.sum_empty]
      h_sub := fun X hna => by
        obtain ⟨i, hi⟩ := hna
        rw [← (Finset.mem_filter.mp hi).2]
        exact (wordFlowBall_sub_and_diam word l_loc i).1 }
  let w_loc : Finset Site → ℝ := fun X => ((fiber X).card : ℝ) * (16 * T)
  have hG_K_eq : ∀ s : ℝ, G_loc.K s = ∑ i : Fin word.numResources, k_loc i s := by
    intro s
    unfold TimeDepEvenFermGen.K
    dsimp only [G_loc]
    rw [← Finset.sum_biUnion]
    · have hbi : Λ.powerset.biUnion fiber = activeRes := by
        ext i; simp only [Finset.mem_biUnion, Finset.mem_powerset, fiber, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hi, _⟩; exact hi
        · intro hi; exact ⟨wordFlowBall word l_loc i, (wordFlowBall_sub_and_diam word l_loc i).1, hi, rfl⟩
      rw [hbi]
      refine Finset.sum_subset (Finset.subset_univ activeRes) ?_
      intro i _ hi
      have hemp : word.resRegion i = ∅ := by
        simp only [activeRes, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.not_nonempty_iff_eq_empty] at hi
        exact hi
      exact (hk_empty i hemp s).2
    · intro X _ Y _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro i hiX hiY
      exact hne ((Finset.mem_filter.mp hiX).2.symm.trans (Finset.mem_filter.mp hiY).2)
  -- Per-resource CAR localization bound via lemma_C_2_allrate_even_lr_ce (lam = 1)
  have hloc_err_i : ∀ i : Fin word.numResources, ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      opNorm (k_trunc i s - k_loc i s) ≤
        2 * T * opNorm (wordTermH' word i s) *
          Real.exp (2 * Real.exp 1 * wordHamOverlap word * T - (l_loc : ℝ)) := by
    intro i s hs
    have hcl : clamp01 s = s := clamp01_eq_self hs
    let K := wordLocalHam hk₀ word hSmall s hs
    have hKH : K.H = H_cl s := by rw [wordLocalHam_H, hH_cl_eq, hcl]
    have hO_supp : IsFermSupportedOn (wordSuppD word i) (Hi'_cl i s) := by
      rw [show Hi'_cl i s = wordTermH' word i s by simp [Hi'_cl, hcl]]
      exact (hHi'_props i s hs).2.2.1
    have hO_even : IsParityEven (Hi'_cl i s) := by
      rw [show Hi'_cl i s = wordTermH' word i s by simp [Hi'_cl, hcl]]
      exact (hHi'_props i s hs).2.1
    -- Overlap bound χ_H for any Y ⊆ Λ with l1Diam Y ≤ 3 * diamBound
    have hOvl_diam : ∀ Y : Finset Site, Y ⊆ Λ → l1Diam Y ≤ 3 * word.diamBound →
        ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y), opNorm (K.h X) ≤ wordHamOverlap word := by
      intro Y hYΛ hYd
      have h1 : ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y), opNorm (K.h X) ≤
          ∑ y ∈ Y, ∑ X ∈ Λ.powerset.filter (fun X => y ∈ X), opNorm (K.h X) := by
        have hstep : ∀ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y),
            opNorm (K.h X) ≤ ∑ y ∈ Y.filter (fun y => y ∈ X), opNorm (K.h X) := by
          intro X hX
          obtain ⟨y, hyX, hyY⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hX).2
          exact Finset.single_le_sum (fun _ _ => opNorm_nonneg _)
            (Finset.mem_filter.mpr ⟨hyY, hyX⟩)
        calc ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y), opNorm (K.h X)
            ≤ ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y),
                ∑ y ∈ Y.filter (fun y => y ∈ X), opNorm (K.h X) := Finset.sum_le_sum hstep
          _ = ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y),
                ∑ y ∈ Y, if y ∈ X then opNorm (K.h X) else 0 := by
              apply Finset.sum_congr rfl; intro X _; rw [Finset.sum_filter]
          _ = ∑ y ∈ Y, ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y),
                if y ∈ X then opNorm (K.h X) else 0 := Finset.sum_comm
          _ ≤ ∑ y ∈ Y, ∑ X ∈ Λ.powerset, if y ∈ X then opNorm (K.h X) else 0 := by
              apply Finset.sum_le_sum; intro y _
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
                split_ifs <;> [exact opNorm_nonneg _; exact le_rfl]
          _ = ∑ y ∈ Y, ∑ X ∈ Λ.powerset.filter (fun X => y ∈ X), opNorm (K.h X) := by
              apply Finset.sum_congr rfl; intro y _; rw [Finset.sum_filter]
      have hcardY : (Y.card : ℝ) ≤ (6 * (word.diamBound : ℝ) + 1) ^ 2 := by
        have h := card_le_of_l1Diam hYd
        have hR : (Y.card : ℝ) ≤ ((2 * (3 * word.diamBound) + 1) ^ 2 : ℕ) := by exact_mod_cast h
        push_cast at hR; linarith
      calc _ ≤ ∑ y ∈ Y, (4 * (1 + (2 * (word.diamBound : ℝ) + 1) ^ 2)) :=
            le_trans h1 (Finset.sum_le_sum fun y hy => K.h_bound y (hYΛ hy))
        _ = (Y.card : ℝ) * (4 * (1 + (2 * (word.diamBound : ℝ) + 1) ^ 2)) := by simp
        _ ≤ (6 * (word.diamBound : ℝ) + 1) ^ 2 * (4 * (1 + (2 * (word.diamBound : ℝ) + 1) ^ 2)) := by
            gcongr
        _ = wordHamOverlap word := rfl
    have hOvl0 := hOvl_diam (wordSuppD word i) (wordSuppD_sub_and_diam word i).1
      (wordSuppD_sub_and_diam word i).2
    have hOvl : ∀ Y ∈ Λ.powerset, K.h Y ≠ 0 →
        ∑ X ∈ Λ.powerset.filter (fun X => ¬ Disjoint X Y), opNorm (K.h X) ≤ wordHamOverlap word :=
      fun Y hY hne => hOvl_diam Y (Finset.mem_powerset.mp hY) (K.h_diam Y hne)
    have hχ0 : 0 ≤ wordHamOverlap word := by unfold wordHamOverlap; positivity
    -- Pointwise LR bound for each u with |u| ≤ T
    have hLR_u : ∀ u : ℝ, |u| ≤ T →
        opNorm (matExp ((Complex.I * (u : ℂ)) • H_cl s) * Hi'_cl i s *
            (matExp ((Complex.I * (u : ℂ)) • H_cl s))ᴴ -
          carCondExp (wordFlowBall word l_loc i)
            (matExp ((Complex.I * (u : ℂ)) • H_cl s) * Hi'_cl i s *
              (matExp ((Complex.I * (u : ℂ)) • H_cl s))ᴴ)) ≤
        2 * opNorm (wordTermH' word i s) *
          Real.exp (2 * Real.exp 1 * wordHamOverlap word * T - (l_loc : ℝ)) := by
      intro u hu
      have hlr := lemma_C_2_allrate_even_lr_ce K (Hi'_cl i s) (u := -u) (l_S := l_loc)
        (S := wordFlowBall word l_loc i) hχ0 hO_supp hO_even hOvl0 hOvl
        (wordLocalHam_interact_dist hk₀ word hSmall s hs l_loc i) 1
      -- Rewrite (matExp ((I * (-u)) • K.H))ᴴ = matExp ((I * u) • H_cl s) without unfolding K
      have hUconj : (matExp ((Complex.I * ((-u : ℝ) : ℂ)) • K.H))ᴴ =
          matExp ((Complex.I * (u : ℂ)) • H_cl s) := by
        rw [hKH]
        unfold matExp
        change star (NormedSpace.exp _) = NormedSpace.exp _
        rw [NormedSpace.star_exp]
        congr 1
        rw [star_smul, show star (H_cl s) = H_cl s from (hH_cl_herm s).eq, star_mul',
          Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
        congr 1; push_cast; ring
      have hUback : matExp ((Complex.I * ((-u : ℝ) : ℂ)) • K.H) =
          (matExp ((Complex.I * (u : ℂ)) • H_cl s))ᴴ := by
        rw [← hUconj, Matrix.conjTranspose_conjTranspose]
      have hlr' : opNorm ((matExp ((Complex.I * ((-u : ℝ) : ℂ)) • K.H))ᴴ * Hi'_cl i s *
            matExp ((Complex.I * ((-u : ℝ) : ℂ)) • K.H) -
          carCondExp (wordFlowBall word l_loc i)
            ((matExp ((Complex.I * ((-u : ℝ) : ℂ)) • K.H))ᴴ * Hi'_cl i s *
              matExp ((Complex.I * ((-u : ℝ) : ℂ)) • K.H))) ≤
          2 * opNorm (Hi'_cl i s) *
            Real.exp (2 * Real.exp 1 * wordHamOverlap word * |-u| - 1 * (l_loc : ℝ)) := hlr
      rw [hUconj, hUback, abs_neg, one_mul] at hlr'
      have hHi'_norm_eq : opNorm (Hi'_cl i s) = opNorm (wordTermH' word i s) := by
        simp [Hi'_cl, hcl]
      rw [hHi'_norm_eq] at hlr'
      refine le_trans hlr' ?_
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg zero_le_two (opNorm_nonneg _))
      apply Real.exp_le_exp.mpr
      have : 0 ≤ 2 * Real.exp 1 * wordHamOverlap word := by positivity
      nlinarith
    -- Commute carCondExp inside both intervalIntegrals
    let ceCLM := carCondExpCLM Λ k₀ (wordFlowBall word l_loc i)
    have hUcont := continuous_matExp_i_smul (H_cl s)
    have hinner_c : Continuous (fun u : ℝ =>
        matExp ((Complex.I * (u : ℂ)) • H_cl s) * Hi'_cl i s *
          (matExp ((Complex.I * (u : ℂ)) • H_cl s))ᴴ) :=
      (hUcont.mul continuous_const).mul (continuous_star.comp hUcont)
    have hout_c : Continuous (fun t : ℝ => (gaussianDensity σ t : ℂ) •
        ∫ u in (0 : ℝ)..t, matExp ((Complex.I * (u : ℂ)) • H_cl s) * Hi'_cl i s *
          (matExp ((Complex.I * (u : ℂ)) • H_cl s))ᴴ) :=
      (Complex.continuous_ofReal.comp (continuous_gaussianDensity σ)).smul
        (intervalIntegral.continuous_primitive (fun a b => hinner_c.intervalIntegrable a b) 0)
    have hdiff_eq : k_trunc i s - k_loc i s =
        ∫ t in (-T)..T, (gaussianDensity σ t : ℂ) •
          ∫ u in (0 : ℝ)..t,
            (matExp ((Complex.I * (u : ℂ)) • H_cl s) * Hi'_cl i s *
                (matExp ((Complex.I * (u : ℂ)) • H_cl s))ᴴ -
              carCondExp (wordFlowBall word l_loc i)
                (matExp ((Complex.I * (u : ℂ)) • H_cl s) * Hi'_cl i s *
                  (matExp ((Complex.I * (u : ℂ)) • H_cl s))ᴴ)) := by
      have hce_int : k_loc i s =
          ∫ t in (-T)..T, (gaussianDensity σ t : ℂ) •
            ∫ u in (0 : ℝ)..t, carCondExp (wordFlowBall word l_loc i)
              (matExp ((Complex.I * (u : ℂ)) • H_cl s) * Hi'_cl i s *
                (matExp ((Complex.I * (u : ℂ)) • H_cl s))ᴴ) := by
        change ceCLM (hwSpectralFlowTrunc σ T (H_cl s) (Hi'_cl i s)) = _
        unfold hwSpectralFlowTrunc
        rw [← ceCLM.intervalIntegral_comp_comm (hout_c.intervalIntegrable (-T) T)]
        apply intervalIntegral.integral_congr; intro t _
        change carCondExp _ ((gaussianDensity σ t : ℂ) • _) = _
        rw [carCondExp_smul_complex]
        congr 1
        exact (ceCLM.intervalIntegral_comp_comm (hinner_c.intervalIntegrable 0 t)).symm
      rw [hce_int]
      unfold k_trunc hwSpectralFlowTrunc
      rw [← intervalIntegral.integral_sub (hout_c.intervalIntegrable (-T) T)
        ((ceCLM.continuous.comp hout_c).congr (fun t => by
          change carCondExp _ ((gaussianDensity σ t : ℂ) • _) = _
          rw [carCondExp_smul_complex]; congr 1
          exact (ceCLM.intervalIntegral_comp_comm (hinner_c.intervalIntegrable 0 t)).symm) |>.intervalIntegrable (-T) T)]
      apply intervalIntegral.integral_congr; intro t _
      dsimp only
      rw [← smul_sub]
      congr 1
      exact (intervalIntegral.integral_sub
        (f := fun u => matExp ((Complex.I * (u : ℂ)) • H_cl s) * Hi'_cl i s *
          (matExp ((Complex.I * (u : ℂ)) • H_cl s))ᴴ)
        (g := fun u => carCondExp (wordFlowBall word l_loc i)
          (matExp ((Complex.I * (u : ℂ)) • H_cl s) * Hi'_cl i s *
            (matExp ((Complex.I * (u : ℂ)) • H_cl s))ᴴ))
        (hinner_c.intervalIntegrable 0 t)
        ((ceCLM.continuous.comp hinner_c).intervalIntegrable 0 t)).symm
    rw [hdiff_eq]
    have hle : (-T) ≤ T := by linarith
    let C_err := 2 * opNorm (wordTermH' word i s) *
      Real.exp (2 * Real.exp 1 * wordHamOverlap word * T - (l_loc : ℝ))
    have hC0 : 0 ≤ C_err := by
      unfold C_err; have := opNorm_nonneg (wordTermH' word i s); positivity
    have hinner_diff_c : Continuous (fun u : ℝ =>
        matExp ((Complex.I * (u : ℂ)) • H_cl s) * Hi'_cl i s *
          (matExp ((Complex.I * (u : ℂ)) • H_cl s))ᴴ -
        carCondExp (wordFlowBall word l_loc i)
          (matExp ((Complex.I * (u : ℂ)) • H_cl s) * Hi'_cl i s *
            (matExp ((Complex.I * (u : ℂ)) • H_cl s))ᴴ)) :=
      hinner_c.sub (ceCLM.continuous.comp hinner_c)
    have hprim_diff : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t,
        (matExp ((Complex.I * (u : ℂ)) • H_cl s) * Hi'_cl i s *
          (matExp ((Complex.I * (u : ℂ)) • H_cl s))ᴴ -
        carCondExp (wordFlowBall word l_loc i)
          (matExp ((Complex.I * (u : ℂ)) • H_cl s) * Hi'_cl i s *
            (matExp ((Complex.I * (u : ℂ)) • H_cl s))ᴴ))) :=
      intervalIntegral.continuous_primitive (fun a b => hinner_diff_c.intervalIntegrable a b) 0
    let diff_u : ℝ → ClOp Λ k₀ := fun u =>
      matExp ((Complex.I * (u : ℂ)) • H_cl s) * Hi'_cl i s *
        (matExp ((Complex.I * (u : ℂ)) • H_cl s))ᴴ -
      carCondExp (wordFlowBall word l_loc i)
        (matExp ((Complex.I * (u : ℂ)) • H_cl s) * Hi'_cl i s *
          (matExp ((Complex.I * (u : ℂ)) • H_cl s))ᴴ)
    have h1 := intervalIntegral.norm_integral_le_integral_norm hle (μ := MeasureTheory.volume)
      (f := fun t => (gaussianDensity σ t : ℂ) • ∫ u in (0 : ℝ)..t, diff_u u)
    have h2 : ∫ t in (-T)..T, ‖(gaussianDensity σ t : ℂ) • ∫ u in (0 : ℝ)..t, diff_u u‖ ≤
        ∫ t in (-T)..T, gaussianDensity σ t * (T * C_err) := by
      apply intervalIntegral.integral_mono_on hle
      · exact (continuous_norm.comp ((Complex.continuous_ofReal.comp (continuous_gaussianDensity σ)).smul hprim_diff)).intervalIntegrable _ _
      · exact ((continuous_gaussianDensity σ).mul continuous_const).intervalIntegrable _ _
      · intro t ht
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (gaussianDensity_nonneg hσ t)]
        have ht_abs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
        have hinner_bd : ‖∫ u in (0 : ℝ)..t, diff_u u‖ ≤ C_err * |t| := by
          simpa [sub_zero] using
            (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
              (f := diff_u) (C := C_err) fun u hu => by
                have hu_abs : |u| ≤ T := by
                  by_cases ht0 : 0 ≤ t
                  · rw [Set.uIoc_of_le ht0] at hu
                    rw [abs_of_nonneg (le_of_lt hu.1)]; linarith [hu.2, ht.2]
                  · push Not at ht0
                    rw [Set.uIoc_of_ge (le_of_lt ht0)] at hu
                    rw [abs_of_nonpos hu.2]; linarith [hu.1, ht.1]
                exact hLR_u u hu_abs)
        calc gaussianDensity σ t * ‖∫ u in (0 : ℝ)..t, diff_u u‖
            ≤ gaussianDensity σ t * (C_err * |t|) :=
              mul_le_mul_of_nonneg_left hinner_bd (gaussianDensity_nonneg hσ t)
          _ ≤ gaussianDensity σ t * (T * C_err) := by
              have hgd := gaussianDensity_nonneg hσ t
              have hle_c : C_err * |t| ≤ T * C_err := by
                rw [mul_comm T]; exact mul_le_mul_of_nonneg_left ht_abs hC0
              exact mul_le_mul_of_nonneg_left hle_c hgd
    have hgauss_le : ∫ t in (-T)..T, gaussianDensity σ t ≤ 1 := by
      rw [intervalIntegral.integral_of_le hle, ← integral_gaussianDensity hσ]
      exact MeasureTheory.setIntegral_le_integral (integrable_gaussianDensity hσ)
        (Filter.Eventually.of_forall fun t => gaussianDensity_nonneg hσ t)
    calc opNorm _ ≤ ∫ t in (-T)..T, gaussianDensity σ t * (T * C_err) := le_trans h1 h2
      _ = (∫ t in (-T)..T, gaussianDensity σ t) * (T * C_err) := intervalIntegral.integral_mul_const _ _
      _ ≤ 1 * (T * C_err) := mul_le_mul_of_nonneg_right hgauss_le (mul_nonneg hT hC0)
      _ = 2 * T * opNorm (wordTermH' word i s) *
            Real.exp (2 * Real.exp 1 * wordHamOverlap word * T - (l_loc : ℝ)) := by
          unfold C_err; ring
  -- Now assemble the 6 required conclusions
  refine ⟨G_loc, w_loc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hna
    obtain ⟨i, hi⟩ := hna
    rw [← (Finset.mem_filter.mp hi).2]
    exact wordFlowBall_sub_and_diam word l_loc i
  · intro X; unfold w_loc; positivity
  · intro X _ s
    calc opNorm (∑ i ∈ fiber X, k_loc i s) ≤ ∑ i ∈ fiber X, opNorm (k_loc i s) := norm_sum_le _ _
      _ ≤ ∑ _ ∈ fiber X, (16 * T) := Finset.sum_le_sum fun i _ => (hk_loc_props i s).2.2.2
      _ = ((fiber X).card : ℝ) * (16 * T) := by simp
  · intro x _
    have hsum_card : ∑ X ∈ Λ.powerset.filter (fun X => x ∈ X), (fiber X).card ≤
        (Finset.univ.filter fun i : Fin word.numResources => x ∈ wordFlowBall word l_loc i).card := by
      rw [← Finset.card_biUnion]
      · apply Finset.card_le_card; intro i hi
        obtain ⟨X, hX, hif⟩ := Finset.mem_biUnion.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hif).2 ▸ (Finset.mem_filter.mp hX).2⟩
      · intro X _ Y _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro i hiX hiY
        exact hne ((Finset.mem_filter.mp hiX).2.symm.trans (Finset.mem_filter.mp hiY).2)
    have hcard_R : (∑ X ∈ Λ.powerset.filter (fun X => x ∈ X), ((fiber X).card : ℝ)) ≤
        (((2 * (l_loc * (3 * word.diamBound)) + 1) ^ 2 *
          (1 + (2 * word.diamBound + 1) ^ 2) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast le_trans hsum_card (card_wordFlowBall_contains_le word l_loc x)
    calc ∑ X ∈ Λ.powerset.filter (fun X => x ∈ X), ((fiber X).card : ℝ) * (16 * T)
        = (∑ X ∈ Λ.powerset.filter (fun X => x ∈ X), ((fiber X).card : ℝ)) * (16 * T) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ _ * (16 * T) := mul_le_mul_of_nonneg_right hcard_R (by positivity)
      _ = 16 * T * _ := by ring
  · have hsum_card : ∑ X ∈ Λ.powerset, (fiber X).card = activeRes.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext i
        simp only [Finset.mem_biUnion, Finset.mem_powerset, fiber, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hi, _⟩; exact hi
        · intro hi; exact ⟨wordFlowBall word l_loc i, (wordFlowBall_sub_and_diam word l_loc i).1, hi, rfl⟩
      · intro X _ Y _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro i hiX hiY
        exact hne ((Finset.mem_filter.mp hiX).2.symm.trans (Finset.mem_filter.mp hiY).2)
    have hcard_R : (∑ X ∈ Λ.powerset, ((fiber X).card : ℝ)) ≤ (Λ.card : ℝ) := by
      rw [← Nat.cast_sum, hsum_card]
      exact_mod_cast card_active_resources_le word
    calc ∑ X ∈ Λ.powerset, ((fiber X).card : ℝ) * (16 * T)
        = (∑ X ∈ Λ.powerset, ((fiber X).card : ℝ)) * (16 * T) := (Finset.sum_mul _ _ _).symm
      _ ≤ (Λ.card : ℝ) * (16 * T) := mul_le_mul_of_nonneg_right hcard_R (by positivity)
      _ = 16 * T * (Λ.card : ℝ) := by ring
  · -- Unitarity, parity-evenness, and trace-norm state-preparation bound
    intro U_loc
    have hGK_cont : Continuous G_loc.K := G_loc.K_cont
    have hU_unit : IsUnitaryMat U_loc :=
      timeOrderedExp_isUnitary hGK_cont G_loc.K_herm 0 1
    have hU_even : IsParityEven U_loc :=
      timeOrderedExp_isParityEven (by fun_prop)
        (fun s => isParityEven_smul _ (G_loc.K_even s)) 0 1
    refine ⟨hU_unit, hU_even, ?_⟩
    obtain ⟨ψ, ψ', hket0, hket1, hψ_norm, hψ_deriv, hψ'_cont, hpt, hgs, hunique, hdiff_gs⟩ :=
      exists_word_smooth_ground_path word hSmall
    have hQ_props : ∀ i : Fin word.numResources,
        IsParityEven (wordResourceProj word i) ∧
        IsFermSupportedOn (word.resRegion i) (wordResourceProj word i) ∧
        (wordResourceProj word i).IsHermitian ∧
        wordResourceProj word i * wordResourceProj word i = wordResourceProj word i := by
      intro i
      refine ⟨isParityEven_sub isParityEven_one (word.hResEven i),
        isFermSupportedOn_sub (isFermSupportedOn_one _) (word.hResSupp i), ?_, ?_⟩
      · simp only [wordResourceProj, Matrix.IsHermitian, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_one, (word.hResHerm i).eq]
      · simp only [wordResourceProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
          Matrix.mul_one, word.hResIdem i]; abel
    -- Total norm of parentPathHamDeriv word s ≤ 16 * Λ.card
    have hH'_sum_norm : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        ∑ i : Fin word.numResources, opNorm (wordTermH' word i s) ≤ 16 * (Λ.card : ℝ) := by
      intro s hs
      have hsub : ∑ i : Fin word.numResources, opNorm (wordTermH' word i s) =
          ∑ i ∈ activeRes, opNorm (wordTermH' word i s) := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        have hemp : word.resRegion i = ∅ := by
          simp only [activeRes, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.not_nonempty_iff_eq_empty] at hi; exact hi
        rw [(hHi_empty i hemp s).2]; simp [opNorm]
      rw [hsub]
      have hcard : (activeRes.card : ℝ) ≤ (Λ.card : ℝ) := by
        exact_mod_cast card_active_resources_le word
      calc ∑ i ∈ activeRes, opNorm (wordTermH' word i s)
          ≤ ∑ _ ∈ activeRes, (16 : ℝ) := Finset.sum_le_sum fun i _ => (hHi'_props i s hs).2.2.2
        _ = (activeRes.card : ℝ) * 16 := by simp
        _ ≤ (Λ.card : ℝ) * 16 := by gcongr
        _ = 16 * (Λ.card : ℝ) := by ring
    have hH'_norm : ∀ s ∈ Set.uIcc (0 : ℝ) 1, opNorm (parentPathHamDeriv word s) ≤ 16 * (Λ.card : ℝ) :=
      fun s hs => le_trans (norm_sum_le _ _) (hH'_sum_norm s hs)
    -- Pointwise residual bound on [0, 1]
    let E_tot : ℝ := 16 * (Λ.card : ℝ) *
      (2 * Real.exp (-(σ ^ 2 / 8)) +
       σ * Real.sqrt (2 / Real.pi) * Real.exp (-(T ^ 2 / (2 * σ ^ 2))) +
       2 * T * Real.exp (2 * Real.exp 1 * wordHamOverlap word * T - (l_loc : ℝ)))
    have hres_pt : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        vecNorm (ψ' s - (Complex.I • G_loc.K s) *ᵥ ψ s) ≤ E_tot := by
      intro s hs
      have hcl : clamp01 s = s := clamp01_eq_self hs
      have hs01 : 0 ≤ s ∧ s ≤ 1 := by rwa [Set.uIcc_of_le zero_le_one] at hs
      have hgap := lemma_C_5_parent_path_gap_proof word (wordResourceProj word) hSmall hQ_props s hs01.1 hs01.2
      let H := parentPathHam word (wordResourceProj word) s
      let H' := parentPathHamDeriv word s
      let K_ex := hwSpectralFlowExact σ H H'
      let K_tr := hwSpectralFlowTrunc σ T H H'
      have h1 : vecNorm (ψ' s - (Complex.I • K_ex) *ᵥ ψ s) ≤
          2 * Real.exp (-(σ ^ 2 / 8)) * opNorm H' := by
        have h := vecNorm_hwSpectralFlow_residual_le (γ₀ := 1 / 2) hσ (by norm_num)
          hgap.2.2.1.isHermitian hgap.2.2.1
          (by simpa using hgap.2.2.2) (hgs s hs) (hunique s hs) (hdiff_gs s hs) (hpt s hs)
        rw [hψ_norm s hs, mul_one] at h
        have heq : Real.exp (-(σ ^ 2 * (1 / 2 : ℝ) ^ 2 / 2)) / (1 / 2 : ℝ) =
            2 * Real.exp (-(σ ^ 2 / 8)) := by ring_nf
        rwa [heq] at h
      have h2 : opNorm (K_ex - K_tr) ≤
          σ * Real.sqrt (2 / Real.pi) * Real.exp (-(T ^ 2 / (2 * σ ^ 2))) * opNorm H' := by
        have h := opNorm_hwSpectralFlow_sub_trunc_le hσ hT hgap.2.2.1.isHermitian H'
        rwa [show -T ^ 2 / (2 * σ ^ 2) = -(T ^ 2 / (2 * σ ^ 2)) by ring] at h
      have hKtr_sum : K_tr = ∑ i : Fin word.numResources, k_trunc i s := by
        simp only [K_tr, H', parentPathHamDeriv, hwSpectralFlowTrunc_sum_right]
        apply Finset.sum_congr rfl; intro i _
        simp only [k_trunc, hH_cl_eq, Hi'_cl, hcl, H]
      have h3 : opNorm (K_tr - G_loc.K s) ≤
          2 * T * Real.exp (2 * Real.exp 1 * wordHamOverlap word * T - (l_loc : ℝ)) *
            (16 * (Λ.card : ℝ)) := by
        rw [hKtr_sum, hG_K_eq s, ← Finset.sum_sub_distrib]
        calc opNorm (∑ i, (k_trunc i s - k_loc i s))
            ≤ ∑ i, opNorm (k_trunc i s - k_loc i s) := norm_sum_le _ _
          _ ≤ ∑ i, 2 * T * opNorm (wordTermH' word i s) *
                Real.exp (2 * Real.exp 1 * wordHamOverlap word * T - (l_loc : ℝ)) :=
              Finset.sum_le_sum fun i _ => hloc_err_i i s hs
          _ = 2 * T * Real.exp (2 * Real.exp 1 * wordHamOverlap word * T - (l_loc : ℝ)) *
                ∑ i, opNorm (wordTermH' word i s) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
          _ ≤ 2 * T * Real.exp (2 * Real.exp 1 * wordHamOverlap word * T - (l_loc : ℝ)) *
                (16 * (Λ.card : ℝ)) :=
              mul_le_mul_of_nonneg_left (hH'_sum_norm s hs) (by positivity)
      -- Combine via triangle inequality in EuclideanSpace
      have htri : vecNorm (ψ' s - (Complex.I • G_loc.K s) *ᵥ ψ s) ≤
          vecNorm (ψ' s - (Complex.I • K_ex) *ᵥ ψ s) + opNorm (K_ex - K_tr) + opNorm (K_tr - G_loc.K s) := by
        have hvec_tri : ∀ a b : FockBasis Λ k₀ → ℂ, vecNorm (a + b) ≤ vecNorm a + vecNorm b := by
          intro a b
          rw [vecNorm_eq_euclidean, vecNorm_eq_euclidean, vecNorm_eq_euclidean]
          exact norm_add_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)
        have hsplit : ψ' s - (Complex.I • G_loc.K s) *ᵥ ψ s =
            (ψ' s - (Complex.I • K_ex) *ᵥ ψ s) +
            ((Complex.I • (K_ex - K_tr)) *ᵥ ψ s + (Complex.I • (K_tr - G_loc.K s)) *ᵥ ψ s) := by
          simp only [smul_sub, Matrix.sub_mulVec]; abel
        have hnorm_smul : ∀ A : ClOp Λ k₀, vecNorm ((Complex.I • A) *ᵥ ψ s) ≤ opNorm A := by
          intro A
          calc vecNorm ((Complex.I • A) *ᵥ ψ s)
              ≤ opNorm (Complex.I • A) * vecNorm (ψ s) := vecNorm_mulVec_le _ _
            _ = opNorm A := by
                rw [hψ_norm s hs, mul_one]
                change ‖Complex.I • A‖ = ‖A‖
                rw [norm_smul, Complex.norm_I, one_mul]
        rw [hsplit]
        linarith [hvec_tri (ψ' s - (Complex.I • K_ex) *ᵥ ψ s)
            ((Complex.I • (K_ex - K_tr)) *ᵥ ψ s + (Complex.I • (K_tr - G_loc.K s)) *ᵥ ψ s),
          hvec_tri ((Complex.I • (K_ex - K_tr)) *ᵥ ψ s) ((Complex.I • (K_tr - G_loc.K s)) *ᵥ ψ s),
          hnorm_smul (K_ex - K_tr), hnorm_smul (K_tr - G_loc.K s)]
      have hH'b := hH'_norm s hs
      have h1' : vecNorm (ψ' s - (Complex.I • K_ex) *ᵥ ψ s) ≤
          2 * Real.exp (-(σ ^ 2 / 8)) * (16 * (Λ.card : ℝ)) :=
        le_trans h1 (mul_le_mul_of_nonneg_left hH'b (by positivity))
      have h2' : opNorm (K_ex - K_tr) ≤
          σ * Real.sqrt (2 / Real.pi) * Real.exp (-(T ^ 2 / (2 * σ ^ 2))) * (16 * (Λ.card : ℝ)) :=
        le_trans h2 (mul_le_mul_of_nonneg_left hH'b (by positivity))
      calc vecNorm (ψ' s - (Complex.I • G_loc.K s) *ᵥ ψ s)
          ≤ 2 * Real.exp (-(σ ^ 2 / 8)) * (16 * (Λ.card : ℝ)) +
            σ * Real.sqrt (2 / Real.pi) * Real.exp (-(T ^ 2 / (2 * σ ^ 2))) * (16 * (Λ.card : ℝ)) +
            2 * T * Real.exp (2 * Real.exp 1 * wordHamOverlap word * T - (l_loc : ℝ)) *
              (16 * (Λ.card : ℝ)) := by linarith
        _ = E_tot := by unfold E_tot; ring
    have htrack := vecNorm_unitary_track_Icc_le G_loc.K_cont G_loc.K_herm hψ_deriv hψ'_cont
    have hcont_res : ContinuousOn (fun s => vecNorm (ψ' s - (Complex.I • G_loc.K s) *ᵥ ψ s)) (Set.uIcc 0 1) := by
      have hψ_cont : ContinuousOn ψ (Set.uIcc 0 1) := fun s hs =>
        (hψ_deriv s hs).continuousAt.continuousWithinAt
      have hraw : ContinuousOn (fun s => ψ' s - (Complex.I • G_loc.K s) *ᵥ ψ s) (Set.uIcc 0 1) := by
        rw [continuousOn_pi]; intro σ_i
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
        refine ((continuous_apply σ_i).comp_continuousOn hψ'_cont).sub ?_
        refine my_continuousOn_finset_sum _ _ fun τ _ => ?_
        have h1 : Continuous (fun s => (Complex.I • G_loc.K s) σ_i τ) :=
          ((continuous_apply τ).comp (continuous_apply σ_i : Continuous fun M : ClOp Λ k₀ => M σ_i)).comp
            (hGK_cont.const_smul Complex.I)
        exact h1.continuousOn.mul ((continuous_apply τ).comp_continuousOn hψ_cont)
      have hrew : (fun s => vecNorm (ψ' s - (Complex.I • G_loc.K s) *ᵥ ψ s)) =
          fun s => Real.sqrt (∑ σ_i : FockBasis Λ k₀, ‖(ψ' s - (Complex.I • G_loc.K s) *ᵥ ψ s) σ_i‖ ^ 2) := by
        ext s; rfl
      rw [hrew]
      exact Real.continuous_sqrt.comp_continuousOn
        (my_continuousOn_finset_sum _ _ fun σ_i _ =>
          (continuous_norm.comp_continuousOn ((continuous_apply σ_i).comp_continuousOn hraw)).pow 2)
    have hvec_err : vecNorm (ψ 1 - U_loc *ᵥ ψ 0) ≤ E_tot := by
      calc vecNorm (ψ 1 - U_loc *ᵥ ψ 0)
          ≤ ∫ s in (0 : ℝ)..1, vecNorm (ψ' s - (Complex.I • G_loc.K s) *ᵥ ψ s) := htrack
        _ ≤ ∫ _ in (0 : ℝ)..1, E_tot :=
            intervalIntegral.integral_mono_on zero_le_one hcont_res.intervalIntegrable
              intervalIntegrable_const fun s hs => hres_pt s (by rwa [Set.uIcc_of_le zero_le_one])
        _ = E_tot := by simp
    -- Convert vector error to trace-norm error on density matrices!
    have hrho_eq : U_loc * wordInitPureState word * U_locᴴ - wordFilteredState word =
        -(ketBra (ψ 1) (ψ 1) - ketBra (U_loc *ᵥ ψ 0) (U_loc *ᵥ ψ 0)) := by
      rw [← hket0, ← hket1, mat_mul_ketBra_mul_conj]; abel
    have hneg_tr : ∀ A : ClOp Λ k₀, traceNorm (-A) = traceNorm A := by
      intro A; unfold traceNorm; simp
    rw [hrho_eq, hneg_tr]
    have hnorm_U0 : vecNorm (U_loc *ᵥ ψ 0) = 1 := by
      rw [vecNorm_unitary_mulVec hU_unit, hψ_norm 0 Set.left_mem_uIcc]
    calc traceNorm (ketBra (ψ 1) (ψ 1) - ketBra (U_loc *ᵥ ψ 0) (U_loc *ᵥ ψ 0))
        ≤ 2 * vecNorm (ψ 1 - U_loc *ᵥ ψ 0) :=
          traceNorm_ketBra_sub_le (hψ_norm 1 Set.right_mem_uIcc) hnorm_U0
      _ ≤ 2 * E_tot := mul_le_mul_of_nonneg_left hvec_err zero_le_two
      _ = 32 * (Λ.card : ℝ) *
            (2 * Real.exp (-(σ ^ 2 / 8)) +
             σ * Real.sqrt (2 / Real.pi) * Real.exp (-(T ^ 2 / (2 * σ ^ 2))) +
             2 * T * Real.exp (2 * Real.exp 1 * wordHamOverlap word * T - (l_loc : ℝ))) := by
          unfold E_tot; ring

end PerturbedThermalTriviality
