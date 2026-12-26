-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_VerticalCuts

/-!
# Composing local conjugation estimates

An outer frame transports a line estimate by raising its moment.
A product of failure factors on a disjoint seam can first be placed
outside that frame. Only its boxes meeting the original ball count.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

structure BallCost where
  C : ℝ
  rate : ℝ
  hc : 0 ≤ C
  hr : 0 ≤ rate

namespace BallCost

variable {Λ R : Finset Site} {k r : ℕ} {J : ℝ} {α : Type*}
    (b : BallCost)

def Controls (U : ClOp Λ k) : Prop :=
  ∀ (c : Site) (n : ℕ) (X : ClOp Λ k), IsFermSupportedOn (l1Ball Λ n c) X →
    IsParityEven X → ‖U * X * U⁻¹‖ ≤ b.C * Real.exp (b.rate*n) * ‖X‖

noncomputable def start : BallCost := ⟨1,0,zero_le_one,le_rfl⟩

lemma identity : start.Controls (1 : ClOp Λ k) := by
  intro c n X _ _
  simp [start]

noncomputable def step (w : ℝ → ℝ) (hw : ∀ ξ, 0 ≤ w ξ) : BallCost where
  C := b.C * Real.exp (2*w 0 + 2*w (2*w 0 + b.rate))
  rate := 2*w 0 + b.rate
  hc := mul_nonneg b.hc (Real.exp_pos _).le
  hr := add_nonneg (mul_nonneg zero_le_two (hw _)) b.hr

noncomputable def failure : BallCost where
  C := Real.exp 1 * b.C
  rate := 2 + b.rate
  hc := mul_nonneg (Real.exp_pos _).le b.hc
  hr := add_nonneg zero_le_two b.hr

noncomputable def observe (U : ClOp Λ k) : ClOp Λ k →L[ℝ] ClOp Λ k where
  toFun := fun X => U * X * U⁻¹
  map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' := fun t X => by simp
  cont := (continuous_const.mul continuous_id).mul continuous_const

lemma line (w : ℝ → ℝ) (hw : ∀ ξ, 0 ≤ w ξ) (F : ℝ → ClOp Λ k)
    (hF : Continuous F)
    (L : Site → LevelTerms Λ k α)
    (hfull : ∀ c, (L c).full = F) (hc : ∀ c, (L c).c = c)
    (hm : ∀ c ξ, 0 ≤ ξ → (L c).moment ξ (w ξ))
    {U : ClOp Λ k} (hu : b.Controls U) :
    (b.step w hw).Controls (U * timeOrderedExp F 0 1) := by
  intro c n X hs he
  have hl : IsFermSupportedOn (l1Ball Λ n (L c).c) X := by rwa [hc]
  have h := (L c).line_weighted_bound b.hc b.hr (observe U)
    (by rw [hc]; exact hu c) (hw 0) (hm c _ le_rfl)
    (hm c _ (add_nonneg (mul_nonneg zero_le_two (hw 0)) b.hr))
    le_rfl zero_le_one le_rfl hl he
  rw [hfull, sub_zero, mul_one] at h
  have heq : U * timeOrderedExp F 0 1 * X * (U * timeOrderedExp F 0 1)⁻¹ =
      observe U (lineConjugate F 0 1 X) := by
    rw [Matrix.mul_inv_rev, timeOrderedExp_inv_eq hF]
    change _ = U * (timeOrderedExp F 0 1 * X * timeOrderedExp F 1 0) * U⁻¹
    simp only [Matrix.mul_assoc]
  rw [heq]
  refine h.trans_eq ?_
  simp only [step, mul_assoc b.C (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 3
  ring

lemma truncated (A : GaussianLineData Λ k r J α) (z : ℝ) (N : ℕ)
    {w : ℝ → ℝ} (hw : ∀ ξ, 0 ≤ w ξ) (h : A.intervalCost z = w)
    {U : ClOp Λ k} (hu : b.Controls U) :
    (b.step w hw).Controls (U * timeOrderedExp (A.truncated z N) 0 1) := by
  refine b.line w hw _ (A.continuous_truncated z N)
    (fun c => A.levelTerms c z (Finset.range (N+1))) (fun c => A.levelTerms_full c z N)
    (fun _ => rfl) ?_ hu
  intro c ξ hξ
  rw [← h]; exact A.interval_moment _ _ _ hξ

lemma inverse_local {U : ClOp Λ k} (hu : IsUnit U.det)
    (hs : IsFermSupportedOn R U) (he : IsParityEven U) : IsFermSupportedOn R U⁻¹ := by
  have hf : carCondExp R U⁻¹ = U⁻¹ := by
    have h := EvenExpectation.keep_left hs he U⁻¹
    rw [Matrix.mul_nonsing_inv _ hu, (lemma_C_2_part2_carCondExp R R R U he).1] at h
    have h' := congrArg (fun X => U⁻¹ * X) h
    rw [Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul] at h'
    exact h'.symm
  rw [← hf]
  exact (lemma_C_2_part2_carCondExp R R R _ (isParityEven_inv he hu)).2.2.1

open GapTrial

lemma compensations {D : ℝ} {box : α → Finset Site} {A : α → ClOp Λ k}
    (ha : LocalRatios D box A) (T : Finset α) {U : ClOp Λ k}
    (hu : b.Controls U) (hi : IsUnit U.det)
    (hs : IsFermSupportedOn R U) (he : IsParityEven U)
    (hd : ∀ i, Disjoint (box i) R) :
    b.failure.Controls (factors D A T * U) := by
  classical
  intro c n X hx ex
  let V := U * X * U⁻¹
  let B := R ∪ l1Ball Λ n c
  have hV : IsFermSupportedOn B V := isFermSupportedOn_mul_cg (isFermSupportedOn_mul_cg
    (isFermSupportedOn_mono Finset.subset_union_left hs)
    (isFermSupportedOn_mono Finset.subset_union_right hx))
    (isFermSupportedOn_mono Finset.subset_union_left (inverse_local hi hs he))
  have eV := isParityEven_mul (isParityEven_mul he ex) (isParityEven_inv he hi)
  have hc := ha.count T B (Finset.Icc (c.2 - n) (c.2 + n)) (by
    intro i _ y hy h
    have := (Finset.mem_filter.mp ((Finset.mem_union.mp h).resolve_left
      (Finset.disjoint_left.mp (hd i) hy))).2
    unfold l1Dist at this
    rw [Finset.mem_Icc]; omega)
  have hc' : (LocalRatios.active box B T).card ≤ 2*n+1 := by rw [Int.card_Icc] at hc; omega
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hpow : (2 : ℝ) ^ (LocalRatios.active box B T).card ≤ Real.exp 1 * Real.exp (2*n) := by
    calc
      _ ≤ Real.exp 1 ^ (2*n+1) :=
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc').trans
          (pow_le_pow_left₀ zero_le_two h2 _)
      _ = _ := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; push_cast; ring_nf
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc _ U X, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ U⁻¹]
  refine (ha.sparse T hV eV).trans ((mul_le_mul hpow (hu c n X hx ex)
    (norm_nonneg _) (by positivity)).trans_eq ?_)
  simp only [failure, add_mul, Real.exp_add]
  ring

end BallCost

namespace VerticalSeam

open GapTrial

variable {Λ R : Finset Site} {k r : ℕ} {J ℓ : ℝ} {α β : Type*} [DecidableEq β]
  (S : VerticalSeam Λ k r J α β)

def box (i : β) := S.zone ∩ l1Ball Λ S.m (S.mark i)

noncomputable def branch (s f : Finset β) := frame S.D S.ratio S.propagator s f

lemma ratios (hℓ : 0 ≤ ℓ) (hc : S.clearanceCost ℓ ≤ 3 * S.m) :
    LocalRatios S.D S.box S.ratio := by
  have hD : 1 ≤ S.D := Real.one_le_exp_iff.mpr (add_nonneg S.responseCost_nonneg zero_le_one)
  have hE : S.frameError 3 ≤ 1 :=
    le_trans (le_mul_of_one_le_left (S.frameError_nonneg 3) (by nlinarith : 1 ≤ 512 * S.D ^ 2))
      ((S.clearance hc).trans (Real.exp_le_one_iff.mpr (by linarith)))
  have hh (i : β) := S.local_deletion ∅ i le_rfl hE
  refine ⟨hD,?_,?_,fun i => (S.ratio_piece (Finset.notMem_empty i)).2,
    fun i => (hh i).conditioned.1,fun i => (hh i).conditioned.2⟩
  · intro i j hne
    refine Finset.disjoint_left.mpr fun z hx hy => ?_
    obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,hy',he⟩ := Finset.mem_image.mp hy
    have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx').2).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hy').2).2
    unfold l1Dist at h1 h2
    have := S.apart i j hne
    omega
  · intro i
    obtain ⟨hs,he⟩ := S.ratio_piece (Finset.notMem_empty i)
    have hz : IsFermSupportedOn S.zone (S.ratio i) :=
      isFermSupportedOn_mono (Finset.filter_subset _ _) hs
    have hb : IsFermSupportedOn (l1Ball Λ S.m (S.mark i)) (S.ratio i) :=
      (local_props (S.after ∅ i) (hh i).cont (hh i).size (hh i).supp (hh i).even).1
    have h := EvenExpectation.localized hb he S.zone
    rw [EvenExpectation.fixed hz he] at h
    exact h

lemma failures_local (h : LocalRatios S.D S.box S.ratio) (f : Finset β) :
    IsFermSupportedOn S.zone (factors S.D S.ratio f) ∧
      IsParityEven (factors S.D S.ratio f) := by
  unfold factors
  induction f.toList with
  | nil => exact ⟨isFermSupportedOn_one _,isParityEven_one⟩
  | cons i l ih =>
    exact ⟨isFermSupportedOn_mul_cg (isFermSupportedOn_mono Finset.inter_subset_left
      (compensation_supported h.one (h.bound i) (h.supp i) (h.even i))) ih.1,
      isParityEven_mul (compensation_even h.one (h.bound i) (h.even i)) ih.2⟩

lemma branch_local (h : LocalRatios S.D S.box S.ratio) (s f : Finset β) :
    IsFermSupportedOn S.zone (S.branch s f) ∧ IsParityEven (S.branch s f) ∧
      IsUnit (S.branch s f).det := by
  let L := S.kept s (0,0)
  have hs (u : ℝ) : IsFermSupportedOn S.zone (S.generator s u) := by
    refine Submodule.sum_mem _ fun p hp => ?_
    exact isFermSupportedOn_mono (show qbpBall Λ (S.G.center p.2) r p.1 ⊆ S.zone from
      fun _ hx => Finset.mem_biUnion.mpr ⟨p, S.live_sub s hp, hx⟩) (L.supp p hp u)
  have he (u : ℝ) : IsParityEven (S.generator s u) :=
    isParityEven_sum _ _ fun p hp => L.even p hp u
  have hf := S.failures_local h f
  refine ⟨isFermSupportedOn_mul_cg hf.1
    (timeOrderedExp_isFermSupportedOn (S.generator_continuous s) hs he 0 1),
    isParityEven_mul hf.2 (timeOrderedExp_isParityEven (S.generator_continuous s) he 0 1), ?_⟩
  rw [branch,frame,Matrix.det_mul]
  exact (factors_invertible h.one _ h.bound f).mul
    (timeOrderedExp_isUnit_det (S.generator_continuous s) 0 1)

theorem add_branch (h : LocalRatios S.D S.box S.ratio) (s f : Finset β)
    {w : ℝ → ℝ} (hw : ∀ ξ, 0 ≤ w ξ) (hm : S.moment = w)
    (b : BallCost) {U : ClOp Λ k} (hu : b.Controls U) (hi : IsUnit U.det)
    (hs : IsFermSupportedOn R U) (he : IsParityEven U) (hd : Disjoint S.zone R) :
    (b.failure.step w hw).Controls (U * S.branch s f) := by
  have hf := S.failures_local h f
  rw [branch, frame, ← Matrix.mul_assoc, lemma_C_2_part1_disjoint_even_comm _ _ _ _
    hd.symm hs he hf.1 hf.2]
  refine b.failure.line w hw _ (S.generator_continuous s) (S.kept s) (fun _ => rfl)
    (fun _ => rfl) ?_ (b.compensations h f hu hi hs he (fun i =>
      Disjoint.mono_left Finset.inter_subset_left hd))
  intro c ξ hξ
  rw [← hm]; exact S.kept_moment s c hξ

noncomputable def pairCost (w : ℝ → ℝ) (hw : ∀ ξ, 0 ≤ w ξ) :=
  (BallCost.start.failure.step w hw).failure.step w hw

theorem two_branches (T : VerticalSeam Λ k r J α β)
    (hS : LocalRatios S.D S.box S.ratio) (hT : LocalRatios T.D T.box T.ratio)
    (s f s' f' : Finset β) {w : ℝ → ℝ} (hw : ∀ ξ, 0 ≤ w ξ)
    (hm : S.moment = w) (hm' : T.moment = w) (hd : Disjoint S.zone T.zone) :
    (pairCost w hw).Controls (S.branch s f * T.branch s' f') := by
  have first := S.add_branch hS s f hw hm BallCost.start BallCost.identity
    (by simp) (isFermSupportedOn_one ∅) isParityEven_one (by simp)
  rw [Matrix.one_mul] at first
  obtain ⟨hs,he,hi⟩ := S.branch_local hS s f
  exact T.add_branch hT s' f' hw hm' _ first hi hs he hd.symm

end VerticalSeam

end PerturbedThermalTriviality
