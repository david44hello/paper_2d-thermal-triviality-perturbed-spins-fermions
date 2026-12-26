-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_ParallelSplit
public import PerturbedThermalTriviality.Proofs.C3_LineCut

/-!
# Compensation for earlier failed trials

The condition number of the full product can be large. For a local even
operator, only the boxes meeting its support contribute to the estimate.
On a seam the boxes have disjoint row projections.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace GapTrial

variable {Λ : Finset Site} {k : ℕ} {α : Type*} {D : ℝ}
  {box : α → Finset Site} {A : α → ClOp Λ k}

/-- Local gap ratios on one vertical seam. -/
structure LocalRatios (D : ℝ) (box : α → Finset Site) (A : α → ClOp Λ k) : Prop where
  one : 1 ≤ D
  rows : ∀ i j, i ≠ j → Disjoint ((box i).image Prod.snd) ((box j).image Prod.snd)
  supp : ∀ i, IsFermSupportedOn (box i) (A i)
  even : ∀ i, IsParityEven (A i)
  bound : ∀ i, opNorm (A i) ≤ D
  inverse : ∀ i, ∃ B : ClOp Λ k, B * A i = 1 ∧ opNorm B ≤ D

namespace LocalRatios

variable (h : LocalRatios D box A)
include h

lemma disjoint (i j : α) (hne : i ≠ j) : Disjoint (box i) (box j) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  exact Finset.disjoint_left.mp (h.rows i j hne)
    (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy)

lemma commute (i j : α) : Commute (compensation D (A i)) (compensation D (A j)) := by
  by_cases hij : i = j
  · subst j; exact Commute.refl _
  exact lemma_C_2_part1_disjoint_even_comm _ _ _ _ (h.disjoint i j hij)
    (compensation_supported h.one (h.bound i) (h.supp i) (h.even i))
    (compensation_even h.one (h.bound i) (h.even i))
    (compensation_supported h.one (h.bound j) (h.supp j) (h.even j))
    (compensation_even h.one (h.bound j) (h.even j))

lemma outside (i : α) {S : Finset Site} {X : ClOp Λ k}
    (hd : Disjoint (box i) S) (hs : IsFermSupportedOn S X) (he : IsParityEven X) :
    compensation D (A i) * X * (compensation D (A i))⁻¹ = X := by
  have hc := lemma_C_2_part1_disjoint_even_comm _ _ _ _ hd
    (compensation_supported h.one (h.bound i) (h.supp i) (h.even i))
    (compensation_even h.one (h.bound i) (h.even i)) hs he
  rw [hc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (compensation_bounds h.one (h.bound i)).1,
    Matrix.mul_one]

lemma cost (i : α) (X : ClOp Λ k) :
    ‖compensation D (A i) * X * (compensation D (A i))⁻¹‖ ≤ 2 * ‖X‖ := by
  obtain ⟨_, hb, hi⟩ := compensation_bounds h.one (h.bound i)
  let B := compensation D (A i)
  calc
    _ ≤ ‖B * X‖ * ‖B⁻¹‖ := norm_mul_le _ _
    _ ≤ (5 / 4 * ‖X‖) * (4 / 3) :=
      mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) hi (norm_nonneg _) (by positivity)
    _ ≤ 2 * ‖X‖ := by linarith [norm_nonneg X]

variable [DecidableEq α]

lemma right_insert (i : α) (T : Finset α) (hi : i ∉ T) :
    factors D A (insert i T) = factors D A T * compensation D (A i) := by
  rw [factors_insert D A (fun a b => h.commute a b) hi]
  change Commute _ _
  unfold factors
  induction T.toList with
  | nil => exact Commute.one_right _
  | cons a l ih => exact (h.commute i a).mul_right ih

omit h [DecidableEq α] in
def active (box : α → Finset Site) (S : Finset Site) (T : Finset α) : Finset α :=
  T.filter fun i => ¬ Disjoint (box i) S

lemma sparse (T : Finset α) {S : Finset Site} {X : ClOp Λ k}
    (hs : IsFermSupportedOn S X) (he : IsParityEven X) :
    ‖factors D A T * X * (factors D A T)⁻¹‖ ≤ 2 ^ (active box S T).card * ‖X‖ := by
  induction T using Finset.induction_on with
  | empty => simp [factors, active]
  | @insert i T hi ih =>
    by_cases hd : Disjoint (box i) S
    · have ha : active box S (insert i T) = active box S T := by
        simp [active, Finset.filter_insert, hd]
      rw [ha, h.right_insert i T hi, Matrix.mul_inv_rev]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (compensation D (A i)) X,
        ← Matrix.mul_assoc (compensation D (A i) * X), h.outside i hd hs he]
      simpa only [Matrix.mul_assoc] using ih
    · have ha : active box S (insert i T) = insert i (active box S T) := by
        simp [active, Finset.filter_insert, hd]
      have hn : i ∉ active box S T := fun hx => hi (Finset.mem_filter.mp hx).1
      rw [ha, Finset.card_insert_of_notMem hn, pow_succ', mul_assoc (2 : ℝ),
        factors_insert D A (fun a b => h.commute a b) hi, Matrix.mul_inv_rev]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih zero_le_two)
      simpa only [Matrix.mul_assoc] using h.cost i (factors D A T * X * (factors D A T)⁻¹)

omit [DecidableEq α] in
lemma count (T : Finset α) (S : Finset Site) (rows : Finset ℤ)
    (hr : ∀ i ∈ T, ∀ x ∈ box i, x ∈ S → x.2 ∈ rows) :
    (active box S T).card ≤ rows.card := by
  classical
  have hw (i : α) (hi : i ∈ active box S T) : ∃ x ∈ box i, x ∈ S :=
    Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
  choose! x hx hy using hw
  refine Finset.card_le_card_of_injOn (fun i => (x i).2)
    (fun i hi => hr i (Finset.mem_filter.mp hi).1 _ (hx i hi) (hy i hi)) ?_
  intro i hi j hj he
  by_contra hij
  apply Finset.disjoint_left.mp (h.rows i j hij) (Finset.mem_image_of_mem _ (hx i hi))
  rw [show (x i).2 = (x j).2 from he]
  exact Finset.mem_image_of_mem _ (hx j hj)

lemma ball_bound (T : Finset α) (c : Site) (n : ℕ) (X : ClOp Λ k)
    (hs : IsFermSupportedOn (l1Ball Λ n c) X) (he : IsParityEven X) :
    ‖factors D A T * X * (factors D A T)⁻¹‖ ≤
      Real.exp 1 * Real.exp (2 * n) * ‖X‖ := by
  have hc := h.count T (l1Ball Λ n c) (Finset.Icc (c.2 - n) (c.2 + n)) (by
    intro i _ x _ hx
    have := (Finset.mem_filter.mp hx).2
    unfold l1Dist at this
    rw [Finset.mem_Icc]; omega)
  have hc' : (active box (l1Ball Λ n c) T).card ≤ 2*n+1 := by
    rw [Int.card_Icc] at hc; omega
  refine (h.sparse T hs he).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg X))
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ Real.exp 1 ^ (2*n+1) :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc').trans
        (pow_le_pow_left₀ zero_le_two h2 _)
    _ = _ := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; push_cast; ring_nf

/-- The previous failures can surround a fresh Gaussian cut. The deletion
cost depends on their local density, independently of their total count. -/
theorem framed_cut {r : ℕ} {J : ℝ} {β : Type*} (G : GaussianLineData Λ k r J β)
    (T : Finset α) (z : ℝ) (N : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    let B := factors D A T
    let P := G.truncated z N
    let F := G.generator z
    let err := Real.exp (G.deletionCost z (Real.exp 1) 2 lam *
      G.totalStrength * Real.exp (-lam * N)) - 1
    ‖B * (timeOrderedExp P 0 1 * timeOrderedExp F 1 0) * B⁻¹ - 1‖ ≤ err ∧
    ‖B * (timeOrderedExp F 0 1 * timeOrderedExp P 1 0) * B⁻¹ - 1‖ ≤ err := by
  have hi := factors_invertible h.one A h.bound T
  exact G.gaussian_line_ratio z N (Real.exp_pos _).le zero_le_two hlam
    (Matrix.mul_nonsing_inv _ hi) (Matrix.nonsing_inv_mul _ hi) (h.ball_bound T)

omit h [DecidableEq α] in
/-- The original row interval and its j-row enlargement. -/
def band (Λ : Finset Site) (a b : ℤ) (j : ℕ) :=
  Λ.filter fun x => a - j ≤ x.2 ∧ x.2 ≤ b + j

omit [DecidableEq α] in
lemma band_count (T : Finset α) (a b : ℤ) (j : ℕ)
    (hfree : ∀ i ∈ T, Disjoint (box i) (band Λ a b 0)) :
    (active box (band Λ a b j) T).card ≤ 2*j := by
  let L := Finset.Icc (a - j) (a - 1)
  let R := Finset.Icc (b + 1) (b + j)
  refine (h.count T _ (L ∪ R) ?_).trans ((Finset.card_union_le L R).trans ?_)
  · intro i hi x hx hs
    obtain ⟨hΛ, h1, h2⟩ := Finset.mem_filter.mp hs
    have hn := Finset.disjoint_left.mp (hfree i hi) hx
    simp only [band, Finset.mem_filter, hΛ, true_and, Nat.cast_zero, sub_zero, add_zero] at hn
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    omega
  · simp only [L, R, Int.card_Icc]; omega

lemma fixed {S : Finset Site} (T : Finset α) (hfree : ∀ i ∈ T, Disjoint (box i) S)
    {X : ClOp Λ k} (hs : IsFermSupportedOn S X) (he : IsParityEven X) :
    factors D A T * X * (factors D A T)⁻¹ = X := by
  induction T using Finset.induction_on with
  | empty => simp [factors]
  | @insert i T hi ih =>
    rw [h.right_insert i T hi, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (compensation D (A i)) X,
      ← Matrix.mul_assoc (compensation D (A i) * X),
      h.outside i (hfree _ (Finset.mem_insert_self _ _)) hs he]
    simpa only [Matrix.mul_assoc] using ih (fun j hj => hfree j (Finset.mem_insert_of_mem hj))

lemma band_cost (T : Finset α) {a b : ℤ} (j : ℕ)
    (hfree : ∀ i ∈ T, Disjoint (box i) (band Λ a b 0))
    {X : ClOp Λ k} (hs : IsFermSupportedOn (band Λ a b j) X) (he : IsParityEven X) :
    ‖factors D A T * X * (factors D A T)⁻¹‖ ≤ 4 ^ j * ‖X‖ := by
  refine (h.sparse T hs he).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg X))
  have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (h.band_count T a b j hfree)
  rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at hh
  exact hh

/-- Telescoping over increasing clearances removes the dependence on
the number of old failures. The unconjugated approximation error at
clearance j is at most E times (1/8)^j. -/
theorem compare (T : Finset α) {a b : ℤ}
    (hfree : ∀ i ∈ T, Disjoint (box i) (band Λ a b 0))
    (X : ClOp Λ k) (Q : ℕ → ClOp Λ k) (N : ℕ) (hN : Q N = X)
    (hs : ∀ j, IsFermSupportedOn (band Λ a b j) (Q j))
    (he : ∀ j, IsParityEven (Q j))
    {E : ℝ} (hE : 0 ≤ E) (herr : ∀ j, ‖Q j - X‖ ≤ E * (1 / 8) ^ j) :
    ‖factors D A T * X * (factors D A T)⁻¹ - Q 0‖ ≤ 16 * E := by
  let B := factors D A T
  let Y := fun j => B * Q j * B⁻¹
  have hstep (j : ℕ) : ‖Y (j+1) - Y j‖ ≤ 8 * E * (1 / 2 : ℝ) ^ j := by
    have sub : band Λ a b j ⊆ band Λ a b (j+1) := by
      intro x hx
      obtain ⟨hx, hx1, hx2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx, by omega, by omega⟩
    have hloc := isFermSupportedOn_sub (hs (j+1)) (isFermSupportedOn_mono sub (hs j))
    have hdiff : ‖Q (j+1) - Q j‖ ≤ 2 * E * (1 / 8 : ℝ) ^ j := by
      have hm := norm_sub_le (Q (j+1) - X) (Q j - X)
      rw [sub_sub_sub_cancel_right] at hm
      refine hm.trans ((add_le_add (herr _) (herr _)).trans ?_)
      rw [pow_succ]
      nlinarith [show 0 ≤ E * (1 / 8 : ℝ) ^ j by positivity]
    unfold Y
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    refine (h.band_cost T (j+1) hfree hloc (isParityEven_sub (he _) (he _))).trans
      ((mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq ?_)
    rw [pow_succ, show (1 / 2 : ℝ) = 4 * (1 / 8) by norm_num, mul_pow]
    ring
  have htotal (n : ℕ) : ‖Y n - Q 0‖ ≤ 16 * E * (1 - (1 / 2 : ℝ) ^ n) := by
    induction n with
    | zero =>
      change ‖factors D A T * Q 0 * (factors D A T)⁻¹ - Q 0‖ ≤ _
      rw [h.fixed T hfree (hs 0) (he 0)]; simp
    | succ j ih =>
      have htri := norm_add_le (Y (j+1) - Y j) (Y j - Q 0)
      rw [sub_add_sub_cancel] at htri
      exact htri.trans
        ((add_le_add (hstep j) ih).trans_eq (by rw [pow_succ]; ring))
  have hh := htotal N
  unfold Y at hh
  rw [hN] at hh
  exact hh.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))

/-- A family of comparisons in the original frame suffices for the
adaptive binary expansion. The estimate does not depend on which other
gaps failed, nor on the order of their trials. -/
theorem family {E Δ : ℝ} (hE : 0 ≤ E) (hloss : 16 * E ≤ Δ)
    (hsmall : Δ ≤ 1 / (2 * D)) (P : Finset α → ClOp Λ k)
    (hP : ∀ S, IsUnit (P S).det)
    (a b : α → ℤ) (hbox : ∀ i, band Λ (a i) (b i) 0 ⊆ box i)
    (hlocal : ∀ S : Finset α, ∀ i, i ∉ S →
      ∃ (Q : ℕ → ClOp Λ k) (N : ℕ), Q 0 = A i ∧ Q N = P (insert i S) * (P S)⁻¹ ∧
        (∀ j, IsFermSupportedOn (band Λ (a i) (b i) j) (Q j)) ∧
        (∀ j, IsParityEven (Q j)) ∧
        (∀ j, ‖Q j - P (insert i S) * (P S)⁻¹‖ ≤ E * (1 / 8) ^ j)) :
    Family (word D Δ A P) (1 / (32 * D ^ 4)) (4 * Δ) := by
  have hΔ : 0 ≤ Δ := le_trans (by positivity) hloss
  refine disjoint_gap_family h.one hΔ hsmall box A P h.disjoint h.supp h.even
    h.bound h.inverse hP ?_
  intro S T _ i hi ht
  obtain ⟨Q, N, h0, hN, hs, he, herr⟩ := hlocal S i hi
  have hfree : ∀ j ∈ T, Disjoint (box j) (band Λ (a i) (b i) 0) := by
    intro j hj
    have hne : j ≠ i := by rintro rfl; contradiction
    exact (h.disjoint j i hne).mono_right (hbox i)
  rw [adjustedRatio, ← h0]
  exact (h.compare T hfree _ Q N hN hs he hE herr).trans hloss

end LocalRatios
end GapTrial

end PerturbedThermalTriviality
