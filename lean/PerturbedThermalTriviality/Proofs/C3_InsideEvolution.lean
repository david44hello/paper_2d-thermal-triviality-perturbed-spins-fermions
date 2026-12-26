-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_LineEvolution

/-!
# Restricting a line evolution to input intervals

For the first commutator across the boundary, a term starting far away
commutes with every smaller ball. This gives a decaying prefactor in
the weighted conjugation estimate. The second propagation only needs
the ordinary estimate on a ball covering the crossing interval.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace LevelTerms

variable {Λ : Finset Site} {k : ℕ} {α : Type*} (L : LevelTerms Λ k α)
  {M V W W₀ ξ μ : ℝ}

/-- Keep any subfamily with the original interval labels and weights. -/
noncomputable def keep (s : Finset α) (hs : s ⊆ L.labels) : LevelTerms Λ k α where
  c := L.c
  labels := s
  term := L.term
  lo := L.lo
  hi := L.hi
  w := L.w
  range := L.range
  ordered := fun i hi => L.ordered i (hs hi)
  band := fun i hi => L.band i (hs hi)
  cont := fun i hi => L.cont i (hs hi)
  supp := fun i hi => L.supp i (hs hi)
  even := fun i hi => L.even i (hs hi)
  nonneg := fun i hi => L.nonneg i (hs hi)
  bound := fun i hi => L.bound i (hs hi)

lemma keep_moment {s : Finset α} (hs : s ⊆ L.labels) (hm : L.moment ξ M) :
    (L.keep s hs).moment ξ M := by
  intro n
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hs)
    (fun i hi _ => mul_nonneg (Real.exp_pos _).le (L.nonneg i (Finset.mem_filter.mp hi).1))) (hm n)

/-- The observation is zero for radii below the first level of the term. -/
lemma term_commutator {i : α} (hi : i ∈ L.labels)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hξ : 0 ≤ ξ)
    (n : ℕ) (Z : ClOp Λ k) (hs : IsFermSupportedOn (l1Ball Λ n L.c) Z) (he : IsParityEven Z) :
    ‖L.term i u * Z - Z * L.term i u‖ ≤
      (2 * L.w i * Real.exp (-ξ * L.lo i)) * Real.exp (ξ * n) * ‖Z‖ := by
  have hw := L.nonneg i hi
  by_cases hlo : n < L.lo i
  · have hd : Disjoint (L.range i) (l1Ball Λ n L.c) := by
      refine Finset.disjoint_left.mpr fun x hx hy => hlo.not_ge ?_
      exact (Finset.mem_Icc.mp (L.band i hi x hx).2).1.trans (Finset.mem_filter.mp hy).2
    rw [lemma_C_2_part1_disjoint_even_comm _ _ _ _ hd (L.supp i hi u) (L.even i hi u) hs he,
      sub_self, norm_zero]
    positivity
  have hle : (L.lo i : ℝ) ≤ n := by exact_mod_cast le_of_not_gt hlo
  have h1 : 1 ≤ Real.exp (-ξ * L.lo i) * Real.exp (ξ * n) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    nlinarith
  calc
    _ ≤ ‖L.term i u‖ * ‖Z‖ + ‖Z‖ * ‖L.term i u‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ 2 * L.w i * ‖Z‖ := by nlinarith [L.bound i hi u hu, norm_nonneg Z]
    _ ≤ _ := by
      rw [mul_assoc (2 * L.w i) (Real.exp _)]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h1) (norm_nonneg _)

lemma inside_commutator (hM : 0 ≤ M) (hW : 0 ≤ W) (hξ : 0 ≤ ξ)
    (hm : L.moment 0 M) (hw : L.moment (2*M+ξ) W)
    {i : α} (hi : i ∈ L.labels) {n : ℕ} (m : ℕ)
    {a u : ℝ} (ha : 0 ≤ a) (hau : a ≤ u) (hu : u ≤ 1)
    {X : ClOp Λ k} (hs : IsFermSupportedOn (l1Ball Λ n L.c) X) (he : IsParityEven X) :
    let Y := lineConjugate (L.inside m) a u X
    ‖L.term i u * Y - Y * L.term i u‖ ≤
      2 * L.w i * Real.exp (-ξ * L.lo i + ξ*n + 2 * ((n : ℝ)+1) * M + 2*W) * ‖X‖ := by
  let R : ClOp Λ k →L[ℝ] ClOp Λ k :=
    { toFun := fun Z => L.term i u * Z - Z * L.term i u
      map_add' := fun Z U => by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun t Z => by simp [smul_sub]
      cont := (continuous_const.mul continuous_id).sub (continuous_id.mul continuous_const) }
  have hsub := Finset.filter_subset (fun i => L.hi i ≤ m) L.labels
  have hwi := L.nonneg i hi
  have hb := (L.keep _ hsub).line_weighted_bound
    (K := 2 * L.w i * Real.exp (-ξ * L.lo i)) (by positivity) hξ R
    (L.term_commutator hi ⟨ha.trans hau, hu⟩ hξ) hM
    (L.keep_moment hsub hm) (L.keep_moment hsub hw) ha hau hu hs he
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg X))
  simp only [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hwi) zero_le_two
  have h := mul_le_of_le_one_right
    (show 0 ≤ 2 * ((n : ℝ)+1) * M + 2 * W by positivity) (show u-a ≤ 1 by linarith)
  linarith

noncomputable def boundaryCost (M W₀ W μ : ℝ) (n m : ℕ) :=
  2 * Real.exp ((2*M+μ)*n + 2*((n : ℝ)+1)*M + 2*W + 2*M + 2*W₀ - μ*m)

private lemma crossing_cost (hM : 0 ≤ M) (hμ : 0 ≤ μ) {l m r n : ℕ}
    (h : m < r) (a x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (W₀ W : ℝ) :
    Real.exp (2 * ((r : ℝ)+1)*M + 2*W₀) *
      (2 * a * Real.exp (-(2*M+μ) * l + (2*M+μ)*n + 2*((n : ℝ)+1)*M + 2*W) * x) ≤
    boundaryCost M W₀ W μ n m * x *
      (Real.exp ((2*M+μ) * ((Finset.Icc l r).card : ℝ)) * a) := by
  have hrl : (r : ℝ) ≤ (l : ℝ) + ((Finset.Icc l r).card : ℝ) := by
    exact_mod_cast (show r ≤ l + (Finset.Icc l r).card by rw [Nat.card_Icc]; omega)
  have hmr : (m : ℝ) ≤ r := by exact_mod_cast h.le
  unfold boundaryCost
  conv_lhs =>
    rw [show ∀ a b c d e : ℝ, a * (b * c * d * e) = b * c * e * (a * d) from
      fun _ _ _ _ _ => by ring, ← Real.exp_add]
  conv_rhs =>
    rw [show ∀ a b c d e : ℝ, a * b * c * (d * e) = a * e * c * (b * d) from
      fun _ _ _ _ _ => by ring, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hrl (show 0 ≤ 2*M+μ by positivity),
    mul_le_mul_of_nonneg_left hmr hμ]

lemma propagated_crossing (hM : 0 ≤ M) (h₀ : 0 ≤ W₀) (hW : 0 ≤ W) (hμ : 0 ≤ μ)
    (hm : L.moment 0 M) (hw₀ : L.moment (2*M) W₀) (hw : L.moment (2*M+(2*M+μ)) W)
    {i : α} {n m : ℕ} (hi : i ∈ L.crossing m) (hn : n ≤ m)
    {a u b : ℝ} (ha : 0 ≤ a) (hau : a ≤ u) (hub : u ≤ b) (hb : b ≤ 1)
    {X : ClOp Λ k} (hs : IsFermSupportedOn (l1Ball Λ n L.c) X) (he : IsParityEven X) :
    let Y := lineConjugate (L.inside m) a u X
    ‖lineConjugate L.full u b (L.term i u * Y - Y * L.term i u)‖ ≤
      boundaryCost M W₀ W μ n m * ‖X‖ *
        (Real.exp ((2*M+μ) * ((Finset.Icc (L.lo i) (L.hi i)).card : ℝ)) * L.w i) := by
  intro Y
  obtain ⟨hi, _, hhi⟩ := Finset.mem_filter.mp hi
  have hsub {p q : ℕ} (hp : p ≤ q) : l1Ball Λ p L.c ⊆ l1Ball Λ q L.c :=
    fun _ hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
      (Finset.mem_filter.mp hv).2.trans hp⟩
  have hinside := timeOrderedExp_isFermSupportedOn (L.inside_continuous m)
    (L.inside_supp m) (L.inside_even m)
  have heven := timeOrderedExp_isParityEven (L.inside_continuous m) (L.inside_even m)
  have hys : IsFermSupportedOn (l1Ball Λ (L.hi i) L.c) Y :=
    isFermSupportedOn_mono_cg (hsub hhi.le) (isFermSupportedOn_mul_cg
      (isFermSupportedOn_mul_cg (hinside a u) (isFermSupportedOn_mono_cg (hsub hn) hs)) (hinside u a))
  have hye : IsParityEven Y := isParityEven_mul (isParityEven_mul (heven a u) he) (heven u a)
  have ht := L.term_supp_ball i hi le_rfl u
  have hte := L.even i hi u
  have hh := L.line_conjugation_bound hM hm hw₀ (ha.trans hau) hub hb
    (isFermSupportedOn_sub (isFermSupportedOn_mul_cg ht hys) (isFermSupportedOn_mul_cg hys ht))
    (isParityEven_sub (isParityEven_mul hte hye) (isParityEven_mul hye hte))
  have hc := L.inside_commutator hM hW (by positivity : 0 ≤ 2*M+μ) hm hw hi m ha hau
    (hub.trans hb) hs he
  refine hh.trans (le_trans ?_ (crossing_cost hM hμ hhi (L.w i) ‖X‖ (L.nonneg i hi)
    (norm_nonneg _) W₀ W (l := L.lo i) (n := n)))
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity)
    (by linarith))) hc (norm_nonneg _) (Real.exp_pos _).le

/-- The full conjugation and the one using only intervals ending by m
agree up to an exponentially small error at any prescribed rate. -/
theorem compare_inside (hM : 0 ≤ M) (h₀ : 0 ≤ W₀) (hW : 0 ≤ W) (hμ : 0 ≤ μ)
    (hm : L.moment 0 M) (hw₀ : L.moment (2*M) W₀) (hv : L.moment (2*M+μ) V)
    (hw : L.moment (2*M+(2*M+μ)) W) {n m : ℕ} (hn : n ≤ m)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {X : ClOp Λ k} (hs : IsFermSupportedOn (l1Ball Λ n L.c) X) (he : IsParityEven X) :
    ‖lineConjugate L.full a b X - lineConjugate (L.inside m) a b X‖ ≤
      boundaryCost M W₀ W μ n m * ‖X‖ * V := by
  let Y := fun u => lineConjugate (L.inside m) a u X
  let F := fun u => lineConjugate L.full u b
    ((L.full u - L.inside m u) * Y u - Y u * (L.full u - L.inside m u))
  let K := boundaryCost M W₀ W μ n m * ‖X‖
  have hK : 0 ≤ K := by unfold K boundaryCost; positivity
  have hV : 0 ≤ V := le_trans (Finset.sum_nonneg fun i hi =>
    mul_nonneg (Real.exp_pos _).le (L.nonneg i (Finset.mem_filter.mp hi).1)) (hv m)
  have hf (u : ℝ) (hu : u ∈ Set.uIoc a b) : ‖F u‖ ≤ K * V := by
    have huu := Set.uIoc_subset_uIcc hu
    rw [Set.uIcc_of_le hab] at huu
    obtain ⟨hau, hub⟩ := huu
    have hsub : l1Ball Λ n L.c ⊆ l1Ball Λ m L.c :=
      fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.trans hn⟩
    have hp := timeOrderedExp_isFermSupportedOn (L.inside_continuous m)
      (L.inside_supp m) (L.inside_even m)
    have hpe := timeOrderedExp_isParityEven (L.inside_continuous m) (L.inside_even m)
    have hys : IsFermSupportedOn (l1Ball Λ m L.c) (Y u) :=
      isFermSupportedOn_mul_cg (isFermSupportedOn_mul_cg (hp a u)
        (isFermSupportedOn_mono_cg hsub hs)) (hp u a)
    have hye : IsParityEven (Y u) := isParityEven_mul (isParityEven_mul (hpe a u) he) (hpe u a)
    let Z := fun i => L.term i u * Y u - Y u * L.term i u
    have hsum : lineConjugate L.full u b (∑ i ∈ L.crossing m, Z i) =
        ∑ i ∈ L.crossing m, lineConjugate L.full u b (Z i) := by
      simp only [lineConjugate, Finset.mul_sum, Finset.sum_mul]
    unfold F
    rw [L.crossing_commutator m u hys hye, hsum]
    calc
      _ ≤ ∑ i ∈ L.crossing m, ‖lineConjugate L.full u b (Z i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ L.crossing m, K *
          (Real.exp ((2*M+μ) * ((Finset.Icc (L.lo i) (L.hi i)).card : ℝ)) * L.w i) :=
        Finset.sum_le_sum fun i hi =>
          L.propagated_crossing hM h₀ hW hμ hm hw₀ hw hi hn ha hau hub hb hs he
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (L.crossing_moment hv m) hK
  rw [lineConjugate_duhamel L.full_continuous (L.inside_continuous m)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hf).trans ?_
  exact mul_le_of_le_one_right (mul_nonneg hK hV) (by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; linarith)

end LevelTerms

end PerturbedThermalTriviality
