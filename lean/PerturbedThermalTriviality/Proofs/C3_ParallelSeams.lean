-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_SeamSegments
public import PerturbedThermalTriviality.Proofs.C3_Amplitude

/-!
# Parallel gap trials

For disjoint seams the same positive comparisons hold after tensoring
with the other seam weights. This permits adjacent trials on distinct
seams to be tested in either order.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace GapTrial

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι]
  {X Y N C : Matrix ι ι ℂ} {p q loss loss' : ℝ}

lemma Split.weaken (h : Split X Y N p loss) (hx : X.PosSemidef) (hp : q ≤ p) (hl : loss ≤ loss') :
    Split X Y N q loss' :=
  ⟨h.yes_pos, h.no_pos, loewnerLe_trans (loewnerLe_smul_mono hx hp) h.yes_lower,
   h.retained_upper, loewnerLe_trans (loewnerLe_smul_mono hx (sub_le_sub_left hl 1))
    h.retained_lower⟩

lemma Split.spectator (h : Split X Y N p loss) (hc : C.PosSemidef)
    (hx : X * C = C * X) (hy : Y * C = C * Y) (hn : N * C = C * N) :
    Split (X * C) (Y * C) (N * C) p loss := by
  have hs : (Y + N) * C = C * (Y + N) := by rw [Matrix.add_mul, Matrix.mul_add, hy, hn]
  have hsc (c : ℂ) : (c • X) * C = C * (c • X) := by rw [Matrix.smul_mul, Matrix.mul_smul, hx]
  refine ⟨posSemidef_mul_comm_b1 h.yes_pos hc hy, posSemidef_mul_comm_b1 h.no_pos hc hn,
    ?_, ?_, ?_⟩
  · simpa only [Matrix.smul_mul] using loewnerLe_mul_comm_right h.yes_lower hc (hsc _) hy
  · simpa only [Matrix.add_mul] using loewnerLe_mul_comm_right h.retained_upper hc hs hx
  · simpa only [Matrix.smul_mul, Matrix.add_mul] using
      loewnerLe_mul_comm_right h.retained_lower hc (hsc _) hs

variable [DecidableEq α] [DecidableEq β]

def slice (s : Finset (α × β)) (i : α) :=
  (s.filter fun p => p.1 = i).image Prod.snd

lemma mem_slice {s : Finset (α × β)} {i : α} {j : β} : j ∈ slice s i ↔ (i,j) ∈ s := by
  simp [slice]

lemma slice_insert (s : Finset (α × β)) (i : α) (j : β) :
    slice (insert (i,j) s) i = insert j (slice s i) := by
  ext; simp [mem_slice]

lemma slice_other (s : Finset (α × β)) {i i' : α} (hne : i' ≠ i) (j : β) :
    slice (insert (i,j) s) i' = slice s i' := by
  ext; simp [mem_slice, hne]

lemma slice_disjoint {s t : Finset (α × β)} (h : Disjoint s t) (i : α) :
    Disjoint (slice s i) (slice t i) :=
  Finset.disjoint_left.mpr fun _ hs ht => Finset.disjoint_left.mp h
    (mem_slice.mp hs) (mem_slice.mp ht)

variable (W : α → Finset β → Finset β → Matrix ι ι ℂ)

noncomputable def combine (I : Finset α) (s t : Finset (α × β)) :=
  I.toList.foldr (fun i acc => W i (slice s i) (slice t i) * acc) 1

variable (hcomm : ∀ i j, i ≠ j → ∀ a b c d, W i a b * W j c d = W j c d * W i a b)

include hcomm in
lemma combine_pos (hpos : ∀ i a b, (W i a b).PosSemidef)
    (I : Finset α) (s t : Finset (α × β)) : (combine W I s t).PosSemidef := by
  apply posSemidef_foldr_mul_b1 (fun i => W i (slice s i) (slice t i))
  · exact fun i _ => hpos i _ _
  · intro i _ j _
    by_cases h : i = j
    · subst j; rfl
    exact hcomm _ _ h _ _ _ _

include hcomm in
lemma combine_comm {I : Finset α} {i : α} (hi : i ∉ I) (a b : Finset β)
    (s t : Finset (α × β)) :
    W i a b * combine W I s t = combine W I s t * W i a b := by
  refine foldr_mul_comm_left_b1 (fun j => W j (slice s j) (slice t j)) _ _ ?_
  intro j hj
  exact hcomm i j (by rintro rfl; exact hi (Finset.mem_toList.mp hj)) _ _ _ _

include hcomm in
lemma combine_first {I : Finset α} {i : α} (hi : i ∈ I) (s t : Finset (α × β)) :
    combine W I s t =
      W i (slice s i) (slice t i) * combine W (I.erase i) s t := by
  conv_lhs => rw [← Finset.insert_erase hi]
  apply finset_foldr_insert_b1 (fun j => W j (slice s j) (slice t j)) (Finset.notMem_erase _ _)
  intro a _ b _
  by_cases hab : a = b
  · subst b; rfl
  exact hcomm _ _ hab _ _ _ _

lemma combine_skip {I : Finset α} {i : α} (hi : i ∉ I)
    (j : β) (s t : Finset (α × β)) :
    combine W I (insert (i,j) s) t = combine W I s t ∧
    combine W I s (insert (i,j) t) = combine W I s t := by
  have h (a : α) (ha : a ∈ I.toList) : a ≠ i := by
    rintro rfl; exact hi (Finset.mem_toList.mp ha)
  constructor
  · refine foldr_mul_congr_b1 (fun a => W a (slice (insert (i,j) s) a) (slice t a))
      (fun a => W a (slice s a) (slice t a)) _ ?_
    intro a ha; rw [slice_other _ (h a ha)]
  · refine foldr_mul_congr_b1 (fun a => W a (slice s a) (slice (insert (i,j) t) a))
      (fun a => W a (slice s a) (slice t a)) _ ?_
    intro a ha; rw [slice_other _ (h a ha)]

include hcomm in
theorem combine_family [Fintype α] (h : ∀ i, Family (W i) p loss) :
    Family (combine W Finset.univ) p loss := by
  have hpos := fun i => (h i).pos
  refine ⟨combine_pos W hcomm hpos _, ?_⟩
  rintro s t hst ⟨i,j⟩ hs ht
  have hi := Finset.mem_univ i
  have he := Finset.notMem_erase i (Finset.univ : Finset α)
  have hstep := (h i).step _ _ (slice_disjoint hst i) j (mt mem_slice.mp hs) (mt mem_slice.mp ht)
  obtain ⟨hy, hn⟩ := combine_skip W he j s t
  rw [combine_first W hcomm hi, combine_first W hcomm hi (insert (i,j) s),
    combine_first W hcomm hi s (insert (i,j) t), hy, hn, slice_insert, slice_insert]
  exact hstep.spectator (combine_pos W hcomm hpos _ _ _)
    (combine_comm W hcomm he _ _ _ _) (combine_comm W hcomm he _ _ _ _)
    (combine_comm W hcomm he _ _ _ _)

end GapTrial

namespace VerticalSeam

variable {Λ : Finset Site} {k r : ℕ} {J : ℝ} {α β γ : Type*} [DecidableEq β]
  (S : VerticalSeam Λ k r J α β)

noncomputable def weight (ℓ : ℝ) := GapTrial.word S.D (S.trialError ℓ) S.ratio S.propagator

lemma supported_weight {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hc : S.clearanceCost ℓ ≤ 3 * S.m)
    (s f : Finset β) :
    IsFermSupportedOn S.zone (S.weight ℓ s f) ∧ IsParityEven (S.weight ℓ s f) := by
  have hD : 1 ≤ S.D := Real.one_le_exp_iff.mpr (add_nonneg S.responseCost_nonneg zero_le_one)
  have he : S.frameError 3 ≤ 1 :=
    le_trans (le_mul_of_one_le_left (S.frameError_nonneg 3) (by nlinarith : 1 ≤ 512 * S.D ^ 2))
      ((S.clearance hc).trans (Real.exp_le_one_iff.mpr (by linarith)))
  let L := S.kept s (0,0)
  have hs (u : ℝ) : IsFermSupportedOn S.zone (S.generator s u) := by
    refine Submodule.sum_mem _ fun p hp => ?_
    exact isFermSupportedOn_mono (show qbpBall Λ (S.G.center p.2) r p.1 ⊆ S.zone from
      fun _ hx => Finset.mem_biUnion.mpr ⟨p, S.live_sub s hp, hx⟩) (L.supp p hp u)
  have hp (u : ℝ) : IsParityEven (S.generator s u) :=
    isParityEven_sum _ _ fun p hp => L.even p hp u
  have hframe : IsFermSupportedOn S.zone (GapTrial.frame S.D S.ratio S.propagator s f) ∧
      IsParityEven (GapTrial.frame S.D S.ratio S.propagator s f) := by
    have hf : IsFermSupportedOn S.zone (GapTrial.factors S.D S.ratio f) ∧
        IsParityEven (GapTrial.factors S.D S.ratio f) := by
      unfold GapTrial.factors
      induction f.toList with
      | nil => exact ⟨isFermSupportedOn_one _, isParityEven_one⟩
      | cons i l ih =>
        have hb : opNorm (S.ratio i) ≤ S.D := (S.local_deletion ∅ i le_rfl he).conditioned.1
        obtain ⟨hl, hv⟩ := S.ratio_piece (Finset.notMem_empty i)
        have hz : IsFermSupportedOn S.zone (S.ratio i) :=
          isFermSupportedOn_mono (Finset.filter_subset _ _) hl
        exact ⟨isFermSupportedOn_mul_cg (GapTrial.compensation_supported hD hb hz hv) ih.1,
          isParityEven_mul (GapTrial.compensation_even hD hb hv) ih.2⟩
    exact ⟨isFermSupportedOn_mul_cg hf.1 (timeOrderedExp_isFermSupportedOn
      (S.generator_continuous s) hs hp 0 1), isParityEven_mul hf.2
      (timeOrderedExp_isParityEven (S.generator_continuous s) hp 0 1)⟩
  exact ⟨isFermSupportedOn_smul _ (isFermSupportedOn_mul_cg
      (isFermSupportedOn_conjTranspose hframe.1) hframe.1),
    isParityEven_smul _ (isParityEven_mul (isParityEven_conjTranspose hframe.2) hframe.2)⟩

/-- On parallel disjoint seams a pair of neighboring tests can be
examined in either order. Both the loss and the rate are uniform. -/
theorem parallel [Fintype γ] [DecidableEq γ] (V : γ → VerticalSeam Λ k r J α β)
    {ℓ p : ℝ} (hℓ : 0 ≤ ℓ) (hc : ∀ i, (V i).clearanceCost ℓ ≤ 3 * (V i).m)
    (hd : ∀ i j, i ≠ j → Disjoint (V i).zone (V j).zone)
    (hp : ∀ i, p ≤ 1 / (32 * (V i).D ^ 4)) :
    GapTrial.Family (GapTrial.combine (fun i => (V i).weight ℓ) Finset.univ)
      p (Real.exp (-ℓ) / 8) := by
  apply GapTrial.combine_family
  · intro i j hij s t s' t'
    have hi := (V i).supported_weight hℓ (hc i) s t
    have hj := (V j).supported_weight hℓ (hc j) s' t'
    exact lemma_C_2_part1_disjoint_even_comm _ _ _ _ (hd i j hij) hi.1 hi.2 hj.1 hj.2
  · intro i
    obtain ⟨h, hle, _⟩ := (V i).seam_split hℓ (hc i)
    exact ⟨h.pos, fun s t hst j hs ht =>
      (h.step s t hst j hs ht).weaken (h.pos s t) (hp i) hle⟩

end VerticalSeam

namespace GapTrial

variable {α β ι κ : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {X : Finset α → Finset α → Matrix ι ι ℂ}
  {p loss : ℝ}

lemma Family.selected_pos (h : Family X p loss) (E : Finset α → Prop)
    (l : List α) (s f : Finset α) : (binarySum (selected E X) l s f).PosSemidef := by
  induction l generalizing s f with
  | nil => rw [binarySum, selected]; split; exact h.pos _ _; exact Matrix.PosSemidef.zero
  | cons _ _ ih => exact Matrix.PosSemidef.add (ih _ _) (ih _ _)

omit [Fintype ι] [DecidableEq ι] in
lemma partition (E : Finset α → Prop) (X : Finset α → Finset α → Matrix ι ι ℂ)
    (l : List α) (s f : Finset α) :
    binarySum (selected (fun u => ¬ E u) X) l s f + binarySum (selected E X) l s f =
      binarySum X l s f := by
  classical
  induction l generalizing s f with
  | nil => by_cases h : E s <;> simp [binarySum, selected, h]
  | cons a l ih =>
    rw [binarySum, binarySum, binarySum, add_add_add_comm, ih, ih]

/-- The simultaneous window event and the total rejected branches are
charged before applying a common positive continuation. -/
theorem Family.accept_windows (h : Family X p loss) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hl : loss ≤ 1) (I : Finset β) (E : β → Finset α → Prop) (w : β → List (α × α))
    (order : List α) (hnd : order.Nodup)
    (hperm : ∀ k ∈ I, ∃ l, order.Perm (pairs (w k) ++ l))
    (hexcl : ∀ k ∈ I, ∀ q ∈ w k, ∀ U, q.1 ∈ U → q.2 ∈ U → ¬ E k U)
    (r : ℝ) (hr : (∑ k ∈ I, Real.exp (-(p ^ 2) * (w k).length)) + order.length * loss ≤ r) :
    let Y := binarySum (selected (fun U => ¬ ∃ k ∈ I, E k U) X) order ∅ ∅
    Y.PosSemidef ∧ loewnerLe Y (X ∅ ∅) ∧ loewnerLe (X ∅ ∅ - Y) ((r : ℂ) • X ∅ ∅) := by
  intro Y
  let F := fun U => ∃ k ∈ I, E k U
  let B := binarySum (selected F X) order ∅ ∅
  have hpre : Prefix ∅ ∅ order := ⟨by simp, hnd, by simp⟩
  obtain ⟨R, hR, heq, hle⟩ := h.total_discard hl hpre
  have hpart : Y + B = binarySum X order ∅ ∅ := partition F X order ∅ ∅
  have hsub : X ∅ ∅ - Y = B + R := by rw [heq, ← hpart]; abel
  refine ⟨h.selected_pos _ _ _ _, h.keep_selected _ hpre, ?_⟩
  rw [hsub]
  have hsum := loewnerLe_add (h.windows_union hp hp' I E w order hnd hperm hexcl) hle
  rw [← add_smul, ← Complex.ofReal_add] at hsum
  exact loewnerLe_trans hsum (loewnerLe_smul_mono (h.pos _ _) hr)

/-- Normalize only after all windows have been selected and a common
positive map has been applied to the unnormalized weight. -/
theorem after_positive_map {Y Z : Matrix ι ι ℂ} (hy : Y.PosSemidef)
    (hz : Z.PosSemidef) (hle : loewnerLe Y Z) {r : ℝ} (hr : r < 1)
    (hcost : loewnerLe (Z - Y) ((r : ℂ) • Z))
    (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (hp : ∀ A, A.PosSemidef → (L A).PosSemidef)
    (ht : 0 < (L Z).trace.re) :
    0 < (L Y).trace.re ∧
    traceNorm ((L Y).trace⁻¹ • L Y - (L Z).trace⁻¹ • L Z) ≤ 2*r := by
  have h0 := hp (Z - Y) hle
  rw [map_sub] at h0
  have h1 : loewnerLe (L Z - L Y) ((r : ℂ) • L Z) := by
    have h := hp _ hcost
    rwa [map_sub, map_smul, map_sub] at h
  apply CutAmplitude.normalize_error (hp _ hz) (hp _ hy) ht hr
  rw [← neg_sub (L Z), CutAmplitude.traceNorm_neg, CutAmplitude.traceNorm_psd h0]
  have h := loewnerLe_trace_re h1
  rwa [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h

omit [DecidableEq α] in
lemma total_window_error (I : Finset β) (w : β → List (α × α)) (order : List α)
    {n : ℕ} {ε : ℝ} (hn : 0 < n) (hε : 0 < ε)
    (hw : I.card ≤ n) (ht : order.length ≤ n)
    (hl : loss ≤ Real.exp (-Real.log (100 * (n : ℝ) / ε)) / 8)
    (hm : ∀ i ∈ I, Real.log (100 * (n : ℝ) / ε) ≤ p ^ 2 * (w i).length) :
    (∑ i ∈ I, Real.exp (-(p ^ 2) * (w i).length)) + order.length * loss ≤ 9 * ε / 800 := by
  let ℓ := Real.log (100 * (n : ℝ) / ε)
  have he : (n : ℝ) * Real.exp (-ℓ) = ε / 100 := by
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 100 * (n : ℝ) / ε)]
    field_simp
  have h1 : (∑ i ∈ I, Real.exp (-(p ^ 2) * (w i).length)) ≤ ε / 100 := by
    calc
      _ ≤ ∑ _i ∈ I, Real.exp (-ℓ) := Finset.sum_le_sum fun i hi =>
        Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg (hm i hi))
      _ = I.card * Real.exp (-ℓ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * Real.exp (-ℓ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by positivity)
      _ = _ := he
  have h2 : order.length * loss ≤ ε / 800 := by
    calc
      _ ≤ order.length * (Real.exp (-ℓ) / 8) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ (n : ℝ) * (Real.exp (-ℓ) / 8) := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
      _ = _ := by rw [← mul_div_assoc, he]; ring
  linarith

end GapTrial

end PerturbedThermalTriviality
