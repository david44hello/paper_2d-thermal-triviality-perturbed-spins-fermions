-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_LegProduct
public import PerturbedThermalTriviality.Proofs.C3_Reduction

/-!
# Local resources, filters and a retained branch

Local projector traces acquire the spectator dimension when embedded.
Hermitian filters keep their norm bound under the same embedding.
The final state is normalized only once, by its actual trace.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace RetainedLeaf

open LegProduct

variable {Λ S : Finset Site} {k a : ℕ}

lemma embed_sub (h : S ⊆ Λ) (X Y : ClOp S k) :
    embedFerm h (X-Y) = embedFerm h X - embedFerm h Y := by
  rw [sub_eq_add_neg, embedFerm_add, ← neg_one_smul ℂ Y, embedFerm_smul, neg_one_smul, sub_eq_add_neg]

lemma embed_order (h : S ⊆ Λ) {X Y : ClOp S k} (hxy : loewnerLe X Y) :
    loewnerLe (embedFerm h X) (embedFerm h Y) := by
  rw [loewnerLe, ← embed_sub]
  exact embed_pos h hxy

lemma filter_norm (h : S ⊆ Λ) {M : ClOp S k} (hm : M.IsHermitian) :
    opNorm (embedFerm h M - 1) ≤ opNorm (M-1) := by
  have hh : (M-1).IsHermitian := hm.sub Matrix.isHermitian_one
  have he : (embedFerm h (M-1)).IsHermitian := by
    rw [Matrix.IsHermitian, ← embedFerm_conjTranspose_ba, hh.eq]
  obtain ⟨hl, hu⟩ := hermitian_loewner_bounds hh
  have h1 := embed_order h hl
  have h2 := embed_order h hu
  rw [embedFerm_smul, embedFerm_one] at h1 h2
  rw [← embedFerm_one h, ← embed_sub]
  exact opNorm_le_of_hermitian_loewner he (opNorm_nonneg _) h1 h2

lemma resource_trace (h : S ⊆ Λ) {X : ClOp S k} (hx : X.trace = 1) :
    (embedFerm h X).trace = (2 : ℂ) ^ (k * (Λ \ S).card) := by
  apply mul_left_cancel₀ (pow_ne_zero (k*S.card) (by norm_num : (2 : ℂ) ≠ 0))
  rw [embedFerm_trace, hx, mul_one, ← pow_add, ← Nat.mul_add,
    Finset.card_sdiff_of_subset h, Nat.add_sub_of_le (Finset.card_le_card h)]

lemma trace_anc (X : ClOp Λ (k+a)) : (fermPartialTraceAnc (anc := a) X).trace = X.trace := by
  have h0 : majoranaMonomial (∅ : Finset (MajoranaIdx Λ k)) = 1 := by
    simp [majoranaMonomial, majoranaOrderedList]
  have h1 : majoranaMonomial (∅ : Finset (MajoranaIdx Λ (k+a))) = 1 := by
    simp [majoranaMonomial, majoranaOrderedList]
  have ht (I : Finset (MajoranaIdx Λ k)) :
      (majoranaMonomial I).trace = if I = ∅ then (2 : ℂ) ^ (k * Λ.card) else 0 := by
    have hh := majoranaMonomial_trace_ortho (∅ : Finset (MajoranaIdx Λ k)) I
    rw [h0, Matrix.conjTranspose_one, Matrix.one_mul] at hh
    simpa only [eq_comm] using hh
  rw [fermPartialTraceAnc, Matrix.trace_smul, Matrix.trace_sum, Finset.sum_eq_single ∅,
    Matrix.trace_smul, ht]
  · simp only [liftAncModes, Finset.image_empty, h1, Matrix.conjTranspose_one, Matrix.one_mul,
      ↓reduceIte, smul_eq_mul]
    have hn : (2 : ℂ) ^ (k * Λ.card) ≠ 0 := by positivity
    field_simp
  · intro I _ hi
    rw [Matrix.trace_smul, ht]; simp [hi]
  · simp

lemma smul_anc (X : ClOp Λ (k+a)) (c : ℂ) :
    fermPartialTraceAnc (anc := a) (c • X) = c • fermPartialTraceAnc (anc := a) X := by
  unfold fermPartialTraceAnc
  rw [smul_comm c]
  simp only [Matrix.mul_smul, Matrix.trace_smul, Finset.smul_sum, smul_smul, smul_eq_mul]

lemma degree_small {ℓ C c z δ : ℝ} {n : ℕ}
    (hℓ : 0 < ℓ) (hC : 0 < C) (hc : 0 ≤ c) (hz : 0 ≤ z)
    (hc' : c ≤ 1 / (700*C^3)) (hbig : 700*C^3 ≤ ℓ)
    (hdeg : (n : ℝ) ≤ C*ℓ) (he : δ ≤ c * ℓ ^ (-3 : ℤ) + 6*z)
    (hz' : z ≤ (ℓ ^ 4)⁻¹) :
    (n : ℝ)^3 * δ ≤ 1 / 100 := by
  have h1 : 700*C^3 * c ≤ 1 := by rwa [le_div_iff₀' (by positivity)] at hc'
  have h2 : 700*C^3 * ℓ⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_iff₀ hℓ, one_mul]; exact hbig
  calc
    _ ≤ (C*ℓ)^3 * (c * ℓ ^ (-3 : ℤ) + 6*z) :=
      (mul_le_mul_of_nonneg_left he (by positivity)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdeg 3) (by positivity))
    _ ≤ (C*ℓ)^3 * (c * ℓ ^ (-3 : ℤ) + 6 * (ℓ ^ 4)⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = C^3 * c + 6*C^3*ℓ⁻¹ := by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
      field_simp
    _ ≤ _ := by linarith

/-- A partition and a collection of disjoint processing regions, before
embedding any operators. Both incidence bounds refer to these same regions. -/
structure Regions (Λ : Finset Site) (m n d r : ℕ) where
  res : Fin m → Finset Site
  tile : Fin n → Finset Site
  sub : ∀ i, res i ⊆ Λ
  sub' : ∀ j, tile j ⊆ Λ
  disjoint : ∀ i j, i ≠ j → Disjoint (res i) (res j)
  disjoint' : ∀ i j, i ≠ j → Disjoint (tile i) (tile j)
  cover : Finset.univ.biUnion res = Λ
  size : ∀ i, l1Diam (res i) ≤ r
  size' : ∀ i, l1Diam (tile i) ≤ r
  degree : ∀ i, (Finset.univ.filter fun j => ¬ Disjoint (res i) (tile j)).card ≤ d
  degree' : ∀ j, (Finset.univ.filter fun i => ¬ Disjoint (res i) (tile j)).card ≤ d

variable {m n d r : ℕ} (P : Regions Λ m n d r)

structure LocalData (P : Regions Λ m n d r) (s : ℕ) (η : ℝ) where
  positive : 0 ≤ η
  small : η < 1
  state : (i : Fin m) → ClOp (P.res i) s
  dense : ∀ i, IsDensityMat (state i)
  even : ∀ i, IsParityEven (state i)
  pure : ∀ i, state i * state i = state i
  filter : (i : Fin n) → ClOp (P.tile i) s
  herm : ∀ i, (filter i).IsHermitian
  preserves : ∀ i, IsParityEven (filter i)
  near : ∀ i, opNorm (filter i - 1) ≤ η

variable {η : ℝ} {s : ℕ}

noncomputable def word (D : LocalData P s η) : RetainedPercolationWord Λ s where
  numResources := m
  resRegion := P.res
  resProj := fun i => embedFerm (P.sub i) (D.state i)
  hResSub := P.sub
  hResDisj := P.disjoint
  hResCover := P.cover
  hResSupp := fun _ => embedFerm_isFermSupportedOn _ _
  hResEven := fun i => embedFerm_isParityEven _ (D.even i)
  hResHerm := fun i => by
    rw [Matrix.IsHermitian, ← embedFerm_conjTranspose_ba, (D.dense i).1.isHermitian.eq]
  hResIdem := fun i => by rw [← embedFerm_mul, D.pure]
  hResRankOne := fun i => resource_trace _ (D.dense i).2
  numTiles := n
  tileRegion := P.tile
  tileFilter := fun i => embedFerm (P.sub' i) (D.filter i)
  hTileSub := P.sub'
  hTileDisj := P.disjoint'
  hTileSupp := fun _ => embedFerm_isFermSupportedOn _ _
  hTileEven := fun i => embedFerm_isParityEven _ (D.preserves i)
  epsLoc := η
  hEpsLoc_nonneg := D.positive
  hEpsLoc_lt_one := D.small
  hTileClose := fun i => (filter_norm _ (D.herm i)).trans (D.near i)
  maxDeg := d
  hIncidence := P.degree
  hTileIncidence := P.degree'
  diamBound := r
  hResDiam := P.size
  hTileDiam := P.size'

noncomputable def start (D : LocalData P s η) :=
  prod (fun i => embedFerm (P.sub i) (D.state i)) (List.finRange m)

noncomputable def filters (D : LocalData P s η) :=
  prod (fun i => embedFerm (P.sub' i) (D.filter i)) (List.finRange n)

lemma filters_eq (D : LocalData P s η) : parentPathSim (word P D) 1 = filters P D := by
  unfold parentPathSim
  exact foldr_mul_congr_b1 (fun j => 1 + ((1 : ℝ) : ℂ) •
    (embedFerm (P.sub' j) (D.filter j) - 1))
    (fun j => embedFerm (P.sub' j) (D.filter j)) (List.finRange n) (fun _ _ => by simp)

noncomputable def raw (D : LocalData P s η) :=
  filters P D * start P D * (filters P D)ᴴ

noncomputable def physical (D : LocalData P (k+a) η) (post : List (FermCircuitLayer Λ (k+a))) :=
  fermPartialTraceAnc (anc := a) (fermCircuitUnitary post * raw P D * (fermCircuitUnitary post)ᴴ)

lemma physical_trace (D : LocalData P (k+a) η) (post : List (FermCircuitLayer Λ (k+a))) :
    (physical (a := a) P D post).trace = (raw P D).trace := by
  rw [physical, trace_anc, Matrix.trace_mul_cycle, fermCircuitUnitary_isUnitary, Matrix.one_mul]

lemma physical_target (D : LocalData P (k+a) η) (post : List (FermCircuitLayer Λ (k+a))) :
    wordPostTarget (anc := a) (word P D) post =
      (raw P D).trace⁻¹ • physical (a := a) P D post := by
  rw [wordPostTarget, wordFilteredState, filters_eq, Matrix.mul_smul, Matrix.smul_mul, smul_anc]
  rfl

/-- When the unnormalized leaf is any scalar multiple of the physical
output, its own trace gives the coefficient in the retained ensemble. -/
theorem realize (D : LocalData P (k+a) η) (post : List (FermCircuitLayer Λ (k+a)))
    {bound : ℝ} (hd : (d : ℝ)^3 * η ≤ 1/100) (hr : (r : ℝ) ≤ bound)
    (hp : (fermCircuitRange post : ℝ) ≤ bound)
    {X : ClOp Λ k} (hx : X.PosSemidef) {c : ℂ} (h : X = c • physical (a := a) P D post) :
    ∃ v : WordBranch Λ k bound, X = (X.trace.re : ℂ) • v.target := by
  have htr := word_filtered_trace_pos (word P D) hd
  rw [filters_eq] at htr
  have hn : (raw P D).trace ≠ 0 := by
    intro h0
    change 0 < (raw P D).trace.re at htr
    simp [h0] at htr
  refine ⟨⟨a, word P D, post, hd, hr, hp⟩, ?_⟩
  change X = (X.trace.re : ℂ) • wordPostTarget (anc := a) (word P D) post
  rw [← posSemidef_trace_eq_ofReal hx, h, Matrix.trace_smul, smul_eq_mul, physical_trace,
    physical_target, smul_smul, mul_assoc, mul_inv_cancel₀ hn, mul_one]

end RetainedLeaf

end PerturbedThermalTriviality
