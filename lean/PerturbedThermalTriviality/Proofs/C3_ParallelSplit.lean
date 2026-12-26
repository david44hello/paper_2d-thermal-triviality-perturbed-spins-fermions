-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_GradedKraus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Positive gap trials and local thinning

Work first in the current comparison frame. The success, failure and
discard operators are pulled back by congruence, which does not require
the comparison frame to be unitary.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality
namespace GapTrial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def successScale (D : ℝ) := (1 / (2 * D)) ^ 2

noncomputable def retain (Δ : ℝ) := 1 / (1 + 2 * Δ)

noncomputable def success (D : ℝ) (C : Matrix ι ι ℂ) :=
  (successScale D : ℂ) • (Cᴴ * C)

noncomputable def failure (D : ℝ) (A : Matrix ι ι ℂ) :=
  1 - success D A

omit [DecidableEq ι] in
lemma success_pos (D : ℝ) (C : Matrix ι ι ℂ) : (success D C).PosSemidef :=
  (Matrix.posSemidef_conjTranspose_mul_self C).smul (complex_ofReal_nonneg_b1 (sq_nonneg _))

private lemma gram_lower (C : Matrix ι ι ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ v, c * vecNorm v ≤ vecNorm (C *ᵥ v)) :
    loewnerLe (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) (Cᴴ * C) := by
  have hh : (Cᴴ * C - ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  rw [loewnerLe, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hh, fun v => Complex.nonneg_iff.mpr ⟨?_, (isHermitian_dotProduct_mulVec_im hh v).symm⟩⟩
  have hsq := pow_le_pow_left₀ (mul_nonneg hc (vecNorm_nonneg v)) (hv v) 2
  rw [mul_pow, vecNorm_sq, vecNorm_sq] at hsq
  have hdot : star v ⬝ᵥ ((Cᴴ * C) *ᵥ v) = star (C *ᵥ v) ⬝ᵥ (C *ᵥ v) := by
    conv_rhs => rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    rw [Matrix.dotProduct_mulVec]
  rw [Matrix.sub_mulVec, dotProduct_sub, hdot, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, re_star_dotProduct_self, re_star_dotProduct_self]
  exact sub_nonneg.mpr hsq

private lemma ratio_lower {A B C : Matrix ι ι ℂ} {D Δ : ℝ} (hD : 1 ≤ D)
    (hBA : B * A = 1) (hB : opNorm B ≤ D) (hCA : opNorm (C - A) ≤ Δ)
    (hsmall : Δ ≤ 1 / (2 * D)) :
    loewnerLe ((successScale D : ℂ) • (1 : Matrix ι ι ℂ)) (Cᴴ * C) := by
  have hd : 0 < D := by linarith
  apply gram_lower C (by positivity : 0 ≤ (1 : ℝ) / (2 * D))
  intro v
  have h1 : vecNorm v ≤ D * vecNorm (A *ᵥ v) := by
    have h := (vecNorm_mulVec_le B (A *ᵥ v)).trans
      (mul_le_mul_of_nonneg_right hB (vecNorm_nonneg _))
    rwa [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] at h
  have h2 : vecNorm (A *ᵥ v) ≤ vecNorm (C *ᵥ v) + vecNorm ((C - A) *ᵥ v) := by
    rw [Matrix.sub_mulVec]
    have h := norm_sub_le (WithLp.toLp 2 (C *ᵥ v) : EuclideanSpace ℂ ι)
      (WithLp.toLp 2 (C *ᵥ v - A *ᵥ v))
    rw [vecNorm_eq_euclidean, vecNorm_eq_euclidean, vecNorm_eq_euclidean]
    rwa [← WithLp.toLp_sub, sub_sub_cancel] at h
  have h3 := (vecNorm_mulVec_le (C - A) v).trans
    (mul_le_mul_of_nonneg_right (hCA.trans hsmall) (vecNorm_nonneg _))
  have h := h1.trans (mul_le_mul_of_nonneg_left
    (h2.trans (add_le_add le_rfl h3)) hd.le)
  rw [mul_add, ← mul_assoc D (1 / _), show D * (1 / (2 * D)) = (1 : ℝ) / 2 by field_simp]
    at h
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith only [h]

lemma failure_lower {D : ℝ} (hD : 1 ≤ D) {A : Matrix ι ι ℂ} (hA : opNorm A ≤ D) :
    loewnerLe (((3 / 4 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) (failure D A) := by
  have hnn := opNorm_nonneg A
  have hgram : opNorm (Aᴴ * A) ≤ D ^ 2 := by
    refine (opNorm_mul_le _ _).trans ?_
    rw [opNorm_conjTranspose, sq]
    exact mul_le_mul hA hA hnn (by linarith)
  have hu := (hermitian_loewner_bounds
    (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian).2
  have hb := loewnerLe_smul_real (show 0 ≤ successScale D from sq_nonneg _)
    (loewnerLe_trans hu (loewnerLe_smul_mono Matrix.PosSemidef.one hgram))
  have hd : 0 < D := by linarith
  have he : successScale D * D ^ 2 = (1 : ℝ) / 4 := by
    unfold successScale; field_simp; ring
  rw [smul_smul, ← Complex.ofReal_mul, he] at hb
  have he' : (1 : Matrix ι ι ℂ) = ((3 / 4 : ℝ) : ℂ) • 1 + ((1 / 4 : ℝ) : ℂ) • 1 := by
    rw [← add_smul, ← Complex.ofReal_add, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num,
      Complex.ofReal_one, one_smul]
  have heq : failure D A - ((3 / 4 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
      ((1 / 4 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - success D A := by
    unfold failure; nth_rw 1 [he']; abel
  rw [loewnerLe, heq]
  exact hb

end GapTrial
namespace GapTrial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma gram_change {A C : Matrix ι ι ℂ} {D Δ : ℝ} (hD : 1 ≤ D)
    (hA : opNorm A ≤ D) (hCA : opNorm (C - A) ≤ Δ)
    (hsmall : Δ ≤ 1 / (2 * D)) :
    opNorm (success D C - success D A) ≤ 2 * Δ := by
  have hd : 0 < D := by linarith
  have hΔ := (opNorm_nonneg _).trans hCA
  have hΔ1 : Δ ≤ 1 / 2 := hsmall.trans (by gcongr; linarith)
  have hC : opNorm C ≤ D + Δ := by
    have h : opNorm (A + (C - A)) ≤ opNorm A + opNorm (C - A) := norm_add_le _ _
    rw [add_sub_cancel] at h
    exact h.trans (add_le_add hA hCA)
  have heq : Cᴴ * C - Aᴴ * A = (C - A)ᴴ * C + Aᴴ * (C - A) := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
  have h1 := (opNorm_mul_le (C - A)ᴴ C).trans (mul_le_mul
    ((opNorm_conjTranspose _).le.trans hCA) hC (opNorm_nonneg _) hΔ)
  have h2 := (opNorm_mul_le Aᴴ (C - A)).trans (mul_le_mul
    ((opNorm_conjTranspose _).le.trans hA) hCA (opNorm_nonneg _) hd.le)
  have hs : 0 ≤ successScale D := sq_nonneg _
  have hscale : successScale D * (2 * D + Δ) ≤ 2 := by
    unfold successScale
    field_simp
    nlinarith
  unfold success
  rw [← smul_sub, heq, opNorm, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) hs).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hscale hΔ]

lemma failure_pos {D : ℝ} (hD : 1 ≤ D) {A : Matrix ι ι ℂ} (hA : opNorm A ≤ D) :
    (failure D A).PosSemidef := by
  have h := failure_lower hD hA
  have hpos := (show (1 : Matrix ι ι ℂ).PosSemidef from Matrix.PosSemidef.one).smul
    (complex_ofReal_nonneg_b1 (by norm_num : (0 : ℝ) ≤ 3 / 4))
  simpa using (Matrix.PosSemidef.add h hpos)

private lemma sum_comparison {A C : Matrix ι ι ℂ} {D Δ : ℝ} (hD : 1 ≤ D)
    (hA : opNorm A ≤ D) (hCA : opNorm (C - A) ≤ Δ) (hsmall : Δ ≤ 1 / (2 * D)) :
    loewnerLe (((1 - 2 * Δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) (success D C + failure D A) ∧
    loewnerLe (success D C + failure D A) (((1 + 2 * Δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
  let X := success D C - success D A
  have hh : X.IsHermitian :=
    (success_pos D C).isHermitian.sub (success_pos D A).isHermitian
  have hnorm : opNorm X ≤ 2 * Δ := gram_change hD hA hCA hsmall
  obtain ⟨hl, hu⟩ := hermitian_loewner_bounds hh
  have hl' := loewnerLe_trans (loewnerLe_smul_mono Matrix.PosSemidef.one
    (neg_le_neg hnorm)) hl
  have hu' := loewnerLe_trans hu (loewnerLe_smul_mono Matrix.PosSemidef.one hnorm)
  have heq : success D C + failure D A = 1 + X := by unfold failure X; abel
  rw [heq, sub_eq_add_neg, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul,
    Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
  exact ⟨loewnerLe_add (loewnerLe_refl _) hl', loewnerLe_add (loewnerLe_refl _) hu'⟩

/-- A three-way split, including the rejected remainder. The lower bound on the
success child and the upper bound on the remainder hold in positive order. -/
structure Split (parent yes no : Matrix ι ι ℂ) (p loss : ℝ) : Prop where
  yes_pos : yes.PosSemidef
  no_pos : no.PosSemidef
  yes_lower : loewnerLe ((p : ℂ) • parent) yes
  retained_upper : loewnerLe (yes + no) parent
  retained_lower : loewnerLe (((1 - loss : ℝ) : ℂ) • parent) (yes + no)

lemma Split.discard {X Y N : Matrix ι ι ℂ} {p loss : ℝ} (h : Split X Y N p loss) :
    ∃ R, R.PosSemidef ∧ X = Y + N + R ∧ loewnerLe R ((loss : ℂ) • X) := by
  refine ⟨X - (Y + N), h.retained_upper, (add_sub_cancel _ _).symm, ?_⟩
  have heq : (loss : ℂ) • X - (X - (Y + N)) =
      Y + N - ((1 - loss : ℝ) : ℂ) • X := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  rw [loewnerLe, heq]; exact h.retained_lower

lemma Split.pullback {X Y N : Matrix ι ι ℂ} {p loss : ℝ} (h : Split X Y N p loss)
    (B : Matrix ι ι ℂ) :
    Split (Bᴴ * X * B) (Bᴴ * Y * B) (Bᴴ * N * B) p loss := by
  refine ⟨h.yes_pos.conjTranspose_mul_mul_same _, h.no_pos.conjTranspose_mul_mul_same _,
    ?_, ?_, ?_⟩
  · simpa only [Matrix.mul_smul, Matrix.smul_mul] using loewnerLe_conj h.yes_lower B
  · simpa only [Matrix.mul_add, Matrix.add_mul] using loewnerLe_conj h.retained_upper B
  · simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] using
      loewnerLe_conj h.retained_lower B

lemma Split.scale {X Y N : Matrix ι ι ℂ} {p loss : ℝ} (h : Split X Y N p loss)
    {w : ℝ} (hw : 0 ≤ w) :
    Split ((w : ℂ) • X) ((w : ℂ) • Y) ((w : ℂ) • N) p loss := by
  refine ⟨h.yes_pos.smul (complex_ofReal_nonneg_b1 hw), h.no_pos.smul (complex_ofReal_nonneg_b1 hw),
    ?_, ?_, ?_⟩
  · rw [smul_comm]; exact loewnerLe_smul_real hw h.yes_lower
  · rw [← smul_add]; exact loewnerLe_smul_real hw h.retained_upper
  · rw [smul_comm, ← smul_add]; exact loewnerLe_smul_real hw h.retained_lower

theorem positive_gap_split {A B C : Matrix ι ι ℂ} {D Δ : ℝ} (hD : 1 ≤ D)
    (hA : opNorm A ≤ D) (hBA : B * A = 1) (hB : opNorm B ≤ D)
    (hCA : opNorm (C - A) ≤ Δ) (hsmall : Δ ≤ 1 / (2 * D)) :
    Split 1 ((retain Δ : ℂ) • success D C) ((retain Δ : ℂ) • failure D A)
      (1 / (32 * D ^ 4)) (4 * Δ) := by
  have hd : 0 < D := by linarith
  have hΔ := (opNorm_nonneg _).trans hCA
  have hΔ1 : Δ ≤ 1 / 2 := hsmall.trans (by gcongr; linarith)
  have hr : 0 ≤ retain Δ := by unfold retain; positivity
  have hr' : (1 : ℝ) / 2 ≤ retain Δ := by
    unfold retain; rw [le_div_iff₀ (by positivity)]; linarith
  have hk : 0 ≤ successScale D := sq_nonneg _
  have hs : loewnerLe ((((successScale D * successScale D : ℝ)) : ℂ) • (1 : Matrix ι ι ℂ))
      (success D C) := by
    rw [Complex.ofReal_mul, ← smul_smul]
    exact loewnerLe_smul_real hk (ratio_lower hD hBA hB hCA hsmall)
  obtain ⟨hl, hu⟩ := sum_comparison hD hA hCA hsmall
  refine ⟨(success_pos _ _).smul (complex_ofReal_nonneg_b1 hr),
    (failure_pos hD hA).smul (complex_ofReal_nonneg_b1 hr), ?_, ?_, ?_⟩
  · have h := loewnerLe_smul_real hr hs
    rw [smul_smul, ← Complex.ofReal_mul] at h
    refine loewnerLe_trans (loewnerLe_smul_mono Matrix.PosSemidef.one ?_) h
    apply le_trans _ (mul_le_mul_of_nonneg_right hr' (mul_nonneg hk hk))
    unfold successScale; apply le_of_eq; field_simp; ring
  · have h := loewnerLe_smul_real hr hu
    have he : retain Δ * (1 + 2 * Δ) = 1 := by unfold retain; field_simp
    rw [smul_smul, ← Complex.ofReal_mul, he, Complex.ofReal_one, one_smul, smul_add] at h
    exact h
  · have h := loewnerLe_smul_real hr hl
    rw [smul_smul, ← Complex.ofReal_mul, smul_add] at h
    refine loewnerLe_trans (loewnerLe_smul_mono Matrix.PosSemidef.one ?_) h
    unfold retain
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith

end GapTrial

namespace GapTrial

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

/-- The square root of the failure weight is defined on the full space. -/
noncomputable def compensation (D : ℝ) (A : Matrix ι ι ℂ) := CFC.sqrt (failure D A)

lemma compensation_gram {D : ℝ} (hD : 1 ≤ D) {A : Matrix ι ι ℂ} (hA : opNorm A ≤ D) :
    (compensation D A)ᴴ * compensation D A = failure D A := by
  have h := failure_pos hD hA
  unfold compensation
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (failure D A))).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr h)]

lemma compensation_even {Λ : Finset Site} {k₀ : ℕ} {D : ℝ} (hD : 1 ≤ D)
    {A : ClOp Λ k₀} (hA : opNorm A ≤ D) (he : IsParityEven A) :
    IsParityEven (compensation D A) :=
  parityOp_mul_cfc_sqrt (failure_pos hD hA)
    (isParityEven_sub isParityEven_one
      (isParityEven_smul _ (isParityEven_mul (isParityEven_conjTranspose he) he)))

noncomputable def factors (D : ℝ) (A : α → Matrix ι ι ℂ) (T : Finset α) :=
  T.toList.foldr (fun i acc => compensation D (A i) * acc) 1

variable [DecidableEq α]

lemma factors_insert (D : ℝ) (A : α → Matrix ι ι ℂ)
    (hcomm : ∀ i j, compensation D (A i) * compensation D (A j) =
      compensation D (A j) * compensation D (A i))
    {i : α} {T : Finset α} (hi : i ∉ T) :
    factors D A (insert i T) = compensation D (A i) * factors D A T := by
  exact finset_foldr_insert_b1 (fun j => compensation D (A j)) hi (fun j _ k _ => hcomm j k)

omit [DecidableEq α] in
noncomputable def frame (D : ℝ) (A : α → Matrix ι ι ℂ)
    (P : Finset α → Matrix ι ι ℂ) (S T : Finset α) :=
  factors D A T * P S

noncomputable def mass (D Δ : ℝ) (S T : Finset α) :=
  (retain Δ * successScale D) ^ S.card * retain Δ ^ T.card

noncomputable def word (D Δ : ℝ) (A : α → Matrix ι ι ℂ)
    (P : Finset α → Matrix ι ι ℂ) (S T : Finset α) :=
  (mass D Δ S T : ℂ) • ((frame D A P S T)ᴴ * frame D A P S T)

omit [DecidableEq α] in
lemma mass_nonneg (D : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (S T : Finset α) :
    0 ≤ mass D Δ S T := by unfold mass retain successScale; positivity

omit [DecidableEq α] in
lemma word_positive (D : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (A : α → Matrix ι ι ℂ) (P : Finset α → Matrix ι ι ℂ) (S T : Finset α) :
    (word D Δ A P S T).PosSemidef :=
  (Matrix.posSemidef_conjTranspose_mul_self _).smul (complex_ofReal_nonneg_b1
    (mass_nonneg D hΔ S T))

/-- Comparison in the current frame suffices. In particular C may depend on
the previous outcomes, although each local ratio A i is fixed. -/
theorem word_split {D Δ : ℝ} (hD : 1 ≤ D) (hsmall : Δ ≤ 1 / (2 * D))
    (A : α → Matrix ι ι ℂ) (P : Finset α → Matrix ι ι ℂ)
    (hcomm : ∀ i j, compensation D (A i) * compensation D (A j) =
      compensation D (A j) * compensation D (A i))
    {S T : Finset α} {i : α} (hi : i ∉ S) (hi' : i ∉ T)
    {B C : Matrix ι ι ℂ} (hA : opNorm (A i) ≤ D) (hinv : B * A i = 1)
    (hB : opNorm B ≤ D) (hCA : opNorm (C - A i) ≤ Δ)
    (hC : C * frame D A P S T = frame D A P (insert i S) T) :
    Split (word D Δ A P S T) (word D Δ A P (insert i S) T) (word D Δ A P S (insert i T))
      (1 / (32 * D ^ 4)) (4 * Δ) := by
  let X := frame D A P S T
  have hΔ := (opNorm_nonneg _).trans hCA
  have h := ((positive_gap_split hD hA hinv hB hCA hsmall).pullback X).scale
    (mass_nonneg D hΔ S T)
  have hyes : mass D Δ (insert i S) T = mass D Δ S T * (retain Δ * successScale D) := by
    unfold mass; rw [Finset.card_insert_of_notMem hi, pow_succ]; ring
  have hno : mass D Δ S (insert i T) = mass D Δ S T * retain Δ := by
    unfold mass; rw [Finset.card_insert_of_notMem hi', pow_succ]; ring
  have hframe : frame D A P S (insert i T) = compensation D (A i) * X := by
    unfold X frame; rw [factors_insert D A hcomm hi', Matrix.mul_assoc]
  have hgram (Y : Matrix ι ι ℂ) :
      (Y * X)ᴴ * (Y * X) = Xᴴ * (Yᴴ * Y) * X := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hy : word D Δ A P (insert i S) T =
      (mass D Δ S T : ℂ) • (Xᴴ * ((retain Δ : ℂ) • success D C) * X) := by
    unfold word
    rw [hyes, ← hC]
    change _ • ((C * X)ᴴ * (C * X)) = _
    rw [hgram]
    simp only [success, Complex.ofReal_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have hn : word D Δ A P S (insert i T) =
      (mass D Δ S T : ℂ) • (Xᴴ * ((retain Δ : ℂ) • failure D (A i)) * X) := by
    unfold word
    rw [hno, hframe, hgram, compensation_gram hD hA]
    simp only [Complex.ofReal_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [hy, hn]
  rw [Matrix.mul_one] at h
  exact h

/-- At a terminal node the sets determine the weight. This sum can include
an arbitrary event or a positive downstream map through the choice of f. -/
def binarySum {β : Type*} [AddCommMonoid β] (f : Finset α → Finset α → β) :
    List α → Finset α → Finset α → β
  | [], S, T => f S T
  | i :: l, S, T => binarySum f l (insert i S) T + binarySum f l S (insert i T)

theorem binarySum_perm {β : Type*} [AddCommMonoid β] (f : Finset α → Finset α → β)
    {l l' : List α} (hp : l.Perm l') (S T : Finset α) :
    binarySum f l S T = binarySum f l' S T := by
  induction hp generalizing S T with
  | nil => rfl
  | cons i _ ih => rw [binarySum, binarySum, ih, ih]
  | swap i j l =>
    simp only [binarySum]
    rw [Finset.insert_comm i j S, Finset.insert_comm i j T]
    ac_rfl
  | trans _ _ ih₁ ih₂ => exact (ih₁ S T).trans (ih₂ S T)

end GapTrial

namespace GapTrial

variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Valid prefixes have disjoint outcomes. Each outstanding trial is fresh. -/
structure Prefix (S T : Finset α) (l : List α) : Prop where
  disjoint : Disjoint S T
  nodup : l.Nodup
  fresh : ∀ i ∈ l, i ∉ S ∧ i ∉ T

variable {S T : Finset α} {i : α} {l : List α}

lemma Prefix.yes (h : Prefix S T (i :: l)) : Prefix (insert i S) T l := by
  obtain ⟨hi, hl⟩ := List.nodup_cons.mp h.nodup
  refine ⟨Finset.disjoint_insert_left.mpr ⟨(h.fresh i List.mem_cons_self).2, h.disjoint⟩, hl, ?_⟩
  intro j hj
  obtain ⟨hs, ht⟩ := h.fresh j (List.mem_cons_of_mem i hj)
  have hne : j ≠ i := fun he => hi (he ▸ hj)
  exact ⟨by simp [hne, hs], ht⟩

lemma Prefix.no (h : Prefix S T (i :: l)) : Prefix S (insert i T) l := by
  obtain ⟨hi, hl⟩ := List.nodup_cons.mp h.nodup
  refine ⟨Finset.disjoint_insert_right.mpr ⟨(h.fresh i List.mem_cons_self).1, h.disjoint⟩, hl, ?_⟩
  intro j hj
  obtain ⟨hs, ht⟩ := h.fresh j (List.mem_cons_of_mem i hj)
  have hne : j ≠ i := fun he => hi (he ▸ hj)
  exact ⟨hs, by simp [hne, ht]⟩

/-- Positive splitting at every fresh trial. -/
structure Family (X : Finset α → Finset α → Matrix ι ι ℂ) (p loss : ℝ) : Prop where
  pos : ∀ S T, (X S T).PosSemidef
  step : ∀ S T, Disjoint S T → ∀ i, i ∉ S → i ∉ T →
    Split (X S T) (X (insert i S) T) (X S (insert i T)) p loss

variable {X : Finset α → Finset α → Matrix ι ι ℂ} {p loss : ℝ}

lemma Family.next (h : Family X p loss) (hpre : Prefix S T (i :: l)) :
    Split (X S T) (X (insert i S) T) (X S (insert i T)) p loss :=
  h.step S T hpre.disjoint i (hpre.fresh i List.mem_cons_self).1
    (hpre.fresh i List.mem_cons_self).2

lemma Family.keep (h : Family X p loss) (hpre : Prefix S T l) :
    loewnerLe (binarySum X l S T) (X S T) := by
  induction l generalizing S T with
  | nil => exact loewnerLe_refl _
  | cons i l ih =>
    rw [binarySum]
    exact loewnerLe_trans (loewnerLe_add (ih hpre.yes) (ih hpre.no))
      (h.next hpre).retained_upper

lemma Family.retain_lower (h : Family X p loss) (hloss : loss ≤ 1) (hpre : Prefix S T l) :
    loewnerLe ((((1 - loss) ^ l.length : ℝ) : ℂ) • X S T) (binarySum X l S T) := by
  induction l generalizing S T with
  | nil => simpa [binarySum] using loewnerLe_refl (X S T)
  | cons i l ih =>
    have ha := loewnerLe_smul_real (pow_nonneg (sub_nonneg.mpr hloss) l.length)
      (h.next hpre).retained_lower
    rw [smul_smul, ← Complex.ofReal_mul, ← pow_succ, smul_add] at ha
    rw [binarySum, List.length_cons]
    exact loewnerLe_trans ha (loewnerLe_add (ih hpre.yes) (ih hpre.no))

/-- The combined loss of the discarded branches is bounded before applying
any positive downstream contraction, hence independent of the number of words. -/
theorem Family.total_discard (h : Family X p loss) (hloss : loss ≤ 1) (hpre : Prefix S T l) :
    ∃ R, R.PosSemidef ∧ X S T = binarySum X l S T + R ∧
      loewnerLe R (((l.length * loss : ℝ) : ℂ) • X S T) := by
  let Z := binarySum X l S T
  refine ⟨X S T - Z, h.keep hpre, (add_sub_cancel _ _).symm, ?_⟩
  have hscalar : 1 - (l.length : ℝ) * loss ≤ (1 - loss) ^ l.length := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -loss by linarith) l.length
    simpa only [sub_eq_add_neg, mul_neg] using hb
  have hb := loewnerLe_trans (loewnerLe_smul_mono (h.pos S T) hscalar)
    (h.retain_lower hloss hpre)
  have heq : ((l.length * loss : ℝ) : ℂ) • X S T - (X S T - Z) =
      Z - ((1 - l.length * loss : ℝ) : ℂ) • X S T := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
  rw [loewnerLe, heq]
  exact hb

/-- A relative comparison yields an exact positive two-outcome thinning. -/
theorem local_thinning {Y Y₀ : Matrix ι ι ℂ} {z : ℝ}
    (hy : Y.PosSemidef) (hy₀ : Y₀.PosSemidef) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hl : loewnerLe (((1 - z : ℝ) : ℂ) • Y) Y₀)
    (hu : loewnerLe Y₀ (((1 + z : ℝ) : ℂ) • Y)) :
    ∃ R, R.PosSemidef ∧ Y = ((1 - z : ℝ) : ℂ) • Y₀ + R ∧
      loewnerLe R (((2 * z : ℝ) : ℂ) • Y) ∧
      (((1 - z : ℝ) : ℂ) • Y₀).PosSemidef := by
  have h := loewnerLe_smul_real (sub_nonneg.mpr hz') hu
  rw [smul_smul, ← Complex.ofReal_mul] at h
  have h1 := loewnerLe_trans h (loewnerLe_smul_mono hy
    (show (1 - z) * (1 + z) ≤ (1 : ℝ) by nlinarith))
  rw [Complex.ofReal_one, one_smul] at h1
  refine ⟨_, h1, (add_sub_cancel _ _).symm, ?_,
    hy₀.smul (complex_ofReal_nonneg_b1 (sub_nonneg.mpr hz'))⟩
  have h2 := loewnerLe_smul_real (sub_nonneg.mpr hz') hl
  rw [smul_smul, ← Complex.ofReal_mul] at h2
  have h3 := loewnerLe_trans (loewnerLe_smul_mono hy
    (show 1 - 2 * z ≤ (1 - z) * (1 - z) by nlinarith)) h2
  have heq : ((2 * z : ℝ) : ℂ) • Y - (Y - ((1 - z : ℝ) : ℂ) • Y₀) =
      ((1 - z : ℝ) : ℂ) • Y₀ - ((1 - 2 * z : ℝ) : ℂ) • Y := by
    rw [Complex.ofReal_sub (1 : ℝ) (2 * z), Complex.ofReal_one, sub_smul, one_smul]; abel
  rw [loewnerLe, heq]
  exact h3

end GapTrial

namespace GapTrial

variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {X : Finset α → Finset α → Matrix ι ι ℂ} {p loss : ℝ}

def pairs : List (α × α) → List α
  | [] => []
  | (i,j) :: w => i :: j :: pairs w

/-- Keep an outcome exactly when its success set satisfies E. -/
noncomputable def selected (E : Finset α → Prop) (X : Finset α → Finset α → Matrix ι ι ℂ)
    (S T : Finset α) : Matrix ι ι ℂ := by
  classical
  exact if E S then X S T else 0

omit [Fintype ι] [DecidableEq ι] in
lemma binarySum_zero (E : Finset α → Prop) (l : List α) {S : Finset α}
    (h : ∀ U, S ⊆ U → ¬ E U) (T : Finset α) :
    binarySum (selected E X) l S T = 0 := by
  induction l generalizing S T with
  | nil => simp [binarySum, selected, h _ (Finset.Subset.refl _)]
  | cons i l ih =>
    rw [binarySum, ih (S := insert i S) (fun U hU =>
      h U (Finset.Subset.trans (Finset.subset_insert _ _) hU)), ih h, add_zero]

lemma Family.keep_selected (h : Family X p loss) (E : Finset α → Prop)
    {l : List α} {S T : Finset α} (hpre : Prefix S T l) :
    loewnerLe (binarySum (selected E X) l S T) (X S T) := by
  induction l generalizing S T with
  | nil =>
    rw [binarySum, selected]
    split
    · exact loewnerLe_refl _
    · rw [loewnerLe, sub_zero]; exact h.pos S T
  | cons i l ih =>
    rw [binarySum]
    exact loewnerLe_trans (loewnerLe_add (ih hpre.yes) (ih hpre.no))
      (h.next hpre).retained_upper

private lemma complement_order {G B Y : Matrix ι ι ℂ} {q : ℝ}
    (h : loewnerLe (G + B) Y) (hg : loewnerLe ((q : ℂ) • Y) G) :
    loewnerLe B (((1 - q : ℝ) : ℂ) • Y) := by
  have hsum := loewnerLe_trans (loewnerLe_add hg (loewnerLe_refl B)) h
  rw [loewnerLe, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, sub_sub]
  exact hsum

lemma Family.pair_miss (h : Family X p loss) (hp : 0 ≤ p)
    {i j : α} {l : List α} {S T : Finset α} (hpre : Prefix S T (i :: j :: l)) :
    loewnerLe (X (insert i S) (insert j T) +
      (X (insert j S) (insert i T) + X S (insert j (insert i T))))
      (((1 - p * p : ℝ) : ℂ) • X S T) := by
  have hy := h.next hpre.yes
  have hn := h.next hpre.no
  have ht := loewnerLe_trans (loewnerLe_add hy.retained_upper hn.retained_upper)
    (h.next hpre).retained_upper
  rw [add_assoc] at ht
  have hyy := loewnerLe_trans (loewnerLe_smul_real hp (h.next hpre).yes_lower) hy.yes_lower
  rw [smul_smul, ← Complex.ofReal_mul] at hyy
  exact complement_order ht hyy

/-- If a successful pair makes E impossible, the weight of E falls by a
factor at most 1-p² for each opportunity. Later trials may remain. -/
theorem Family.no_successful_pair (h : Family X p loss) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (E : Finset α → Prop) (w : List (α × α)) (l : List α)
    (hexcl : ∀ q ∈ w, ∀ U, q.1 ∈ U → q.2 ∈ U → ¬ E U)
    {S T : Finset α} (hpre : Prefix S T (pairs w ++ l)) :
    loewnerLe (binarySum (selected E X) (pairs w ++ l) S T)
      ((((1 - p * p) ^ w.length : ℝ) : ℂ) • X S T) := by
  induction w generalizing S T with
  | nil => simpa [pairs] using h.keep_selected E hpre
  | cons q w ih =>
    rcases q with ⟨i,j⟩
    have hpre' : Prefix S T (i :: j :: (pairs w ++ l)) := hpre
    have h0 : binarySum (selected E X) (pairs w ++ l) (insert j (insert i S)) T = 0 := by
      apply binarySum_zero
      exact fun U hU => hexcl (i,j) List.mem_cons_self U
        (hU (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))) (hU (Finset.mem_insert_self ..))
    have htail : ∀ q ∈ w, ∀ U, q.1 ∈ U → q.2 ∈ U → ¬ E U :=
      fun q hq => hexcl q (List.mem_cons_of_mem _ hq)
    have hsum := loewnerLe_add (ih htail hpre'.yes.no)
      (loewnerLe_add (ih htail hpre'.no.yes) (ih htail hpre'.no.no))
    have hpow := pow_nonneg (show 0 ≤ 1 - p * p by nlinarith) w.length
    have hle := loewnerLe_smul_real hpow (h.pair_miss hp hpre')
    rw [smul_add, smul_add, smul_smul, ← Complex.ofReal_mul, ← pow_succ] at hle
    simp only [pairs, List.cons_append, List.length_cons, binarySum, h0, zero_add]
    exact loewnerLe_trans hsum hle

/-- The same event estimate holds in the original order of all the trials. -/
theorem Family.window_bound (h : Family X p loss) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (E : Finset α → Prop) (w : List (α × α)) (l order : List α)
    (hperm : order.Perm (pairs w ++ l)) (hnd : order.Nodup)
    (hexcl : ∀ q ∈ w, ∀ U, q.1 ∈ U → q.2 ∈ U → ¬ E U) :
    loewnerLe (binarySum (selected E X) order ∅ ∅)
      ((Real.exp (-(p ^ 2) * w.length) : ℂ) • X ∅ ∅) := by
  have hpre : Prefix ∅ ∅ (pairs w ++ l) := ⟨by simp, hperm.nodup_iff.mp hnd, by simp⟩
  rw [binarySum_perm _ hperm]
  refine loewnerLe_trans (h.no_successful_pair hp hp' E w l hexcl hpre)
    (loewnerLe_smul_mono (h.pos _ _) ?_)
  rw [mul_comm (-(p ^ 2)), Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by nlinarith) (by linarith [Real.add_one_le_exp (-(p ^ 2))]) _

end GapTrial

namespace GapTrial

variable {α ι β : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- All branch comparisons follow from the same local candidates and
a uniform bound on the change of frame for each fresh trial. -/
theorem word_family {D Δ : ℝ} (hD : 1 ≤ D) (hΔ : 0 ≤ Δ) (hsmall : Δ ≤ 1 / (2 * D))
    (A : α → Matrix ι ι ℂ) (P : Finset α → Matrix ι ι ℂ)
    (hcomm : ∀ i j, compensation D (A i) * compensation D (A j) =
      compensation D (A j) * compensation D (A i))
    (hA : ∀ i, opNorm (A i) ≤ D)
    (hinv : ∀ i, ∃ B : Matrix ι ι ℂ, B * A i = 1 ∧ opNorm B ≤ D)
    (hc : ∀ S T : Finset α, Disjoint S T → ∀ i, i ∉ S → i ∉ T →
      ∃ C, opNorm (C - A i) ≤ Δ ∧ C * frame D A P S T = frame D A P (insert i S) T) :
    Family (word D Δ A P) (1 / (32 * D ^ 4)) (4 * Δ) := by
  refine ⟨word_positive D hΔ _ _, ?_⟩
  intro S T hd i hi hi'
  obtain ⟨B, hbi, hb⟩ := hinv i
  obtain ⟨C, hδ, he⟩ := hc S T hd i hi hi'
  exact word_split hD hsmall A P hcomm hi hi' (hA i) hbi hb hδ he

lemma selected_union {X : Finset α → Finset α → Matrix ι ι ℂ}
    (hx : ∀ S T, (X S T).PosSemidef) (I : Finset β) (E : β → Finset α → Prop)
    (l : List α) (S T : Finset α) :
    loewnerLe (binarySum (selected (fun U => ∃ k ∈ I, E k U) X) l S T)
      (∑ k ∈ I, binarySum (selected (E k) X) l S T) := by
  classical
  induction l generalizing S T with
  | nil =>
    simp only [binarySum]
    have hpos (k : β) : (selected (E k) X S T).PosSemidef := by
      unfold selected; split
      · exact hx _ _
      · exact Matrix.PosSemidef.zero
    by_cases h : ∃ k ∈ I, E k S
    · obtain ⟨k, hk, he⟩ := h
      have h := loewnerLe_sub_sum_subset (Finset.singleton_subset_iff.mpr hk)
        (fun j => selected (E j) X S T) (fun j _ => hpos j)
      rw [Finset.sum_singleton] at h
      have heq : selected (fun U => ∃ j ∈ I, E j U) X S T = selected (E k) X S T := by
        simp [selected, he, show ∃ j ∈ I, E j S from ⟨k, hk, he⟩]
      rwa [heq]
    · simp only [selected, h, ↓reduceIte, loewnerLe, sub_zero]
      exact posSemidef_sum_b1 _ _ (fun j _ => hpos j)
  | cons i l ih =>
    simp only [binarySum, Finset.sum_add_distrib]
    exact loewnerLe_add (ih _ _) (ih _ _)

/-- A single union estimate even when each window is analyzed with its own
permutation. No independence between windows is assumed. -/
theorem Family.windows_union {X : Finset α → Finset α → Matrix ι ι ℂ} {p loss : ℝ}
    (h : Family X p loss) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (I : Finset β) (E : β → Finset α → Prop) (w : β → List (α × α))
    (order : List α) (hnd : order.Nodup)
    (hperm : ∀ k ∈ I, ∃ l, order.Perm (pairs (w k) ++ l))
    (hexcl : ∀ k ∈ I, ∀ q ∈ w k, ∀ U, q.1 ∈ U → q.2 ∈ U → ¬ E k U) :
    loewnerLe (binarySum (selected (fun U => ∃ k ∈ I, E k U) X) order ∅ ∅)
      (((∑ k ∈ I, Real.exp (-(p ^ 2) * (w k).length) : ℝ) : ℂ) • X ∅ ∅) := by
  apply loewnerLe_trans (selected_union h.pos I E order ∅ ∅)
  rw [Complex.ofReal_sum, Finset.sum_smul]
  apply loewnerLe_sum
  intro k hk
  obtain ⟨l, hl⟩ := hperm k hk
  exact h.window_bound hp hp' (E k) (w k) l order hl hnd (hexcl k hk)

/-- At an exact identity trial the two nonzero retained weights are 1/4
and 3/4 of the parent, with no discarded remainder. -/
theorem identity_trial :
    let I := (1 : Matrix (Fin 2) (Fin 2) ℂ)
    Split I (((1 / 4 : ℝ) : ℂ) • I) (((3 / 4 : ℝ) : ℂ) • I) (1 / 32) 0 := by
  intro I
  have hi : opNorm I ≤ 1 := opNorm_one_le
  have h := positive_gap_split (D := 1) (Δ := 0) (C := I) le_rfl hi
    (Matrix.one_mul I) hi (by simp [opNorm]) (by norm_num)
  have hyes : success 1 I = ((1 / 4 : ℝ) : ℂ) • I := by
    unfold success
    rw [show successScale 1 = 1 / 4 by norm_num [successScale]]
    simp [I]
  have hno : failure 1 I = ((3 / 4 : ℝ) : ℂ) • I := by
    rw [failure, hyes]
    change I - _ = _
    rw [sub_eq_iff_eq_add, ← add_smul, ← Complex.ofReal_add]
    norm_num
  rw [hyes, hno, show retain 0 = 1 by norm_num [retain], Complex.ofReal_one,
    one_smul, one_smul, mul_zero, one_pow, mul_one] at h
  exact h

end GapTrial

namespace GapTrial

variable {Λ : Finset Site} {k₀ : ℕ} {ι α : Type*} [Fintype ι] [DecidableEq ι]

/-- The compensation factors are uniformly well conditioned. These coarse
bounds suffice for estimates with an arbitrary exponential decay rate. -/
lemma compensation_bounds {D : ℝ} (hD : 1 ≤ D) {A : Matrix ι ι ℂ} (hA : opNorm A ≤ D) :
    IsUnit (compensation D A).det ∧ opNorm (compensation D A) ≤ 5 / 4 ∧
      opNorm (compensation D A)⁻¹ ≤ 4 / 3 := by
  let B := compensation D A
  have hpsd : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hs : B * B = failure D A := CFC.sqrt_mul_sqrt_self _
    (Matrix.nonneg_iff_posSemidef.mpr (failure_pos hD hA))
  have hF : opNorm (failure D A - 1) ≤ 1 / 4 := by
    have hd : 0 < D := by linarith
    have hk : 0 ≤ successScale D := sq_nonneg _
    have hc := (opNorm_mul_le Aᴴ A).trans
      (mul_le_mul ((opNorm_conjTranspose _).le.trans hA) hA (opNorm_nonneg _) hd.le)
    rw [failure, sub_right_comm, sub_self, zero_sub, opNorm, norm_neg, success, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg hk]
    refine (mul_le_mul_of_nonneg_left hc hk).trans_eq ?_
    unfold successScale; field_simp; ring
  have hB : opNorm (B - 1) ≤ 1 / 4 := (opNorm_sqrt_sub_one_le hpsd hs).trans hF
  obtain ⟨hinv, hn⟩ := isUnit_and_inv_sub_one_le (E := B - 1) (by linarith)
  rw [add_sub_cancel] at hinv hn
  have h1 : opNorm B ≤ 5 / 4 := by
    have h : opNorm (B - 1 + 1) ≤ opNorm (B - 1) + opNorm (1 : Matrix ι ι ℂ) := norm_add_le _ _
    rw [sub_add_cancel] at h
    linarith only [h, hB, opNorm_one_le (ι := ι)]
  have h2 : opNorm (B⁻¹ - 1) ≤ 1 / 3 := by
    refine hn.trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1 - opNorm (B - 1))]
    linarith
  have h : opNorm (B⁻¹ - 1 + 1) ≤ opNorm (B⁻¹ - 1) + opNorm (1 : Matrix ι ι ℂ) := norm_add_le _ _
  rw [sub_add_cancel] at h
  exact ⟨hinv, h1, show opNorm B⁻¹ ≤ 4 / 3 by linarith only [h, h2, opNorm_one_le (ι := ι)]⟩

lemma sqrt_supported {S : Finset Site} {X : ClOp Λ k₀} (hp : X.PosSemidef)
    (hs : IsFermSupportedOn S X) (he : IsParityEven X) :
    IsFermSupportedOn S (CFC.sqrt X) := by
  have hse := parityOp_mul_cfc_sqrt hp he
  obtain ⟨_, _, hsup, _, _, _, I, hi, hc⟩ := lemma_C_2_part2_carCondExp S S S _ hse
  have hout : ∀ a ∈ I, (a.1.1 : Site) ∉ S := by
    intro a ha
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp hi ha)).2).2
  have hcomm : Commute X (majoranaMonomial I) := even_supp_comm_monomial hs he hout
  have hroot : Commute (CFC.sqrt X) (majoranaMonomial I) := by
    rw [CFC.sqrt_eq_cfc]
    exact Commute.cfc_nnreal hcomm NNReal.sqrt
  rw [hroot.eq, sub_self, opNorm, opNorm, norm_zero] at hc
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hc)).symm ▸ hsup

lemma compensation_supported {D : ℝ} (hD : 1 ≤ D) {S : Finset Site} {A : ClOp Λ k₀}
    (hA : opNorm A ≤ D) (hs : IsFermSupportedOn S A) (he : IsParityEven A) :
    IsFermSupportedOn S (compensation D A) := by
  apply sqrt_supported (failure_pos hD hA)
  · exact isFermSupportedOn_sub (isFermSupportedOn_one _)
      (isFermSupportedOn_smul _ (isFermSupportedOn_mul_cg (isFermSupportedOn_conjTranspose hs) hs))
  · exact isParityEven_sub isParityEven_one (isParityEven_smul _
      (isParityEven_mul (isParityEven_conjTranspose he) he))

lemma factors_invertible {D : ℝ} (hD : 1 ≤ D) (A : α → Matrix ι ι ℂ)
    (hA : ∀ i, opNorm (A i) ≤ D) (T : Finset α) : IsUnit (factors D A T).det := by
  unfold factors
  induction T.toList with
  | nil => simp
  | cons i l ih =>
    rw [List.foldr_cons, Matrix.det_mul]
    exact (compensation_bounds hD (hA i)).1.mul ih

variable [DecidableEq α]

/-- The effective ratio from a successful deletion, conjugated by all old
failure factors. -/
noncomputable def adjustedRatio (D : ℝ) (A : α → Matrix ι ι ℂ)
    (P : Finset α → Matrix ι ι ℂ) (S T : Finset α) (i : α) :=
  factors D A T * (P (insert i S) * (P S)⁻¹) * (factors D A T)⁻¹

/-- A family of disjoint local gaps. The geometric comparison still needed
from the cut construction is the bound on adjustedRatio. -/
theorem disjoint_gap_family {D Δ : ℝ} (hD : 1 ≤ D) (hΔ : 0 ≤ Δ)
    (hsmall : Δ ≤ 1 / (2 * D)) (box : α → Finset Site)
    (A : α → ClOp Λ k₀) (P : Finset α → ClOp Λ k₀)
    (hdisj : ∀ i j, i ≠ j → Disjoint (box i) (box j))
    (hs : ∀ i, IsFermSupportedOn (box i) (A i))
    (he : ∀ i, IsParityEven (A i))
    (hA : ∀ i, opNorm (A i) ≤ D)
    (hinv : ∀ i, ∃ B : ClOp Λ k₀, B * A i = 1 ∧ opNorm B ≤ D)
    (hP : ∀ S, IsUnit (P S).det)
    (hc : ∀ S T : Finset α, Disjoint S T → ∀ i, i ∉ S → i ∉ T →
      opNorm (adjustedRatio D A P S T i - A i) ≤ Δ) :
    Family (word D Δ A P) (1 / (32 * D ^ 4)) (4 * Δ) := by
  refine word_family hD hΔ hsmall A P ?_ hA hinv ?_
  · intro i j
    by_cases hij : i = j
    · rw [hij]
    exact lemma_C_2_part1_disjoint_even_comm _ _ _ _ (hdisj i j hij)
      (compensation_supported hD (hA i) (hs i) (he i)) (compensation_even hD (hA i) (he i))
      (compensation_supported hD (hA j) (hs j) (he j)) (compensation_even hD (hA j) (he j))
  · intro S T hd i hi ht
    refine ⟨_, hc S T hd i hi ht, ?_⟩
    simp only [adjustedRatio, frame, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (factors D A T)⁻¹, Matrix.nonsing_inv_mul _ (factors_invertible hD A hA T),
      Matrix.one_mul, Matrix.nonsing_inv_mul _ (hP S), Matrix.mul_one]

end GapTrial

end PerturbedThermalTriviality
