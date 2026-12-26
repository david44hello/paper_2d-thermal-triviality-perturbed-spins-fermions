-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_ShellThinning

/-!
# Stability of the failure factors under thinning

The two square roots need not commute. Their distances from the
identity let us absorb both error terms in the difference of their
squares. For the original and thinned gap ratios we use the common
conditioning bound on both ratios.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace GapTrial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D δ u v : ℝ} {A B : Matrix ι ι ℂ}

lemma ratio_difference {A' B' : Matrix ι ι ℂ} (hB : IsUnit B.det) (hA' : IsUnit A'.det)
    (h₁ : ‖A * B⁻¹‖ ≤ D) (h₂ : ‖A' * B'⁻¹‖ ≤ D)
    (ha : ‖A * A'⁻¹ - 1‖ ≤ δ) (hb : ‖B * B'⁻¹ - 1‖ ≤ δ) :
    ‖A' * B'⁻¹ - A * B⁻¹‖ ≤ 2*D*δ := by
  have hd := (norm_nonneg _).trans h₁
  have he : A' * B'⁻¹ - A * B⁻¹ =
      A * B⁻¹ * (B * B'⁻¹ - 1) - (A * A'⁻¹ - 1) * (A' * B'⁻¹) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B⁻¹ B, Matrix.nonsing_inv_mul _ hB,
      ← Matrix.mul_assoc A'⁻¹ A', Matrix.nonsing_inv_mul _ hA',Matrix.one_mul]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have h₃ := (norm_mul_le _ _).trans (mul_le_mul h₁ hb (norm_nonneg _) hd)
  have h₄ := (norm_mul_le _ _).trans (mul_le_mul ha h₂ (norm_nonneg _) ((norm_nonneg _).trans ha))
  linarith only [h₃,h₄]

lemma norm_near (h : ‖A-1‖ ≤ Real.exp u - 1) : ‖A‖ ≤ Real.exp u := by
  have hh := norm_add_le (A-1) 1
  rw [sub_add_cancel] at hh
  have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := opNorm_one_le
  linarith

lemma near_mul (ha : ‖A-1‖ ≤ Real.exp u - 1) (hb : ‖B-1‖ ≤ Real.exp v - 1) :
    ‖A*B-1‖ ≤ Real.exp (u+v) - 1 := by
  have he : A*B-1 = A*(B-1)+(A-1) := by rw [Matrix.mul_sub,Matrix.mul_one]; abel
  rw [he,Real.exp_add]
  refine (norm_add_le _ _).trans ?_
  have hh := (norm_mul_le _ _).trans (mul_le_mul (norm_near ha) hb
    (norm_nonneg _) (Real.exp_pos _).le)
  linarith only [ha,hh]

lemma gram_diff (ha : ‖A‖ ≤ D) (hb : ‖B‖ ≤ D) :
    ‖Aᴴ * A - Bᴴ * B‖ ≤ 2*D*‖A-B‖ := by
  have he : Aᴴ * A - Bᴴ * B = (A-B)ᴴ * A + Bᴴ * (A-B) := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  change opNorm (A-B)ᴴ * ‖A‖ + opNorm Bᴴ * ‖A-B‖ ≤ _
  rw [opNorm_conjTranspose, opNorm_conjTranspose]
  unfold opNorm
  nlinarith [mul_le_mul_of_nonneg_left ha (norm_nonneg (A-B)),
    mul_le_mul_of_nonneg_right hb (norm_nonneg (A-B))]

lemma failure_diff (hD : 1 ≤ D) (ha : ‖A‖ ≤ D) (hb : ‖B‖ ≤ D)
    (he : ‖A-B‖ ≤ 2*D*δ) : ‖failure D A - failure D B‖ ≤ δ := by
  have hpos : 0 < D := by linarith
  have hh : ‖Aᴴ * A - Bᴴ * B‖ ≤ 2*D*(2*D*δ) :=
    (gram_diff ha hb).trans (mul_le_mul_of_nonneg_left he (by positivity))
  rw [failure,failure,sub_sub_sub_cancel_left,norm_sub_rev,success,success,
    ← smul_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ successScale D from sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq ?_
  field_simp

lemma comp_close (hD : 1 ≤ D) (ha : ‖A‖ ≤ D) : ‖compensation D A - 1‖ ≤ 1/4 := by
  have hd : 0 < D := by linarith
  have hp : (compensation D A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hs : compensation D A * compensation D A = failure D A :=
    CFC.sqrt_mul_sqrt_self _ (failure_pos hD ha).nonneg
  refine (opNorm_sqrt_sub_one_le hp hs).trans ?_
  rw [failure,sub_right_comm,sub_self,zero_sub,opNorm,norm_neg,success,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ successScale D from sq_nonneg _)]
  have hh := (opNorm_mul_le Aᴴ A).trans
    (mul_le_mul ((opNorm_conjTranspose _).le.trans ha) ha (opNorm_nonneg _) hd.le)
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq ?_
  field_simp; ring

lemma roots_diff (ha : ‖A-1‖ ≤ 1/4) (hb : ‖B-1‖ ≤ 1/4) :
    ‖A-B‖ ≤ ‖A*A-B*B‖ := by
  let X := A-B
  have he : (2:ℂ) • X = (A*A-B*B) - (A-1)*X - X*(B-1) := by
    rw [two_smul,Matrix.sub_mul A 1 X,Matrix.mul_sub X B 1,Matrix.one_mul,Matrix.mul_one]
    unfold X
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  have h := norm_sub_le ((A*A-B*B) - (A-1)*X) (X*(B-1))
  rw [← he, norm_smul, show ‖(2:ℂ)‖ = 2 by norm_num] at h
  have h1 := norm_sub_le (A*A-B*B) ((A-1)*X)
  have h2 := (norm_mul_le (A-1) X).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have h3 := (norm_mul_le X (B-1)).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  change ‖X‖ ≤ _
  linarith only [h,h1,h2,h3,norm_nonneg X]

theorem comp_ratio (hD : 1 ≤ D) (ha : ‖A‖ ≤ D) (hb : ‖B‖ ≤ D)
    (he : ‖A-B‖ ≤ 2*D*δ) :
    ‖compensation D A * (compensation D B)⁻¹ - 1‖ ≤ Real.exp (2*δ)-1 := by
  have h := roots_diff (comp_close hD ha) (comp_close hD hb)
  have hs (U : Matrix ι ι ℂ) (hu : ‖U‖ ≤ D) :
      compensation D U * compensation D U = failure D U :=
    CFC.sqrt_mul_sqrt_self _ (failure_pos hD hu).nonneg
  rw [hs A ha,hs B hb] at h
  have hle := h.trans (failure_diff hD ha hb he)
  obtain ⟨hi,_,hinv⟩ := compensation_bounds hD hb
  have heq : compensation D A * (compensation D B)⁻¹ - 1 =
      (compensation D A - compensation D B) * (compensation D B)⁻¹ := by
    rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ hi]
  rw [heq]
  have hd := (norm_nonneg _).trans hle
  refine (norm_mul_le _ _).trans ((mul_le_mul hle hinv (norm_nonneg _) hd).trans ?_)
  linarith [Real.add_one_le_exp (2*δ)]

open LegProduct

variable {Λ : Finset Site} {k : ℕ} {α : Type*}

lemma prod_near (f : α → ClOp Λ k) (l : List α)
    (h : ∀ i ∈ l, ‖f i - 1‖ ≤ Real.exp u - 1) :
    ‖prod f l - 1‖ ≤ Real.exp (l.length*u) - 1 := by
  induction l with
  | nil => simp [prod]
  | cons i l ih =>
    have ht := near_mul (h i List.mem_cons_self) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ u]
    exact ht

lemma prod_ratio (R : α → Finset Site) (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    {f g : α → ClOp Λ k} (hf : Local R f) (hg : Local R g)
    (hu : ∀ i, IsUnit (g i).det) (l : List α) (hl : l.Nodup) :
    prod f l * (prod g l)⁻¹ = prod (fun i => f i * (g i)⁻¹) l := by
  let q := fun i => f i * (g i)⁻¹
  have hq : Local R q := fun i =>
    ⟨isFermSupportedOn_mul_cg (hf i).1 (BallCost.inverse_local (hu i) (hg i).1 (hg i).2),
     isParityEven_mul (hf i).2 (isParityEven_inv (hg i).2 (hu i))⟩
  have he : prod q l * prod g l = prod f l := by
    rw [prod_mul R hd hq hg l hl]
    refine foldr_mul_congr_b1 _ _ l ?_
    intro i _
    rw [show q i = f i * (g i)⁻¹ from rfl, Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (hu i),
      Matrix.mul_one]
  rw [← he, Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (invertible hu l),Matrix.mul_one]

theorem compensation_product {box box' : α → Finset Site} {X X' : α → ClOp Λ k}
    (h : LocalRatios D box X) (h' : LocalRatios D box' X')
    (hs : ∀ i, box' i ⊆ box i) (f : Finset α)
    (he : ∀ i ∈ f, ‖X' i - X i‖ ≤ 2*D*δ) :
    ‖factors D X' f * (factors D X f)⁻¹ - 1‖ ≤ Real.exp (f.card*(2*δ))-1 := by
  have h₁ : Local box (fun i => compensation D (X i)) :=
    fun i => ⟨compensation_supported h.one (h.bound i) (h.supp i) (h.even i),
      compensation_even h.one (h.bound i) (h.even i)⟩
  have h₂ : Local box (fun i => compensation D (X' i)) :=
    fun i => ⟨isFermSupportedOn_mono (hs i)
      (compensation_supported h'.one (h'.bound i) (h'.supp i) (h'.even i)),
      compensation_even h'.one (h'.bound i) (h'.even i)⟩
  change ‖prod (fun i => compensation D (X' i)) f.toList *
    (prod (fun i => compensation D (X i)) f.toList)⁻¹ - 1‖ ≤ _
  rw [prod_ratio box h.disjoint h₂ h₁ (fun i => (compensation_bounds h.one (h.bound i)).1)
    _ (Finset.nodup_toList _)]
  simpa only [Finset.length_toList] using
    prod_near (fun i => compensation D (X' i) * (compensation D (X i))⁻¹) f.toList
      (u := 2*δ) (fun i hi => comp_ratio h.one (h'.bound i) (h.bound i)
        (he i (Finset.mem_toList.mp hi)))

theorem frame_ratio {A' B' : Matrix ι ι ℂ} (ha : IsUnit A.det)
    (h₁ : ‖A' * A⁻¹ - 1‖ ≤ Real.exp u - 1)
    (h₂ : ‖A * (B' * B⁻¹) * A⁻¹ - 1‖ ≤ Real.exp v - 1) :
    ‖(A' * B') * (A*B)⁻¹ - 1‖ ≤ Real.exp (u+v) - 1 := by
  have hh := near_mul h₁ h₂
  rw [Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc] at hh ⊢
  rwa [← Matrix.mul_assoc A⁻¹ A, Matrix.nonsing_inv_mul _ ha, Matrix.one_mul] at hh

theorem ratio_order {z : ℝ} (ha : IsUnit A.det)
    (hz : z ≤ 1/4) (h : ‖B*A⁻¹-1‖ ≤ z/4) :
    loewnerLe (((1-z : ℝ) : ℂ) • (Aᴴ*A)) (Bᴴ*B) ∧
      loewnerLe (Bᴴ*B) (((1+z : ℝ) : ℂ) • (Aᴴ*A)) := by
  let E := B*A⁻¹ - 1
  have he : opNorm E ≤ z/4 := h
  obtain ⟨hl,hu⟩ := lemma_C_4_part1_F_sandwich A E (by linarith)
  have heq : (1+E)*A = B := by
    rw [show E = B*A⁻¹-1 from rfl,add_sub_cancel,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ha,
      Matrix.mul_one]
  rw [heq] at hl hu
  have hp := Matrix.posSemidef_conjTranspose_mul_self A
  have := opNorm_nonneg E
  exact ⟨loewnerLe_trans (loewnerLe_smul_mono hp (by linarith)) hl,
    loewnerLe_trans hu (loewnerLe_smul_mono hp (by linarith))⟩

end GapTrial

end PerturbedThermalTriviality
