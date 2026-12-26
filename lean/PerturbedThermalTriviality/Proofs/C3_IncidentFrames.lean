-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_BallFrame

/-!
# The incident vertical factors in a horizontal cut

For an arbitrary vertical word the product of the branch frames is
invertible. Restricted to one strip its action is exactly the action
of the two neighboring seams. This reduction still holds after a
previous cut whose effective frame stays inside that strip.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace ActiveRegion

variable {Λ R S : Finset Site} {k : ℕ} {A B C D : ClOp Λ k}

structure Agrees (R : Finset Site) (A B : ClOp Λ k) : Prop where
  entire : IsUnit A.det
  localUnit : IsUnit B.det
  on_region : ∀ X, IsFermSupportedOn R X → IsParityEven X →
    A * X * A⁻¹ = B * X * B⁻¹

lemma Agrees.frame (h : Agrees R A B) {b : BallCost} (hb : b.Controls B) :
    Frame R A A⁻¹ b.C b.rate :=
  ⟨Matrix.nonsing_inv_mul _ h.entire, B, B⁻¹, Matrix.mul_nonsing_inv _ h.localUnit,
    Matrix.nonsing_inv_mul _ h.localUnit, h.on_region, hb⟩

lemma Agrees.drop (ha : IsUnit A.det) (hb : IsUnit B.det)
    (hc : ∀ X, IsFermSupportedOn R X → IsParityEven X → B * X = X * B) :
    Agrees R (A * B) A := by
  refine ⟨by rw [Matrix.det_mul]; exact ha.mul hb, ha, ?_⟩
  intro X hs he
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc A B X, hc X hs he]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc B, Matrix.mul_nonsing_inv _ hb, Matrix.one_mul]

lemma Agrees.comp (h : Agrees S A B) (h' : Agrees R C D) (hr : R ⊆ S)
    (hs : IsFermSupportedOn S D) (he : IsParityEven D) :
    Agrees R (A*C) (B*D) := by
  refine ⟨by rw [Matrix.det_mul]; exact h.entire.mul h'.entire,
    by rw [Matrix.det_mul]; exact h.localUnit.mul h'.localUnit, ?_⟩
  intro X hx ex
  have hs' := isFermSupportedOn_mul_cg
    (isFermSupportedOn_mul_cg hs (isFermSupportedOn_mono hr hx))
    (BallCost.inverse_local h'.localUnit hs he)
  have he' := isParityEven_mul (isParityEven_mul he ex) (isParityEven_inv he h'.localUnit)
  have mul (U V : ClOp Λ k) : U * V * X * (U * V)⁻¹ = U * (V * X * V⁻¹) * U⁻¹ := by
    rw [Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
  rw [mul,mul B D,h'.on_region X hx ex,h.on_region _ hs' he']

end ActiveRegion

namespace LegProduct

variable {Λ R : Finset Site} {k : ℕ} {α : Type*} {f : α → ClOp Λ k}

lemma invertible (hf : ∀ i, IsUnit (f i).det) (l : List α) : IsUnit (prod f l).det := by
  induction l with
  | nil => simp [prod]
  | cons i l ih =>
    change IsUnit (f i * prod f l).det
    rw [Matrix.det_mul]; exact (hf i).mul ih

lemma scalar (f : α → ClOp Λ k) (d : α → ℝ) (l : List α) :
    prod (fun i => (d i : ℂ) • f i) l = ((l.map d).prod : ℂ) • prod f l := by
  induction l with
  | nil => simp [prod]
  | cons i l ih =>
    unfold prod at *
    rw [List.foldr_cons, ih, List.foldr_cons, List.map_cons, List.prod_cons,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]

lemma two_incident [Fintype α] [DecidableEq α] (U : α → Finset Site)
    (hU : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hl : Local U f) (hf : ∀ i, IsUnit (f i).det)
    {a b : α} (h : a ≠ b) (hfar : ∀ i, i ≠ a → i ≠ b → Disjoint (U i) R) :
    ActiveRegion.Agrees R (prod f Finset.univ.toList) (f a * f b) := by
  obtain ⟨l,hp⟩ := PhysicalCuts.place_first [a,b] (by simp [h])
  have hn := hp.nodup_iff.mp (Finset.nodup_toList _)
  have hfree : ∀ i ∈ l, i ≠ a ∧ i ≠ b := by
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hn
    intro i hi
    constructor
    · rintro rfl; exact hn.1 (Or.inr hi)
    · rintro rfl; exact hn.2.1 hi
  have he : prod f Finset.univ.toList = f a * f b * prod f l := by
    unfold prod
    rw [foldr_mul_perm_b1 _ hp, List.cons_append, List.cons_append,
      List.nil_append, List.foldr_cons, List.foldr_cons, Matrix.mul_assoc]
    intro i _ j _
    by_cases h : i = j
    · subst j; rfl
    exact lemma_C_2_part1_disjoint_even_comm _ _ _ _ (hU i j h)
      (hl i).1 (hl i).2 (hl j).1 (hl j).2
  rw [he]
  refine ActiveRegion.Agrees.drop (by rw [Matrix.det_mul]; exact (hf a).mul (hf b))
    (invertible hf l) ?_
  intro X hx ex
  have hd : Disjoint (l.toFinset.biUnion U) R := by
    rw [Finset.disjoint_biUnion_left]
    intro i hi
    obtain ⟨h1,h2⟩ := hfree i (List.mem_toFinset.mp hi)
    exact hfar i h1 h2
  obtain ⟨hs,he⟩ := prod_local U hl l
  exact lemma_C_2_part1_disjoint_even_comm _ _ _ _ hd hs he hx ex

end LegProduct

namespace Staggered.Schedule

open GapTrial LegProduct

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale} (S : Schedule P J ℓ L H n w m)
  (K : LocalEvenFermHam (openSquare L) k P.r J)
  (s f : Finset (Label n w m))

noncomputable def pieceFrame (i : Fin (n+1)) :=
  (S.seam K i).branch (slice s i) (slice f i)

noncomputable def totalFrame := prod (S.pieceFrame K s f) Finset.univ.toList

noncomputable def incident (i : Fin n) :=
  S.pieceFrame K s f i.castSucc * S.pieceFrame K s f i.succ

lemma branch_props (i : Fin (n+1)) :
    IsFermSupportedOn (S.seam K i).zone (S.pieceFrame K s f i) ∧
    IsParityEven (S.pieceFrame K s f i) ∧ IsUnit (S.pieceFrame K s f i).det :=
  (S.seam K i).branch_local
    ((S.seam K i).ratios (zero_le_one.trans S.scale) (S.bounds K i).1) _ _

lemma frame_unit : IsUnit (S.totalFrame K s f).det :=
  invertible (fun i => (S.branch_props K s f i).2.2) _

lemma remote (i : Fin n) (j : Fin (n+1)) (hj : j ≠ i.castSucc) (hj' : j ≠ i.succ) :
    Disjoint (S.seam K j).zone (column L H n i) := by
  refine Finset.disjoint_left.mpr fun y hy hx => ?_
  have hz := (Finset.mem_filter.mp (S.inside K j hy)).2
  have hc := (Finset.mem_filter.mp hx).2
  simp only [AxisCut.coord, ↓reduceIte] at hz
  have h1 : j.val ≠ i.val := fun h => hj (Fin.ext h)
  have h2 : j.val ≠ i.val + 1 := fun h => hj' (Fin.ext h)
  rcases lt_or_gt_of_ne h1 with h|h
  · have := S.spaced _ _ h i.castSucc.isLt
    omega
  · have := S.spaced (i.val+1) j.val (by omega) j.isLt
    omega

theorem restrict (i : Fin n) :
    ActiveRegion.Agrees (column L H n i) (S.totalFrame K s f) (S.incident K s f i) := by
  have hn : i.castSucc ≠ i.succ := fun h => by
    have := congrArg Fin.val h; simp at this
  exact two_incident (fun j => (S.seam K j).zone) (S.separate K)
    (fun j => ⟨(S.branch_props K s f j).1,(S.branch_props K s f j).2.1⟩)
    (fun j => (S.branch_props K s f j).2.2) hn (S.remote K i)

theorem incident_bound (i : Fin n) :
    (VerticalSeam.pairCost P.moment P.nonneg).Controls (S.incident K s f i) := by
  have hh (j : Fin (n+1)) := (S.seam K j).ratios (zero_le_one.trans S.scale) (S.bounds K j).1
  have hm (j : Fin (n+1)) : (S.seam K j).moment = P.moment :=
    (AxisCut.uniform_cost _ _ _ _).trans S.cost.symm
  exact VerticalSeam.two_branches _ _ (hh i.castSucc) (hh i.succ) _ _ _ _ P.nonneg
    (hm _) (hm _) (S.separate K _ _ (by intro h; have := congrArg Fin.val h; simp at this))

noncomputable def scalarAt (i : Fin (n+1)) :=
  let V := S.seam K i
  GapTrial.mass V.D (V.trialError ℓ) (slice s i) (slice f i)

noncomputable def weightScalar :=
  ((Finset.univ : Finset (Fin (n+1))).toList.map (S.scalarAt K s f)).prod

lemma scalar_nonneg : 0 ≤ S.weightScalar K s f := by
  have ha (i : Fin (n+1)) : 0 ≤ S.scalarAt K s f i := by
    refine mass_nonneg _ ?_ _ _
    unfold VerticalSeam.trialError VerticalSeam.D
    positivity
  unfold weightScalar
  induction (Finset.univ : Finset (Fin (n+1))).toList with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]; exact mul_nonneg (ha i) ih

noncomputable def weight :=
  combine (fun i => (S.seam K i).weight ℓ) Finset.univ s f

theorem gram : S.weight K s f = (S.weightScalar K s f : ℂ) •
    ((S.totalFrame K s f)ᴴ * S.totalFrame K s f) := by
  have hl : Local (fun i => (S.seam K i).zone) (S.pieceFrame K s f) :=
    fun i => ⟨(S.branch_props K s f i).1, (S.branch_props K s f i).2.1⟩
  rw [totalFrame, prod_gram _ (S.separate K) hl _ (Finset.nodup_toList _),
    weightScalar, ← scalar]
  rfl

end Staggered.Schedule

namespace PhysicalCuts

open CutAmplitude

variable {Λ : Finset Site} {k : ℕ} {ε d : ℝ}

lemma hs_scale (hd : 0 ≤ d) (X : ClOp Λ k) : hs ((d : ℂ) • X) = d * hs X := by
  have h : hs ((d : ℂ) • X) ^ 2 = (d * hs X)^2 := by
    rw [mul_pow,hs_sq,hs_sq,Matrix.conjTranspose_smul,Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Matrix.trace_smul,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  nlinarith [hs_nonneg ((d : ℂ) • X), mul_nonneg hd (hs_nonneg X)]

lemma Accurate.scale {X Y : ClOp Λ k} (h : Accurate ε X Y) (hd : 0 ≤ d) :
    Accurate ε ((d : ℂ) • X) ((d : ℂ) • Y) := by
  obtain ⟨U,V,rfl,rfl,he⟩ := h
  let a := Real.sqrt d
  have ha := Real.sqrt_nonneg d
  have hg (Z : ClOp Λ k) : (d : ℂ) • (Z*Zᴴ) = ((a : ℂ) • Z) * ((a : ℂ) • Z)ᴴ := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hd]
  refine ⟨(a : ℂ) • U, (a : ℂ) • V, hg _, hg _, ?_⟩
  rw [← smul_sub, hs_scale ha, hs_scale ha, mul_left_comm]
  exact mul_le_mul_of_nonneg_left he ha

lemma weighted {X Y A B T U : ClOp Λ k} (hd : 0 ≤ d) (hx : X = (d : ℂ) • (Tᴴ * T))
    (hy : Y = (d : ℂ) • (Uᴴ * U))
    (h : hs (B * Uᴴ - A * Tᴴ) ≤ ε / 32 * hs (A * Tᴴ)) :
    Accurate ε (congruence A X) (congruence B Y) := by
  rw [hx,hy,map_smul,map_smul]
  refine Accurate.scale ⟨A * Tᴴ, B * Uᴴ, ?_, ?_, h⟩ hd <;>
    simp only [congruence, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

end PhysicalCuts

end PerturbedThermalTriviality
