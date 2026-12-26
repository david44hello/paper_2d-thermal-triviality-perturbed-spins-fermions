-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_PendingRows

/-!
# A horizontal trial with all other factors present

The clean incident factors enter the comparison with their unchanged
success scalar. Every other resource is a positive spectator disjoint
from the band and from the incident segments.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered.Schedule

open PhysicalCuts LegProduct GapTrial

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale}
    (S : Schedule P J ℓ L H n w m) (h : Edge n w → Fin m)
    (K : LocalEvenFermHam (openSquare L) k P.r J) (s f : Finset (Label n w m))
    (b : Large P H ℓ)

noncomputable def oldPair (hl : 32 ≤ ℓ) (e : Edge n w) :=
  S.applyRow h K e (S.touching h K s f hl e)

noncomputable def newPair (hl : 32 ≤ ℓ) (e : Edge n w) :=
  S.shortGram h K e * S.touching h K s f hl e

noncomputable def residualPair (hl : 32 ≤ ℓ) (e : Edge n w) :=
  S.oldPair h K s f hl e - ((1-(ℓ^4)⁻¹:ℝ):ℂ) • S.newPair h K s f hl e

noncomputable def footprint (e : Edge n w) :=
  S.belt h e ∪ (neighbors e).biUnion (S.region h K)

lemma touch_local (hs : Disjoint s f) (hh : Paired s h) (e : Edge n w) :
    IsFermSupportedOn (S.footprint h K e) (S.touching h K s f b.lower e) ∧
    IsParityEven (S.touching h K s f b.lower e) ∧
    (S.touching h K s f b.lower e).PosSemidef := by
  have ht := prod_local _ (S.thin_local h K s f b.lower hs hh) (neighbors e).toList
  rw [Finset.toList_toFinset] at ht
  refine ⟨isFermSupportedOn_mono Finset.subset_union_right ht.1,ht.2,?_⟩
  rw [S.touching_gram h K s f b hs hh e]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma old_local (hs : Disjoint s f) (hh : Paired s h) (e : Edge n w) :
    IsFermSupportedOn (S.footprint h K e) (S.oldPair h K s f b.lower e) ∧
    IsParityEven (S.oldPair h K s f b.lower e) ∧
    (S.oldPair h K s f b.lower e).PosSemidef := by
  obtain ⟨hl,he,hp⟩ := S.touch_local h K s f b hs hh e
  obtain ⟨hr,er,_⟩ := S.supported h K e (1/2)
  have hr' := isFermSupportedOn_mono (show S.belt h e ⊆ S.footprint h K e from
    Finset.subset_union_left) hr
  exact ⟨isFermSupportedOn_mul_cg (isFermSupportedOn_mul_cg
    (isFermSupportedOn_conjTranspose hr') hl) hr',
    isParityEven_mul (isParityEven_mul (isParityEven_conjTranspose er) he) er,
    hp.conjTranspose_mul_mul_same (S.rowFactor h K e (1/2))⟩

lemma new_local (hs : Disjoint s f) (hh : Paired s h) {e : Edge n w} (he : e ∈ windows n w) :
    IsFermSupportedOn (S.footprint h K e) (S.newPair h K s f b.lower e) ∧
    IsParityEven (S.newPair h K s f b.lower e) ∧
    (S.newPair h K s f b.lower e).PosSemidef := by
  obtain ⟨hl,ev,hp⟩ := S.touch_local h K s f b hs hh e
  obtain ⟨hr,er,_⟩ := S.short_props h K e
  have hr' := isFermSupportedOn_mono (show S.shortBelt h e ⊆ S.footprint h K e from
    (S.short_sub h b e).trans Finset.subset_union_left) hr
  rw [newPair, ← S.short_clean h K s f b hs hh he]
  exact ⟨isFermSupportedOn_mul_cg (isFermSupportedOn_mul_cg
    (isFermSupportedOn_conjTranspose hr') hl) hr',
    isParityEven_mul (isParityEven_mul (isParityEven_conjTranspose er) ev) er,
    hp.conjTranspose_mul_mul_same (S.shortRow h K e)⟩

lemma failure_local (hs : Disjoint s f) (hh : Paired s h) {e : Edge n w} (he : e ∈ windows n w) :
    IsFermSupportedOn (S.footprint h K e) (S.residualPair h K s f b.lower e) ∧
    IsParityEven (S.residualPair h K s f b.lower e) ∧
    (S.residualPair h K s f b.lower e).PosSemidef := by
  obtain ⟨hm,em,pm⟩ := S.old_local h K s f b hs hh e
  obtain ⟨hn,en,pn⟩ := S.new_local h K s f b hs hh he
  obtain ⟨hl,hu⟩ := S.horizontal_order h K s f b hs hh he
  have hz := ThinScale.z_small b.lower
  obtain ⟨R,hr,heq,_,_⟩ := local_thinning pm pn hz.1.le (by linarith [hz.2]) hl hu
  refine ⟨isFermSupportedOn_sub hm (isFermSupportedOn_smul _ hn),
    isParityEven_sub em (isParityEven_smul _ en),?_⟩
  rw [residualPair,heq,add_sub_cancel_left]
  exact hr

structure Spectator {Λ : Finset Site} {k : ℕ} (R : Finset Site) (X : ClOp Λ k) : Prop where
  positive : X.PosSemidef
  outside : ∀ A, IsFermSupportedOn R A → IsParityEven A → A*X = X*A

lemma attached (e : Edge n w) {X W : ClOp (openSquare L) k}
    (hx : Spectator (S.footprint h K e) X) :
    S.applyRow h K e (W*X) = S.applyRow h K e W * X := by
  obtain ⟨hs,he,_⟩ := S.supported h K e (1/2)
  have heq := hx.outside _ (isFermSupportedOn_mono Finset.subset_union_left hs) he
  unfold applyRow
  simp only [Matrix.mul_assoc]
  rw [heq]

theorem concrete_test (hs : Disjoint s f) (hh : Paired s h)
    {e : Edge n w} (he : e ∈ windows n w) {X Y : ClOp (openSquare L) k}
    (hx : Spectator (S.footprint h K e) X)
    (hy : Y = S.touching h K s f b.lower e * X) :
    ∃ T : S.RowTest h K (ℓ^4)⁻¹ Y e,
      T.yes = ((1-(ℓ^4)⁻¹:ℝ):ℂ) • (S.shortGram h K e * Y) ∧
      T.no = S.residualPair h K s f b.lower e * X := by
  subst Y
  obtain ⟨hm,em,pm⟩ := S.old_local h K s f b hs hh e
  obtain ⟨hn,en,pn⟩ := S.new_local h K s f b hs hh he
  have hmc := hx.outside _ hm em
  have hnc := hx.outside _ hn en
  have hscale (a : ℂ) := hx.outside _ (isFermSupportedOn_smul a hm) (isParityEven_smul a em)
  have hp := posSemidef_mul_comm_b1 pm hx.positive hmc
  have hq := posSemidef_mul_comm_b1 pn hx.positive hnc
  obtain ⟨hl,hu⟩ := S.horizontal_order h K s f b hs hh he
  have hl' := loewnerLe_mul_comm_right hl hx.positive (hscale _) hnc
  have hu' := loewnerLe_mul_comm_right hu hx.positive hnc (hscale _)
  rw [Matrix.smul_mul] at hl' hu'
  let T : S.RowTest h K (ℓ^4)⁻¹ (S.touching h K s f b.lower e * X) e :=
    ⟨S.newPair h K s f b.lower e * X,by rw [S.attached h K e hx];exact hp,hq,
     by rw [S.attached h K e hx];exact hl',by rw [S.attached h K e hx];exact hu'⟩
  refine ⟨T,?_,?_⟩
  · rw [← Matrix.mul_assoc];rfl
  · rw [RowTest.no,S.attached h K e hx,residualPair,Matrix.sub_mul,Matrix.smul_mul]
    rfl

end Staggered.Schedule

end PerturbedThermalTriviality
