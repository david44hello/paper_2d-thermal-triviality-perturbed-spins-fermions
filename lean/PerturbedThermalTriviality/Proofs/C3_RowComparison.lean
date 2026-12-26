-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_RowIncidence
public import PerturbedThermalTriviality.Proofs.C3_ThinningBounds

/-!
# Horizontal thinning in the incident vertical weights

The short factors of the neighboring pairs act by conjugation just
like the two entire short vertical seams on the horizontal band.
The comparison keeps only the four incident slots, so unrelated
failures and skipped positions need no inverse.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace LegProduct

variable {Λ : Finset Site} {k : ℕ} {α : Type*} [DecidableEq α]
  {R : α → Finset Site} {f : α → ClOp Λ k}

lemma split_prod (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (hf : Local R f)
    {I J : Finset α} (hj : J ⊆ I) :
    prod f I.toList = prod f J.toList * prod f (I \ J).toList := by
  have he : J ∪ (I \ J) = I := Finset.union_sdiff_of_subset hj
  conv_lhs => rw [← he]
  exact finset_foldr_union_b1 f (Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_sdiff.mp hy).2 hx) (fun i _ j _ => LegProduct.commute hf hd i j)

lemma restrict_set [Fintype α] (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (hf : Local R f)
    (hi : ∀ i, IsUnit (f i).det) (I : Finset α) {T : Finset Site}
    (hdis : ∀ i ∉ I, Disjoint T (R i)) :
    ActiveRegion.Agrees T (prod f Finset.univ.toList) (prod f I.toList) := by
  rw [split_prod hd hf (Finset.subset_univ I)]
  exact ActiveRegion.Agrees.drop (invertible hi _) (invertible hi _)
    (fun _ hs he => away _ hf (fun i h => (hdis i (Finset.mem_sdiff.mp h).2).symm) hs he)

end LegProduct

namespace PhysicalCuts

lemma old_to_new {Λ : Finset Site} {k : ℕ} {z : ℝ} {P Q T : ClOp Λ k}
    (ht : IsUnit T.det) (hq : IsUnit Q.det) (hz : 0 ≤ z) (hz' : z ≤ 1/4)
    (h : ‖T * (P * Q⁻¹) * T⁻¹ - 1‖ ≤ z/4) :
    loewnerLe (((1-z:ℝ):ℂ) • (Pᴴ * (Tᴴ*T) * P)) (Qᴴ * (Tᴴ*T) * Q) ∧
    loewnerLe (Qᴴ * (Tᴴ*T) * Q) (((1+z:ℝ):ℂ) • (Pᴴ * (Tᴴ*T) * P)) := by
  let E := T * (P * Q⁻¹) * T⁻¹ - 1
  have he : opNorm Eᴴ ≤ z/4 := by rw [opNorm_conjTranspose]; exact h
  have heq : Pᴴ*Tᴴ = Qᴴ*Tᴴ*(1+Eᴴ) := by
    have hh : (1+E) * (T*Q) = T*P := by
      unfold E
      rw [add_sub_cancel]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc T⁻¹,Matrix.nonsing_inv_mul _ ht,Matrix.one_mul,
        Matrix.nonsing_inv_mul _ hq,Matrix.mul_one]
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_add,
      Matrix.conjTranspose_one] using (congrArg Matrix.conjTranspose hh).symm
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    using right_comparison hz hz' he heq

end PhysicalCuts

namespace Staggered.Schedule

open LegProduct GapTrial

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale} (S : Schedule P J ℓ L H n w m)
  (h : Edge n w → Fin m) (K : LocalEvenFermHam (openSquare L) k P.r J)
  (s f : Finset (Label n w m)) (b : Large P H ℓ)

noncomputable def shortened (i : Fin (n+1)) :=
  (S.seam K i).slim (S.cutoff_le b.lower)

noncomputable def residual (i : Fin (n+1)) :=
  (S.shortened K b i).branch (slice s i) (slice f i)

lemma short_ratios (i : Fin (n+1)) :
    let V := S.shortened K b i
    LocalRatios V.D V.box V.ratio :=
  (S.shortened K b i).ratios (zero_le_one.trans S.scale)
    ((S.seam K i).slim_clearance _ (S.bounds K i).1)

lemma residual_props (i : Fin (n+1)) :
    IsFermSupportedOn (S.seam K i).zone (S.residual K s f b i) ∧
    IsParityEven (S.residual K s f b i) ∧ IsUnit (S.residual K s f b i).det := by
  obtain ⟨hs,he,hu⟩ := (S.shortened K b i).branch_local (S.short_ratios K b i) (slice s i) (slice f i)
  exact ⟨isFermSupportedOn_mono ((S.seam K i).short_zone _) hs,he,hu⟩

lemma residual_product (hs : Disjoint s f) (hh : Paired s h) :
    prod (S.residual K s f b) Finset.univ.toList =
      prod (S.smallFrame h K s f b.lower) Finset.univ.toList := by
  rw [product_prod _ (LegProduct.commute (S.small_local h K s f b.lower hs hh)
    (S.region_disjoint h K))]
  unfold prod
  refine foldr_mul_congr_b1 _ _ _ fun i _ => ?_
  let V := S.shortened K b i
  let a := S.heights h i
  have ha := (S.aligned h K i hs hh).slim (S.cutoff_le b.lower)
  have hr := S.short_ratios K b i
  have hprod := V.aligned_product (groups a) hr ha (S.to_group K i a)
  have hc := LegProduct.commute (V.aligned_local hr ha) (fun _ _ => V.piece_disjoint (chosen a))
  rw [groups,image_prod _ hc (lower a) (lower_injective a)] at hprod
  exact hprod

noncomputable def sides (i : Fin n) :=
  S.residual K s f b i.castSucc * S.residual K s f b i.succ

lemma side_bound (i : Fin n) :
    (VerticalSeam.pairCost P.moment P.nonneg).Controls (S.sides K s f b i) := by
  have hm (j : Fin (n+1)) : (S.shortened K b j).moment = P.moment :=
    (AxisCut.uniform_cost _ _ _ _).trans S.cost.symm
  have hn : i.castSucc ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this
  exact VerticalSeam.two_branches _ _ (S.short_ratios K b i.castSucc)
    (S.short_ratios K b i.succ) _ _ _ _ P.nonneg (hm _) (hm _)
    (Disjoint.mono ((S.seam K _).short_zone _) ((S.seam K _).short_zone _) (S.separate K _ _ hn))

noncomputable def edgeFrame (e : Edge n w) :=
  prod (S.smallFrame h K s f b.lower) (neighbors e).toList

lemma small_unit (u : PairIndex n w) : IsUnit (S.smallFrame h K s f b.lower u).det :=
  (S.shortened K b u.1).segment_unit (S.short_ratios K b u.1) _ _ _ _

lemma edge_agrees (hs : Disjoint s f) (hh : Paired s h) (e : Edge n w) :
    ActiveRegion.Agrees (S.belt h e) (S.edgeFrame h K s f b e) (S.sides K s f b e.1) := by
  have hn : e.1.castSucc ≠ e.1.succ := by intro h; have := congrArg Fin.val h; simp at this
  have ha := two_incident (f := S.residual K s f b) (fun i => (S.seam K i).zone)
    (S.separate K) (fun i => ⟨(S.residual_props K s f b i).1,(S.residual_props K s f b i).2.1⟩)
    (fun i => (S.residual_props K s f b i).2.2) hn (S.remote K e.1)
  have hc := restrict_set (S.region_disjoint h K) (S.small_local h K s f b.lower hs hh)
    (S.small_unit h K s f b) (neighbors e) (fun _ => S.not_incident h K)
  refine ⟨hc.localUnit,ha.localUnit,?_⟩
  intro X hx ex
  have he := ha.on_region X (isFermSupportedOn_mono (S.belt_sub h e) hx) ex
  rw [S.residual_product h K s f b hs hh,hc.on_region X hx ex] at he
  exact he

noncomputable def shortRow (e : Edge n w) := S.rowAt h K e (1/2) (ThinScale.shells ℓ)

noncomputable def shortGram (e : Edge n w) := (S.shortRow h K e)ᴴ * S.shortRow h K e

noncomputable def touching (hl : 32 ≤ ℓ) (e : Edge n w) :=
  prod (S.thinPair h K s f hl) (neighbors e).toList

lemma short_props (e : Edge n w) : IsFermSupportedOn (S.shortBelt h e) (S.shortRow h K e) ∧
    IsParityEven (S.shortRow h K e) ∧ IsUnit (S.shortRow h K e).det :=
  ⟨S.row_support h K e _ _,S.row_inst h K e _ _⟩

lemma touching_gram (hs : Disjoint s f) (hh : Paired s h) (e : Edge n w) :
    S.touching h K s f b.lower e = (S.edgeFrame h K s f b e)ᴴ * S.edgeFrame h K s f b e := by
  rw [edgeFrame, prod_gram _ (S.region_disjoint h K) (S.small_local h K s f b.lower hs hh)
    _ (Finset.nodup_toList _)]
  rfl

theorem replacement_ratio (hs : Disjoint s f) (hh : Paired s h) (e : Edge n w) :
    let T := S.edgeFrame h K s f b e
    let X := S.rowFactor h K e (1/2) * (S.shortRow h K e)⁻¹
    ‖T * X * T⁻¹ - 1‖ ≤ (ℓ^4)⁻¹/4 := by
  intro T X
  let c := VerticalSeam.pairCost P.moment P.nonneg
  have he := S.edge_agrees h K s f b hs hh e
  have hp := S.supported h K e (1/2)
  obtain ⟨hq,eq,hqi⟩ := S.short_props h K e
  have hx : IsFermSupportedOn (S.belt h e) X :=
    isFermSupportedOn_mul_cg hp.1 (isFermSupportedOn_mono (S.short_sub h b e)
      (BallCost.inverse_local hqi hq eq))
  have ex := isParityEven_mul hp.2.1 (isParityEven_inv eq hqi)
  rw [he.on_region X hx ex]
  have hm := (S.row_moment h K e (1/2)).trans S.cost.symm
  have hcost := (S.rowData h K e).compare_cutoffs (1/2) P.nonneg hm
    c (S.side_bound K s f b e.1) he.localUnit _ (ThinScale.decay_nonneg P.degree)
    (S.cutoff_le b.lower) _ (S.row_distance h K e)
  exact hcost.2.trans (ThinScale.compare P.moment P.nonneg c b.lower b.size le_rfl b.horiz)

lemma short_clean (hs : Disjoint s f) (hh : Paired s h) {e : Edge n w}
    (he : e ∈ windows n w) :
    (S.shortRow h K e)ᴴ * S.touching h K s f b.lower e * S.shortRow h K e =
      S.shortGram h K e * S.touching h K s f b.lower e := by
  obtain ⟨hl,ev,_⟩ := S.short_props h K e
  have hd : Disjoint (S.shortBelt h e) ((neighbors e).toList.toFinset.biUnion (S.region h K)) := by
    rw [Finset.disjoint_biUnion_right]
    exact fun i _ => S.short_disjoint h K b he i
  obtain ⟨hs',he'⟩ := prod_local _ (S.thin_local h K s f b.lower hs hh) (neighbors e).toList
  have hc : S.touching h K s f b.lower e * S.shortRow h K e =
      S.shortRow h K e * S.touching h K s f b.lower e :=
    lemma_C_2_part1_disjoint_even_comm _ _ _ _ hd.symm hs' he' hl ev
  rw [Matrix.mul_assoc,hc,← Matrix.mul_assoc];rfl

theorem horizontal_order (hs : Disjoint s f) (hh : Paired s h) {e : Edge n w}
    (he : e ∈ windows n w) :
    let Pₑ := S.rowFactor h K e (1/2)
    let W := S.touching h K s f b.lower e
    let M := Pₑᴴ * W * Pₑ
    let N := S.shortGram h K e * W
    let z := (ℓ^4)⁻¹
    loewnerLe (((1-z : ℝ) : ℂ) • M) N ∧ loewnerLe N (((1+z : ℝ) : ℂ) • M) := by
  have hz := ThinScale.z_small b.lower
  have ho := PhysicalCuts.old_to_new (S.edge_agrees h K s f b hs hh e).entire
    (S.short_props h K e).2.2 hz.1.le hz.2 (S.replacement_ratio h K s f b hs hh e)
  rw [← S.touching_gram h K s f b hs hh e, S.short_clean h K s f b hs hh he] at ho
  exact ho

end Staggered.Schedule

end PerturbedThermalTriviality
