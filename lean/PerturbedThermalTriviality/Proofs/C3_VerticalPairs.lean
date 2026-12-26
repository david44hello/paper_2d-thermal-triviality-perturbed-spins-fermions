-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_AlignedSeams

/-!
# Vertical pair indexing and charge bounds

Index every pair by its seam and its slot between consecutive selected
gaps. The two end slots use the outside of the square. Every two slots
share one coarse row for the accounting.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace LegProduct

variable {Λ : Finset Site} {k : ℕ} {α β : Type*}

lemma image_prod [DecidableEq β] (f : β → ClOp Λ k) (h : ∀ i j, f i * f j = f j * f i)
    (g : α → β) (hg : Function.Injective g) (I : Finset α) :
    prod f (I.image g).toList = prod (fun i => f (g i)) I.toList := by
  have hp : (I.image g).toList.Perm (I.toList.map g) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ((Finset.nodup_toList _).map hg)).mpr
    intro b
    simp only [Finset.mem_toList,Finset.mem_image,List.mem_map]
  unfold prod
  rw [foldr_mul_perm_b1 _ hp (fun a _ b _ => h a b),List.foldr_map]

lemma product_prod [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    (f : (α × β) → ClOp Λ k) (h : ∀ i j, f i * f j = f j * f i) :
    prod f Finset.univ.toList = prod (fun i =>
      prod (fun j => f (i,j)) Finset.univ.toList) Finset.univ.toList := by
  let g := fun i : α => (Finset.univ : Finset β).image (fun j => (i,j))
  have hu : Finset.univ.biUnion g = Finset.univ := by
    ext p
    simp [g]
  have hd (a : α) (_ : a ∈ Finset.univ) (b : α) (_ : b ∈ Finset.univ) (hne : a ≠ b) :
      Disjoint (g a) (g b) := by
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hq
    exact hne (congrArg Prod.fst he.symm)
  conv_lhs => rw [← hu]
  unfold prod
  rw [finset_foldr_biUnion_b1 f _ g hd (fun a _ b _ => h a b)]
  refine foldr_mul_congr_b1 _ _ _ fun i _ => ?_
  exact image_prod f h (fun j : β => (i,j)) (fun _ _ hh => congrArg Prod.snd hh) _

lemma commute {R : α → Finset Site} {f : α → ClOp Λ k} (hf : Local R f)
    (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (i j : α) :
    f i * f j = f j * f i := by
  by_cases h : i = j
  · rw [h]
  exact lemma_C_2_part1_disjoint_even_comm _ _ _ _ (hd i j h)
    (hf i).1 (hf i).2 (hf j).1 (hf j).2

end LegProduct

namespace VerticalSeam

open Classical

variable {Λ : Finset Site} {k r : ℕ} {J : ℝ} {α β : Type*}
  (V : VerticalSeam Λ k r J α β) (t v : Finset β)

lemma piece_sub : V.piece t v ⊆ V.zone := Finset.filter_subset _ _

lemma piece_mem {x : Site} (hx : x ∈ V.piece t v) :
    x ∈ V.zone ∧ (∀ i ∈ t, x.2 < (V.mark i).2 ∨ (V.mark i).2 + V.b ≤ x.2) ∧
      V.profile t x.2 = v := Finset.mem_filter.mp hx

lemma slim_piece {j : ℕ} (hj : j ≤ V.N) : (V.slim hj).piece t v ⊆ V.piece t v :=
  fun _ hy => Finset.mem_filter.mpr ⟨V.short_zone hj (Finset.mem_filter.mp hy).1,
    (Finset.mem_filter.mp hy).2⟩

end VerticalSeam

namespace Staggered

abbrev PairIndex (n w : ℕ) := Fin (n+1) × Fin (w+1)

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale}

def charge (u : PairIndex n w) : Site := (u.1.val, ((u.2.val + 1) / 2 : ℕ))

def sites (n w : ℕ) : Finset Site :=
  Finset.univ.image (charge (n := n) (w := w))

lemma charge_bound (I : Finset (PairIndex n w)) (x : Site) :
    (I.filter fun i => charge i = x).card ≤ 2 := by
  have hsmall : (Finset.range 2).card = 2 := Finset.card_range _
  refine le_trans (Finset.card_le_card_of_injOn (fun i => i.2.val % 2) ?_ ?_) hsmall.le
  · exact fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  · intro i hi j hj he
    have hc := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    simp only [charge, Prod.mk.injEq, Nat.cast_inj] at hc
    change i.2.val % 2 = j.2.val % 2 at he
    exact Prod.ext (Fin.ext hc.1) (Fin.ext (by omega))

namespace Schedule

open GapTrial LegProduct

variable (S : Schedule P J ℓ L H n w m)
  (h : Edge n w → Fin m) (K : LocalEvenFermHam (openSquare L) k P.r J)
  (s f : Finset (Label n w m))

include S in
lemma site_count : (sites n w).card ≤ (openSquare L).card := by
  have hw := (Nat.le_mul_of_pos_right (w+1) (show 0 < H/2 by have := S.grid.size;omega)).trans
    S.grid.bins.1
  have he : (Finset.Icc (1 : ℤ) (L:ℤ)).card = L := by rw [Int.card_Icc];omega
  apply Finset.card_image_le.trans
  rw [Finset.card_univ]
  change Fintype.card (Fin (n+1) × Fin (w+1)) ≤ _
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    openSquare,openRect,Finset.card_product,he]
  exact Nat.mul_le_mul S.grid.strips hw

noncomputable def region (u : PairIndex n w) :=
  (S.seam K u.1).piece (chosen (S.heights h u.1)) (lower (S.heights h u.1) u.2)

noncomputable def pairFrame (u : PairIndex n w) :=
  (S.seam K u.1).segment (slice s u.1) (slice f u.1)
    (chosen (S.heights h u.1)) (lower (S.heights h u.1) u.2)

noncomputable def fullPair (u : PairIndex n w) :=
  (S.pairFrame h K s f u)ᴴ * S.pairFrame h K s f u

noncomputable def smallFrame (hl : 32 ≤ ℓ) (u : PairIndex n w) :=
  ((S.seam K u.1).slim (S.cutoff_le hl)).segment (slice s u.1) (slice f u.1)
    (chosen (S.heights h u.1)) (lower (S.heights h u.1) u.2)

noncomputable def thinPair (hl : 32 ≤ ℓ) (u : PairIndex n w) :=
  (S.smallFrame h K s f hl u)ᴴ * S.smallFrame h K s f hl u

lemma region_sub (u : PairIndex n w) : S.region h K u ⊆ (S.seam K u.1).zone :=
  (S.seam K u.1).piece_sub _ _

lemma region_disjoint (u v : PairIndex n w) (hne : u ≠ v) :
    Disjoint (S.region h K u) (S.region h K v) := by
  rcases u with ⟨i,p⟩
  rcases v with ⟨j,q⟩
  by_cases hij : i = j
  · subst j
    refine (S.seam K i).piece_disjoint _ ?_
    exact fun he => hne (Prod.ext rfl (lower_injective _ he))
  · exact Disjoint.mono (S.region_sub h K _) (S.region_sub h K _) (S.separate K _ _ hij)

lemma frame_local (hs : Disjoint s f) (hh : Paired s h) :
    Local (S.region h K) (S.pairFrame h K s f) := by
  intro u
  exact (S.seam K u.1).aligned_local
    ((S.seam K u.1).ratios (zero_le_one.trans S.scale) (S.bounds K _).1)
    (S.aligned h K _ hs hh) _

lemma full_local (hs : Disjoint s f) (hh : Paired s h) :
    Local (S.region h K) (S.fullPair h K s f) := by
  intro u
  obtain ⟨hu,he⟩ := S.frame_local h K s f hs hh u
  exact ⟨isFermSupportedOn_mul_cg (isFermSupportedOn_conjTranspose hu) hu,
    isParityEven_mul (isParityEven_conjTranspose he) he⟩

lemma small_local (hl : 32 ≤ ℓ) (hs : Disjoint s f) (hh : Paired s h) :
    Local (S.region h K) (S.smallFrame h K s f hl) := by
  intro u
  let V := S.seam K u.1
  have hj : ThinScale.shells ℓ ≤ V.N := S.cutoff_le hl
  have hc := V.slim_clearance hj (S.bounds K u.1).1
  have ht := (V.slim hj).aligned_local ((V.slim hj).ratios (zero_le_one.trans S.scale) hc)
    ((S.aligned h K u.1 hs hh).slim hj) (lower (S.heights h u.1) u.2)
  refine ⟨isFermSupportedOn_mono ?_ ht.1,ht.2⟩
  exact V.slim_piece _ _ hj

lemma thin_local (hl : 32 ≤ ℓ) (hs : Disjoint s f) (hh : Paired s h) :
    Local (S.region h K) (S.thinPair h K s f hl) := by
  intro u
  obtain ⟨hu,he⟩ := S.small_local h K s f hl hs hh u
  exact ⟨isFermSupportedOn_mul_cg (isFermSupportedOn_conjTranspose hu) hu,
    isParityEven_mul (isParityEven_conjTranspose he) he⟩

lemma pair_product (hs : Disjoint s f) (hh : Paired s h) :
    S.totalFrame K s f = prod (S.pairFrame h K s f) Finset.univ.toList := by
  rw [product_prod _ (LegProduct.commute (S.frame_local h K s f hs hh) (S.region_disjoint h K))]
  unfold totalFrame prod
  refine foldr_mul_congr_b1 _ _ _ fun i _ => ?_
  let V := S.seam K i
  let a := S.heights h i
  have hr := V.ratios (zero_le_one.trans S.scale) (S.bounds K i).1
  have ha := S.aligned h K i hs hh
  have hprod := V.aligned_product (groups a) hr ha (S.to_group K i a)
  have hcomm := LegProduct.commute (V.aligned_local hr ha)
    (fun _ _ => V.piece_disjoint (chosen a))
  rw [groups,image_prod _ hcomm (lower a) (lower_injective a)] at hprod
  exact hprod

theorem weight_pairs (hs : Disjoint s f) (hh : Paired s h) :
    S.weight K s f = (S.weightScalar K s f : ℂ) • prod (S.fullPair h K s f) Finset.univ.toList := by
  rw [S.gram,S.pair_product h K s f hs hh,prod_gram _ (S.region_disjoint h K)
    (S.frame_local h K s f hs hh) _ (Finset.nodup_toList _)]
  rfl

structure Large (P : Scale) (H : ℕ) (ℓ : ℝ) : Prop where
  lower : 32 ≤ ℓ
  size : H = ⌈ℓ ^ P.degree⌉₊
  gaps : ThinScale.minimum P.r ≤ P.a
  base : ThinScale.start P.moment P.nonneg BallCost.start P.degree ≤ ℓ
  corr : ThinScale.start P.moment P.nonneg VerticalSeam.correctionCost P.degree ≤ ℓ
  horiz : ThinScale.start P.moment P.nonneg (VerticalSeam.pairCost P.moment P.nonneg) P.degree ≤ ℓ

noncomputable def verticalPairs (b : Large P H ℓ) (hs : Disjoint s f) (hh : Paired s h) :
    PhysicalCuts.Pairs (openSquare L) k (PairIndex n w) (ℓ^4)⁻¹ where
  charge := charge
  region := S.region h K
  separate := S.region_disjoint h K
  full := S.fullPair h K s f
  thin := S.thinPair h K s f b.lower
  full_local := S.full_local h K s f hs hh
  thin_local := S.thin_local h K s f b.lower hs hh
  full_pos := fun _ => Matrix.posSemidef_conjTranspose_mul_self _
  thin_pos := fun _ => Matrix.posSemidef_conjTranspose_mul_self _
  lower := fun u => (S.thin_order K u.1 (S.heights h u.1) (slice s u.1) (slice f u.1)
    u.2 b.lower b.size b.base b.corr).1
  upper := fun u => (S.thin_order K u.1 (S.heights h u.1) (slice s u.1) (slice f u.1)
    u.2 b.lower b.size b.base b.corr).2

open PhysicalCuts

noncomputable def downstream : ClOp (openSquare L) k →ₗ[ℂ] ClOp (openSquare L) k :=
  (S.weightScalar K s f : ℂ) • (congruence (S.input h K (windows n w))).comp
    (congruence (S.rows h K (1/2) (windows n w))ᴴ)

lemma positive_comp {R : Finset Site} {a : ℕ} (V U X : ClOp R a) {d : ℝ}
    (hd : 0 ≤ d) (hx : X.PosSemidef) :
    (((d:ℂ) • (congruence U).comp (congruence V)) X).PosSemidef := by
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, congruence,
    LinearMap.coe_mk,AddHom.coe_mk]
  exact ((hx.mul_mul_conjTranspose_same V).mul_mul_conjTranspose_same U).smul
    (complex_ofReal_nonneg_b1 hd)

lemma downstream_pos (X : ClOp (openSquare L) k) (hx : X.PosSemidef) :
    (S.downstream h K s f X).PosSemidef :=
  positive_comp (S.rows h K (1/2) (windows n w))ᴴ (S.input h K (windows n w)) X
    (S.scalar_nonneg K s f) hx

lemma output_pairs (hs : Disjoint s f) (hh : Paired s h) :
    S.output h K s f = S.downstream h K s f (prod (S.fullPair h K s f) Finset.univ.toList) := by
  rw [output,middle,S.weight_pairs h K s f hs hh]
  simp only [downstream,LinearMap.smul_apply,LinearMap.comp_apply,congruence,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_mul,Matrix.mul_smul,Matrix.conjTranspose_conjTranspose]

noncomputable def afterVertical (b : Large P H ℓ) (hs : Disjoint s f) (hh : Paired s h)
    (F : Finset (PairIndex n w)) :=
  prod ((S.verticalPairs h K s f b hs hh).leaf F) Finset.univ.toList

theorem vertical_trials (b : Large P H ℓ) (hs : Disjoint s f) (hh : Paired s h)
    {p B : ℝ} {E : Finset Site → Prop} (hp : 2 * (ℓ^4)⁻¹ ≤ p)
    (hc : ∀ F : Finset (PairIndex n w),
      Thinning (sites n w) p B (fun _ => 6) (fun U => E (F.image charge ∪ U))
        (S.downstream h K s f (S.afterVertical h K s f b hs hh F))) :
    Thinning (sites n w) p B (fun _ => 8) E (S.output h K s f) := by
  let T := S.verticalPairs h K s f b hs hh
  have hz := ThinScale.z_small b.lower
  have hcap (x : Site) : 6 + T.calls Finset.univ.toList x ≤ 8 :=
    Nat.add_le_add_left (charge_bound _ x) 6
  rw [S.output_pairs h K s f hs hh]
  exact T.run hz.1.le (by linarith [hz.2]) hp _ (Finset.nodup_toList _) 6 hcap
    (S.downstream h K s f) (S.downstream_pos h K s f) (fun F _ => hc F)

/-- Each remaining history begins with a fixed set of vertical pair
failures and a fixed positive state, with six possible charges left. -/
def Later (b : Large P H ℓ) (ε p B : ℝ) : Prop :=
  ∀ s f : Finset (Label n w m), ∀ hs : Disjoint s f, s ∪ f = Finset.univ →
    ∀ h : Edge n w → Fin m, ∀ hh : Paired s h,
    ∀ F : Finset (PairIndex n w),
      Thinning (sites n w) p B (fun _ => 6)
        (fun U => ¬ DefectTree.largeCluster (sites n w) 4 (DefectTree.cutoff (openSquare L).card ε)
          (F.image charge ∪ U))
        (S.downstream h K s f (S.afterVertical h K s f b hs hh F))

theorem of_later (b : Large P H ℓ) {ε p B : ℝ} (hp : 2 * (ℓ^4)⁻¹ ≤ p)
    (hc : S.Later K b ε p B) : S.Thin K ε p B := by
  refine ⟨sites n w,S.site_count,?_⟩
  intro s f hs hf h hh
  exact S.vertical_trials h K s f b hs hh hp (hc s f hs hf h hh)

end Schedule
end Staggered

open Staggered in
/-- The open step starts after all vertical pair trials. It still
requires the horizontal and interior trials, the instruments, and
the realization of the retained local resources. -/
def RemainingTrials : Prop :=
  ∀ (k r : ℕ) (β J : ℝ), 1 ≤ k → ∀ (hβ : 0 < β) (hJ : 0 ≤ J),
    ∃ a₀ cMax qMax : ℝ, 0 < a₀ ∧ 0 < cMax ∧ 0 < qMax ∧
    ∀ a c₀ q : ℝ, a₀ ≤ a → 0 < c₀ → c₀ ≤ cMax →
      0 ≤ q → q ≤ qMax → q ≤ 1 / 307328 →
      ∀ hA : 0 < a,
      let P := physicalScale r (mul_nonneg hβ.le hJ) hA
      ∃ (e : ℕ) (C ℓ₀ : ℝ), 0 < C ∧
        ∀ (L : ℕ) (ε : ℝ) (sys : LocalEvenFermHam (openSquare L) k r J),
          0 < L → 0 < ε → ε < 1 / 2 → TileContactInput sys β a c₀ q ε P.degree →
          let ℓ := Real.log (100 * ((openSquare L).card : ℝ) / ε)
          max 32 ℓ₀ ≤ ℓ → 4 * ⌈ℓ ^ P.degree⌉₊ < L →
          ∀ {n w m : ℕ} (S : Schedule P (β*J) ℓ L ⌈ℓ ^ P.degree⌉₊ n w m),
            ∀ b : Schedule.Large P ⌈ℓ ^ P.degree⌉₊ ℓ,
              S.Later (StripCuts.scaled sys hβ) b ε (2 * max q (ℓ ^ 4)⁻¹) (C * ℓ ^ e)

namespace Staggered.Scale

noncomputable def thinStart (P : Scale) :=
  max (ThinScale.start P.moment P.nonneg BallCost.start P.degree)
    (max (ThinScale.start P.moment P.nonneg VerticalSeam.correctionCost P.degree)
      (ThinScale.start P.moment P.nonneg (VerticalSeam.pairCost P.moment P.nonneg) P.degree))

theorem large (P : Scale) {ℓ : ℝ} (hl : 32 ≤ ℓ) (ha : ThinScale.minimum P.r ≤ P.a)
    (hc : P.thinStart ≤ ℓ) : Schedule.Large P ⌈ℓ^P.degree⌉₊ ℓ := by
  rw [thinStart,max_le_iff,max_le_iff] at hc
  exact ⟨hl,rfl,ha,hc.1,hc.2.1,hc.2.2⟩

end Staggered.Scale

open Staggered in
theorem thinning_of_remaining (h : RemainingTrials) : ThinningConstruction := by
  intro k r β J hk hβ hJ
  obtain ⟨a₀,cMax,qMax,ha₀,hc,hq,h⟩ := h k r β J hk hβ hJ
  refine ⟨max a₀ (ThinScale.minimum r),cMax,qMax,ha₀.trans_le (le_max_left _ _),hc,hq,?_⟩
  intro a c₀ q ha hc₀ hc' hq₀ hq' hqsmall hA P
  obtain ⟨ha',hmin⟩ := max_le_iff.mp ha
  obtain ⟨e,C,ℓ₀,hC,hwork⟩ := h a c₀ q ha' hc₀ hc' hq₀ hq' hqsmall hA
  refine ⟨e,C,max ℓ₀ P.thinStart,hC,?_⟩
  intro L ε sys hL hε hε' ht ℓ hℓ hbig n w m S
  have hs : max 32 ℓ₀ ≤ ℓ := (max_le_max le_rfl (le_max_left _ _)).trans hℓ
  have hstart : P.thinStart ≤ ℓ := (le_max_right _ _).trans ((le_max_right _ _).trans hℓ)
  have b := P.large ((le_max_left _ _).trans hℓ) hmin hstart
  exact S.of_later (StripCuts.scaled sys hβ) b (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
    (hwork L ε sys hL hε hε' ht hs hbig S b)

end PerturbedThermalTriviality
