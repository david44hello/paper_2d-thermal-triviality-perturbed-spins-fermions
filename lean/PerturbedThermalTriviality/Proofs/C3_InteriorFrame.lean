-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_TileIncidence

/-!
# Comparison in the incident pair weights

Only the ends of the thin pairs at a tile enter its input frame.
The vertical segments can be extended to two full seam factors for
the comparison. The two horizontal factors cost at most two further
line estimates.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered

noncomputable def Scale.tileCost (P : Scale) := P.horizontalCost.step P.moment P.nonneg

namespace Schedule

open LegProduct ActiveRegion

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale} (S : Schedule P J ℓ L H n w m)
  (h : Edge n w → Fin m) (K : LocalEvenFermHam (openSquare L) k P.r J)
  (s f : Finset (Label n w m)) (b : Large P H ℓ) (t : Cell n w)

noncomputable def verticalInput :=
  prod (S.smallFrame h K s f b.lower) t.verticalPairs.toList

noncomputable def horizontalInput := prod (S.shortRow h K) t.horizontalPairs.toList

noncomputable def inputFrame := S.verticalInput h K s f b t * S.horizontalInput h K t

noncomputable def extendedFrame := S.sides K s f b t.col * S.horizontalInput h K t

lemma row_local : Local (S.shortBelt h) (S.shortRow h K) :=
  fun e => ⟨(S.short_props h K e).1,(S.short_props h K e).2.1⟩

lemma horizontal_local :
    IsFermSupportedOn (S.hRegion h t) (S.horizontalInput h K t) ∧
    IsParityEven (S.horizontalInput h K t) := by
  have he := prod_local _ (S.row_local h K) t.horizontalPairs.toList
  rw [Finset.toList_toFinset] at he
  exact he

lemma vertical_local (hs : Disjoint s f) (hh : Paired s h) :
    IsFermSupportedOn (S.vRegion h K b t) (S.verticalInput h K s f b t) ∧
    IsParityEven (S.verticalInput h K s f b t) := by
  have he := prod_local _ (S.slim_local h K b hs hh) t.verticalPairs.toList
  rw [Finset.toList_toFinset] at he
  exact he

lemma input_local (hs : Disjoint s f) (hh : Paired s h) :
    let T := S.inputFrame h K s f b t
    IsFermSupportedOn (S.vRegion h K b t ∪ S.hRegion h t) T ∧ IsParityEven T := by
  obtain ⟨hv,ev⟩ := S.vertical_local h K s f b t hs hh
  obtain ⟨hr,er⟩ := S.horizontal_local h K t
  exact ⟨isFermSupportedOn_mul_cg (isFermSupportedOn_mono Finset.subset_union_left hv)
    (isFermSupportedOn_mono Finset.subset_union_right hr),isParityEven_mul ev er⟩

lemma extended_controls : P.tileCost.Controls (S.extendedFrame h K s f b t) := by
  have hbase := S.side_bound K s f b t.col
  have step {B : ClOp (openSquare L) k} {c : BallCost} (hc : c.Controls B) (e) :
      (c.step P.moment P.nonneg).Controls (B * S.shortRow h K e) :=
    c.truncated (S.rowData h K e) (1/2) (ThinScale.shells ℓ) P.nonneg
      ((S.row_moment h K e _).trans S.cost.symm) hc
  have hlen : t.horizontalPairs.toList.length ≤ 2 := by rw [Finset.length_toList]; exact t.h_count
  unfold extendedFrame horizontalInput prod
  generalize t.horizontalPairs.toList = l at hlen ⊢
  match l with
  | [] =>
    rw [List.foldr_nil,Matrix.mul_one]
    exact BallCost.lift _ P.moment P.nonneg (BallCost.lift _ P.moment P.nonneg hbase)
  | [e] =>
    rw [List.foldr_cons,List.foldr_nil,Matrix.mul_one]
    exact BallCost.lift _ P.moment P.nonneg (step hbase e)
  | [e,i] =>
    rw [List.foldr_cons,List.foldr_cons,List.foldr_nil,Matrix.mul_one,← Matrix.mul_assoc]
    exact step (step hbase e) i
  | _::_::_::_ => simp at hlen

lemma extended_agrees (hs : Disjoint s f) (hh : Paired s h) :
    Agrees (S.tile h t) (S.inputFrame h K s f b t) (S.extendedFrame h K s f b t) := by
  let R := S.tile h t ∪ S.hRegion h t
  have hc : R ⊆ column L H n t.col := Finset.union_subset (S.tile_column h t) (S.h_inside h t)
  have hn : t.col.castSucc ≠ t.col.succ := by intro h; have := congrArg Fin.val h; simp at this
  have ha := two_incident (f := S.residual K s f b) (fun i => (S.seam K i).zone)
    (S.separate K) (fun i => ⟨(S.residual_props K s f b i).1,(S.residual_props K s f b i).2.1⟩)
    (fun i => (S.residual_props K s f b i).2.2) hn (S.remote K t.col)
  have hd (i j) (hne : i ≠ j) : Disjoint (S.slimRegion h K b i) (S.slimRegion h K b j) :=
    Disjoint.mono (S.slim_sub h K b i) (S.slim_sub h K b j) (S.region_disjoint h K i j hne)
  have hfar (i) (hi : i ∉ t.verticalPairs) : Disjoint R (S.slimRegion h K b i) := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr
      (fun _ hx hy => hi (S.vertical_touch h K b t hx hy).1),?_⟩
    rw [hRegion,Finset.disjoint_biUnion_left]
    exact fun e he => Disjoint.mono_right (S.slim_sub h K b i)
      (S.short_disjoint h K b (Finset.mem_filter.mp he).1 i)
  have hv := restrict_set hd (S.slim_local h K b hs hh)
    (S.small_unit h K s f b) t.verticalPairs hfar
  have he : Agrees R (S.verticalInput h K s f b t) (S.sides K s f b t.col) := by
    refine ⟨hv.localUnit,ha.localUnit,?_⟩
    intro X hx ex
    have h' := ha.on_region X (isFermSupportedOn_mono hc hx) ex
    rw [S.residual_product h K s f b hs hh,hv.on_region X hx ex] at h'
    exact h'
  have hu : IsUnit (S.horizontalInput h K t).det := invertible (fun e => (S.short_props h K e).2.2) _
  have hh' : Agrees (S.tile h t) (S.horizontalInput h K t) (S.horizontalInput h K t) :=
    ⟨hu,hu,fun _ _ _ => rfl⟩
  exact he.comp hh' Finset.subset_union_left (isFermSupportedOn_mono Finset.subset_union_right
    (S.horizontal_local h K t).1) (S.horizontal_local h K t).2

noncomputable def incidentWeight :=
  (S.inputFrame h K s f b t)ᴴ * S.inputFrame h K s f b t

noncomputable def innerU := (S.layout h t b).inputU (S.corner h t) K

noncomputable def innerOutput := (S.layout h t b).leftOp (S.corner h t) K

lemma inner_eq : S.tileRoot h K t = S.innerOutput h K b t * (S.innerU h K b t)ᴴ :=
  ((S.layout h t b).inputs_split (S.corner h t) K (S.tile_sub h t)).2

lemma inner_local : Local (S.tile h) (S.innerU h K b) :=
  fun i => (S.layout h i b).input_local (S.corner h i) K

lemma output_local : Local (S.tile h) (S.innerOutput h K b) :=
  fun i => (S.layout h i b).left_local (S.corner h i) K

lemma incident_local (hs : Disjoint s f) (hh : Paired s h) :
    LocalWeight (S.vRegion h K b t ∪ S.hRegion h t) (S.incidentWeight h K s f b t) := by
  obtain ⟨hs,he⟩ := S.input_local h K s f b t hs hh
  exact ⟨Matrix.posSemidef_conjTranspose_mul_self _,
    isFermSupportedOn_mul_cg (isFermSupportedOn_conjTranspose hs) hs,
    isParityEven_mul (isParityEven_conjTranspose he) he⟩

theorem tile_order (hs : Disjoint s f) (hh : Paired s h)
    (hbig : TileGeometry.Layout.threshold P.r K.hJ 0 P.tileCost P.degree ≤ ℓ) :
    let U := S.innerU h K b t
    let W := S.incidentWeight h K s f b t
    let z := (ℓ^4)⁻¹
    loewnerLe (((1-z:ℝ):ℂ) • (Uᴴ * W * U)) W ∧
      loewnerLe W (((1+z:ℝ):ℂ) • (Uᴴ * W * U)) := by
  let A := S.layout h t b
  have hf : P.r + VerticalSeam.radius P.r (ThinScale.shells ℓ) ≤ S.gapWidth / 100 := by
    have := S.band_depth b; omega
  refine A.interior_order (S.corner h t) _ (K.within_isolated _) b.lower b.size hf P.tileCost
    (S.extended_agrees h K s f b t hs hh) (S.extended_controls h K s f b t) hbig ?_
  have hw := S.incident_local h K s f b t hs hh
  exact lemma_C_2_part1_disjoint_even_comm _ _ _ _ (S.clear_port h K b t)
    (A.short_free (S.corner h t) _ (K.within_isolated _) hf 0)
    ((A.path (S.corner h t) (K.withinTile (S.tile h t))).truncated_evolution_even _ _ _ _)
    hw.supp hw.even

end Schedule
end Staggered

end PerturbedThermalTriviality
