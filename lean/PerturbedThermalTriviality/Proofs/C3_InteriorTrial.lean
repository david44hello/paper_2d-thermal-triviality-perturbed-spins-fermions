-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_InteriorFrame

/-!
# The interior trial and its two exact continuations

Delay each output operator until all tile inputs have been processed.
Changing one tile from its full root to the output transfer exposes
exactly one unitary conjugation on the input.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered.Schedule

open LegProduct PhysicalCuts TrialAssembly Classical

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale} (S : Schedule P J ℓ L H n w m)
  (h : Edge n w → Fin m) (K : LocalEvenFermHam (openSquare L) k P.r J)
  (s f : Finset (Label n w m)) (b : Large P H ℓ) (t : Cell n w)

noncomputable def panel (A : Finset (Cell n w)) (j : Cell n w) :=
  if j ∈ A then S.innerOutput h K b j else S.tileRoot h K j

lemma panel_local (A : Finset (Cell n w)) : Local (S.tile h) (S.panel h K b A) := by
  intro i
  unfold panel
  split
  · exact S.output_local h K b i
  · exact S.tileRoot_local h K i

noncomputable def panels (A : Finset (Cell n w)) :=
  prod (S.panel h K b A) Finset.univ.toList

noncomputable def stage (A : Finset (Cell n w)) :=
  congruence (S.rotation h K (windows n w) * S.panels h K b A)

lemma stage_start (I : Finset (Edge n w)) (X : ClOp (openSquare L) k) :
    ∃ c : ℝ, 0 ≤ c ∧ S.pending h K s f I X =
      S.stage h K b ∅ ((c:ℂ) • congruence (S.rows h K (1/2) I)ᴴ X) := by
  obtain ⟨z,_,hz⟩ := S.factorization h K
  have hp := S.scalar_nonneg K s f
  refine ⟨S.weightScalar K s f * Complex.normSq z,
    mul_nonneg hp (Complex.normSq_nonneg _),?_⟩
  have he : S.panel h K b ∅ = S.tileRoot h K := by funext i; simp [panel]
  change StripCuts.thermal (S.cutSystem h K (windows n w)).H = _ at hz
  simp only [pending,stage,input,panels,he,hz,LinearMap.smul_apply,LinearMap.comp_apply,
    congruence,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.conjTranspose_smul,Complex.star_def,smul_smul,Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self,← mul_assoc]

lemma stage_insert {A : Finset (Cell n w)} (ht : t ∉ A) :
    S.panels h K b A = S.panels h K b (insert t A) * (S.innerU h K b t)ᴴ := by
  let I := (Finset.univ : Finset (Cell n w)).erase t
  have hend (D : Finset (Cell n w)) :
      S.panels h K b D = prod (S.panel h K b D) I.toList * S.panel h K b D t := by
    unfold panels
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ t)]
    exact LegProduct.append _ (S.tile_disjoint h) (S.panel_local h K b D)
      (Finset.notMem_erase _ _)
  have he : prod (S.panel h K b A) I.toList = prod (S.panel h K b (insert t A)) I.toList := by
    refine foldr_mul_congr_b1 _ _ _ ?_
    intro j hj
    have hne := (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1
    simp only [panel,Finset.mem_insert,hne,false_or]
  rw [hend,hend (insert t A),he,Matrix.mul_assoc]
  simp only [panel,ht,Finset.mem_insert_self,↓reduceIte,S.inner_eq h K b t]

noncomputable def onInput (X : ClOp (openSquare L) k) :=
  (S.innerU h K b t)ᴴ * X * S.innerU h K b t

lemma stage_move {A : Finset (Cell n w)} (ht : t ∉ A) (X : ClOp (openSquare L) k) :
    S.stage h K b A X = S.stage h K b (insert t A) (S.onInput h K b t X) := by
  simp only [stage, S.stage_insert h K b t ht, onInput,congruence,LinearMap.coe_mk,
    AddHom.coe_mk,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

noncomputable def starRegion :=
  S.tile h t ∪ (S.vRegion h K b t ∪ S.hRegion h t)

noncomputable def interiorBad :=
  let W := S.incidentWeight h K s f b t
  S.onInput h K b t W - ((1-(ℓ^4)⁻¹:ℝ):ℂ) • W

lemma bad_weight (hs : Disjoint s f) (hh : Paired s h)
    (hbig : TileGeometry.Layout.threshold P.r K.hJ 0 P.tileCost P.degree ≤ ℓ) :
    LocalWeight (S.starRegion h K b t) (S.interiorBad h K s f b t) := by
  let W := S.incidentWeight h K s f b t
  let U := S.innerU h K b t
  have hw : LocalWeight (S.starRegion h K b t) W :=
    (S.incident_local h K s f b t hs hh).extend Finset.subset_union_right
  have hu : IsFermSupportedOn (S.starRegion h K b t) U :=
    isFermSupportedOn_mono Finset.subset_union_left (S.inner_local h K b t).1
  have eu := (S.inner_local h K b t).2
  have hz := ThinScale.z_small b.lower
  obtain ⟨hl,hh'⟩ := S.tile_order h K s f b t hs hh hbig
  obtain ⟨R,hr,he,_,_⟩ := GapTrial.local_thinning (hw.pos.conjTranspose_mul_mul_same U)
    hw.pos hz.1.le (by linarith [hz.2]) hl hh'
  refine ⟨?_,isFermSupportedOn_sub (isFermSupportedOn_mul_cg (isFermSupportedOn_mul_cg
    (isFermSupportedOn_conjTranspose hu) hw.supp) hu) (isFermSupportedOn_smul _ hw.supp),
    isParityEven_sub (isParityEven_mul (isParityEven_mul (isParityEven_conjTranspose eu)
      hw.even) eu) (isParityEven_smul _ hw.even)⟩
  change (Uᴴ * W * U - ((1-(ℓ^4)⁻¹:ℝ):ℂ) • W).PosSemidef
  rw [he,add_sub_cancel_left]
  exact hr

lemma trial_step {Λ' : Finset Site} {k' : ℕ} {U W Y : ClOp Λ' k'} {p B z : ℝ}
    {tiles : Finset Site} {cap : Site → ℕ} {E : Finset Site → Prop} {x : Site}
    (hw : W.PosSemidef) (hy : Y.PosSemidef)
    (hc : 1 ≤ cap x) (hz : 0 ≤ z) (hz' : z ≤ 1) (hp : 2*z ≤ p)
    (hu : U*Y = Y*U) (hv : Uᴴ*Y = Y*Uᴴ) (hwy : W*Y = Y*W)
    (hl : loewnerLe (((1-z:ℝ):ℂ) • (Uᴴ*W*U)) W)
    (hh : loewnerLe W (((1+z:ℝ):ℂ) • (Uᴴ*W*U)))
    (L' : ClOp Λ' k' →ₗ[ℂ] ClOp Λ' k') (hL : ∀ V, V.PosSemidef → (L' V).PosSemidef)
    (ha : Thinning tiles p B (spend x cap) E (L' (((1-z:ℝ):ℂ) • (W*Y))))
    (hb : Thinning tiles p B (spend x cap) (fun V => E (insert x V))
      (L' ((Uᴴ * W * U - ((1-z:ℝ):ℂ) • W) * Y))) :
    Thinning tiles p B cap E (L' (Uᴴ * (W*Y) * U)) := by
  have hm : Uᴴ * W * U * Y = Y * (Uᴴ * W * U) := by
    rw [Matrix.mul_assoc _ U Y,hu,Matrix.mul_assoc Uᴴ W,← Matrix.mul_assoc W,hwy,
      Matrix.mul_assoc Y W U,← Matrix.mul_assoc Uᴴ Y,hv]
    simp only [Matrix.mul_assoc]
  have hs (c : ℂ) : c • (Uᴴ * W * U) * Y = Y * (c • (Uᴴ * W * U)) := by
    rw [Matrix.smul_mul,Matrix.mul_smul,hm]
  have hl' := loewnerLe_mul_comm_right hl hy (hs _) hwy
  have hh' := loewnerLe_mul_comm_right hh hy hwy (hs _)
  rw [Matrix.smul_mul] at hl' hh'
  have heq : Uᴴ * (W*Y) * U = Uᴴ * W * U * Y := by
    rw [Matrix.mul_assoc _ U Y,hu]; simp only [Matrix.mul_assoc]
  rw [heq]
  rw [Matrix.sub_mul,Matrix.smul_mul] at hb
  exact .split x hc L' hL (posSemidef_mul_comm_b1 (hw.conjTranspose_mul_mul_same U) hy hm)
    (posSemidef_mul_comm_b1 hw hy hwy) hz hz' hp hl' hh' ha hb

lemma stage_positive (A : Finset (Cell n w)) (V : ClOp (openSquare L) k)
    (hv : V.PosSemidef) : (S.stage h K b A V).PosSemidef :=
  hv.mul_mul_conjTranspose_same (S.rotation h K (windows n w) * S.panels h K b A)

set_option maxHeartbeats 450000 in
theorem trial {p B : ℝ} {tiles : Finset Site} {cap : Site → ℕ} {E : Finset Site → Prop}
    (hs : Disjoint s f) (hh : Paired s h)
    (hbig : TileGeometry.Layout.threshold P.r K.hJ 0 P.tileCost P.degree ≤ ℓ)
    (hp : 2*(ℓ^4)⁻¹ ≤ p) (hc : 1 ≤ cap t.coord) {A : Finset (Cell n w)} (ht : t ∉ A)
    {X Y : ClOp (openSquare L) k} (hy : Spectator (S.starRegion h K b t) Y)
    (hx : X = S.incidentWeight h K s f b t * Y)
    (ha : Thinning tiles p B (spend t.coord cap) E
      (S.stage h K b (insert t A) (((1-(ℓ^4)⁻¹:ℝ):ℂ) • X)))
    (hb : Thinning tiles p B (spend t.coord cap) (fun V => E (insert t.coord V))
      (S.stage h K b (insert t A) (S.interiorBad h K s f b t * Y))) :
    Thinning tiles p B cap E (S.stage h K b A X) := by
  subst X
  have hw : LocalWeight (S.starRegion h K b t) (S.incidentWeight h K s f b t) :=
    (S.incident_local h K s f b t hs hh).extend Finset.subset_union_right
  have hu := S.inner_local h K b t
  have hs' : IsFermSupportedOn (S.starRegion h K b t) (S.innerU h K b t) :=
    isFermSupportedOn_mono Finset.subset_union_left hu.1
  obtain ⟨hl,hh'⟩ := S.tile_order h K s f b t hs hh hbig
  have hz := ThinScale.z_small b.lower
  refine (show S.stage h K b A _ = _ from S.stage_move h K b t ht
    (S.incidentWeight h K s f b t * Y)).symm ▸ ?_
  exact trial_step (U := S.innerU h K b t) (z := (ℓ^4)⁻¹) (cap := cap) (x := t.coord)
    hw.pos hy.positive hc hz.1.le (by linarith [hz.2]) hp
    (hy.outside _ hs' hu.2) (hy.outside _ (isFermSupportedOn_conjTranspose hs')
      (isParityEven_conjTranspose hu.2)) (hy.outside _ hw.supp hw.even) hl hh'
    (S.stage h K b (insert t A)) (S.stage_positive h K b _) ha hb

end Staggered.Schedule

end PerturbedThermalTriviality
