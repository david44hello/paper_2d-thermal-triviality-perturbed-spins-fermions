-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_NotchTransfer

/-!
# The contact instrument supplied by the actual interior cut

The truncated arm flows act on the whole collars, including spectators.
The exact correction remains in the transfer. On inputs supported away
from the core, the unsplit action is the full transfer congruence.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace TileGeometry.Layout

open LegProduct StripCuts LocalEvenFermHam

variable {Λ : Finset Site} {Lx Ly t g p k r H d : ℕ} {J ℓ q δ a : ℝ}
  (P : Layout Lx Ly t g p H) (u : Site) (K : LocalEvenFermHam Λ k r J)
  (ht : shiftedRect u Lx Ly ⊆ Λ)

noncomputable def coreGram :=
  let Y := thermal (K.HCore ((P.core_sub u).trans ht))
  Y * Yᴴ

lemma scaled_gram {β : ℝ} (hβ : 0 < β) :
    P.coreGram u (scaled K hβ) ht = gibbsUnnorm β (K.HCore ((P.core_sub u).trans ht)) := by
  let hD := (P.core_sub u).trans ht
  have h := (initial (K.restrictTo hD) hβ).1
  rw [scaled_H,K.restrict_H] at h
  unfold coreGram
  rw [K.scaled_core]
  exact h

structure Eligible (ℓ : ℝ) (d : ℕ) (q δ a : ℝ) : Prop where
  lower : 32 ≤ ℓ
  size : H = ⌈ℓ^d⌉₊
  fits : r + VerticalSeam.radius r (ThinScale.shells ℓ) ≤ t
  large : threshold r K.hJ (1/2) BallCost.start d ≤ ℓ
  rate : 2*q ≤ a
  good : 0 ≤ q
  nonneg : 0 ≤ δ
  small : δ + 6*((ℓ^4)⁻¹/4) < 1
  contact : SatisfiesFermContactLoewner (P.strips_sub u) q δ (P.coreGram u K ht)

variable (h : P.Eligible u K ht ℓ d q δ a)

include h in
lemma err :
    opNorm (P.correction u (K.withinTile (shiftedRect u Lx Ly)) ht (ThinScale.shells ℓ)) ≤
      (ℓ^4)⁻¹/4 :=
  P.correction_bound u _ (K.within_isolated _) ht h.lower h.size h.fits h.large

noncomputable def device (h : P.Eligible u K ht ℓ d q δ a) (x : Site) :
    ContactTile Λ k a where
  x := x
  T := shiftedRect u Lx Ly
  B := P.collar u
  D := shiftedSites u P.core
  hT := ht
  hB := P.collar_sub u
  hD := P.core_sub u
  bd := Finset.sdiff_disjoint
  cover := P.partition u
  j := p
  hj := P.hp
  K := fun i => shiftedSites u (P.strip i)
  arm := P.arm u
  disj := P.arm_disjoint u
  sub := fun _ => TileShift.subset u Finset.subset_union_right
  upper := P.arm_sub u
  core := P.strips_sub u
  W := P.coreGram u K ht
  q := q
  δ := δ
  hq := h.good
  hd := h.nonneg
  hp := h.rate
  contact := h.contact
  F := P.armOp u (K.withinTile _) ht (ThinScale.shells ℓ)
  hf := P.armOp_local u _ (K.within_isolated _) ht h.fits
  Z := P.correction u (K.withinTile _) ht (ThinScale.shells ℓ)
  hz := P.correction_even u _ (K.within_isolated _) ht h.fits
  herr := (P.err u K ht h).trans (by linarith [(ThinScale.z_small h.lower).2])
  small := (add_le_add le_rfl (mul_le_mul_of_nonneg_left (P.err u K ht h) (by norm_num :
    (0:ℝ) ≤ 6))).trans_lt h.small

noncomputable def leftOp :=
  let A := K.withinTile (shiftedRect u Lx Ly)
  P.transfer u A * thermal (P.innerHam u A)

noncomputable def inputU := P.exactFlow u (K.withinTile (shiftedRect u Lx Ly)) 0

lemma input_local :
    IsFermSupportedOn (shiftedRect u Lx Ly) (P.inputU u K) ∧ IsParityEven (P.inputU u K) :=
  P.exact_inside u _ (K.within_isolated _) 0

lemma inputs_split (ht : shiftedRect u Lx Ly ⊆ Λ) :
    IsUnitaryMat (P.inputU u K) ∧
      thermal (∑ X ∈ (shiftedRect u Lx Ly).powerset, K.h X) = P.leftOp u K * (P.inputU u K)ᴴ := by
  rw [← K.within_sum _ ht]
  exact P.root_split u _ (K.within_active _)

lemma left_local :
    IsFermSupportedOn (shiftedRect u Lx Ly) (P.leftOp u K) ∧ IsParityEven (P.leftOp u K) := by
  let A := K.withinTile (shiftedRect u Lx Ly)
  have he := P.exact_inside u A (K.within_isolated _) (1/2)
  have hp := prod_local _ (P.patch_root_local u A) (List.finRange p)
  have hs := isFermSupportedOn_mono (Finset.biUnion_subset.mpr (fun i _ => P.arm_in u i)) hp.1
  have hd := P.inner_local u A
  have hb := isFermSupportedOn_mono (P.core_sub u) hd.1
  refine ⟨isFermSupportedOn_mul_cg (isFermSupportedOn_mul_cg he.1 hs) ?_,
    isParityEven_mul (isParityEven_mul he.2 hp.2) ?_⟩
  · exact ActiveRegion.exp_support (isFermSupportedOn_smul _ hb) (isParityEven_smul _ hd.2)
  · exact commute_matExp_of_commute (isParityEven_smul _ hd.2)

lemma device_left (x : Site) :
    (P.device u K ht h x).left = P.transfer u (K.withinTile (shiftedRect u Lx Ly)) :=
  P.transfer_eq u _ (K.within_isolated _) ht h.fits

theorem device_action (x : Site) {R : ClOp Λ k} (hr : (P.device u K ht h x).Ready R)
    (he : IsParityEven R) :
    let A := P.device u K ht h x
    A.act A.W R = P.leftOp u K * R * (P.leftOp u K)ᴴ := by
  let A := P.device u K ht h x
  let hD := (P.core_sub u).trans ht
  let G := thermal (K.HCore hD)
  let Y := embedFerm hD G
  have hc : R * Y = Y * R := BlockColumns.even_commutes hD Finset.sdiff_disjoint hr he G
  have hW : A.right A.W = Y * Yᴴ * A.leftᴴ := by
    change embedFerm hD (G * Gᴴ) * A.leftᴴ = _
    rw [embedFerm_mul,embedFerm_conjTranspose_ba]
  have hL : P.leftOp u K = A.left * Y := by
    unfold leftOp
    dsimp only
    rw [P.inner_embed u K ht,thermal,← embedFerm_smul,← embedFerm_matExp]
    exact congrArg (fun U => U * Y) (P.device_left u K ht h x).symm
  change A.act A.W R = _
  rw [A.action,hW,hL,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R Y,hc,Matrix.mul_assoc]

end TileGeometry.Layout

end PerturbedThermalTriviality
