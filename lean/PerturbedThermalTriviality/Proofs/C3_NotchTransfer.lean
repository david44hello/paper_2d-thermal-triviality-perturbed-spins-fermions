-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_NotchRoots

/-!
# The transfer on a single tile

Absorb each notch root into its own arm. After restriction back to the
tile, the transfer is a product of disjoint arms multiplied on the left
by a uniformly small even correction.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace LocalEvenFermHam

lemma reflect_norm {Λ T : Finset Site} {k : ℕ} (hT : T ⊆ Λ) (X : ClOp T k) :
    opNorm X ≤ opNorm (embedFerm hT X) := by
  have hh : (embedFerm hT (Xᴴ * X)).IsHermitian := by
    rw [embedFerm_mul,embedFerm_conjTranspose_ba]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian
  have h := norm_restrict hT hh
  rw [embedFerm_mul,embedFerm_conjTranspose_ba] at h
  have he {S : Finset Site} (Y : ClOp S k) : opNorm (Yᴴ * Y) = opNorm Y ^ 2 :=
    CStarRing.norm_sq.symm
  rw [he,he] at h
  nlinarith [opNorm_nonneg (embedFerm hT X)]

lemma within_active {Λ : Finset Site} {k r : ℕ} {J : ℝ} (K : LocalEvenFermHam Λ k r J)
    (T : Finset Site) (X : Finset Site) (hx : (K.withinTile T).h X ≠ 0) : X ⊆ T := by
  by_contra hn
  exact hx (by rw [within_term,ite_eq_right hn])

end LocalEvenFermHam

namespace TileGeometry.Layout

open LegProduct StripCuts ActiveRegion LocalEvenFermHam

variable {Λ : Finset Site} {Lx Ly t g p k r N d H : ℕ} {J ℓ : ℝ}
  (P : Layout Lx Ly t g p H) (u : Site) (K : LocalEvenFermHam Λ k r J)
  (hi : Isolated K (shiftedRect u Lx Ly)) (ht : shiftedRect u Lx Ly ⊆ Λ)

lemma arm_in (i : Fin p) : P.arm u i ⊆ shiftedRect u Lx Ly := by
  refine (P.arm_sub u i).trans (Finset.union_subset (P.collar_sub u) ?_)
  exact (P.strips_sub u i).trans (P.core_sub u)

noncomputable def component (N : ℕ) (i : Fin p) :=
  P.armFlow u K (1/2) N i * P.patchRoot u K i

include hi in
lemma component_local (hf : r + VerticalSeam.radius r N ≤ t) :
    Local (P.arm u) (P.component u K N) := by
  intro i
  obtain ⟨ha,ea⟩ := P.arm_flow_local u K hi hf (1/2) i
  obtain ⟨hb,eb⟩ := P.patch_root_local u K i
  exact ⟨isFermSupportedOn_mul_cg ha hb,isParityEven_mul ea eb⟩

noncomputable def armOp (ht : shiftedRect u Lx Ly ⊆ Λ) (N : ℕ) (i : Fin p) :=
  restrictFermOp ht (P.component u K N i)

include hi in
lemma arm_embed (hf : r + VerticalSeam.radius r N ≤ t) (i : Fin p) :
    embedFerm ht (P.armOp u K ht N i) = P.component u K N i :=
  embedFerm_restrictFermOp_ba ht (isFermSupportedOn_mono (P.arm_in u i)
    (P.component_local u K hi hf i).1)

include hi in
lemma armOp_local (hf : r + VerticalSeam.radius r N ≤ t) :
    Local (P.arm u) (P.armOp u K ht N) := by
  intro i
  have h := P.component_local u K hi hf i
  rw [← P.arm_embed u K hi ht hf i] at h
  exact ⟨support_in ht (P.arm_in u i) h.1,reflect_even ht h.2⟩

noncomputable def ratioError (N : ℕ) :=
  P.exactFlow u K (1/2) * (P.shortFlow u K (1/2) N)⁻¹ - 1

lemma short_det (N : ℕ) (z : ℝ) : IsUnit (P.shortFlow u K z N).det :=
  timeOrderedExp_isUnit_det ((P.path u K).continuous_truncated z N) 0 1

include hi in
lemma error_local (hf : r + VerticalSeam.radius r N ≤ t) :
    IsFermSupportedOn (shiftedRect u Lx Ly) (P.ratioError u K N) ∧
      IsParityEven (P.ratioError u K N) := by
  obtain ⟨hs,he⟩ := P.exact_inside u K hi (1/2)
  have hf' := isFermSupportedOn_mono Finset.sdiff_subset (P.short_free u K hi hf (1/2))
  have ee : IsParityEven (P.shortFlow u K (1/2) N) :=
    (P.path u K).truncated_evolution_even _ _ _ _
  have hu := P.short_det u K N (1/2)
  exact ⟨isFermSupportedOn_sub (isFermSupportedOn_mul_cg hs (BallCost.inverse_local hu hf' ee))
    (isFermSupportedOn_one _),isParityEven_sub (isParityEven_mul he
      (isParityEven_inv ee hu)) isParityEven_one⟩

noncomputable def correction (ht : shiftedRect u Lx Ly ⊆ Λ) (N : ℕ) :=
  restrictFermOp ht (P.ratioError u K N)

include hi in
lemma correction_embed (hf : r + VerticalSeam.radius r N ≤ t) :
    embedFerm ht (P.correction u K ht N) = P.ratioError u K N :=
  embedFerm_restrictFermOp_ba ht (P.error_local u K hi hf).1

include hi in
lemma correction_even (hf : r + VerticalSeam.radius r N ≤ t) :
    IsParityEven (P.correction u K ht N) := by
  apply reflect_even ht
  rw [P.correction_embed u K hi ht hf]
  exact (P.error_local u K hi hf).2

include hi in
theorem transfer_eq (hf : r + VerticalSeam.radius r N ≤ t) :
    embedFerm ht ((1 + P.correction u K ht N) * prod (P.armOp u K ht N) (List.finRange p)) =
      P.transfer u K := by
  rw [embedFerm_mul,embedFerm_add,embedFerm_one,P.correction_embed u K hi ht hf,embed_prod]
  simp_rw [P.arm_embed u K hi ht hf]
  unfold component
  rw [← prod_mul _ (P.arm_disjoint u) (P.arm_flow_local u K hi hf (1/2))
    (P.patch_root_local u K) _ (List.nodup_finRange _),← P.by_arm u K hi hf,ratioError,
    add_sub_cancel,← Matrix.mul_assoc,Matrix.mul_assoc _ (P.shortFlow u K (1/2) N)⁻¹,
    Matrix.nonsing_inv_mul _ (P.short_det u K N (1/2)),Matrix.mul_one]
  rfl

noncomputable def threshold (r : ℕ) {J : ℝ} (hj : 0 ≤ J) (z : ℝ) (b : BallCost) (d : ℕ) :=
  ThinScale.start (moments r J z) (moments_nonneg r hj z) b d

theorem compare_flow (hl : 32 ≤ ℓ) (hh : H = ⌈ℓ^d⌉₊) (z : ℝ)
    (b : BallCost) {B : ClOp Λ k} (hb : b.Controls B) (hbi : IsUnit B.det)
    (hbig : threshold r K.hJ z b d ≤ ℓ) :
    ‖B * (P.exactFlow u K z * (P.shortFlow u K z (ThinScale.shells ℓ))⁻¹) * B⁻¹ - 1‖ ≤
      (ℓ^4)⁻¹/4 := by
  have h := (P.path u K).compare_exact z (moments_nonneg r K.hJ z) (P.path_cost u K z)
    b hb hbi u (ThinScale.decay_nonneg d) (ThinScale.shells ℓ) (6*H)
    (P.seed_dist u K rfl)
  exact h.2.trans (ThinScale.compare _ (moments_nonneg r K.hJ z) b hl hh (by omega) hbig)

include hi in
theorem correction_bound (hl : 32 ≤ ℓ) (hh : H = ⌈ℓ^d⌉₊)
    (hf : r + VerticalSeam.radius r (ThinScale.shells ℓ) ≤ t)
    (hbig : threshold r K.hJ (1/2) BallCost.start d ≤ ℓ) :
    opNorm (P.correction u K ht (ThinScale.shells ℓ)) ≤ (ℓ^4)⁻¹/4 := by
  refine (reflect_norm ht _).trans ?_
  rw [P.correction_embed u K hi ht hf]
  have h := P.compare_flow u K hl hh (1/2) BallCost.start BallCost.identity (by simp) hbig
  rw [Matrix.one_mul,inv_one,Matrix.mul_one] at h
  exact h

include hi in
theorem interior_order (hl : 32 ≤ ℓ) (hh : H = ⌈ℓ^d⌉₊)
    (hf : r + VerticalSeam.radius r (ThinScale.shells ℓ) ≤ t)
    (b : BallCost) {T B : ClOp Λ k} (ha : Agrees (shiftedRect u Lx Ly) T B)
    (hb : b.Controls B) (hbig : threshold r K.hJ 0 b d ≤ ℓ)
    (hc : P.shortFlow u K 0 (ThinScale.shells ℓ) * (Tᴴ * T) =
      (Tᴴ * T) * P.shortFlow u K 0 (ThinScale.shells ℓ)) :
    let M := (P.exactFlow u K 0)ᴴ * (Tᴴ*T) * P.exactFlow u K 0
    let z := (ℓ^4)⁻¹
    loewnerLe (((1-z:ℝ):ℂ) • M) (Tᴴ*T) ∧ loewnerLe (Tᴴ*T) (((1+z:ℝ):ℂ) • M) := by
  let Q := P.shortFlow u K 0 (ThinScale.shells ℓ)
  let U := P.exactFlow u K 0
  have hu := P.exact_inside u K hi 0
  have hq : IsFermSupportedOn (shiftedRect u Lx Ly) Q :=
    isFermSupportedOn_mono Finset.sdiff_subset (P.short_free u K hi hf 0)
  have he : IsParityEven Q := (P.path u K).truncated_evolution_even _ _ _ _
  have hunit : IsUnitaryMat Q :=
    (P.path u K).truncated_unitary (fun X _ => K.h_herm X) _ _ _
  have hdet : IsUnit Q.det := P.short_det u K _ 0
  have hX : IsFermSupportedOn (shiftedRect u Lx Ly) (U * Q⁻¹) :=
    isFermSupportedOn_mul_cg hu.1 (BallCost.inverse_local hdet hq he)
  have hE : IsParityEven (U * Q⁻¹) := isParityEven_mul hu.2 (isParityEven_inv he hdet)
  have hratio : ‖T * (U * Q⁻¹) * T⁻¹ - 1‖ ≤ (ℓ^4)⁻¹/4 := by
    rw [ha.on_region _ hX hE]
    exact P.compare_flow u K hl hh 0 b hb ha.localUnit hbig
  have hz := ThinScale.z_small hl
  have ho := PhysicalCuts.old_to_new ha.entire hdet hz.1.le hz.2 hratio
  have hfix : Qᴴ * (Tᴴ*T) * Q = Tᴴ*T := by
    change Q * _ = _ * Q at hc
    rw [Matrix.mul_assoc,← hc,← Matrix.mul_assoc,hunit,Matrix.one_mul]
  rw [hfix] at ho
  exact ho

end TileGeometry.Layout

end PerturbedThermalTriviality
