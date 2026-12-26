-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_ModeTrace

/-!
# Compressing the physical modes against a purified core

Test the core marginal on products of the two subalgebras. This
identifies the Gram matrix on the subspace occupied by the pure
core resource. No inverse of the marginal is used.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace ModeLift

variable {Λ B D : Finset Site} {k a : ℕ} (hB : B ⊆ Λ) (hD : D ⊆ Λ)
  (hd : Disjoint B D) (ht : B ∪ D = Λ)

lemma site_dual (X : ClOp B k) (Y : ClOp Λ k) :
    (embedFerm hB X * Y).trace = (X * fermPartialTrace hB Y).trace := by
  simpa only [embedFerm_conjTranspose_ba,Matrix.conjTranspose_conjTranspose] using
    TileKraus.trace_dual hB Xᴴ Y

noncomputable def marginal : ClOp Λ k →ₗ[ℂ] ClOp B k where
  toFun := fermPartialTrace hB
  map_add' X Y := trace_ext fun A => by
    rw [Matrix.mul_add,Matrix.trace_add,← site_dual,← site_dual,← site_dual,
      Matrix.mul_add,Matrix.trace_add]
  map_smul' c X := trace_ext fun A => by
    rw [RingHom.id_apply,Matrix.mul_smul,Matrix.trace_smul,← site_dual,← site_dual,
      Matrix.mul_smul,Matrix.trace_smul]

include hd ht in
lemma marginal_pair (A : ClOp B k) (G : ClOp D k) :
    marginal hB (embedFerm hB A * embedFerm hD G) = G.trace • A := by
  apply trace_ext
  intro X
  change (X * fermPartialTrace hB _).trace = _
  rw [← site_dual,← Matrix.mul_assoc,← embedFerm_mul,trace_blocks hB hD hd ht,
    Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,mul_comm]

lemma rank_one_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℂ}
    (hq : IsDensityMat Q) (hp : Q*Q = Q) (A : Matrix ι ι ℂ) :
    Q * A * Q = (A*Q).trace • Q := by
  obtain ⟨u,_,rfl⟩ := exists_unitVec_ketBra_of_rank1 hq.1.isHermitian hp hq.2
  ext i j
  simp only [ketBra,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.trace,
    Matrix.diag_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

variable {ω : ClOp D k} {Q : ClOp D (k+a)} {c : ℂ}
  (hw : IsParityEven ω) (hq : IsDensityMat Q) (he : IsParityEven Q)
  (hp : Q * Q = Q) (hω : ω = c • fermPartialTraceAnc (k₀ := k) Q)

include hd ht hw hq he hp hω in
lemma compress_pair (A : ClOp B k) (G : ClOp D k) :
    let X := embedFerm hB A * embedFerm hD G
    c • (embedFerm hD Q * lift a X * embedFerm hD Q) =
      lift a (embedFerm hB (marginal hB (embedFerm hD ω * X))) * embedFerm hD Q := by
  intro X
  have he' := BlockColumns.even_commutes hB hd.symm (embedFerm_isFermSupportedOn hD Q)
    (embedFerm_isParityEven hD he) (lift a A)
  have hw' := BlockColumns.even_commutes hB hd.symm (embedFerm_isFermSupportedOn hD ω)
    (embedFerm_isParityEven hD hw) A
  have hc : (ω * G).trace = c * (lift a G * Q).trace := by
    rw [Matrix.trace_mul_comm,hω,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,dual]
  unfold X
  rw [← Matrix.mul_assoc (embedFerm hD ω),hw',Matrix.mul_assoc (embedFerm hB A) (embedFerm hD ω),
    ← embedFerm_mul hD,marginal_pair hB hD hd ht,hc,embedFerm_smul,map_smul,lift_embed,
    lift_mul,lift_embed,lift_embed,← Matrix.mul_assoc (embedFerm hD Q),he']
  simp only [Matrix.mul_assoc]
  rw [← embedFerm_mul hD,← embedFerm_mul hD,← Matrix.mul_assoc Q,
    rank_one_sandwich hq hp,embedFerm_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]

include hd ht hw hq he hp hω in
theorem compression (X : ClOp Λ k) :
    c • (embedFerm hD Q * lift a X * embedFerm hD Q) =
      lift a (embedFerm hB (fermPartialTrace hB (embedFerm hD ω * X))) * embedFerm hD Q := by
  change _ = lift a (embedFerm hB (marginal hB (embedFerm hD ω * X))) * embedFerm hD Q
  rw [clOp_monomial_expansion X]
  simp only [map_smul,map_sum,embedFerm_smul,embedFerm_sum,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro I _
  obtain ⟨A,G,heq⟩ := split_word hB hD ht (majoranaOrderedList I)
  change majoranaMonomial I = _ at heq
  rw [heq,smul_comm c,smul_comm c,compress_pair hB hD hd ht hw hq he hp hω]

end ModeLift

end PerturbedThermalTriviality
