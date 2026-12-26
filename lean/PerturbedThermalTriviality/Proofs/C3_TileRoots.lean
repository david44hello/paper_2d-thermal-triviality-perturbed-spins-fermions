-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_TileHamiltonian

/-!
# Product of the physical tile roots

A scalar interaction labelled by the empty set would be included in
every tile. Isolate the scalar difference before exponentiating. The
resulting scalar factor is retained explicitly.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

open Classical

lemma empty_support_scalar {Λ : Finset Site} {k : ℕ} {X : ClOp Λ k}
    (hs : IsFermSupportedOn ∅ X) : ∃ c : ℂ, X = c • (1 : ClOp Λ k) := by
  have he : modesOf Λ k ∅ = ∅ := by simp [modesOf]
  have hh : majoranaMonomial (∅ : Finset (MajoranaIdx Λ k)) = 1 := by
    simp [majoranaMonomial,majoranaOrderedList]
  simp only [IsFermSupportedOn,he,Finset.powerset_empty,Finset.image_singleton,hh,
    Finset.coe_singleton,Submodule.mem_span_singleton] at hs
  obtain ⟨c,hc⟩ := hs
  exact ⟨c,hc.symm⟩

lemma exp_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ℂ) :
    matExp (z • (1 : Matrix ι ι ℂ)) = Complex.exp z • (1 : Matrix ι ι ℂ) := by
  have hd : z • (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ => z) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hd,matExp_diagonal_b1]
  ext i j; by_cases h : i = j <;> simp [h]

namespace Staggered.Schedule

open StripCuts LegProduct

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale}
  (S : Schedule P J ℓ L H n w m) (h : Edge n w → Fin m)
  (K : LocalEvenFermHam (openSquare L) k P.r J)

noncomputable def tilePart (t : Cell n w) :=
  ∑ X ∈ (S.tile h t).powerset, K.h X

lemma tilePart_local : Local (S.tile h) (S.tilePart h K) := by
  intro t
  exact ⟨Submodule.sum_mem _ fun X hx => isFermSupportedOn_mono
    (Finset.mem_powerset.mp hx) (K.h_supp X),isParityEven_sum _ _ fun X _ => K.h_even X⟩

lemma part_sum (t : Cell n w) :
    S.tilePart h K t = ∑ X ∈ (openSquare L).powerset, if X ⊆ S.tile h t then K.h X else 0 := by
  rw [← Finset.sum_filter]
  have he : (S.tile h t).powerset =
      (openSquare L).powerset.filter fun X => X ⊆ S.tile h t := by
    ext X
    simp only [Finset.mem_filter,Finset.mem_powerset]
    exact ⟨fun ht => ⟨ht.trans (S.tile_sub h t),ht⟩,And.right⟩
  rw [tilePart,he]

lemma term_sum {X : Finset Site} (hx : X.Nonempty) :
    (S.finalHam h K).h X = ∑ t : Cell n w, if X ⊆ S.tile h t then K.h X else 0 := by
  rw [S.whole_term]
  split
  · rename_i he
    obtain ⟨t,ht⟩ := he
    rw [Finset.sum_eq_single t,ite_eq_left ht]
    · intro u _ hu
      obtain ⟨x,hx⟩ := hx
      exact ite_eq_right fun h' => Finset.disjoint_left.mp (S.tile_disjoint h u t hu) (h' hx) (ht hx)
    · simp
  · rename_i he
    exact (Finset.sum_eq_zero (fun t _ => ite_eq_right fun ht => he ⟨t,ht⟩)).symm

theorem scalar_difference :
    ∃ c : ℂ, (S.finalHam h K).H - ∑ t, S.tilePart h K t = c • (1 : ClOp (openSquare L) k) := by
  apply empty_support_scalar
  simp_rw [part_sum]
  rw [LocalEvenFermHam.H,Finset.sum_comm (s := Finset.univ),← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun X hx => ?_
  by_cases h0 : X = ∅
  · subst X
    refine isFermSupportedOn_sub ((S.finalHam h K).h_supp ∅) ?_
    refine Submodule.sum_mem _ fun _ _ => ?_
    rw [ite_eq_left (Finset.empty_subset _)]
    exact K.h_supp _
  · rw [S.term_sum h K (Finset.ne_empty_iff_nonempty.mp h0),sub_self]
    exact Submodule.zero_mem _

noncomputable def tileRoot (t : Cell n w) := thermal (S.tilePart h K t)

lemma tileRoot_local : Local (S.tile h) (S.tileRoot h K) := by
  intro t
  obtain ⟨ht,he⟩ := S.tilePart_local h K t
  exact ⟨ActiveRegion.exp_support (isFermSupportedOn_smul _ ht) (isParityEven_smul _ he),
    commute_matExp_of_commute (isParityEven_smul _ he)⟩

lemma embed_core (t : Cell n w) :
    embedFerm (S.tile_sub h t) (K.HCore (S.tile_sub h t)) = S.tilePart h K t := by
  rw [LocalEvenFermHam.HCore,embedFerm_sum]
  exact Finset.sum_congr rfl fun X hx =>
    embedFerm_restrictFermOp_ba _ (isFermSupportedOn_mono (Finset.mem_powerset.mp hx) (K.h_supp X))

lemma tileRoot_embed (t : Cell n w) :
    S.tileRoot h K t = embedFerm (S.tile_sub h t) (thermal (K.HCore (S.tile_sub h t))) := by
  rw [tileRoot,thermal,thermal,embedFerm_matExp,embedFerm_smul,S.embed_core]

lemma scalar_product {Λ : Finset Site} {α : Type} [DecidableEq α] [Fintype α]
    (A : ClOp Λ k) (B : α → ClOp Λ k) (d : ℂ)
    (hd : A - ∑ t, B t = d • (1 : ClOp Λ k))
    (hc : ∀ i j, B i * B j = B j * B i) :
    thermal A = Complex.exp ((-(1/2:ℝ) : ℂ)*d) •
      prod (fun t => thermal (B t)) Finset.univ.toList := by
  let z : ℂ := (-(1/2:ℝ) : ℂ)
  let G := fun t => z • B t
  have hG (i j) : G i * G j = G j * G i := by
    simp only [G,Matrix.smul_mul,Matrix.mul_smul,hc i j]
  have he : z • A = (z*d) • (1 : ClOp Λ k) + ∑ t, G t := by
    rw [sub_eq_iff_eq_add.mp hd,smul_add,smul_smul,Finset.smul_sum]
  have hcomm : ((z*d) • (1 : ClOp Λ k)) * (∑ t, G t) =
      (∑ t, G t) * ((z*d) • (1 : ClOp Λ k)) := by
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  change matExp (z • A) = _
  rw [he,matExp_add_comm_b1 hcomm,exp_scalar,Matrix.smul_mul,Matrix.one_mul,
    matExp_sum_comm_b1 Finset.univ G (fun i _ j _ => hG i j)]
  rfl

theorem factorization : ∃ c : ℂ, c ≠ 0 ∧ thermal (S.finalHam h K).H =
    c • prod (S.tileRoot h K) Finset.univ.toList := by
  obtain ⟨d,hd⟩ := S.scalar_difference h K
  exact ⟨_,Complex.exp_ne_zero _,scalar_product (S.finalHam h K).H (S.tilePart h K) d hd
    (LegProduct.commute (S.tilePart_local h K) (S.tile_disjoint h))⟩

end Staggered.Schedule

end PerturbedThermalTriviality
