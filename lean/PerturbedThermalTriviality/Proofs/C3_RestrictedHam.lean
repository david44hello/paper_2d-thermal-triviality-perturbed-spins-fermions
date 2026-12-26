-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_TileRoots

/-!
# Whole-term restriction to a subsystem

Restriction keeps the original local strength and range. Nested
restrictions agree, so the Hamiltonian on an interior core is the
one in the contact test of the original square.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace LocalEvenFermHam

open LegProduct TileKraus Classical

variable {Λ T D : Finset Site} {k r : ℕ} {J : ℝ}

lemma reflect_pos (hT : T ⊆ Λ) {A : ClOp T k} (hp : (embedFerm hT A).PosSemidef) :
    A.PosSemidef := by
  have he : (extendMarginal hT A).PosSemidef :=
    hp.smul (complex_ofReal_nonneg_b1 (by positivity))
  simpa only [marginal_extend] using (fermPartialTrace_posSemidef_and_even hT _).1 he

lemma reflect_even (hT : T ⊆ Λ) {A : ClOp T k} (he : IsParityEven (embedFerm hT A)) :
    IsParityEven A := by
  have he' : IsParityEven (extendMarginal hT A) := isParityEven_smul _ he
  simpa only [marginal_extend] using (fermPartialTrace_posSemidef_and_even hT _).2.2 he'

lemma reflect_order (hT : T ⊆ Λ) {A B : ClOp T k}
    (h : loewnerLe (embedFerm hT A) (embedFerm hT B)) : loewnerLe A B := by
  apply reflect_pos hT
  rw [RetainedLeaf.embed_sub]; exact h

lemma reflect_herm (hT : T ⊆ Λ) {A : ClOp T k}
    (hh : (embedFerm hT A).IsHermitian) : A.IsHermitian := by
  apply embed_inj hT
  exact (embedFerm_conjTranspose_ba hT A).trans hh.eq

lemma norm_restrict (hT : T ⊆ Λ) {A : ClOp T k} (hh : (embedFerm hT A).IsHermitian) :
    opNorm A ≤ opNorm (embedFerm hT A) := by
  refine opNorm_le_of_hermitian_loewner (reflect_herm hT hh) (opNorm_nonneg _) ?_ ?_
  · apply reflect_order hT
    rw [embedFerm_smul,embedFerm_one]
    exact (hermitian_loewner_bounds hh).1
  · apply reflect_order hT
    rw [embedFerm_smul,embedFerm_one]
    exact (hermitian_loewner_bounds hh).2

variable (K : LocalEvenFermHam Λ k r J) (hT : T ⊆ Λ)

noncomputable def localTerm (X : Finset Site) :=
  if X ⊆ T then restrictFermOp hT (K.h X) else 0

lemma embed_term {X : Finset Site} (hx : X ⊆ T) :
    embedFerm hT (K.localTerm hT X) = K.h X := by
  rw [localTerm,ite_eq_left hx]
  exact embedFerm_restrictFermOp_ba _ (isFermSupportedOn_mono hx (K.h_supp X))

lemma local_inside {X : Finset Site} (hx : K.localTerm hT X ≠ 0) : X ⊆ T := by
  by_contra h
  exact hx (by rw [localTerm,ite_eq_right h])

lemma local_nonzero {X : Finset Site} (hx : K.localTerm hT X ≠ 0) : K.h X ≠ 0 := by
  intro hz
  apply hx
  apply embed_inj hT
  rw [K.embed_term hT (K.local_inside hT hx),hz]
  simp [embedFerm]

noncomputable def restrictTo : LocalEvenFermHam T k r J where
  hk₀ := K.hk₀
  hJ := K.hJ
  h := K.localTerm hT
  h_supp := fun X => by
    by_cases hx : X ⊆ T
    · refine support_in hT hx ?_
      rw [K.embed_term hT hx]; exact K.h_supp X
    · rw [localTerm,ite_eq_right hx]; exact Submodule.zero_mem _
  h_sub := fun _ h => K.local_inside hT h
  h_diam := fun X hx => K.h_diam X (K.local_nonzero hT hx)
  h_herm := fun X => by
    by_cases hx : X ⊆ T
    · apply reflect_herm hT
      rw [K.embed_term hT hx]; exact K.h_herm X
    · rw [localTerm,ite_eq_right hx]; exact Matrix.isHermitian_zero
  h_even := fun X => by
    by_cases hx : X ⊆ T
    · apply reflect_even hT
      rw [K.embed_term hT hx]; exact K.h_even X
    · rw [localTerm,ite_eq_right hx]; simp [IsParityEven]
  h_bound := fun x hx => by
    have hle : T.powerset ⊆ Λ.powerset :=
      fun _ h => Finset.mem_powerset.mpr ((Finset.mem_powerset.mp h).trans hT)
    refine le_trans (Finset.sum_le_sum (g := fun X => opNorm (K.h X)) ?_) (le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hle)
        (fun _ _ _ => opNorm_nonneg _)) (K.h_bound x (hT hx)))
    intro X hX
    have he := K.embed_term hT (Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1)
    rw [← he]
    exact norm_restrict hT (by rw [he]; exact K.h_herm X)

lemma restrict_H : (K.restrictTo hT).H = K.HCore hT := by
  refine Finset.sum_congr rfl fun X hx => ?_
  change K.localTerm hT X = _
  rw [localTerm,ite_eq_left (Finset.mem_powerset.mp hx)]

lemma nested (hD : D ⊆ T) : (K.restrictTo hT).HCore hD = K.HCore (hD.trans hT) := by
  refine Finset.sum_congr rfl fun X hx => ?_
  have h := Finset.mem_powerset.mp hx
  apply embed_inj (hD.trans hT)
  rw [← embed_comp hD hT,embedFerm_restrictFermOp_ba hD
    (isFermSupportedOn_mono h ((K.restrictTo hT).h_supp X)),
    embedFerm_restrictFermOp_ba (hD.trans hT) (isFermSupportedOn_mono h (K.h_supp X))]
  exact K.embed_term hT (h.trans hD)

lemma scaled_core {β : ℝ} (hb : 0 < β) :
    (StripCuts.scaled K hb).HCore hT = (β:ℂ) • K.HCore hT := by
  apply embed_inj hT
  rw [embedFerm_smul,HCore,HCore,embedFerm_sum,embedFerm_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun X hx => ?_
  have h := Finset.mem_powerset.mp hx
  rw [embedFerm_restrictFermOp_ba hT (isFermSupportedOn_mono h ((StripCuts.scaled K hb).h_supp X)),
    embedFerm_restrictFermOp_ba hT (isFermSupportedOn_mono h (K.h_supp X))]
  rfl

end LocalEvenFermHam

end PerturbedThermalTriviality
