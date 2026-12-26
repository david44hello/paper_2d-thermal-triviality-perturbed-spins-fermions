-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_GridInstruments

/-!
# From retained local realizations to the thermal reduction

The contact input is used on the precise core left by the interior
cut, with the inverse temperature absorbed in the terms. All trials
are constructed before asking for a realization of a surviving leaf.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered.Schedule

open TileGeometry

variable {L H n w m k : ℕ} {J J₀ β ℓ c q ε : ℝ} {P : Scale}
  (S : Schedule P J ℓ L H n w m) (b : Large P H ℓ)

lemma contact_error (hl : 32 ≤ ℓ) (_hc : 0 < c) (hc' : c ≤ 1) :
    c * ℓ ^ (-3:ℤ) + 6*((ℓ^4)⁻¹/4) < 1 := by
  have hp : 0 < ℓ := by linarith
  have hh : ℓ ^ (-3:ℤ) ≤ 1/32 := by
    rw [show (-3:ℤ) = -((3:ℕ):ℤ) from rfl,zpow_neg,zpow_natCast,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (hl.trans (le_self_pow₀ (by linarith : 1 ≤ ℓ) (by decide)))
  have ht := mul_le_mul hc' hh (by positivity) (by norm_num)
  linarith [(ThinScale.z_small hl).2]

theorem tested (sys : LocalEvenFermHam (openSquare L) k P.r J₀) (hb : 0 < β)
    (S : Schedule P (β*J₀) ℓ L H n w m)
    (hc : 0 < c) (hc' : c ≤ 1) (hq : 0 ≤ q)
    (hl : ℓ = Real.log (100 * ((openSquare L).card : ℝ) / ε))
    (ht : TileContactInput sys β P.a c q ε P.degree)
    (hbig : Layout.threshold P.r (mul_nonneg hb.le sys.hJ) (1/2) BallCost.start P.degree ≤ ℓ) :
    S.Tested (StripCuts.scaled sys hb) b q (c * ℓ ^ (-3:ℤ)) (2 * max q (ℓ^4)⁻¹) := by
  intro h t
  have hd : 0 < ℓ := zero_lt_one.trans_le S.scale
  refine ⟨b.lower,b.size,by have := S.band_depth b;omega,hbig,
    mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two,hq,by positivity,
    contact_error b.lower hc hc',?_⟩
  erw [(S.layout h t b).scaled_gram (S.corner h t) sys (S.tile_sub h t) hb]
  exact S.tile_test h t b hl ht

end Staggered.Schedule

open Staggered in
/-- Remaining geometric and physical realization of a retained branch.
The input here concerns only positive terminal outcomes surviving the
cluster cutoff. All interior cuts and instruments have been applied. -/
def LeafConstruction : Prop :=
  ∃ cMax : ℝ, 0 < cMax ∧
    ∀ (P : Scale) (k : ℕ) (J c q : ℝ), 1 ≤ k → 0 ≤ J → 0 < c → c ≤ cMax → 0 ≤ q →
    ∃ (e : ℕ) (C ℓ₀ : ℝ), 0 < C ∧
      ∀ (L : ℕ) (ε : ℝ) (K : LocalEvenFermHam (openSquare L) k P.r J),
        0 < L → 0 < ε → ε < 1/2 →
        let ℓ := Real.log (100 * ((openSquare L).card : ℝ) / ε)
        ℓ₀ ≤ ℓ →
        ∀ {n w m : ℕ} (S : Schedule P J ℓ L ⌈ℓ ^ P.degree⌉₊ n w m)
          (b : Schedule.Large P ⌈ℓ ^ P.degree⌉₊ ℓ)
          (test : S.Tested K b q (c * ℓ ^ (-3:ℤ)) (2 * max q (ℓ^4)⁻¹)),
          S.Leaves K b test ε (C * ℓ ^ e)

open Staggered TileGeometry in
theorem interior_of_leaves (h : LeafConstruction) : InteriorConstruction := by
  obtain ⟨cMax,hm,h⟩ := h
  intro k r β J hk hb hj
  refine ⟨1,min cMax 1,1,zero_lt_one,lt_min hm zero_lt_one,zero_lt_one,?_⟩
  intro a c q _ hc hmax hq _ _ hA P
  let hJ := mul_nonneg hb.le hj
  obtain ⟨e,C,ℓ₀,hC,hres⟩ := h P k (β*J) c q hk hJ hc (le_min_iff.mp hmax).1 hq
  let u := Layout.threshold r hJ 0 P.tileCost P.degree
  let v := Layout.threshold r hJ (1/2) BallCost.start P.degree
  refine ⟨e,C,max ℓ₀ (max u v),hC,?_⟩
  intro L ε sys hL he he' ht ℓ hℓ _ n w m S b
  obtain ⟨hr,hu,hv⟩ := (show ℓ₀ ≤ ℓ ∧ u ≤ ℓ ∧ v ≤ ℓ from by
    simpa only [max_le_iff] using (le_max_right _ _).trans hℓ)
  have test := Schedule.tested b sys hb S hc (le_min_iff.mp hmax).2 hq (ε := ε) rfl ht hv
  exact S.interiors_of_end (StripCuts.scaled sys hb) b hu
    (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
    (S.end_of_leaves (StripCuts.scaled sys hb) b test (hres L ε _ hL he he' hr S b test))

end PerturbedThermalTriviality
