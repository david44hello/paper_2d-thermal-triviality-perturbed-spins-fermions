-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_ResourceHistory

/-!
# Geometric requirements for the retained resources

Only the dimensions and incidences of the partition enter the final
scale estimate. The bound on the degree is linear in the logarithmic
scale. The circuit range is polynomial in that scale.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered

open LegProduct RetainedLeaf PhysicalCuts Classical

noncomputable def degreeLimit (ℓ : ℝ) := 1000 * (⌈ℓ / Real.log 2⌉₊ + 1)

noncomputable def rangeLimit (H : ℕ) (ℓ : ℝ) := H * degreeLimit ℓ

noncomputable def coefficient : ℝ := 1 / (700 * 4000^3)

noncomputable def localError (c ℓ : ℝ) := c * ℓ ^ (-3:ℤ) + 6*((ℓ^4)⁻¹/4)

lemma degree_bound {ℓ : ℝ} (hl : 1 ≤ ℓ) : (degreeLimit ℓ : ℝ) ≤ 4000 * ℓ := by
  have h2 : 1/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hp : 0 < Real.log 2 := by linarith
  have hc := Nat.ceil_lt_add_one (div_nonneg (zero_le_one.trans hl) hp.le)
  have hd : ℓ / Real.log 2 ≤ 2 * ℓ := (div_le_iff₀ hp).mpr (by nlinarith)
  unfold degreeLimit
  push_cast
  linarith

lemma polynomial_limit (P : Scale) {J : ℝ} (hJ : 0 ≤ J) :
    NatPowerBound (fun t => outerRange P J t ⌈t^P.degree⌉₊ + rangeLimit ⌈t^P.degree⌉₊ t) := by
  have hd : NatPowerBound degreeLimit :=
    ⟨1,4000,by norm_num,fun _ ht => ⟨Nat.cast_nonneg _,by rw [pow_one];exact degree_bound ht⟩⟩
  exact (outer_bound P hJ).add ((NatPowerBound.ceil (PowerBound.scale.pow P.degree)).mul hd)

lemma local_error_bound {c ℓ : ℝ} (hl : 32 ≤ ℓ) (hc : 0 < c) (hc' : c ≤ coefficient)
    (hlarge : 700*4000^3 ≤ ℓ) :
    0 ≤ localError c ℓ ∧ localError c ℓ < 1 ∧
      (degreeLimit ℓ : ℝ)^3 * localError c ℓ ≤ 1/100 := by
  have hp : 0 < ℓ := by linarith
  have hc1 : c ≤ 1 := hc'.trans (by unfold coefficient;norm_num)
  exact ⟨by unfold localError; positivity,Schedule.contact_error hl hc hc1,
    RetainedLeaf.degree_small hp (by norm_num : (0:ℝ) < 4000) hc.le (by positivity)
      hc' hlarge (degree_bound (by linarith)) (le_refl _) (by
        have := (ThinScale.z_small hl).1
        linarith)⟩

lemma prod_get {Λ : Finset Site} {α : Type*} {k : ℕ} (f : α → ClOp Λ k) (l : List α) :
    prod (fun i => f (l.get i)) (List.finRange l.length) = prod f l := by
  have he : (List.finRange l.length).map l.get = l := by
    apply List.ext_getElem
    · simp
    intro i h h'
    simp
  unfold prod
  conv_rhs => rw [← he,List.foldr_map]

namespace Schedule

variable {L H n w m k : ℕ} {J ℓ ε q δ p : ℝ} {P : Scale} (S : Schedule P J ℓ L H n w m)
  (h : Edge n w → Fin m) (K : LocalEvenFermHam (openSquare L) k P.r J)
  (b : Large P H ℓ) (test : S.Tested K b q δ p)

def Partitioned (C U : Finset Site) (l : List (CleanTile (openSquare L) k p)) :=
  ∃ (m' : ℕ) (R : Regions (openSquare L) m' l.length (degreeLimit ℓ) (rangeLimit H ℓ))
    (A : Allocation R l.get), S.Contains h K b C U (BlockProduct.fits R.res (freeIndex A.index))

lemma instrument_close {C : Finset Site} {T : ContactTile (openSquare L) k p}
    (ht : T ∈ S.instruments h K b test C) :
    T.δ + 6*opNorm T.Z ≤ δ + 6*((ℓ^4)⁻¹/4) := by
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
  have he := (S.layout h t b).err (S.corner h t) K (S.tile_sub h t) (test h t)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 6))

theorem from_partition {C U : Finset Site} {X Y : ClOp (openSquare L) k} {B : ℝ}
    (s f : Finset (Label n w m)) (hs : Disjoint s f) (hh : Paired s h)
    (hx : S.Supplied h K s f b C X) (A : Finset (Cell n w))
    {l : List (CleanTile (openSquare L) k p)} {bad}
    (hsel : Selected (S.instruments h K b test C) U l bad)
    (hy : Y = cleanRun l (failedRun bad (S.beforeTest h K b A C X)))
    (hr : S.Partitioned h K b C U l)
    (he : 0 < ε) (he' : ε < 1/2)
    (hl : ℓ = Real.log (100*((openSquare L).card:ℝ)/ε))
    (hB : ((outerRange P J ℓ H + rangeLimit H ℓ:ℕ):ℝ) ≤ B)
    (hη : let η := δ + 6*((ℓ^4)⁻¹/4)
          0 ≤ η ∧ η < 1 ∧ (degreeLimit ℓ:ℝ)^3*η ≤ 1/100) :
    let V := S.rotation h K (windows n w)
    LocalLeaf B (V * Y * Vᴴ) := by
  obtain ⟨m',R,Z,hz⟩ := hr
  obtain ⟨D,hd⟩ := S.history h K s f b test hs hh hz hx A hsel
  obtain ⟨u,hu,hu'⟩ := S.outer_circuit h K he he' hl (windows n w)
  have hc (i : Fin l.length) := S.instrument_close h K b test (hsel.good _ (List.get_mem l i))
  have ht := Z.assemble hη.1 hη.2.1 hη.2.2 hc u (B := B) (by rw [hu];exact hB) hd
  dsimp only at ht
  rw [hu',prod_get CleanTile.target l,prod_get CleanTile.core l] at ht
  intro V
  rw [hy,clean_product _ hsel.disj]
  exact ht

end Schedule
/-- Remaining input about finite subsets of the square. The data on the
regions are specified in terms of membership, separation, cardinality
and diameter. No circuit or state preparation is requested here. -/
def GridAllocation : Prop :=
  ∀ {L H n w m k : ℕ} {J ℓ ε q δ p : ℝ} {P : Scale}
    (S : Schedule P J ℓ L H n w m) (h : Edge n w → Fin m)
    (K : LocalEvenFermHam (openSquare L) k P.r J)
    (b : Schedule.Large P H ℓ) (test : S.Tested K b q δ p)
    (C U : Finset Site) (l : List (CleanTile (openSquare L) k p)) (bad),
    ℓ = Real.log (100*((openSquare L).card:ℝ)/ε) →
    C ⊆ sites n w → survives L n w ε C U →
    Selected (S.instruments h K b test C) U l bad → S.Partitioned h K b C U l

theorem leaves_of_allocation (hg : GridAllocation) : LeafConstruction := by
  refine ⟨coefficient,by unfold coefficient;positivity,?_⟩
  intro P k J c q _ hj hc hc' _
  obtain ⟨e,C,hC,hpow⟩ := polynomial_limit P hj
  refine ⟨e,C,700*4000^3,hC,?_⟩
  intro L ε K _ he he' ℓ hℓ n w m S b test s f hs h hh C' A X hsub _ hx U Y ho hsel _
  obtain ⟨l,bad,hc'',hy⟩ := RetainedLeaf.select ho
    (S.distinct h K b test (Finset.nodup_toList _))
  have hr := hg S h K b test C' U l bad (ε := ε) rfl hsub hsel hc''
  exact S.from_partition h K b test s f hs hh hx A hc'' hy hr he he' rfl (hpow _ S.scale).2
    (local_error_bound b.lower hc hc' hℓ)

end Staggered

end PerturbedThermalTriviality
