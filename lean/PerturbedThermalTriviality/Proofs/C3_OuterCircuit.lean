-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_HorizontalCuts
public import PerturbedThermalTriviality.Proofs.C3_RotationRange

/-!
# The outer unitary on a retained branch

The entire vertical evolution has already been replaced in the
initial amplitude. Every horizontal rotation fits inside one belt
of a single column. These gates form one additional circuit layer.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace LegProduct

theorem layer {α : Type*} {Λ : Finset Site} {k D : ℕ}
    {R : α → Finset Site} {U : α → ClOp Λ k} (I : Finset α)
    (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (hs : ∀ i, R i ⊆ Λ)
    (hb : ∀ i, l1Diam (R i) ≤ D) (hl : Local R U) (hu : ∀ i, IsUnitaryMat (U i)) :
    ∃ A : FermCircuitLayer Λ k, A.diamBound = D ∧ A.unitary = prod U I.toList := by
  let A : FermCircuitLayer Λ k :=
    { diamBound := D
      gates := I.toList.map fun i => (R i,U i)
      hDisj := by
        rw [List.pairwise_map]
        exact (Finset.nodup_toList I).imp fun {i j} h => hd i j h
      hSub := by
        intro g hg
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
        exact hs i
      hDiam := by
        intro g hg
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
        exact hb i
      hSupp := by
        intro g hg
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
        exact (hl i).1
      hEven := by
        intro g hg
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
        exact (hl i).2
      hUnit := by
        intro g hg
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
        exact hu i }
  exact ⟨A,rfl,by simp only [A,FermCircuitLayer.unitary,prod,List.foldr_map]⟩

end LegProduct

namespace Staggered

noncomputable def outerRange (P : Scale) (J t : ℝ) (H : ℕ) :=
  StripCuts.rotationRange P.r ⌈P.cutoff*t⌉₊ t J + 3*H

lemma outer_bound (P : Scale) {J : ℝ} (hJ : 0 ≤ J) :
    NatPowerBound (fun t => outerRange P J t ⌈t^P.degree⌉₊) :=
  (NatPowerBound.rotation_bound P hJ).add ((NatPowerBound.const 3).mul
    (NatPowerBound.ceil (PowerBound.scale.pow P.degree)))

namespace Schedule

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale} (S : Schedule P J ℓ L H n w m)
  (h : Edge n w → Fin m) (K : LocalEvenFermHam (openSquare L) k P.r J)

lemma belt_diam (e : Edge n w) : l1Diam (S.belt h e) ≤ 3*H := by
  refine l1Diam_le_iff.mpr ?_
  intro y hy z hz
  have hh := (wall_width (L := L) (H := H) (by have := S.grid.size; omega)
    S.strips e.1.isLt).2
  have hy₁ := (Finset.mem_filter.mp (S.belt_sub h e hy)).2
  have hz₁ := (Finset.mem_filter.mp (S.belt_sub h e hz)).2
  have hy₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
  have hz₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
  have := S.fits
  have := S.grid.space
  simp only [AxisCut.coord,Bool.false_eq_true,↓reduceIte] at hy₂ hz₂
  unfold l1Dist
  omega

theorem outer_circuit {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2)
    (hlog : ℓ = Real.log (100 * ((openSquare L).card : ℝ) / ε)) (I : Finset (Edge n w)) :
    ∃ u : List (FermCircuitLayer (openSquare L) k),
      fermCircuitRange u = outerRange P J ℓ H ∧ fermCircuitUnitary u = S.rotation h K I := by
  obtain ⟨A,ha,hu⟩ := LegProduct.layer I (S.belts h)
    (fun i => (S.belt_sub h i).trans (Finset.filter_subset _ _)) (S.belt_diam h)
    (S.local_rows h K 0) (fun e => S.row_unitary h K e _)
  refine ⟨S.blocks K ++ [A],?_,?_⟩
  · rw [fermCircuitRange_append,S.blocks_range K he he' hlog]
    simp only [fermCircuitRange,List.map_singleton,List.sum_singleton,ha,outerRange]
  · rw [fermCircuitUnitary_append]
    change fermCircuitUnitary (S.blocks K) * (A.unitary * 1) = _
    rw [Matrix.mul_one,hu]
    rfl

end Schedule
end Staggered

end PerturbedThermalTriviality
