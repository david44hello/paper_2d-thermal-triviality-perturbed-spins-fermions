-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_CleanTile

/-!
# Preparing a collection of clean tiles

Reserve one distinct resource block for every tested core. Match
the prescribed core projectors to those blocks. Other resources may
contain several legs of the same tile or of different tiles.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace RetainedLeaf

open LegProduct ModeLift BlockProduct PhysicalCuts Classical

variable {Λ : Finset Site} {k m n d r : ℕ} {p η B : ℝ}

def freeIndex (g : Fin n → Fin m) (j : Fin m) := ¬ ∃ i, g i = j

structure Allocation (P : Regions Λ m n d r) (T : Fin n → CleanTile Λ k p) where
  tile : ∀ i, P.tile i = (T i).tile.T
  index : Fin n ↪ Fin m
  core : ∀ i, P.res (index i) = (T i).tile.D
  leg : ∀ i j, ∃ b, (T i).tile.B ∩ (T i).tile.arm j ⊆ P.res b

namespace Allocation

variable {P : Regions Λ m n d r} {T : Fin n → CleanTile Λ k p}
  (A : Allocation P T)

lemma recover_core (U : CleanTile Λ k p) {S : Finset Site} (hs : S ⊆ Λ) (he : S = U.tile.D) :
    ∃ Q : ClOp S (k+k), Pure Q ∧ embedFerm hs Q = U.guard ∧
      embedFerm hs (fermPartialTraceAnc (anc := k) Q) = U.core := by
  subst S
  exact ⟨U.Q,U.pure,rfl,rfl⟩

lemma recover_filter (U : CleanTile Λ k p) {S : Finset Site} (hs : S ⊆ Λ) (he : S = U.tile.T) :
    ∃ M : ClOp S (k+k), M.IsHermitian ∧ IsParityEven M ∧
      opNorm (M-1) ≤ U.tile.δ + 6 * opNorm U.tile.Z ∧
      embedFerm hs M = embedFerm U.tile.hT U.filterOp := by
  subst S
  exact ⟨U.filterOp,U.filter_props.1,U.filter_props.2.1,U.filter_props.2.2,rfl⟩

lemma projectors :
    ∃ Q : (i : Fin m) → ClOp (P.res i) (k+k),
      (∀ j, ¬ freeIndex A.index j → Pure (Q j)) ∧
      (∀ i, embedFerm (P.sub (A.index i)) (Q (A.index i)) = (T i).guard) ∧
      (∀ i, reserved P.res P.sub (freeIndex A.index) Q (A.index i) = (T i).core) := by
  have h (j) : ∃ W : ClOp (P.res j) (k+k), ∀ i, A.index i = j →
      Pure W ∧ embedFerm (P.sub j) W = (T i).guard ∧
        embedFerm (P.sub j) (fermPartialTraceAnc (anc := k) W) = (T i).core := by
    by_cases hj : ∃ i, A.index i = j
    · obtain ⟨i,rfl⟩ := hj
      obtain ⟨Q,hq⟩ := recover_core (T i) (P.sub _) (A.core i)
      exact ⟨Q,fun l he => by rw [A.index.injective he];exact hq⟩
    exact ⟨0,fun i he => False.elim (hj ⟨i,he⟩)⟩
  choose Q hq using h
  refine ⟨Q,?_,fun i => (hq _ i rfl).2.1,?_⟩
  · intro j hj
    obtain ⟨i,hi⟩ := not_not.mp hj
    exact (hq j i hi).1
  intro i
  have hn : ¬freeIndex A.index (A.index i) := fun h => h ⟨i,rfl⟩
  rw [reserved,ite_eq_right hn]
  exact (hq _ i rfl).2.2

lemma ordered_prod {j : ℕ} {f : Fin j → ClOp Λ k} (hf : ∀ i l, f i * f l = f l * f i) :
    prod f (List.finRange j) = prod f Finset.univ.toList := by
  have hp : (List.finRange j).Perm (Finset.univ : Finset (Fin j)).toList := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (Finset.nodup_toList _)).mpr
    simp
  exact foldr_mul_perm_b1 f hp fun i _ l _ => hf i l

lemma cores_eq (Q : (j : Fin m) → ClOp (P.res j) (k+k))
    (hq : ∀ j, ¬ freeIndex A.index j → Pure (Q j))
    (he : ∀ i, reserved P.res P.sub (freeIndex A.index) Q (A.index i) = (T i).core) :
    prod (reserved P.res P.sub (freeIndex A.index) Q) (List.finRange m) =
      prod (fun i => (T i).core) (List.finRange n) := by
  let f := reserved P.res P.sub (freeIndex A.index) Q
  have hf := reserve_local P.res P.sub (freeIndex A.index) Q hq
  have hc := LegProduct.commute hf P.disjoint
  have ht : Local P.tile (fun i => (T i).core) := by
    intro i;rw [A.tile i];exact (T i).core_local
  let I := Finset.univ.image A.index
  have ho : prod f (Finset.univ \ I).toList = 1 := by
    refine Eq.trans ?_ (prod_id (Λ := Λ) (k := k) (Finset.univ \ I).toList)
    refine foldr_mul_congr_b1 _ _ _ ?_
    intro j hj
    have hne := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hj)).2
    have hj' : freeIndex A.index j :=
      fun ⟨i,hi⟩ => hne (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,hi⟩)
    exact ite_eq_left hj'
  rw [ordered_prod hc,ordered_prod (LegProduct.commute ht P.disjoint'),
    split_prod P.disjoint hf (Finset.subset_univ I),ho,Matrix.mul_one,
    image_prod _ hc _ A.index.injective]
  exact foldr_mul_congr_b1 _ _ _ fun i _ => he i

include A in
lemma build (hη : ∀ i, (T i).tile.δ + 6*opNorm (T i).tile.Z ≤ η) :
    ∃ G : Gates P k η, G.target = (fun i => (T i).target) ∧
      G.guard = (fun i => (T i).guard) := by
  choose M hm he hnear hM using fun i => recover_filter (T i) (P.sub' i) (A.tile i)
  let G : Gates P k η :=
    { target := fun i => (T i).target
      guard := fun i => (T i).guard
      gate := fun i => (T i).gateOp
      filter := M
      legs := fun i => (T i).legOp
      localTarget := fun i => by rw [A.tile];exact (T i).target_local
      localGuard := fun i => by rw [A.tile];exact (T i).guard_local
      localGate := fun i => by rw [A.tile];exact (T i).gate_local
      localLegs := fun i => by rw [A.tile];exact (T i).leg_all
      unitary := fun i => (T i).gate_unit
      herm := hm
      even := he
      near := fun i => (hnear i).trans (hη i)
      absorbs := fun i _ hw => (T i).absorb P (A.leg i) hw
      action := fun i => by rw [hM];exact (T i).global_gate }
  exact ⟨G,rfl,rfl⟩

theorem assemble (hη : 0 ≤ η) (hη' : η < 1) (hd : (d:ℝ)^3*η ≤ 1/100)
    (hclose : ∀ i, (T i).tile.δ + 6*opNorm (T i).tile.Z ≤ η)
    (u : List (FermCircuitLayer Λ k)) (hr : ((fermCircuitRange u + r:ℕ):ℝ) ≤ B)
    {R X} (hx : LocalProduct (fits P.res (freeIndex A.index)) R X) :
    let U := fermCircuitUnitary u
    let F := prod (fun i => (T i).target) (List.finRange n)
    let Y := X * prod (fun i => (T i).core) (List.finRange n)
    LocalLeaf B (U * (F * Y * Fᴴ) * Uᴴ) := by
  obtain ⟨Q,hq,hg,he⟩ := A.projectors
  obtain ⟨W,z,hw,hh,_,hfix,ht⟩ := BlockProduct.prepare P.res P.sub (freeIndex A.index) Q
    P.disjoint P.cover hq hx
  obtain ⟨G,hT,hG⟩ := A.build hclose
  have hf (i) : G.guard i * W = W := by
    rw [show G.guard i = (T i).guard from congrFun hG i,← hg i]
    exact hfix _ (fun h => h ⟨i,rfl⟩)
  rw [A.cores_eq Q hq he] at ht
  have hout := G.assemble hη hη' hd u hr hw hh hf ht
  rw [Gates.actual,hT] at hout
  exact hout

end Allocation
end RetainedLeaf

end PerturbedThermalTriviality
