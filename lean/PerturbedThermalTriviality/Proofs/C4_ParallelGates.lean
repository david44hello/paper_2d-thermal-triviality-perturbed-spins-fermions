-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_ReservedCores
public import PerturbedThermalTriviality.Proofs.C3_OuterCircuit

/-!
# Simultaneous realization of the clean tile maps

The initial resource may be correlated between the tiles. Each
local gate agrees with its target on a specified projector fixing
that resource. The factors acting separately on resource legs are
absorbed first, followed by the filters and one layer of gates.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace RetainedLeaf

open LegProduct ModeLift BlockProduct PhysicalCuts

variable {Λ : Finset Site} {m n k d r : ℕ} {η : ℝ}
  (P : Regions Λ m n d r)

structure Gates (P : Regions Λ m n d r) (k : ℕ) (η : ℝ) where
  target : Fin n → ClOp Λ k
  guard : Fin n → ClOp Λ (k+k)
  gate : Fin n → ClOp Λ (k+k)
  filter : (i : Fin n) → ClOp (P.tile i) (k+k)
  legs : Fin n → ClOp Λ (k+k)
  localTarget : Local P.tile target
  localGuard : Local P.tile guard
  localGate : Local P.tile gate
  localLegs : Local P.tile legs
  unitary : ∀ i, IsUnitaryMat (gate i)
  herm : ∀ i, (filter i).IsHermitian
  even : ∀ i, IsParityEven (filter i)
  near : ∀ i, opNorm (filter i - 1) ≤ η
  absorbs : ∀ i, ∀ W, Prepared P.res P.sub W → Prepared P.res P.sub (legs i * W * (legs i)ᴴ)
  action : ∀ i, gate i * embedFerm (P.sub' i) (filter i) * legs i * guard i =
    lift k (target i) * guard i

namespace Gates

variable {P} (A : Gates P k η)

noncomputable def middle (i : Fin n) := embedFerm (P.sub' i) (A.filter i)
noncomputable def total := prod A.gate (List.finRange n) * prod A.middle (List.finRange n) *
  prod A.legs (List.finRange n)
noncomputable def actual := prod A.target (List.finRange n)

lemma local_middle : Local P.tile A.middle :=
  fun i => ⟨embedFerm_isFermSupportedOn _ _,embedFerm_isParityEven _ (A.even i)⟩

lemma mul_local {U V : Fin n → ClOp Λ (k+k)} {T : Fin n → Finset Site}
    (hu : Local T U) (hv : Local T V) : Local T (fun i => U i * V i) :=
  fun i => ⟨isFermSupportedOn_mul_cg (hu i).1 (hv i).1,isParityEven_mul (hu i).2 (hv i).2⟩

lemma agree {W : ClOp Λ (k+k)} (hw : ∀ i, A.guard i * W = W) :
    A.total * W = lift k A.actual * W := by
  let l := List.finRange n
  have hn : l.Nodup := List.nodup_finRange _
  have hf (l : List (Fin n)) : prod A.guard l * W = W := by
    induction l with
    | nil => exact Matrix.one_mul _
    | cons i l ih =>
      change A.guard i * prod A.guard l * W = W
      rw [Matrix.mul_assoc,ih,hw]
  have ht : Local P.tile (fun i => lift k (A.target i)) := fun i =>
    ⟨lift_support k (A.localTarget i).1,lift_even k (A.localTarget i).2⟩
  have hg := mul_local A.localGate A.local_middle
  have he : A.total * prod A.guard l = lift k A.actual * prod A.guard l := by
    rw [total,prod_mul _ P.disjoint' A.localGate A.local_middle l hn,
      prod_mul _ P.disjoint' hg A.localLegs l hn,
      prod_mul _ P.disjoint' (mul_local hg A.localLegs) A.localGuard l hn,
      actual,lift_prod,prod_mul _ P.disjoint' ht A.localGuard l hn]
    exact foldr_mul_congr_b1 _ _ _ fun i _ => A.action i
  rw [← hf l,← Matrix.mul_assoc,he,Matrix.mul_assoc,hf]

lemma output {W : ClOp Λ (k+k)} (hw : ∀ i, A.guard i * W = W)
    (hh : W.IsHermitian) :
    fermPartialTraceAnc (anc := k) (A.total * W * A.totalᴴ) =
      A.actual * fermPartialTraceAnc (anc := k) W * A.actualᴴ := by
  have ht := A.agree hw
  have he := congrArg Matrix.conjTranspose ht
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hh.eq] at he
  rw [ht,Matrix.mul_assoc,he,← Matrix.mul_assoc,trace_conjugate]

lemma absorb {W : ClOp Λ (k+k)} (hw : Prepared P.res P.sub W) (l : List (Fin n)) :
    Prepared P.res P.sub (prod A.legs l * W * (prod A.legs l)ᴴ) := by
  induction l with
  | nil => simpa [prod] using hw
  | cons i l ih =>
    change Prepared _ _ (A.legs i * prod A.legs l * W * (A.legs i * prod A.legs l)ᴴ)
    simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using A.absorbs i _ ih

lemma gate_layer :
    ∃ B : FermCircuitLayer Λ (k+k), B.diamBound = r ∧
      B.unitary = prod A.gate (List.finRange n) := by
  obtain ⟨B,hb,he⟩ := LegProduct.layer Finset.univ P.disjoint' P.sub' P.size' A.localGate A.unitary
  have hp : (Finset.univ : Finset (Fin n)).toList.Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr
    simp
  exact ⟨B,hb,he.trans (foldr_mul_perm_b1 _ hp
    (fun i _ j _ => LegProduct.commute A.localGate P.disjoint' i j))⟩

lemma post (u : List (FermCircuitLayer Λ k)) :
    ∃ v : List (FermCircuitLayer Λ (k+k)), fermCircuitRange v = fermCircuitRange u + r ∧
      fermCircuitUnitary v = lift k (fermCircuitUnitary u) * prod A.gate (List.finRange n) := by
  obtain ⟨B,hb,he⟩ := A.gate_layer
  refine ⟨u.map (ModeLift.layer k) ++ [B],?_,?_⟩
  · rw [fermCircuitRange_append,(circuit k u).1]
    simp only [fermCircuitRange,List.map_singleton,List.sum_singleton,hb]
  · rw [fermCircuitUnitary_append,(circuit k u).2]
    change _ * (B.unitary * 1) = _
    rw [Matrix.mul_one,he]

/-- Combine the local gate identities into the physical output required
by the retained-word construction. -/
theorem assemble {B : ℝ} (hη : 0 ≤ η) (hη' : η < 1) (hd : (d:ℝ)^3*η ≤ 1/100)
    (u : List (FermCircuitLayer Λ k)) (hr : ((fermCircuitRange u + r:ℕ):ℝ) ≤ B)
    {W : ClOp Λ (k+k)} (hw : Prepared P.res P.sub W) (hh : W.IsHermitian)
    (hfix : ∀ i, A.guard i * W = W)
    {X : ClOp Λ k} {c : ℂ} (hx : X = c • fermPartialTraceAnc (anc := k) W) :
    LocalLeaf B (fermCircuitUnitary u * (A.actual * X * A.actualᴴ) * (fermCircuitUnitary u)ᴴ) := by
  obtain ⟨v,hv,he⟩ := A.post u
  obtain ⟨z,Q,hq,hstart⟩ := A.absorb hw (List.finRange n)
  let D : LocalData P (k+k) η :=
    ⟨hη,hη',Q,fun i => (hq i).1,fun i => (hq i).2.1,fun i => (hq i).2.2,
      A.filter,A.herm,A.even,A.near⟩
  have hraw : A.total * W * A.totalᴴ =
      z • (prod A.gate (List.finRange n) * raw P D * (prod A.gate (List.finRange n))ᴴ) := by
    let U := prod A.gate (List.finRange n)
    let M := prod A.middle (List.finRange n)
    let G := prod A.legs (List.finRange n)
    change G * W * Gᴴ = z • start P D at hstart
    change U * M * G * W * (U * M * G)ᴴ =
      z • (U * (M * start P D * Mᴴ) * Uᴴ)
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc (U*M) G,
      Matrix.mul_assoc (U*M),← Matrix.mul_assoc (G*W),hstart]
    simp only [Matrix.mul_assoc,Matrix.mul_smul,Matrix.smul_mul]
  have hout := A.output hfix hh
  rw [hraw,smul_anc] at hout
  have hsize : (r:ℝ) ≤ B := by push_cast at hr; exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hr
  refine ⟨m,n,d,r,k,η,P,D,v,c*z,hd,hsize,by rw [hv];exact hr,?_⟩
  rw [hx,Matrix.mul_smul,Matrix.smul_mul,← hout,physical,he]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  rw [← Matrix.mul_assoc (fermCircuitUnitary u),← trace_conjugate]
  simp only [Matrix.mul_assoc]

end Gates

end RetainedLeaf

end PerturbedThermalTriviality
