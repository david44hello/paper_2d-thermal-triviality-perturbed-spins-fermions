-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_ParallelGates

/-!
# Clean outcomes on the whole lattice

Each chosen outcome carries a pure state on its core and a physical
target multiplied by the square root of the outcome trace. The leg
operators are assigned to resources using whole enlarged notches.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace RetainedLeaf

open LegProduct ModeLift BlockProduct

variable {Λ : Finset Site} {k m n d r : ℕ} {p η : ℝ}

structure CleanTile (Λ : Finset Site) (k : ℕ) (p : ℝ) where
  tile : ContactTile Λ k p
  ω : ClOp tile.D k
  pos : ω.PosSemidef
  even : IsParityEven ω
  good : tile.Good ω
  G : Fin tile.j → ClOp tile.B k
  M : ClOp tile.B k
  Q : ClOp tile.D (k+k)
  V : ClOp tile.T (k+k)
  legs : Local (fun i => tile.B ∩ tile.arm i) G
  herm : M.IsHermitian
  filtEven : IsParityEven M
  close : opNorm (M-1) ≤ tile.δ + 6 * opNorm tile.Z
  pure : Pure Q
  reduce : ω = (ω.trace.re:ℂ) • fermPartialTraceAnc (anc := k) Q
  unitary : IsUnitaryMat V
  gateEven : IsParityEven V
  gate : V * (lift k (embedFerm tile.hB (M * prod G (List.finRange tile.j))) *
    embedFerm tile.hD Q) = (Real.sqrt ω.trace.re:ℂ) •
      (lift k tile.operator * embedFerm tile.hD Q)

namespace CleanTile

theorem make (A : ContactTile Λ k p) {ω : ClOp A.D k} (hw : ω.PosSemidef) (he : IsParityEven ω)
    (hg : A.Good ω) : ∃ T : CleanTile Λ k p, T.tile = A ∧
      ∀ R, T.tile.act T.ω R = A.act ω R := by
  obtain ⟨G,M,Q,V,hl,hm,em,hc,hq,eq,hp,hr,hv,ev,ha⟩ :=
    clean_gate A.hB A.hD A.bd A.cover hw he A.operator_even hg
  exact ⟨⟨A,ω,hw,he,hg,G,M,Q,V,hl,hm,em,hc,⟨hq,eq,hp⟩,hr,hv,ev,ha⟩,rfl,fun _ => rfl⟩

variable (T : CleanTile Λ k p)

noncomputable def target := (Real.sqrt T.ω.trace.re:ℂ) • T.tile.left
noncomputable def core := embedFerm (T.tile.hD.trans T.tile.hT) (fermPartialTraceAnc (anc := k) T.Q)
noncomputable def guard := embedFerm (T.tile.hD.trans T.tile.hT) T.Q
noncomputable def gateOp := embedFerm T.tile.hT T.V
noncomputable def filterOp := embedFerm T.tile.hB (lift k T.M)
noncomputable def onLeg (i : Fin T.tile.j) :=
  embedFerm (T.tile.hB.trans T.tile.hT) (lift k (T.G i))
noncomputable def legOp := prod T.onLeg (List.finRange T.tile.j)

lemma target_local : IsFermSupportedOn T.tile.T T.target ∧ IsParityEven T.target :=
  ⟨isFermSupportedOn_smul _ T.tile.left_local.1,isParityEven_smul _ T.tile.left_local.2⟩

lemma core_local : IsFermSupportedOn T.tile.T T.core ∧ IsParityEven T.core :=
  ⟨isFermSupportedOn_mono T.tile.hD (embedFerm_isFermSupportedOn _ _),
    embedFerm_isParityEven _ (trace_even T.pure.2.1)⟩

lemma guard_local : IsFermSupportedOn T.tile.T T.guard ∧ IsParityEven T.guard :=
  ⟨isFermSupportedOn_mono T.tile.hD (embedFerm_isFermSupportedOn _ _),
    embedFerm_isParityEven _ T.pure.2.1⟩

lemma gate_local : IsFermSupportedOn T.tile.T T.gateOp ∧ IsParityEven T.gateOp :=
  ⟨embedFerm_isFermSupportedOn _ _,embedFerm_isParityEven _ T.gateEven⟩

lemma gate_unit : IsUnitaryMat T.gateOp := by
  rw [IsUnitaryMat,gateOp,← embedFerm_conjTranspose_ba,← embedFerm_mul,T.unitary,embedFerm_one]

lemma leg_local : Local (fun i => T.tile.B ∩ T.tile.arm i) T.onLeg := by
  intro i
  have hs : IsFermSupportedOn (T.tile.B ∩ T.tile.arm i) (lift k (T.G i)) :=
    lift_support k (T.legs i).1
  refine ⟨?_,embedFerm_isParityEven _ (lift_even _ (T.legs i).2)⟩
  have hb : T.tile.B ∩ T.tile.arm i ⊆ T.tile.B := Finset.inter_subset_left
  unfold onLeg
  rw [← embedFerm_restrictFermOp_ba hb hs,embed_comp]
  exact embedFerm_isFermSupportedOn _ _

lemma leg_all : IsFermSupportedOn T.tile.T T.legOp ∧ IsParityEven T.legOp := by
  obtain ⟨hs,he⟩ := prod_local _ T.leg_local (List.finRange _)
  exact ⟨isFermSupportedOn_mono (Finset.biUnion_subset.mpr
    (fun _ _ => Finset.inter_subset_left.trans T.tile.hB)) hs,he⟩

lemma filter_props : T.filterOp.IsHermitian ∧ IsParityEven T.filterOp ∧
    opNorm (T.filterOp - 1) ≤ T.tile.δ + 6 * opNorm T.tile.Z := by
  obtain ⟨hh,hb⟩ := lift_filter k T.herm
  exact ⟨by rw [Matrix.IsHermitian,filterOp,← embedFerm_conjTranspose_ba,hh.eq],
    embedFerm_isParityEven _ (lift_even _ T.filtEven),
    (filter_norm T.tile.hB hh).trans (hb.trans T.close)⟩

lemma global_gate :
    T.gateOp * embedFerm T.tile.hT T.filterOp * T.legOp * T.guard =
      lift k T.target * T.guard := by
  have h := congrArg (embedFerm T.tile.hT) T.gate
  rw [embedFerm_mul T.tile.hB,lift_mul,lift_embed,lift_embed,lift_prod,
    embedFerm_mul,embedFerm_mul,embedFerm_mul,embedFerm_smul,embedFerm_mul,
    embed_comp T.tile.hD,embed_comp T.tile.hB T.tile.hT (prod _ _),embed_prod] at h
  unfold target ContactTile.left
  rw [map_smul,lift_embed,Matrix.smul_mul]
  simp only [Matrix.mul_assoc] at h ⊢
  exact h

lemma physical_action (R : ClOp Λ k) :
    T.tile.act T.ω R = T.target * (R * T.core) * T.targetᴴ := by
  have hz : star (Real.sqrt T.ω.trace.re:ℂ) * (Real.sqrt T.ω.trace.re:ℂ) =
      (T.ω.trace.re:ℂ) := by
    rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
      Real.mul_self_sqrt (posSemidef_trace_re_nonneg T.pos)]
  rw [T.tile.action,ContactTile.right]
  have he : embedFerm (T.tile.hD.trans T.tile.hT) T.ω = (T.ω.trace.re:ℂ) • T.core :=
    (congrArg (embedFerm (T.tile.hD.trans T.tile.hT)) T.reduce).trans (embedFerm_smul _ _ _)
  rw [he,target]
  simp only [Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul,Matrix.conjTranspose_smul,
    smul_smul,hz]

lemma absorb (P : Regions Λ m n d r)
    (hr : ∀ i, ∃ j, T.tile.B ∩ T.tile.arm i ⊆ P.res j) {W : ClOp Λ (k+k)}
    (hw : Prepared P.res P.sub W) : Prepared P.res P.sub (T.legOp * W * T.legOpᴴ) := by
  refine prepared_prod P.res P.sub P.disjoint hw T.onLeg _ ?_
  intro i _
  obtain ⟨j,hj⟩ := hr i
  exact ⟨(T.leg_local i).2,j,isFermSupportedOn_mono hj (T.leg_local i).1⟩

end CleanTile
end RetainedLeaf

end PerturbedThermalTriviality
