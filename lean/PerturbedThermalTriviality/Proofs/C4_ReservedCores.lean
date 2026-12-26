-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_PureFactors

/-!
# Purification with specified core projectors

The noncore part is supplied by a history of local products. Put
the chosen core projector into each reserved block and purify every
other block independently. Keep the normalization outside the state.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace ModeLift

lemma trace_even {Λ : Finset Site} {k a : ℕ} {Y : ClOp Λ (k+a)} (he : IsParityEven Y) :
    IsParityEven (fermPartialTraceAnc (anc := a) Y) := by
  let X := fermPartialTraceAnc (anc := a) Y
  have hh : parityOp * X * parityOp = X := by
    apply trace_ext
    intro A
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm _ parityOp,← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
    unfold X
    rw [← dual,← dual,lift_parity,Matrix.mul_assoc _ parityOp Y,he,
      Matrix.trace_mul_comm _ (_ * parityOp)]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc parityOp parityOp,parityOp_sq_local,Matrix.one_mul,Matrix.trace_mul_comm]
  change parityOp * X = X * parityOp
  conv_rhs => rw [← hh,Matrix.mul_assoc,parityOp_sq_local,Matrix.mul_one]

end ModeLift

namespace BlockProduct

open LegProduct ModeLift LocalEvenFermHam Classical

variable {Λ : Finset Site} {m k : ℕ} (S : Fin m → Finset Site) (hS : ∀ i, S i ⊆ Λ)
  (active : Fin m → Prop) (Q : (i : Fin m) → ClOp (S i) (k+k))

noncomputable def reserved (i : Fin m) :=
  if active i then (1 : ClOp Λ k) else embedFerm (hS i) (fermPartialTraceAnc (anc := k) (Q i))

lemma reserve_local (hq : ∀ i, ¬active i → Pure (Q i)) : Local S (reserved S hS active Q) := by
  intro i
  unfold reserved
  split
  · exact ⟨isFermSupportedOn_one _,isParityEven_one⟩
  · rename_i hn
    exact ⟨embedFerm_isFermSupportedOn _ _,embedFerm_isParityEven _ (trace_even (hq i hn).2.1)⟩

lemma pure_block (hq : ∀ i, ¬active i → Pure (Q i)) (i : Fin m)
    (Y : ClOp Λ k) (hy : LocalWeight (S i) Y) (hi : ¬active i → Y = 1) :
    ∃ (c : ℝ) (W : ClOp (S i) (k+k)), Pure W ∧ (¬active i → W = Q i) ∧
      Y * reserved S hS active Q i =
        (c:ℂ) • embedFerm (hS i) (fermPartialTraceAnc (anc := k) W) := by
  by_cases ha : active i
  · let Z := restrictFermOp (hS i) Y
    have he : embedFerm (hS i) Z = Y := embedFerm_restrictFermOp_ba _ hy.supp
    have hz : Z.PosSemidef := reflect_pos (hS i) (by rw [he];exact hy.pos)
    have ez : IsParityEven Z := reflect_even (hS i) (by rw [he];exact hy.even)
    obtain ⟨W,hw,ew,hp,hz'⟩ := purify hz ez
    refine ⟨Z.trace.re,W,⟨hw,ew,hp⟩,fun h => (h ha).elim,?_⟩
    rw [reserved,ite_eq_left ha,Matrix.mul_one,← embedFerm_smul,← hz',he]
  · exact ⟨1,Q i,hq i ha,fun _ => rfl,by rw [hi ha,reserved,ite_eq_right ha,Matrix.one_mul,
      Complex.ofReal_one,one_smul]⟩

lemma fixes_prod (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    {f : Fin m → ClOp Λ k} (hf : Local S f) {i : Fin m} (hi : f i * f i = f i) :
    f i * prod f (List.finRange m) = prod f (List.finRange m) := by
  have hloc : Local S (single i (f i)) := single_local (hf i).1 (hf i).2
  have h := prod_mul S hd hloc hf _ (List.nodup_finRange m)
  rw [prod_single i _ _ (List.nodup_finRange _) (List.mem_finRange _)] at h
  refine h.trans (foldr_mul_congr_b1 _ _ _ ?_)
  intro j _
  by_cases he : j = i
  · subst j; simp [single,hi]
  · simp [single,he]

theorem prepare (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (hc : Finset.univ.biUnion S = Λ)
    (hq : ∀ i, ¬active i → Pure (Q i)) {R : Finset Site} {X : ClOp Λ k}
    (hx : LocalProduct (fits S active) R X) :
    ∃ (W : ClOp Λ (k+k)) (d : ℂ), Prepared S hS W ∧ W.IsHermitian ∧ IsParityEven W ∧
      (∀ i, ¬active i → embedFerm (hS i) (Q i) * W = W) ∧
      X * prod (reserved S hS active Q) (List.finRange m) =
        d • fermPartialTraceAnc (anc := k) W := by
  obtain ⟨z,f,hf,ha,he⟩ := factor S active hd hx
  choose c w hw hfix hloc using fun i => pure_block S hS active Q hq i (f i)
    ((hf i).extend Finset.inter_subset_left) (ha i)
  let F := fun i => embedFerm (hS i) (w i)
  let G := fun i => embedFerm (hS i) (fermPartialTraceAnc (anc := k) (w i))
  let l := List.finRange m
  have hl : l.Nodup := List.nodup_finRange m
  have hF : Local S F := fun i => ⟨embedFerm_isFermSupportedOn _ _,
    embedFerm_isParityEven _ (hw i).2.1⟩
  have hprod : (prod F l).PosSemidef := posSemidef_foldr_mul_b1 F l
    (fun i _ => embed_pos (hS i) (hw i).1.1) (fun i _ j _ => LegProduct.commute hF hd i j)
  refine ⟨prod F l,z*((l.map c).prod:ℂ),⟨1,w,hw,(one_smul _ _).symm⟩,
    hprod.isHermitian,(prod_local _ hF _).2,?_,?_⟩
  · intro i hi
    rw [← hfix i hi]
    refine fixes_prod S hd hF ?_
    unfold F
    rw [← embedFerm_mul,(hw i).2.2]
  · have heq : l.toFinset.biUnion S = Λ := by
      rw [show l.toFinset = Finset.univ by ext; simp [l],hc]
    have hp := trace_partition S l hl hd heq F G (fun i _ =>
      ⟨hS i,w i,(hw i).2.1,trace_even (hw i).2.1,rfl,rfl⟩)
    rw [he,Matrix.smul_mul,prod_mul S hd (factor_local S hf)
      (reserve_local S hS active Q hq) _ hl,hp,← smul_smul,← scalar]
    exact congrArg (fun M : ClOp Λ k => z • M) (foldr_mul_congr_b1 _ _ _ (fun i _ => hloc i))

end BlockProduct

end PerturbedThermalTriviality
