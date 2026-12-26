-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_BlockProduct

/-!
# Absorbing factors into pure resources

A local operation confined to a single resource maps its rank-one
projector to a nonnegative multiple of another rank-one projector.
The multiplier is kept outside the product, including when it is zero.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace BlockProduct

open LegProduct ModeLift Classical

variable {Λ : Finset Site} {k m : ℕ}

def Pure (Q : ClOp Λ k) : Prop := IsDensityMat Q ∧ IsParityEven Q ∧ Q * Q = Q

lemma Pure.transform {Q A : ClOp Λ k} (hq : Pure Q) (ha : IsParityEven A) :
    ∃ W : ClOp Λ k, Pure W ∧ A * Q * Aᴴ = ((A * Q * Aᴴ).trace.re : ℂ) • W := by
  let Y := A * Q * Aᴴ
  have hy : Y.PosSemidef := hq.1.1.mul_mul_conjTranspose_same A
  have he : IsParityEven Y := isParityEven_mul (isParityEven_mul ha hq.2.1)
    (isParityEven_conjTranspose ha)
  rcases (posSemidef_trace_re_nonneg hy).eq_or_lt with ht|ht
  · refine ⟨Q,hq,?_⟩
    change Y = (Y.trace.re:ℂ) • Q
    rw [← ht,Complex.ofReal_zero,zero_smul]
    exact posSemidef_eq_zero_of_trace_re_eq_zero hy ht.symm
  have hv : Y * Y = (Y.trace.re:ℂ) • Y := by
    have hh := rank_one_sandwich hq.1 hq.2.2 (Aᴴ * A)
    rw [Matrix.mul_assoc (Aᴴ) A Q,Matrix.trace_mul_comm Aᴴ] at hh
    change Q * (Aᴴ * A) * Q = Y.trace • Q at hh
    rw [posSemidef_trace_eq_ofReal hy] at hh
    calc
      _ = A * (Q * (Aᴴ * A) * Q) * Aᴴ := by simp only [Y,Matrix.mul_assoc]
      _ = _ := by rw [hh,Matrix.mul_smul,Matrix.smul_mul]
  obtain ⟨W,hw,ew,hY⟩ := normalized hy he ht
  refine ⟨W,⟨hw,ew,?_⟩,hY⟩
  let c : ℂ := Y.trace.re
  have hc : c ≠ 0 := by unfold c;exact_mod_cast ht.ne'
  change Y * Y = c • Y at hv
  have heq : (c*c) • (W*W) = (c*c) • W := by
    calc
      _ = (c • W) * (c • W) := by rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      _ = Y*Y := by rw [← show Y = c • W from hY]
      _ = _ := by rw [hv,← smul_smul,← show Y = c • W from hY]
  exact smul_right_injective _ (mul_ne_zero hc hc) heq

variable (S : Fin m → Finset Site) (hS : ∀ i, S i ⊆ Λ)

def Prepared (X : ClOp Λ k) : Prop :=
  ∃ (d : ℂ) (Q : (i : Fin m) → ClOp (S i) k), (∀ i, Pure (Q i)) ∧
    X = d • prod (fun i => embedFerm (hS i) (Q i)) (List.finRange m)

lemma prepared_scale {X : ClOp Λ k} (hx : Prepared S hS X) (c : ℂ) :
    Prepared S hS (c • X) := by
  obtain ⟨d,Q,hq,rfl⟩ := hx
  exact ⟨c*d,Q,hq,smul_smul _ _ _⟩

lemma prepared_congr (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) {X : ClOp Λ k}
    (hx : Prepared S hS X) {A : ClOp Λ k} (i : Fin m) (hs : IsFermSupportedOn (S i) A)
    (he : IsParityEven A) : Prepared S hS (A * X * Aᴴ) := by
  obtain ⟨d,Q,hq,rfl⟩ := hx
  let f := fun j => embedFerm (hS j) (Q j)
  let g := single i A
  have hf : Local S f := fun j => ⟨embedFerm_isFermSupportedOn _ _,
    embedFerm_isParityEven _ (hq j).2.1⟩
  have hg : Local S g := single_local hs he
  let U := fun j => restrictFermOp (hS j) (g j)
  have hU (j) : embedFerm (hS j) (U j) = g j := embedFerm_restrictFermOp_ba _ (hg j).1
  have eu (j) : IsParityEven (U j) :=
    LocalEvenFermHam.reflect_even (hS j) (by rw [hU];exact (hg j).2)
  choose W hw heq using fun j => (hq j).transform (eu j)
  let c := fun j => (U j * Q j * (U j)ᴴ).trace.re
  let l := List.finRange m
  have heq' (j) : g j * f j * (g j)ᴴ = (c j:ℂ) • embedFerm (hS j) (W j) := by
    have h := congrArg (embedFerm (hS j)) (heq j)
    rw [embedFerm_mul,embedFerm_mul,embedFerm_conjTranspose_ba,embedFerm_smul,hU] at h
    exact h
  have hp : prod g l = A := prod_single i A _ (List.nodup_finRange _) (List.mem_finRange _)
  refine ⟨d*((l.map c).prod:ℂ),W,hw,?_⟩
  rw [Matrix.mul_smul,Matrix.smul_mul,← smul_smul]
  apply congrArg (fun T : ClOp Λ k => d • T)
  have hc := sandwich hd hg hf l (List.nodup_finRange _)
  rw [hp] at hc
  simp_rw [heq'] at hc
  rw [scalar] at hc
  exact hc

lemma prepared_prod {α : Type*} (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    {X : ClOp Λ k} (hx : Prepared S hS X) (f : α → ClOp Λ k) (l : List α)
    (hf : ∀ j ∈ l, IsParityEven (f j) ∧ ∃ i, IsFermSupportedOn (S i) (f j)) :
    Prepared S hS (prod f l * X * (prod f l)ᴴ) := by
  induction l with
  | nil => simpa [prod] using hx
  | cons j l ih =>
    obtain ⟨he,i,hs⟩ := hf j List.mem_cons_self
    have ht := prepared_congr S hS hd (ih (fun _ h => hf _ (List.mem_cons_of_mem _ h))) i hs he
    change Prepared _ _ (f j * prod f l * X * (f j * prod f l)ᴴ)
    simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using ht

end BlockProduct

end PerturbedThermalTriviality
