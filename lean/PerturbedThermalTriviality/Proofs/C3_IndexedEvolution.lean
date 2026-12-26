-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_StripError

/-!
# Packing a family of local Hermitian terms by their supports

Different truncated seeds may have identical balls after clipping at
the boundary. Group equal supports and add their majorants. The site
and total strength estimates survive unchanged.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace IndexedEvolution

open Classical

variable {Λ : Finset Site} {k : ℕ} {α : Type*}

structure Family (Λ : Finset Site) (k : ℕ) (α : Type*) where
  labels : Finset α
  region : α → Finset Site
  gen : α → ℝ → ClOp Λ k
  weight : α → ℝ
  sub : ∀ i ∈ labels, region i ⊆ Λ
  cont : ∀ i ∈ labels, Continuous (gen i)
  herm : ∀ i ∈ labels, ∀ s, (gen i s).IsHermitian
  even : ∀ i ∈ labels, ∀ s, IsParityEven (gen i s)
  supp : ∀ i ∈ labels, ∀ s, IsFermSupportedOn (region i) (gen i s)
  nonneg : ∀ i ∈ labels, 0 ≤ weight i
  bound : ∀ i ∈ labels, ∀ s ∈ Set.uIcc (0:ℝ) 1, opNorm (gen i s) ≤ weight i

namespace Family

variable (A : Family Λ k α)

def fiber (X : Finset Site) := A.labels.filter fun i => A.region i = X

lemma member {X : Finset Site} {i : α} (hi : i ∈ A.fiber X) :
    i ∈ A.labels ∧ A.region i = X := Finset.mem_filter.mp hi

noncomputable def pack : TimeDepEvenFermGen Λ k where
  h := fun X s => ∑ i ∈ A.fiber X, A.gen i s
  h_cont := fun X => continuous_finsetSum _ fun i hi => A.cont i (A.member hi).1
  h_supp := fun X s => Submodule.sum_mem _ fun i hi =>
    isFermSupportedOn_mono (show A.region i ⊆ X by rw [(A.member hi).2])
      (A.supp i (A.member hi).1 s)
  h_herm := fun X s => by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i hi => (A.herm i (A.member hi).1 s).eq
  h_even := fun X s => isParityEven_sum _ _ fun i hi => A.even i (A.member hi).1 s
  h_active := fun X => (A.fiber X).Nonempty
  h_inactive := fun X hx s => by rw [Finset.not_nonempty_iff_eq_empty.mp hx,Finset.sum_empty]
  h_sub := fun X hx => by
    obtain ⟨i,hi⟩ := hx
    rw [← (A.member hi).2]
    exact A.sub i (A.member hi).1

noncomputable def w (X : Finset Site) := ∑ i ∈ A.fiber X, A.weight i

lemma w_nonneg (X : Finset Site) : 0 ≤ A.w X :=
  Finset.sum_nonneg fun i hi => A.nonneg i (A.member hi).1

lemma packed (s : ℝ) : A.pack.K s = ∑ i ∈ A.labels, A.gen i s :=
  Finset.sum_fiberwise_of_maps_to (t := Λ.powerset) (g := A.region)
    (fun i hi => Finset.mem_powerset.mpr (A.sub i hi)) (fun i => A.gen i s)

lemma weight_bound (X : Finset Site) (s : ℝ) (hs : s ∈ Set.uIcc (0:ℝ) 1) :
    opNorm (A.pack.h X s) ≤ A.w X :=
  (norm_sum_le (A.fiber X) (fun i => A.gen i s)).trans
    (Finset.sum_le_sum fun i hi => A.bound i (A.member hi).1 s hs)

lemma total : ∑ X ∈ Λ.powerset, A.w X = ∑ i ∈ A.labels, A.weight i :=
  Finset.sum_fiberwise_of_maps_to (t := Λ.powerset) (g := A.region)
    (fun i hi => Finset.mem_powerset.mpr (A.sub i hi)) A.weight

lemma site (x : Site) :
    ∑ X ∈ Λ.powerset.filter (fun X => x ∈ X), A.w X =
      ∑ i ∈ A.labels.filter (fun i => x ∈ A.region i), A.weight i := by
  have he := Finset.sum_fiberwise_of_maps_to
    (s := A.labels.filter (fun i => x ∈ A.region i)) (t := Λ.powerset.filter (fun X => x ∈ X))
    (g := A.region) (fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (A.sub _ (Finset.mem_filter.mp hi).1),(Finset.mem_filter.mp hi).2⟩)
    A.weight
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun X hx => Finset.sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp only [fiber,Finset.mem_filter]
  exact ⟨fun h => ⟨⟨h.1,h.2.symm ▸ (Finset.mem_filter.mp hx).2⟩,h.2⟩,
    fun h => ⟨h.1.1,h.2⟩⟩

lemma spread {r : ℕ} (hr : ∀ i ∈ A.labels, l1Diam (A.region i) ≤ r)
    (X : Finset Site) (hx : A.pack.h_active X) : l1Diam X ≤ r := by
  obtain ⟨i,hi⟩ := hx
  rw [← (A.member hi).2]
  exact hr i (A.member hi).1

end Family
namespace Bounds

noncomputable def layers (ℓ W χ : ℝ) :=
  ⌈2*Real.exp 1*χ + 3*ℓ + 6*W⌉₊

lemma layers_pos {ℓ W χ : ℝ} (hl : 1 ≤ ℓ) (hw : 0 ≤ W) (hc : 0 ≤ χ) :
    1 ≤ layers ℓ W χ := by
  have h := mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos 1).le) hc
  exact Nat.ceil_pos.mpr (by linarith)

lemma one_error {ℓ W M : ℝ} (_hw : 0 ≤ W) (_hm : 0 ≤ M)
    (hb : M ≤ W * Real.exp (2*ℓ)) (χ : ℝ) :
    6*M*Real.exp (2*Real.exp 1*χ - (layers ℓ W χ:ℝ)) ≤ Real.exp (-ℓ) := by
  have hW : 6*W ≤ Real.exp (6*W) := by linarith [Real.add_one_le_exp (6*W)]
  have hl : 2*Real.exp 1*χ+3*ℓ+6*W ≤ layers ℓ W χ := Nat.le_ceil _
  have hh : 6*M ≤ Real.exp (6*W) * Real.exp (2*ℓ) := by
    linarith only [hb, mul_le_mul_of_nonneg_right hW (Real.exp_pos (2*ℓ)).le]
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

noncomputable def overlap (r : ℕ) (J : ℝ) := (((2*r+1)^2:ℕ):ℝ)*J

noncomputable def reach (r : ℕ) (ℓ W J : ℝ) :=
  let l := layers ℓ W (overlap r J)
  let c := l*r
  let r' := r + 2*c
  let l' := layers ℓ W (overlap r' (overlap c J))
  let p := 4*(r+c+1)
  let q := 4*(r'+l'*r'+1)
  2*(p+p)+2*(p+q)

theorem extract (A : Family Λ k α) (hne : Λ.Nonempty) {r : ℕ} {ℓ W J : ℝ}
    (hl : 1 ≤ ℓ) (hw : 0 ≤ W) (hJ : 0 ≤ J)
    (hd : ∀ i ∈ A.labels, l1Diam (A.region i) ≤ r)
    (hs : ∀ x ∈ Λ, ∑ i ∈ A.labels.filter (fun i => x ∈ A.region i), A.weight i ≤ J)
    (ht : ∑ i ∈ A.labels, A.weight i ≤ W * Real.exp (2*ℓ)) :
    ∃ u : List (FermCircuitLayer Λ k),
      fermCircuitRange u = reach r ℓ W J ∧
      opNorm (timeOrderedExp (fun t => Complex.I • (∑ i ∈ A.labels, A.gen i t)) 0 1 -
        fermCircuitUnitary u) ≤ Real.exp (-ℓ) := by
  let χ := overlap r J
  let l := layers ℓ W χ
  let c := l*r
  let r' := r + 2*c
  let χ' := overlap r' (overlap c J)
  have hl' : 1 ≤ l := layers_pos hl hw (mul_nonneg (Nat.cast_nonneg _) hJ)
  have hl'' : 1 ≤ layers ℓ W χ' := layers_pos hl hw
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hJ))
  let M := ∑ i ∈ A.labels, A.weight i
  have hm : 0 ≤ M := Finset.sum_nonneg A.nonneg
  obtain ⟨u,hr,he⟩ := car_blocking_2d_four_layers hne A.pack A.w hJ hm hl' hl' hl''
    (A.spread hd) A.w_nonneg (fun X _ => A.weight_bound X)
    (fun x hx => (A.site x).le.trans (hs x hx)) A.total.le
  have h₁ := one_error hw hm ht χ
  have h₂ := one_error hw hm ht χ'
  refine ⟨u,hr,?_⟩
  simp_rw [← A.packed]
  refine he.trans ?_
  change 2*M*(Real.exp (2*Real.exp 1*χ-l) + Real.exp (2*Real.exp 1*χ-l) +
    Real.exp (2*Real.exp 1*χ' - layers ℓ W χ')) ≤ Real.exp (-ℓ)
  unfold l
  unfold M at *
  linarith only [h₁,h₂]

end Bounds

end IndexedEvolution

end PerturbedThermalTriviality
