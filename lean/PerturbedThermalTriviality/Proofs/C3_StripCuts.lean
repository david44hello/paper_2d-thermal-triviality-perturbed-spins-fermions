-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_ActiveRegion

/-!
# A parallel sequence of cuts

Visit the boundaries in increasing coordinate order. For each new
step only the last boundary can act on the current component. The
earlier factors commute past the entire comparison.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace StripCuts

open AxisCut ActiveRegion Classical

variable {Λ : Finset Site} {k r : ℕ} {J : ℝ} (K : LocalEvenFermHam Λ k r J)
    (v : Bool) (x : ℕ → ℤ) (N : ℕ)

noncomputable def system : ℕ → LocalEvenFermHam Λ k r J
  | 0 => K
  | j+1 => AxisCut.cut (system j) v (x j)

lemma terms (j : ℕ) (X : Finset Site) :
    (system K v x j).h X = if ∃ i < j, crosses v (x i) X then 0 else K.h X := by
  classical
  induction j with
  | zero => simp [system]
  | succ j ih =>
    rw [system, cut_apply, ih]
    have h : (∃ i < j+1, crosses v (x i) X) ↔
        crosses v (x j) X ∨ ∃ i < j, crosses v (x i) X := by
      constructor
      · rintro ⟨i,hi,h⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h'
        · exact Or.inl h
        · exact Or.inr ⟨i,h',h⟩
      · rintro (h|⟨i,hi,h⟩)
        · exact ⟨j,by omega,h⟩
        · exact ⟨i,by omega,h⟩
    simp only [h]
    by_cases hc : crosses v (x j) X <;> simp [hc]

def afterLine (Λ : Finset Site) (v : Bool) (a : ℤ) :=
  Λ.filter fun y => a < coord v y

def active (Λ : Finset Site) (v : Bool) (x : ℕ → ℤ) : ℕ → Finset Site
  | 0 => Λ
  | j+1 => afterLine Λ v (x j)

lemma isolated (j : ℕ) : Isolated (system K v x j) (active Λ v x j) := by
  intro X hn
  have hs := (system K v x j).h_sub X hn
  cases j with
  | zero => exact Or.inl hs
  | succ j =>
    have hc : ¬ crosses v (x j) X := by
      intro h
      exact hn (by rw [system, cut_apply, ite_eq_left_iff.mpr (by tauto)])
    by_cases ht : ∃ y ∈ X, x j < coord v y
    · refine Or.inl fun z hz => Finset.mem_filter.mpr ⟨hs hz, ?_⟩
      exact lt_of_not_ge fun h => hc ⟨⟨z,hz,h⟩,ht⟩
    · exact Or.inr (Finset.disjoint_left.mpr fun z hz hy =>
        ht ⟨z,hz,(Finset.mem_filter.mp hy).2⟩)

noncomputable def line (j : ℕ) := AxisCut.data (system K v x j) v (x j)

def band (Λ : Finset Site) (v : Bool) (a : ℤ) (r N : ℕ) :=
  Λ.filter fun y => (a - coord v y).natAbs ≤ r + VerticalSeam.radius r N

lemma ball_in_band {j : ℕ} {X : Finset Site} (hx : X ∈ (line K v x j).seeds)
    {p : ℕ} (hp : p ≤ N) :
    qbpBall Λ ((line K v x j).center X) r p ⊆ band Λ v (x j) r N := by
  intro y hy
  obtain ⟨hy, hd⟩ := Finset.mem_filter.mp hy
  refine Finset.mem_filter.mpr ⟨hy, ?_⟩
  have hb : (x j - coord v ((line K v x j).center X)).natAbs ≤ r :=
    in_band (system K v x j) v (x j) hx (centered _ _ _ X hx)
  have hm := Nat.mul_le_mul_right (r+1) hp
  unfold l1Dist at hd
  unfold VerticalSeam.radius
  cases v <;> simp only [coord, ↓reduceIte, Bool.false_eq_true] at hb ⊢ <;> omega

noncomputable def factor (z a b : ℝ) (j : ℕ) :=
  timeOrderedExp ((line K v x j).truncated z N) a b

lemma factor_local (z a b : ℝ) (j : ℕ) :
    IsFermSupportedOn (band Λ v (x j) r N) (factor K v x N z a b j) ∧
      IsParityEven (factor K v x N z a b j) :=
  ⟨(line K v x j).truncated_evolution_supported z N a b
    (fun _ hx => ball_in_band K v x N hx le_rfl),
    (line K v x j).truncated_evolution_even z N a b⟩

noncomputable def forward (z : ℝ) : ℕ → ClOp Λ k
  | 0 => 1
  | j+1 => forward z j * factor K v x N z 0 1 j

noncomputable def back (z : ℝ) : ℕ → ClOp Λ k
  | 0 => 1
  | j+1 => factor K v x N z 1 0 j * back z j

lemma inverse (z : ℝ) (j : ℕ) :
    forward K v x N z j * back K v x N z j = 1 ∧
    back K v x N z j * forward K v x N z j = 1 := by
  induction j with
  | zero => simp [forward,back]
  | succ j ih =>
    have h := (line K v x j).continuous_truncated z N
    rw [forward, back]
    unfold factor
    constructor
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (timeOrderedExp _ 0 1),
        timeOrderedExp_mul_inv h, Matrix.one_mul, ih.1]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (back _ _ _ _ _ _), ih.2,
        Matrix.one_mul, timeOrderedExp_inv_mul h]

lemma unitary (j : ℕ) : IsUnitaryMat (forward K v x N 0 j) := by
  induction j with
  | zero => exact isUnitaryMat_one
  | succ j ih =>
    exact isUnitaryMat_mul ih ((line K v x j).truncated_unitary
      (fun X _ => (system K v x j).h_herm X) N 0 1)

lemma far {R : Finset Site} {X : ClOp Λ k} {j : ℕ} (z : ℝ)
    (hs : IsFermSupportedOn R X) (he : IsParityEven X)
    (hdis : ∀ i < j, Disjoint (band Λ v (x i) r N) R) :
    forward K v x N z j * X = X * forward K v x N z j := by
  induction j with
  | zero => simp [forward]
  | succ j ih =>
    obtain ⟨hp, ep⟩ := factor_local K v x N z 0 1 j
    rw [forward, Matrix.mul_assoc, lemma_C_2_part1_disjoint_even_comm _ _ _ _
      (hdis j (by omega)) hp ep hs he, ← Matrix.mul_assoc, ih (fun i hi => hdis i (by omega)),
      Matrix.mul_assoc]

def Spaced (x : ℕ → ℤ) (r N m : ℕ) :=
  ∀ i j, i < j → j < m → x i + 2 * ((r + VerticalSeam.radius r N : ℕ) : ℤ) < x j

variable {m : ℕ} (hg : Spaced x r N m)

include hg in
lemma disjoint (Λ : Finset Site) (v : Bool) {i j : ℕ} (h : i < j) (hj : j < m) :
    Disjoint (band Λ v (x i) r N) (band Λ v (x j) r N) := by
  refine Finset.disjoint_left.mpr fun y ha hb => ?_
  have := hg i j h hj
  have := (Finset.mem_filter.mp ha).2
  have := (Finset.mem_filter.mp hb).2
  omega

include hg in
lemma interior {j : ℕ} (hj : j < m) (X : Finset Site)
    (hx : X ∈ AxisCut.labels (system K v x j) v (x j)) : X ⊆ active Λ v x j := by
  have hn := AxisCut.nonzero _ _ _ _ hx
  refine (isolated K v x j X hn).resolve_right ?_
  obtain ⟨y, hy, ht⟩ := (Finset.mem_filter.mp hx).2.2.2
  refine fun hd => Finset.disjoint_left.mp hd hy ?_
  have h := (system K v x j).h_sub X hn hy
  cases j with
  | zero => exact h
  | succ i =>
    have := hg i (i+1) (by omega) hj
    exact Finset.mem_filter.mpr ⟨h, by omega⟩

lemma costs_nonneg (r : ℕ) {J : ℝ} (hJ : 0 ≤ J) (z ξ : ℝ) : 0 ≤ costs r J z ξ := by
  have h := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num : (-1:ℝ) ≤ 0))
  have hc : 0 ≤ qbpShellCost r J z (lineMomentRate r ξ) :=
    add_nonneg (qbpMoment_nonneg z 0) (mul_nonneg (by norm_num) (qbpMoment_nonneg _ _))
  unfold costs lineMomentBound
  positivity

noncomputable def rate (r : ℕ) (J : ℝ) := 2 * costs r J (1/2) 0

noncomputable def prefactor (r : ℕ) (J : ℝ) :=
  Real.exp (rate r J + 2 * costs r J (1/2) (rate r J))

lemma rate_nonneg (r : ℕ) {J : ℝ} (hJ : 0 ≤ J) : 0 ≤ rate r J :=
  mul_nonneg zero_le_two (costs_nonneg r hJ _ _)

lemma prefactor_ge (r : ℕ) {J : ℝ} (hJ : 0 ≤ J) : 1 ≤ prefactor r J :=
  Real.one_le_exp_iff.mpr (add_nonneg (rate_nonneg r hJ)
    (mul_nonneg zero_le_two (costs_nonneg r hJ _ _)))

include hg in
theorem incoming {j : ℕ} (hj : j < m) :
    Frame (active Λ v x j) (forward K v x N (1/2) j) (back K v x N (1/2) j)
      (prefactor r J) (rate r J) := by
  cases j with
  | zero => exact frame_one (prefactor_ge r K.hJ) (rate_nonneg r K.hJ)
  | succ j =>
    have h := (line K v x j).continuous_truncated (1/2) N
    have hp := factor_local K v x N (1/2) 0 1 j
    have ht := inverse K v x N (1/2) j
    refine frame_near ht.2 ht.1 (timeOrderedExp_mul_inv h 0 1)
      (timeOrderedExp_inv_mul h 0 1) (far K v x N (1/2) hp.1 hp.2 ?_) ?_ ?_
    · intro i hi
      exact disjoint x N hg Λ v hi (by omega)
    · intro X hs he
      refine far K v x N (1/2) hs he fun i hlt => Finset.disjoint_left.mpr ?_
      intro y hy hz
      have := (Finset.mem_filter.mp hy).2
      have hz' : x j < coord v y := (Finset.mem_filter.mp hz).2
      have := hg i j hlt (by omega)
      omega
    · intro c n X hs he
      have hb := old_line (line K v x j) (1/2) N c n X hs he
      dsimp only at hb
      rw [show (line K v x j).intervalCost (1/2) = costs r J (1/2) from
        AxisCut.uniform_cost _ _ _ _] at hb
      exact hb

noncomputable def thermal (H : ClOp Λ k) := matExp ((-(1/2 : ℝ) : ℂ) • H)

noncomputable def left (j : ℕ) :=
  forward K v x N 0 j * thermal (system K v x j).H

noncomputable def state (j : ℕ) :=
  left K v x N j * (forward K v x N (1/2) j)ᴴ

noncomputable def error (lam : ℝ) (j : ℕ) :=
  let A := line K v x j
  A.truncCost 0 1 0 lam N + A.truncCost (1/2) (prefactor r J) (rate r J) lam N

lemma nonneg (lam : ℝ) (j : ℕ) : 0 ≤ error K v x N lam j := by
  have hh : 0 ≤ (line K v x j).totalStrength := Finset.sum_nonneg fun _ _ => opNorm_nonneg _
  have hc := zero_le_one.trans (prefactor_ge r K.hJ)
  exact add_nonneg (mul_nonneg (mul_nonneg
    ((line K v x j).deletionCost_nonneg _ zero_le_one _ _) hh) (Real.exp_pos _).le)
    (mul_nonneg (mul_nonneg
    ((line K v x j).deletionCost_nonneg _ hc _ _) hh) (Real.exp_pos _).le)

include hg in
theorem chain {lam : ℝ} (hlam : 0 ≤ lam) :
    CutAmplitude.hs (state K v x N m - thermal K.H) ≤
      (Real.exp (∑ j ∈ Finset.range m, error K v x N lam j) - 1) *
        CutAmplitude.hs (thermal K.H) := by
  have h₀ : state K v x N 0 = thermal K.H := by simp [state,left,forward,system]
  rw [← h₀]
  refine CutAmplitude.amplitude_chain (state K v x N) _ m (fun j _ => nonneg _ _ _ _ _ j) ?_
  intro j hj
  have h := axis_step (system K v x j) (isolated K v x j) v (x j) (interior K v x N hg hj)
    (zero_le_one.trans (prefactor_ge r K.hJ)) (rate_nonneg r K.hJ) hlam N
    (unitary K v x N j) (incoming K v x N hg hj)
  unfold state left
  rw [forward, forward, Matrix.conjTranspose_mul, ← Matrix.mul_assoc _ _ (forward K v x N (1/2) j)ᴴ]
  exact h

lemma by_range (z : ℝ) (j : ℕ) :
    (List.range j).foldr (fun i acc => factor K v x N z 0 1 i * acc) 1 =
      forward K v x N z j := by
  let f := factor K v x N z 0 1
  have fold (l : List ℕ) : l.foldr (fun i acc => f i * acc) 1 = (l.map f).prod := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.foldr_cons,List.map_cons,List.prod_cons,ih]
  rw [fold]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih,
      List.map_singleton, List.prod_singleton, forward]

include hg in
/-- The chronological product agrees with the order used by the
tensor product over the entire finite type of boundaries. -/
theorem by_univ (z : ℝ) :
    LegProduct.prod (fun i : Fin m => factor K v x N z 0 1 i.val) Finset.univ.toList =
      forward K v x N z m := by
  let l := (Finset.univ : Finset (Fin m)).toList
  have hperm : (List.range m).Perm (l.map Fin.val) := by
    apply (List.perm_ext_iff_of_nodup List.nodup_range
      ((Finset.nodup_toList _).map Fin.val_injective)).mpr
    intro i
    rw [List.mem_range, List.mem_map]
    exact ⟨fun hi => ⟨⟨i,hi⟩, Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩,
      by rintro ⟨i,_,rfl⟩; exact i.isLt⟩
  have hcomm (i) (hi : i ∈ List.range m) (j) (hj : j ∈ List.range m) :
      factor K v x N z 0 1 i * factor K v x N z 0 1 j =
      factor K v x N z 0 1 j * factor K v x N z 0 1 i := by
    by_cases h : i = j
    · rw [h]
    have hd : Disjoint (band Λ v (x i) r N) (band Λ v (x j) r N) := by
      rcases lt_or_gt_of_ne h with hlt|hlt
      · exact disjoint x N hg Λ v hlt (List.mem_range.mp hj)
      · exact (disjoint x N hg Λ v hlt (List.mem_range.mp hi)).symm
    obtain ⟨hs,he⟩ := factor_local K v x N z 0 1 i
    obtain ⟨hs',he'⟩ := factor_local K v x N z 0 1 j
    exact lemma_C_2_part1_disjoint_even_comm _ _ _ _ hd hs he hs' he'
  rw [← by_range, foldr_mul_perm_b1 _ hperm hcomm, List.foldr_map]
  rfl

end StripCuts

end PerturbedThermalTriviality
