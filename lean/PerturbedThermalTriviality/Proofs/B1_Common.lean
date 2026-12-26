-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.MatrixBasics
public import PerturbedThermalTriviality.Proofs.B1_Polymer
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Shared spin-algebra, commuting-factor polymer, and multi-algebra `[BV05]` infrastructure for Theorem B1

Provides the shared building blocks for both Part (b) (`B1_PartB.lean`) and Part (a) (`B1_PartA.lean`):
1. Lattice metric & diameter bounds (`linfDiam_connected_le`, `linfDiam_ball3_le`).
2. Matrix Loewner order, commuting `PosSemidef` products, `matExp` bounds, `traceNorm` renormalization bound,
   and unitary extension of isometries (`exists_unitary_extending_isometry`).
3. `SpinSupportedOn`, `embedSpinOp`, `restrictSpinOp`, and `partialTraceSpin` calculus.
4. Commuting-factor polymer decomposition (`b1_commuting_factor_decomposition`) uniting
   `b1_dyson_polymer_activities` and `b1_polymer_expansion_engine_exact`.
5. Successive `[BV05]` decomposition for `r` pairwise-commuting `*`-subalgebras
   (`bv05_multi_commuting_algebras`).
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-! ## 1. Lattice metric and diameter bounds -/

lemma linfDist_symm_b1 (x y : Site) : linfDist x y = linfDist y x := by
  simp only [linfDist]
  rw [← Int.natAbs_neg (x.1 - y.1), ← Int.natAbs_neg (x.2 - y.2)]
  simp

lemma linfDist_self_b1 (x : Site) : linfDist x x = 0 := by
  simp [linfDist]

lemma linfDist_triangle_b1 (x y z : Site) : linfDist x z ≤ linfDist x y + linfDist y z := by
  simp only [linfDist, max_le_iff]
  have h1 : (x.1 - z.1).natAbs ≤ (x.1 - y.1).natAbs + (y.1 - z.1).natAbs := by
    have := Int.natAbs_add_le (x.1 - y.1) (y.1 - z.1)
    rwa [sub_add_sub_cancel] at this
  have h2 : (x.2 - z.2).natAbs ≤ (x.2 - y.2).natAbs + (y.2 - z.2).natAbs := by
    have := Int.natAbs_add_le (x.2 - y.2) (y.2 - z.2)
    rwa [sub_add_sub_cancel] at this
  exact ⟨le_trans h1 (Nat.add_le_add (le_max_left _ _) (le_max_left _ _)),
    le_trans h2 (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))⟩

lemma l1Dist_le_two_mul_linfDist (x y : Site) : l1Dist x y ≤ 2 * linfDist x y := by
  simp only [l1Dist, linfDist]
  omega

lemma linfDist_le_l1Dist (x y : Site) : linfDist x y ≤ l1Dist x y := by
  simp only [l1Dist, linfDist]
  omega

lemma linfDist_le_linfDiam {Y : Finset Site} {x y : Site} (hx : x ∈ Y) (hy : y ∈ Y) :
    linfDist x y ≤ linfDiam Y :=
  le_trans (Finset.le_sup (f := fun w => linfDist x w) hy)
    (Finset.le_sup (f := fun t => Y.sup fun w => linfDist t w) hx)

lemma linfDiam_le_iff {Y : Finset Site} {d : ℕ} :
    linfDiam Y ≤ d ↔ ∀ x ∈ Y, ∀ y ∈ Y, linfDist x y ≤ d := by
  simp [linfDiam, Finset.sup_le_iff]

/-- In a `6R`-connected set `P`, any two points are at `ℓ∞`-distance at most `6 * R * (|P| - 1)`. -/
lemma linfDist_le_of_isB1Connected {R : ℕ} {P : Finset Site}
    (hconn : IsB1Connected R P) :
    ∀ x ∈ P, ∀ y ∈ P, linfDist x y ≤ 6 * R * (P.card - 1) := by
  classical
  intro x hx
  -- BFS layers from `x` inside `P`
  let adj : Site → Site → Prop := fun u v => u ∈ P ∧ v ∈ P ∧ linfDist u v ≤ 6 * R
  let reach : ℕ → Finset Site := fun k =>
    Nat.rec {x} (fun _ S => S ∪ P.filter fun v => ∃ u ∈ S, linfDist u v ≤ 6 * R) k
  have hreach_sub : ∀ k, reach k ⊆ P := by
    intro k
    induction k with
    | zero => exact Finset.singleton_subset_iff.mpr hx
    | succ k ih =>
      exact Finset.union_subset ih (Finset.filter_subset _ _)
  have hreach_mono : ∀ k, reach k ⊆ reach (k + 1) := fun k => Finset.subset_union_left
  have hreach_dist : ∀ k, ∀ y ∈ reach k, linfDist x y ≤ 6 * R * k := by
    intro k
    induction k with
    | zero =>
      intro y hy
      have hyx : y = x := Finset.mem_singleton.mp hy
      subst hyx; simp [linfDist_self_b1]
    | succ k ih =>
      intro y hy
      rcases Finset.mem_union.mp hy with hyk | hynew
      · exact le_trans (ih y hyk) (Nat.mul_le_mul_left _ (Nat.le_succ k))
      · obtain ⟨_, u, hu, huy⟩ := Finset.mem_filter.mp hynew
        calc linfDist x y ≤ linfDist x u + linfDist u y := linfDist_triangle_b1 x u y
          _ ≤ 6 * R * k + 6 * R := Nat.add_le_add (ih u hu) huy
          _ = 6 * R * (k + 1) := by ring
  have hreach_ne : ∀ k, (reach k).Nonempty := by
    intro k
    induction k with
    | zero => exact ⟨x, Finset.mem_singleton_self x⟩
    | succ k' ih => exact ih.mono (hreach_mono k')
  have hstep : ∀ k, reach k ≠ P → (reach k).card < (reach (k + 1)).card := by
    intro k hne
    have hsub := hreach_sub k
    have hssub : (P \ reach k).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hPs
      exact hne (Finset.Subset.antisymm hsub hPs)
    have hkne : (reach k).Nonempty := hreach_ne k
    have hPsplit : P = reach k ∪ (P \ reach k) := (Finset.union_sdiff_of_subset hsub).symm
    obtain ⟨u, hu, v, hv, huv⟩ := hconn.2 (reach k) (P \ reach k) hkne hssub hPsplit Finset.disjoint_sdiff
    have hvP : v ∈ P := (Finset.mem_sdiff.mp hv).1
    have hvnot : v ∉ reach k := (Finset.mem_sdiff.mp hv).2
    have hvnext : v ∈ reach (k + 1) :=
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvP, u, hu, huv⟩)
    exact Finset.card_lt_card ⟨hreach_mono k, fun h => hvnot (h hvnext)⟩
  have hcard_ge : ∀ k, (reach k = P) ∨ k + 1 ≤ (reach k).card := by
    intro k
    induction k with
    | zero => right; simp [reach]
    | succ k ih =>
      rcases ih with heq | hle
      · exact Or.inl (Finset.Subset.antisymm (hreach_sub (k + 1)) (heq ▸ hreach_mono k))
      · rcases Classical.em (reach k = P) with heq | hne
        · exact Or.inl (Finset.Subset.antisymm (hreach_sub (k + 1)) (heq ▸ hreach_mono k))
        · refine Or.inr ?_
          have hlt := hstep k hne
          omega
  have hall : reach (P.card - 1) = P := by
    rcases hcard_ge (P.card - 1) with heq | hle
    · exact heq
    · have hpos : 1 ≤ P.card := Finset.card_pos.mpr hconn.1
      have hcard_eq : (reach (P.card - 1)).card = P.card :=
        le_antisymm (Finset.card_le_card (hreach_sub _)) (by omega)
      exact Finset.eq_of_subset_of_card_le (hreach_sub _) hcard_eq.ge
  intro y hy
  exact hreach_dist (P.card - 1) y (hall.symm ▸ hy)

lemma linfDiam_connected_le {R : ℕ} {P : Finset Site} (hconn : IsB1Connected R P) :
    linfDiam P ≤ 6 * R * (P.card - 1) :=
  linfDiam_le_iff.mpr (linfDist_le_of_isB1Connected hconn)

/-- The `3R`-enlargement of a `6R`-connected polymer `P` has `ℓ∞`-diameter at most `6 * R * |P|`. -/
lemma linfDiam_ball3_le (Λ : Finset Site) {R : ℕ} {P : Finset Site} (hconn : IsB1Connected R P) :
    linfDiam (P.biUnion fun x => linfBall Λ (3 * R) x) ≤ 6 * R * P.card := by
  rw [linfDiam_le_iff]
  intro u hu v hv
  obtain ⟨x, hxP, hux⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨y, hyP, hvy⟩ := Finset.mem_biUnion.mp hv
  have h1 : linfDist x u ≤ 3 * R := (Finset.mem_filter.mp hux).2
  have h2 : linfDist y v ≤ 3 * R := (Finset.mem_filter.mp hvy).2
  have h3 : linfDist x y ≤ 6 * R * (P.card - 1) := linfDist_le_of_isB1Connected hconn x hxP y hyP
  have hpos : 1 ≤ P.card := Finset.card_pos.mpr hconn.1
  calc linfDist u v ≤ linfDist u x + linfDist x v := linfDist_triangle_b1 u x v
    _ ≤ linfDist u x + (linfDist x y + linfDist y v) := Nat.add_le_add_left (linfDist_triangle_b1 x y v) _
    _ = linfDist x u + linfDist x y + linfDist y v := by rw [linfDist_symm_b1 u x]; omega
    _ ≤ 3 * R + 6 * R * (P.card - 1) + 3 * R := by omega
    _ = 6 * R * P.card := by
        have : P.card = (P.card - 1) + 1 := (Nat.sub_add_cancel hpos).symm
        conv_rhs => rw [this]
        ring

lemma nat_sq_le_four_pow (s : ℕ) : (s : ℝ) ^ 2 ≤ (4 : ℝ) ^ s := by
  induction s with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : ((m + 2 : ℕ) : ℝ) ^ 2 ≤ 4 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      calc ((m + 2 : ℕ) : ℝ) ^ 2 ≤ 4 * ((m + 1 : ℕ) : ℝ) ^ 2 := h1
        _ ≤ 4 * (4 : ℝ) ^ (m + 1) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (4 : ℝ) ^ (m + 2) := by ring

lemma b1ParamA_pos_b1 (R : ℕ) : 0 < b1ParamA R := by
  unfold b1ParamA
  positivity

lemma b1ParamA_mul_D_b1 (R : ℕ) :
    ((12 * R + 1 : ℕ) : ℝ) ^ 2 * b1ParamA R = (10 : ℝ) ^ (-12 : ℤ) := by
  unfold b1ParamA
  have hne : (((12 * R + 1 : ℕ) : ℝ) ^ 2) ≠ 0 := by positivity
  field_simp [hne]

/-! ## 2. Commuting `foldr` products, Loewner order, `matExp`, `traceNorm`, and unitary extension -/

lemma complex_ofReal_nonneg_b1 {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨by simpa using hr, by simp⟩

lemma loewnerLe_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A₁ B₁ A₂ B₂ : Matrix ι ι ℂ}
    (h1 : loewnerLe A₁ B₁) (h2 : loewnerLe A₂ B₂) :
    loewnerLe (A₁ + A₂) (B₁ + B₂) := by
  unfold loewnerLe at *
  have h : (B₁ + B₂) - (A₁ + A₂) = (B₁ - A₁) + (B₂ - A₂) := by abel
  rw [h]
  exact h1.add h2

lemma loewnerLe_sum {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f g : α → Matrix ι ι ℂ)
    (h : ∀ x ∈ s, loewnerLe (f x) (g x)) :
    loewnerLe (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [loewnerLe_refl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact loewnerLe_add (h a (Finset.mem_insert_self a s))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

lemma loewnerLe_smul_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} {c : ℝ} (hc : 0 ≤ c) (h : loewnerLe A B) :
    loewnerLe ((c : ℂ) • A) ((c : ℂ) • B) := by
  unfold loewnerLe at *
  rw [← smul_sub]
  exact h.smul (complex_ofReal_nonneg_b1 hc)

lemma loewnerLe_smul_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {c₁ c₂ : ℝ} (hA : A.PosSemidef) (hc : c₁ ≤ c₂) :
    loewnerLe ((c₁ : ℂ) • A) ((c₂ : ℂ) • A) := by
  unfold loewnerLe
  rw [← sub_smul]
  have hsub : (c₂ : ℂ) - (c₁ : ℂ) = ((c₂ - c₁ : ℝ) : ℂ) := by push_cast; ring
  rw [hsub]
  exact hA.smul (complex_ofReal_nonneg_b1 (sub_nonneg.mpr hc))

lemma posSemidef_sum_b1 {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → Matrix ι ι ℂ) (hf : ∀ x ∈ s, (f x).PosSemidef) :
    (∑ x ∈ s, f x).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma loewnerLe_sub_sum_subset {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {s t : Finset α} (hst : s ⊆ t) (f : α → Matrix ι ι ℂ)
    (hf : ∀ x ∈ t, (f x).PosSemidef) :
    loewnerLe (∑ x ∈ s, f x) (∑ x ∈ t, f x) := by
  classical
  unfold loewnerLe
  have hsplit : ∑ x ∈ t, f x = ∑ x ∈ s, f x + ∑ x ∈ t \ s, f x := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hst]
  rw [hsplit, add_sub_cancel_left]
  exact posSemidef_sum_b1 _ _ fun x hx => hf x (Finset.mem_sdiff.mp hx).1

lemma posSemidef_mul_comm_b1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hcomm : A * B = B * A) :
    (A * B).PosSemidef := by
  let hHB := hB.isHermitian
  let U : Matrix ι ι ℂ := (hHB.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hHB.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hHB.eigenvectorUnitary.2
  have hspec : B = U * Matrix.diagonal (RCLike.ofReal ∘ hHB.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hHB.spectral_theorem
  let d : ι → ℂ := fun i => (Real.sqrt (hHB.eigenvalues i) : ℂ)
  let R : Matrix ι ι ℂ := U * Matrix.diagonal d * Uᴴ
  have hRherm : R.IsHermitian := by
    simp only [R, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [d]
    · simp [hij]
  have hRR : R * R = B := by
    calc R * R = U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal d * Uᴴ := by
            simp only [R, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᴴ := by
            rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hHB.eigenvalues) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_apply_eq, d, Function.comp_apply,
                RCLike.ofReal_eq_complex_ofReal]
              norm_cast
              exact Real.mul_self_sqrt (hB.eigenvalues_nonneg i)
            · simp [hij]
      _ = B := hspec.symm
  let A' : Matrix ι ι ℂ := Uᴴ * A * U
  have hA'D : A' * Matrix.diagonal (RCLike.ofReal ∘ hHB.eigenvalues) =
      Matrix.diagonal (RCLike.ofReal ∘ hHB.eigenvalues) * A' := by
    calc A' * Matrix.diagonal (RCLike.ofReal ∘ hHB.eigenvalues)
        = Uᴴ * A * (U * Matrix.diagonal (RCLike.ofReal ∘ hHB.eigenvalues) * Uᴴ) * U := by
            simp only [A', Matrix.mul_assoc]; rw [hU'U, Matrix.mul_one]
      _ = Uᴴ * (A * B) * U := by rw [← hspec]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (B * A) * U := by rw [hcomm]
      _ = Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ hHB.eigenvalues) * Uᴴ) * A * U := by
            conv_lhs => rw [hspec]
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ hHB.eigenvalues) * A' := by
            simp only [A', Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul]
  have hA'd : A' * Matrix.diagonal d = Matrix.diagonal d * A' := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hij := congrFun (congrFun hA'D i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal] at hij
    by_cases heq : hHB.eigenvalues i = hHB.eigenvalues j
    · simp only [d, heq, mul_comm]
    · have hsub : ((hHB.eigenvalues j : ℂ) - (hHB.eigenvalues i : ℂ)) * A' i j = 0 := by
        linear_combination hij
      have hne : ((hHB.eigenvalues j : ℂ) - (hHB.eigenvalues i : ℂ)) ≠ 0 := by
        intro h0; exact heq (Complex.ofReal_injective (sub_eq_zero.mp h0).symm)
      simp [(mul_eq_zero.mp hsub).resolve_left hne]
  have hAR : A * R = R * A := by
    calc A * R = (U * Uᴴ) * A * (U * Matrix.diagonal d * Uᴴ) := by rw [hUU, Matrix.one_mul]
      _ = U * (A' * Matrix.diagonal d) * Uᴴ := by simp only [A', Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * A') * Uᴴ := by rw [hA'd]
      _ = (U * Matrix.diagonal d * Uᴴ) * A * (U * Uᴴ) := by simp only [A', Matrix.mul_assoc]
      _ = R * A := by rw [hUU, Matrix.mul_one]
  have heq : A * B = Rᴴ * A * R := by
    rw [hRherm.eq, ← hRR, ← Matrix.mul_assoc, hAR, Matrix.mul_assoc]
  rw [heq]
  exact hA.conjTranspose_mul_mul_same R

lemma loewnerLe_mul_comm_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C : Matrix ι ι ℂ} (hAB : loewnerLe A B) (hC : C.PosSemidef)
    (hAC : A * C = C * A) (hBC : B * C = C * B) :
    loewnerLe (A * C) (B * C) := by
  unfold loewnerLe at *
  rw [← Matrix.sub_mul]
  exact posSemidef_mul_comm_b1 hAB hC (by rw [Matrix.sub_mul, Matrix.mul_sub, hBC, hAC])

lemma foldr_mul_perm_b1 {α M : Type*} [Monoid M] (f : α → M)
    {l₁ l₂ : List α} (hperm : l₁.Perm l₂)
    (hcomm : ∀ x ∈ l₁, ∀ y ∈ l₁, f x * f y = f y * f x) :
    l₁.foldr (fun x acc => f x * acc) 1 = l₂.foldr (fun x acc => f x * acc) 1 := by
  induction hperm with
  | nil => rfl
  | @cons x l₁ l₂ _ ih =>
    simp only [List.foldr_cons]
    congr 1
    exact ih fun a ha b hb => hcomm a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)
  | @swap x y l =>
    simp only [List.foldr_cons, ← mul_assoc]
    congr 1
    exact hcomm y (List.mem_cons_self ..) x (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  | @trans l₁ l₂ l₃ h12 h23 ih1 ih2 =>
    have hcomm2 : ∀ a ∈ l₂, ∀ b ∈ l₂, f a * f b = f b * f a :=
      fun a ha b hb => hcomm a (h12.mem_iff.mpr ha) b (h12.mem_iff.mpr hb)
    exact (ih1 hcomm).trans (ih2 hcomm2)

lemma foldr_mul_comm_left_b1 {α M : Type*} [Monoid M] (f : α → M)
    (l : List α) (A : M) (hcomm : ∀ x ∈ l, A * f x = f x * A) :
    A * l.foldr (fun x acc => f x * acc) 1 = l.foldr (fun x acc => f x * acc) 1 * A := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [← mul_assoc, hcomm x (List.mem_cons_self ..), mul_assoc,
      ih (fun y hy => hcomm y (List.mem_cons_of_mem x hy)), ← mul_assoc]

lemma foldr_mul_congr_b1 {α M : Type*} [Monoid M] (f g : α → M)
    (l : List α) (h : ∀ x ∈ l, f x = g x) :
    l.foldr (fun x acc => f x * acc) 1 = l.foldr (fun x acc => g x * acc) 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, h x (List.mem_cons_self ..),
      ih fun y hy => h y (List.mem_cons_of_mem x hy)]

lemma finset_foldr_insert_b1 {α M : Type*} [DecidableEq α] [Monoid M] (f : α → M)
    {a : α} {s : Finset α} (ha : a ∉ s)
    (hcomm : ∀ x ∈ insert a s, ∀ y ∈ insert a s, f x * f y = f y * f x) :
    (insert a s).toList.foldr (fun x acc => f x * acc) 1 =
      f a * s.toList.foldr (fun x acc => f x * acc) 1 := by
  have hperm := Finset.toList_insert ha
  rw [foldr_mul_perm_b1 f hperm]
  · rfl
  · intro x hx y hy
    exact hcomm x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy)

lemma finset_foldr_union_b1 {α M : Type*} [DecidableEq α] [Monoid M] (f : α → M)
    {s t : Finset α} (hdisj : Disjoint s t)
    (hcomm : ∀ x ∈ s ∪ t, ∀ y ∈ s ∪ t, f x * f y = f y * f x) :
    (s ∪ t).toList.foldr (fun x acc => f x * acc) 1 =
      s.toList.foldr (fun x acc => f x * acc) 1 * t.toList.foldr (fun x acc => f x * acc) 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj' : Disjoint s t := Disjoint.mono_left (Finset.subset_insert a s) hdisj
    have ha_not : a ∉ s ∪ t := by
      rw [Finset.mem_union]; push Not
      exact ⟨ha, Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a s)⟩
    rw [Finset.insert_union, finset_foldr_insert_b1 f ha_not]
    · rw [finset_foldr_insert_b1 f ha]
      · rw [ih hdisj' (fun x hx y hy => hcomm x (by rw [Finset.insert_union]; exact Finset.mem_insert_of_mem hx)
          y (by rw [Finset.insert_union]; exact Finset.mem_insert_of_mem hy)), mul_assoc]
      · intro x hx y hy
        exact hcomm x (Finset.mem_union_left t hx) y (Finset.mem_union_left t hy)
    · intro x hx y hy
      rw [← Finset.insert_union] at hx hy
      exact hcomm x hx y hy

lemma finset_foldr_biUnion_b1 {α β M : Type*} [DecidableEq α] [DecidableEq β] [Monoid M]
    (f : β → M) (s : Finset α) (g : α → Finset β)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (g a) (g b))
    (hcomm : ∀ x ∈ s.biUnion g, ∀ y ∈ s.biUnion g, f x * f y = f y * f x) :
    (s.biUnion g).toList.foldr (fun x acc => f x * acc) 1 =
      s.toList.foldr (fun a acc => (g a).toList.foldr (fun x acc' => f x * acc') 1 * acc) 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj_as : Disjoint (g a) (s.biUnion g) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun hab => ha (hab ▸ hb))
    rw [Finset.biUnion_insert, finset_foldr_union_b1 f hdisj_as]
    · rw [ih
        (fun x hx y hy hxy => hdisj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
        (fun x hx y hy => hcomm x (Finset.mem_biUnion.mpr (by
          obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
          exact ⟨b, Finset.mem_insert_of_mem hb, hxb⟩)) y (Finset.mem_biUnion.mpr (by
          obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.mp hy
          exact ⟨b, Finset.mem_insert_of_mem hb, hyb⟩)))]
      rw [finset_foldr_insert_b1 (fun a => (g a).toList.foldr (fun x acc' => f x * acc') 1) ha]
      intro a₁ ha₁ a₂ ha₂
      apply foldr_mul_comm_left_b1
      intro y hy
      symm
      apply foldr_mul_comm_left_b1
      intro x hx
      exact (hcomm x (Finset.mem_biUnion.mpr ⟨a₁, ha₁, Finset.mem_toList.mp hx⟩)
        y (Finset.mem_biUnion.mpr ⟨a₂, ha₂, Finset.mem_toList.mp hy⟩)).symm
    · intro x hx y hy
      rw [← Finset.biUnion_insert] at hx hy
      exact hcomm x hx y hy

lemma finset_foldr_smul_b1 {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (c : α → ℂ) (f : α → Matrix ι ι ℂ) (l : List α) :
    l.foldr (fun x acc => (c x • f x) * acc) 1 =
      (l.map c).prod • l.foldr (fun x acc => f x * acc) 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    rw [Matrix.smul_mul, ih, Matrix.mul_smul, smul_smul]

lemma posSemidef_foldr_mul_b1 {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : α → Matrix ι ι ℂ) (l : List α)
    (hpos : ∀ x ∈ l, (f x).PosSemidef)
    (hcomm : ∀ x ∈ l, ∀ y ∈ l, f x * f y = f y * f x) :
    (l.foldr (fun x acc => f x * acc) 1).PosSemidef := by
  induction l with
  | nil => exact Matrix.PosSemidef.one
  | cons x xs ih =>
    simp only [List.foldr_cons]
    have hxs := ih (fun y hy => hpos y (List.mem_cons_of_mem x hy))
      (fun a ha b hb => hcomm a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
    have hc := foldr_mul_comm_left_b1 f xs (f x)
      (fun y hy => hcomm x (List.mem_cons_self ..) y (List.mem_cons_of_mem x hy))
    exact posSemidef_mul_comm_b1 (hpos x (List.mem_cons_self ..)) hxs hc

lemma loewnerLe_foldr_mul_b1 {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : α → Matrix ι ι ℂ) (l : List α)
    (hf : ∀ x ∈ l, (f x).PosSemidef)
    (hg : ∀ x ∈ l, (g x).PosSemidef)
    (hle : ∀ x ∈ l, loewnerLe (f x) (g x))
    (hff : ∀ x ∈ l, ∀ y ∈ l, f x * f y = f y * f x)
    (hgg : ∀ x ∈ l, ∀ y ∈ l, g x * g y = g y * g x)
    (hfg : ∀ x ∈ l, ∀ y ∈ l, f x * g y = g y * f x) :
    loewnerLe (l.foldr (fun x acc => f x * acc) 1) (l.foldr (fun x acc => g x * acc) 1) := by
  induction l with
  | nil => exact loewnerLe_refl 1
  | cons x xs ih =>
    simp only [List.foldr_cons]
    have hih := ih
      (fun y hy => hf y (List.mem_cons_of_mem x hy))
      (fun y hy => hg y (List.mem_cons_of_mem x hy))
      (fun y hy => hle y (List.mem_cons_of_mem x hy))
      (fun a ha b hb => hff a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
      (fun a ha b hb => hgg a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
      (fun a ha b hb => hfg a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
    have hfxs := posSemidef_foldr_mul_b1 f xs
      (fun y hy => hf y (List.mem_cons_of_mem x hy))
      (fun a ha b hb => hff a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
    have hgx := hg x (List.mem_cons_self ..)
    have hc1 := foldr_mul_comm_left_b1 f xs (f x)
      (fun y hy => hff x (List.mem_cons_self ..) y (List.mem_cons_of_mem x hy))
    have hc2 := foldr_mul_comm_left_b1 f xs (g x)
      (fun y hy => (hfg y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..)).symm)
    have hstep1 : loewnerLe (f x * xs.foldr (fun y acc => f y * acc) 1)
        (g x * xs.foldr (fun y acc => f y * acc) 1) :=
      loewnerLe_mul_comm_right (hle x (List.mem_cons_self ..)) hfxs hc1 hc2
    have hc3 := foldr_mul_comm_left_b1 g xs (g x)
      (fun y hy => hgg x (List.mem_cons_self ..) y (List.mem_cons_of_mem x hy))
    have hstep2 : loewnerLe (g x * xs.foldr (fun y acc => f y * acc) 1)
        (g x * xs.foldr (fun y acc => g y * acc) 1) := by
      rw [hc2, hc3]
      exact loewnerLe_mul_comm_right hih hgx hc2.symm hc3.symm
    exact loewnerLe_trans hstep1 hstep2

lemma isUnitaryMat_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitaryMat U) : U * Uᴴ = 1 := by
  have hdet : IsUnit U.det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one
    (by rw [← Matrix.det_mul, hU, Matrix.det_one]))
  have hinv : Uᴴ = U⁻¹ := by
    calc Uᴴ = Uᴴ * (U * U⁻¹) := by rw [Matrix.mul_nonsing_inv U hdet, Matrix.mul_one]
      _ = (Uᴴ * U) * U⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = U⁻¹ := by rw [hU, Matrix.one_mul]
  rw [hinv, Matrix.mul_nonsing_inv U hdet]

lemma matExp_add_comm_b1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : A * B = B * A) :
    matExp (A + B) = matExp A * matExp B :=
  Matrix.exp_add_of_commute A B h

lemma matExp_smul_add_b1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℂ) (A : Matrix ι ι ℂ) :
    matExp ((a + b) • A) = matExp (a • A) * matExp (b • A) := by
  rw [add_smul]
  apply matExp_add_comm_b1
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_comm]

lemma matExp_comm_of_comm_b1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : A * B = B * A) :
    matExp A * matExp B = matExp B * matExp A := by
  rw [← matExp_add_comm_b1 h, add_comm, matExp_add_comm_b1 h.symm]

lemma matExp_comm_left_of_comm_b1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : A * B = B * A) :
    A * matExp B = matExp B * A := by
  unfold matExp
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • B ^ n) :=
    NormedSpace.expSeries_summable' B
  have hpow : ∀ n : ℕ, A * B ^ n = B ^ n * A := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc]
  have hL : A * ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • B ^ n =
      ∑' n : ℕ, A * (((n.factorial : ℂ)⁻¹) • B ^ n) :=
    (ContinuousLinearMap.mul ℂ (Matrix ι ι ℂ) A).map_tsum hsum
  have hR : (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • B ^ n) * A =
      ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • B ^ n) * A :=
    ((ContinuousLinearMap.mul ℂ (Matrix ι ι ℂ)).flip A).map_tsum hsum
  rw [hL, hR]
  congr 1; ext n
  rw [Matrix.mul_smul, Matrix.smul_mul, hpow n]

lemma matExp_conjTranspose_b1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : (matExp A)ᴴ = matExp Aᴴ := by
  unfold matExp
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  dsimp only
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • A ^ n) :=
    NormedSpace.expSeries_summable' A
  have hcont : Continuous (fun M : Matrix ι ι ℂ => Mᴴ) := continuous_star
  have hmap : (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • A ^ n)ᴴ =
      ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • A ^ n)ᴴ := by
    have h1 := hsum.hasSum
    have h2 : HasSum (fun n : ℕ => (((n.factorial : ℂ)⁻¹) • A ^ n)ᴴ)
        (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • A ^ n)ᴴ :=
      h1.map (starAddEquiv : Matrix ι ι ℂ ≃+ Matrix ι ι ℂ) hcont
    exact h2.tsum_eq.symm
  rw [hmap]
  congr 1; ext n
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_pow]
  congr 1
  simp [RCLike.star_def]

lemma matExp_real_smul_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (matExp ((t : ℂ) • H)).IsHermitian := by
  rw [Matrix.IsHermitian, matExp_conjTranspose_b1, Matrix.conjTranspose_smul, hH.eq]
  simp [RCLike.star_def]

lemma matExp_real_smul_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (matExp ((t : ℂ) • H)).PosDef := by
  let R := matExp (((t / 2 : ℝ) : ℂ) • H)
  have hRherm : R.IsHermitian := matExp_real_smul_isHermitian hH (t / 2)
  have hRR : Rᴴ * R = matExp ((t : ℂ) • H) := by
    rw [hRherm.eq, ← matExp_smul_add_b1]
    congr 2; push_cast; ring
  have hRinv : matExp (((-t / 2 : ℝ) : ℂ) • H) * R = 1 := by
    rw [← matExp_smul_add_b1]
    have h0 : (((-t / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ)) = 0 := by push_cast; ring
    rw [h0, zero_smul]; exact NormedSpace.exp_zero
  rw [← hRR, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [hRR]; exact matExp_real_smul_isHermitian hH t, fun v hv => ?_⟩
  have hRv_ne : R *ᵥ v ≠ 0 := by
    intro h0; apply hv
    calc v = (1 : Matrix ι ι ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (matExp (((-t / 2 : ℝ) : ℂ) • H) * R) *ᵥ v := by rw [hRinv]
      _ = matExp (((-t / 2 : ℝ) : ℂ) • H) *ᵥ (R *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have h1 : star v ⬝ᵥ ((Rᴴ * R) *ᵥ v) = star (R *ᵥ v) ⬝ᵥ (R *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  rw [h1]
  have h2 : star (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = ∑ i : ι, ((‖(R *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    apply Finset.sum_congr rfl; intro i _
    rw [Complex.conj_mul']; push_cast; rfl
  rw [h2, Complex.pos_iff]
  refine ⟨?_, ?_⟩
  · have hex : ∃ i : ι, (R *ᵥ v) i ≠ 0 := by
      by_contra hall; push Not at hall; exact hRv_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    rw [Complex.re_sum]
    simp only [Complex.ofReal_re]
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  · rw [Complex.im_sum]
    exact (Finset.sum_eq_zero fun i _ => Complex.ofReal_im _).symm

lemma matExp_real_smul_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (matExp ((t : ℂ) • H)).PosSemidef :=
  (matExp_real_smul_posDef hH t).posSemidef

lemma matExp_diagonal_b1 {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    matExp (Matrix.diagonal d) = Matrix.diagonal (fun i => Complex.exp (d i)) := by
  unfold matExp
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  dsimp only
  ext i j
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (Matrix.diagonal d) ^ n) :=
    NormedSpace.expSeries_summable' (Matrix.diagonal d)
  have heval : (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • (Matrix.diagonal d) ^ n) i j =
      ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • (Matrix.diagonal d) ^ n) i j := by
    have hcont : Continuous (fun M : Matrix ι ι ℂ => M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    have hhas := hsum.hasSum.map (AddMonoidHom.mk' (fun M : Matrix ι ι ℂ => M i j)
      (fun _ _ => rfl)) hcont
    exact hhas.tsum_eq.symm
  rw [heval]
  have hpow : ∀ n : ℕ, (Matrix.diagonal d) ^ n = Matrix.diagonal (fun k => d k ^ n) := by
    intro n
    induction n with
    | zero => ext a b; by_cases h : a = b <;> simp [h]
    | succ n ih =>
      rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
      congr 1
  by_cases hij : i = j
  · subst hij
    simp only [hpow, Matrix.smul_apply, Matrix.diagonal_apply_eq]
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  · simp [hpow, hij]

lemma matExp_real_smul_one_b1 {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℝ) :
    matExp ((t : ℂ) • (1 : Matrix ι ι ℂ)) = (Real.exp t : ℂ) • (1 : Matrix ι ι ℂ) := by
  have hdiag : (t : ℂ) • (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ => (t : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, matExp_diagonal_b1]
  ext i j; by_cases h : i = j <;> simp [h, Complex.ofReal_exp]

lemma matExp_sum_comm_b1 {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → Matrix ι ι ℂ)
    (hcomm : ∀ x ∈ s, ∀ y ∈ s, f x * f y = f y * f x) :
    matExp (∑ x ∈ s, f x) = s.toList.foldr (fun x acc => matExp (f x) * acc) 1 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.toList_empty, List.foldr_nil, matExp, NormedSpace.exp_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hcomm_a : f a * ∑ x ∈ s, f x = (∑ x ∈ s, f x) * f a := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x hx
      exact hcomm a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx)
    rw [matExp_add_comm_b1 hcomm_a, ih fun x hx y hy =>
      hcomm x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)]
    rw [finset_foldr_insert_b1 (fun x => matExp (f x)) ha]
    intro x hx y hy
    exact matExp_comm_of_comm_b1 (hcomm x hx y hy)

lemma matExp_conj_unitary_b1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U A : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1) :
    U * matExp A * Uᴴ = matExp (U * A * Uᴴ) := by
  have hU_unit : IsUnit U := ⟨⟨U, Uᴴ, hU, hU'⟩, rfl⟩
  have hU_inv : U⁻¹ = Uᴴ := by
    have hdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU_unit
    calc U⁻¹ = U⁻¹ * (U * Uᴴ) := by rw [hU, Matrix.mul_one]
      _ = (U⁻¹ * U) * Uᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = Uᴴ := by rw [Matrix.nonsing_inv_mul U hdet, Matrix.one_mul]
  rw [← hU_inv]
  unfold matExp
  exact (Matrix.exp_conj U A hU_unit).symm

/-- Spectral Loewner sandwich for `matExp ((-β : ℂ) • H)` when `H` is Hermitian with `opNorm H ≤ M`. -/
lemma matExp_loewner_bounds_b1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {β M : ℝ}
    (hH : H.IsHermitian) (hβ : 0 ≤ β) (hM : opNorm H ≤ M) :
    loewnerLe ((Real.exp (-β * M) : ℂ) • (1 : Matrix ι ι ℂ)) (matExp ((-β : ℂ) • H)) ∧
    loewnerLe (matExp ((-β : ℂ) • H)) ((Real.exp (β * M) : ℂ) • (1 : Matrix ι ι ℂ)) := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hspec : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have heig_le : ∀ i : ι, |hH.eigenvalues i| ≤ M := by
    intro i
    let v : ι → ℂ := (hH.eigenvectorBasis i : EuclideanSpace ℂ ι)
    have hnorm : ‖(hH.eigenvectorBasis i : EuclideanSpace ℂ ι)‖ = 1 :=
      hH.eigenvectorBasis.orthonormal.1 i
    have hv2 : ∑ k : ι, ‖v k‖ ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis i)
      rw [hnorm, one_pow] at this
      simpa [v] using this.symm
    have hHv : H *ᵥ v = (hH.eigenvalues i : ℂ) • v := by
      simpa [v] using hH.mulVec_eigenvectorBasis i
    have hquad : star v ⬝ᵥ (H *ᵥ v) = (hH.eigenvalues i : ℂ) := by
      rw [hHv, dotProduct_smul, smul_eq_mul]
      have hvv : star v ⬝ᵥ v = 1 := by
        have hsum : star v ⬝ᵥ v = ∑ k : ι, ((‖v k‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Pi.star_apply, RCLike.star_def]
          apply Finset.sum_congr rfl; intro k _
          rw [Complex.conj_mul']; push_cast; rfl
        rw [hsum, ← Complex.ofReal_sum, hv2]; simp
      rw [hvv, mul_one]
    have hbd := norm_dotProduct_mulVec_le H v
    rw [hquad, hv2, mul_one, Complex.norm_real, Real.norm_eq_abs] at hbd
    exact le_trans hbd hM
  have hexp : matExp ((-β : ℂ) • H) =
      U * Matrix.diagonal (fun i => (Real.exp (-β * hH.eigenvalues i) : ℂ)) * Uᴴ := by
    have h1 : (-β : ℂ) • H = U * Matrix.diagonal (fun i => ((-β * hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [hspec]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      · simp [hij]
    rw [h1, ← matExp_conj_unitary_b1 hUU hU'U, matExp_diagonal_b1]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_exp]
    · simp [hij]
  have hone : (1 : Matrix ι ι ℂ) = U * (1 : Matrix ι ι ℂ) * Uᴴ := by
    rw [Matrix.mul_one, hUU]
  constructor
  · rw [hexp]
    have hdiag : loewnerLe ((Real.exp (-β * M) : ℂ) • (1 : Matrix ι ι ℂ))
        (Matrix.diagonal (fun i => (Real.exp (-β * hH.eigenvalues i) : ℂ))) := by
      rw [loewnerLe]
      have heq : Matrix.diagonal (fun i => (Real.exp (-β * hH.eigenvalues i) : ℂ)) -
          (Real.exp (-β * M) : ℂ) • (1 : Matrix ι ι ℂ) =
          Matrix.diagonal (fun i => ((Real.exp (-β * hH.eigenvalues i) - Real.exp (-β * M) : ℝ) : ℂ)) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [heq, Matrix.posSemidef_diagonal_iff]
      intro i
      apply complex_ofReal_nonneg_b1
      have hi := (abs_le.mp (heig_le i)).2
      have hle : -β * M ≤ -β * hH.eigenvalues i := by nlinarith
      linarith [Real.exp_le_exp.mpr hle]
    have hconj := loewnerLe_conj hdiag Uᴴ
    simpa [Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUU] using hconj
  · rw [hexp]
    have hdiag : loewnerLe (Matrix.diagonal (fun i => (Real.exp (-β * hH.eigenvalues i) : ℂ)))
        ((Real.exp (β * M) : ℂ) • (1 : Matrix ι ι ℂ)) := by
      rw [loewnerLe]
      have heq : (Real.exp (β * M) : ℂ) • (1 : Matrix ι ι ℂ) -
          Matrix.diagonal (fun i => (Real.exp (-β * hH.eigenvalues i) : ℂ)) =
          Matrix.diagonal (fun i => ((Real.exp (β * M) - Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [heq, Matrix.posSemidef_diagonal_iff]
      intro i
      apply complex_ofReal_nonneg_b1
      have hi := (abs_le.mp (heig_le i)).1
      have hle : -β * hH.eigenvalues i ≤ β * M := by nlinarith
      linarith [Real.exp_le_exp.mpr hle]
    have hconj := loewnerLe_conj hdiag Uᴴ
    simpa [Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUU] using hconj

lemma posSemidef_trace_im_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : A.trace.im = 0 := by
  have hH := hA.isHermitian
  rw [Matrix.trace, Complex.im_sum]
  apply Finset.sum_eq_zero; intro i _
  have hconj : star (A i i) = A i i := congrFun (congrFun hH.eq i) i
  exact Complex.conj_eq_iff_im.mp hconj

private lemma dotProduct_mulVec_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (i : ι) :
    star (Pi.single i (1 : ℂ) : ι → ℂ) ⬝ᵥ (A *ᵥ Pi.single i 1) = A i i := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, star_one, one_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma posSemidef_trace_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : 0 ≤ A.trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  apply Finset.sum_nonneg; intro i _
  have h := hA.re_dotProduct_nonneg (Pi.single i (1 : ℂ))
  rw [dotProduct_mulVec_single] at h
  exact h

lemma posDef_trace_re_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : 0 < A.trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  apply Finset.sum_pos'
  · intro i _
    have h := hA.posSemidef.re_dotProduct_nonneg (Pi.single i (1 : ℂ))
    rw [dotProduct_mulVec_single] at h
    exact h
  · refine ⟨i₀, Finset.mem_univ _, ?_⟩
    have hne : (Pi.single i₀ (1 : ℂ) : ι → ℂ) ≠ 0 := by
      intro h0
      have h1 : (1 : ℂ) = 0 := by simpa using congrFun h0 i₀
      exact one_ne_zero h1
    have hgt := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hne
    rw [dotProduct_mulVec_single, Complex.pos_iff] at hgt
    exact hgt.1

lemma posSemidef_trace_eq_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : A.trace = (A.trace.re : ℂ) :=
  Complex.ext rfl (posSemidef_trace_im_zero hA)

lemma loewnerLe_trace_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : loewnerLe A B) : A.trace.re ≤ B.trace.re := by
  have hnn := posSemidef_trace_re_nonneg h
  rw [Matrix.trace_sub, Complex.sub_re] at hnn
  linarith

lemma posSemidef_eq_zero_of_trace_re_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (htr : A.trace.re = 0) : A = 0 := by
  let hH := hA.isHermitian
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have htr_eig : A.trace.re = ∑ i : ι, hH.eigenvalues i := by
    conv_lhs => rw [hspec]
    rw [Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    simp [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  have heig0 : ∀ i : ι, hH.eigenvalues i = 0 := by
    intro i
    have hsum0 : ∑ j : ι, hH.eigenvalues j = 0 := htr_eig ▸ htr
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hA.eigenvalues_nonneg j)).mp hsum0 i
      (Finset.mem_univ i)
  conv_lhs => rw [hspec]
  have hd0 : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) = (0 : Matrix ι ι ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij, heig0]
  rw [hd0, Matrix.mul_zero, Matrix.zero_mul]

lemma traceNorm_zero_b1 {ι : Type*} [Fintype ι] [DecidableEq ι] :
    traceNorm (0 : Matrix ι ι ℂ) = 0 := by
  simp [traceNorm]

/-- Trace norm of a Hermitian matrix equals the sum of absolute values of its eigenvalues. -/
lemma traceNorm_hermitian_eq_sum_abs_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    traceNorm H = ∑ i : ι, |hH.eigenvalues i| := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hspec : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  let Dabs : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((|hH.eigenvalues i| : ℝ) : ℂ))
  let S : Matrix ι ι ℂ := U * Dabs * Uᴴ
  have hS_psd : S.PosSemidef := by
    have hD_psd : Dabs.PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i; exact complex_ofReal_nonneg_b1 (abs_nonneg _)
    have h := hD_psd.conjTranspose_mul_mul_same Uᴴ
    simpa [S, Matrix.conjTranspose_conjTranspose] using h
  have hSS : S * S = Hᴴ * H := by
    rw [hH.eq]
    calc S * S = U * Dabs * (Uᴴ * U) * Dabs * Uᴴ := by simp [S, Matrix.mul_assoc]
      _ = U * (Dabs * Dabs) * Uᴴ := by rw [hU'U, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_apply_eq, Dabs, Function.comp_apply,
                RCLike.ofReal_eq_complex_ofReal]
              norm_cast
              exact abs_mul_abs_self (hH.eigenvalues i)
            · simp [hij]
      _ = (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ) *
            (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ) := by
            simp only [Matrix.mul_assoc]
            congr 2
            rw [← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul]
      _ = H * H := by rw [← hspec]
  have hsqrt : CFC.sqrt (Hᴴ * H) = S := by
    have h1 : 0 ≤ S := Matrix.nonneg_iff_posSemidef.mpr hS_psd
    exact (CFC.sqrt_eq_iff (Hᴴ * H) S (Matrix.nonneg_iff_posSemidef.mpr
      (Matrix.posSemidef_conjTranspose_mul_self H)) h1).mpr hSS
  unfold traceNorm
  rw [hsqrt]
  simp only [S, Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, Dabs, Matrix.trace_diagonal,
    Complex.re_sum, Complex.ofReal_re]

/-- If `W = W_good + W_bad` with `W.PosDef`, `W_good.PosSemidef`, `W_bad.PosSemidef`,
and `Tr(W_bad).re ≤ q * Tr(W).re` with `0 ≤ q < 1`, then the normalized states satisfy
`traceNorm (W / Tr W - W_good / Tr W_good) ≤ 2 * q`. -/
lemma traceNorm_gibbs_renorm_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W W_good W_bad : Matrix ι ι ℂ} {q : ℝ}
    (hW : W.PosDef) (hWg : W_good.PosSemidef) (hWb : W_bad.PosSemidef)
    (hsum : W = W_good + W_bad) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbad : W_bad.trace.re ≤ q * W.trace.re) :
    traceNorm ((W.trace)⁻¹ • W - (W_good.trace)⁻¹ • W_good) ≤ 2 * q := by
  have hWtr_pos : 0 < W.trace.re := posDef_trace_re_pos hW
  have hWtr_eq : W.trace = (W.trace.re : ℂ) := posSemidef_trace_eq_ofReal hW.posSemidef
  have hWgtr_eq : W_good.trace = (W_good.trace.re : ℂ) := posSemidef_trace_eq_ofReal hWg
  have hWbtr_eq : W_bad.trace = (W_bad.trace.re : ℂ) := posSemidef_trace_eq_ofReal hWb
  have htr_sum : W.trace.re = W_good.trace.re + W_bad.trace.re := by
    rw [hsum, Matrix.trace_add, Complex.add_re]
  have hWgtr_pos : 0 < W_good.trace.re := by nlinarith
  have hWbtr_nn : 0 ≤ W_bad.trace.re := posSemidef_trace_re_nonneg hWb
  let c₁ : ℝ := (W.trace.re)⁻¹
  let c₂ : ℝ := W_bad.trace.re / (W.trace.re * W_good.trace.re)
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  let H : Matrix ι ι ℂ := (W.trace)⁻¹ • W - (W_good.trace)⁻¹ • W_good
  have hHeq : H = (c₁ : ℂ) • W_bad - (c₂ : ℂ) • W_good := by
    change (W.trace)⁻¹ • W - (W_good.trace)⁻¹ • W_good = _
    rw [hWtr_eq, hWgtr_eq]
    have hW_expand : (W.trace.re : ℂ)⁻¹ • W = (W.trace.re : ℂ)⁻¹ • W_good + (W.trace.re : ℂ)⁻¹ • W_bad := by
      conv_lhs => arg 2; rw [hsum]
      rw [smul_add]
    rw [hW_expand]
    have hcoeff : ((W.trace.re : ℂ)⁻¹ - (W_good.trace.re : ℂ)⁻¹) = -(c₂ : ℂ) := by
      have hrc : W.trace.re⁻¹ - W_good.trace.re⁻¹ = -c₂ := by
        simp only [c₂]
        field_simp [hWtr_pos.ne', hWgtr_pos.ne']
        linarith
      exact_mod_cast hrc
    calc (W.trace.re : ℂ)⁻¹ • W_good + (W.trace.re : ℂ)⁻¹ • W_bad - (W_good.trace.re : ℂ)⁻¹ • W_good
        = ((W.trace.re : ℂ)⁻¹ - (W_good.trace.re : ℂ)⁻¹) • W_good + (c₁ : ℂ) • W_bad := by
            simp only [c₁, sub_smul, Complex.ofReal_inv]; abel
      _ = (c₁ : ℂ) • W_bad - (c₂ : ℂ) • W_good := by rw [hcoeff, neg_smul]; abel
  have hH_herm : H.IsHermitian := by
    rw [hHeq]
    refine Matrix.IsHermitian.sub ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hWb.isHermitian.eq, RCLike.star_def, Complex.conj_ofReal]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hWg.isHermitian.eq, RCLike.star_def, Complex.conj_ofReal]
  rw [traceNorm_hermitian_eq_sum_abs_eigenvalues hH_herm]
  let U : Matrix ι ι ℂ := (hH_herm.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH_herm.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH_herm.eigenvectorUnitary.2
  have heig_le : ∀ i : ι,
      |hH_herm.eigenvalues i| ≤
        c₁ * ((Uᴴ * W_bad * U) i i).re + c₂ * ((Uᴴ * W_good * U) i i).re := by
    intro i
    let v : ι → ℂ := (hH_herm.eigenvectorBasis i : EuclideanSpace ℂ ι)
    have hnorm : ‖(hH_herm.eigenvectorBasis i : EuclideanSpace ℂ ι)‖ = 1 :=
      hH_herm.eigenvectorBasis.orthonormal.1 i
    have hv2 : star v ⬝ᵥ v = 1 := by
      have hsq := EuclideanSpace.norm_sq_eq (hH_herm.eigenvectorBasis i)
      rw [hnorm, one_pow] at hsq
      have hsum : star v ⬝ᵥ v = ∑ k : ι, ((‖v k‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def]
        apply Finset.sum_congr rfl; intro k _
        rw [Complex.conj_mul']; push_cast; rfl
      rw [hsum, ← Complex.ofReal_sum]
      exact_mod_cast hsq.symm
    have hHv : H *ᵥ v = (hH_herm.eigenvalues i : ℂ) • v := by
      simpa [v] using hH_herm.mulVec_eigenvectorBasis i
    have hquad_H : (star v ⬝ᵥ (H *ᵥ v)).re = hH_herm.eigenvalues i := by
      rw [hHv, dotProduct_smul, smul_eq_mul, hv2, mul_one, Complex.ofReal_re]
    have hcol : ∀ M : Matrix ι ι ℂ, star v ⬝ᵥ (M *ᵥ v) = (Uᴴ * M * U) i i := by
      intro M
      have hv_eq : ∀ k : ι, v k = U k i := fun k => rfl
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, hv_eq]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro l _
      ring
    have h1 : hH_herm.eigenvalues i =
        c₁ * ((Uᴴ * W_bad * U) i i).re - c₂ * ((Uᴴ * W_good * U) i i).re := by
      rw [← hquad_H, hHeq]
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hcol]
    have hnn1 : 0 ≤ ((Uᴴ * W_bad * U) i i).re := by
      rw [← hcol W_bad]; exact hWb.re_dotProduct_nonneg v
    have hnn2 : 0 ≤ ((Uᴴ * W_good * U) i i).re := by
      rw [← hcol W_good]; exact hWg.re_dotProduct_nonneg v
    rw [h1]
    exact le_trans (abs_sub _ _) (by rw [abs_of_nonneg (mul_nonneg hc₁ hnn1),
      abs_of_nonneg (mul_nonneg hc₂ hnn2)])
  have htr_conj : ∀ M : Matrix ι ι ℂ, (∑ i : ι, ((Uᴴ * M * U) i i).re) = M.trace.re := by
    intro M
    have h1 : (Uᴴ * M * U).trace = M.trace := by
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    rw [← h1, Matrix.trace, Complex.re_sum]
    rfl
  calc ∑ i : ι, |hH_herm.eigenvalues i|
      ≤ ∑ i : ι, (c₁ * ((Uᴴ * W_bad * U) i i).re + c₂ * ((Uᴴ * W_good * U) i i).re) :=
        Finset.sum_le_sum fun i _ => heig_le i
    _ = c₁ * (∑ i : ι, ((Uᴴ * W_bad * U) i i).re) + c₂ * (∑ i : ι, ((Uᴴ * W_good * U) i i).re) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = c₁ * W_bad.trace.re + c₂ * W_good.trace.re := by rw [htr_conj, htr_conj]
    _ = 2 * (W_bad.trace.re / W.trace.re) := by
        simp only [c₁, c₂]
        field_simp [hWtr_pos.ne', hWgtr_pos.ne']
        ring
    _ ≤ 2 * q := by
        have : W_bad.trace.re / W.trace.re ≤ q := (div_le_iff₀ hWtr_pos).mpr hbad
        linarith

/-- Any map sending an orthonormal family `u : κ → (ι → ℂ)` to an orthonormal family
`v : κ → (ι → ℂ)` in the same finite-dimensional space extends to a unitary matrix `U`. -/
lemma exists_unitary_extending_isometry {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (u v : κ → (ι → ℂ))
    (hu : ∀ a b : κ, star (u a) ⬝ᵥ u b = if a = b then 1 else 0)
    (hv : ∀ a b : κ, star (v a) ⬝ᵥ v b = if a = b then 1 else 0) :
    ∃ U : Matrix ι ι ℂ, IsUnitaryMat U ∧ ∀ a : κ, U *ᵥ u a = v a := by
  classical
  let eu : κ → EuclideanSpace ℂ ι := fun a => (WithLp.equiv 2 (ι → ℂ)).symm (u a)
  let ev : κ → EuclideanSpace ℂ ι := fun a => (WithLp.equiv 2 (ι → ℂ)).symm (v a)
  have horth_u : Orthonormal ℂ eu := by
    rw [orthonormal_iff_ite]
    intro a b
    have hinner : @inner ℂ _ _ (eu a) (eu b) = star (u a) ⬝ᵥ u b := by
      simp [eu, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner, hu a b]
  have horth_v : Orthonormal ℂ ev := by
    rw [orthonormal_iff_ite]
    intro a b
    have hinner : @inner ℂ _ _ (ev a) (ev b) = star (v a) ⬝ᵥ v b := by
      simp [ev, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner, hv a b]
  -- Complete both orthonormal families to orthonormal bases of `EuclideanSpace ℂ ι`.
  by_cases hι : IsEmpty ι
  · refine ⟨1, by simp [IsUnitaryMat], fun a => funext fun i => IsEmpty.elim hι i⟩
  haveI : Nonempty ι := not_isEmpty_iff.mp hι
  let Su : Submodule ℂ (EuclideanSpace ℂ ι) := Submodule.span ℂ (Set.range eu)
  let Sv : Submodule ℂ (EuclideanSpace ℂ ι) := Submodule.span ℂ (Set.range ev)
  let bu_orth := stdOrthonormalBasis ℂ (Suᗮ : Submodule ℂ (EuclideanSpace ℂ ι))
  let bv_orth := stdOrthonormalBasis ℂ (Svᗮ : Submodule ℂ (EuclideanSpace ℂ ι))
  have hcard_u : Fintype.card κ + Module.finrank ℂ (Suᗮ : Submodule ℂ (EuclideanSpace ℂ ι)) =
      Fintype.card ι := by
    have h1 := Submodule.finrank_add_finrank_orthogonal Su
    have h2 : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := finrank_euclideanSpace
    have h3 : Module.finrank ℂ Su = Fintype.card κ := by
      have hli := horth_u.linearIndependent
      exact finrank_span_eq_card hli
    omega
  have hcard_v : Fintype.card κ + Module.finrank ℂ (Svᗮ : Submodule ℂ (EuclideanSpace ℂ ι)) =
      Fintype.card ι := by
    have h1 := Submodule.finrank_add_finrank_orthogonal Sv
    have h2 : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := finrank_euclideanSpace
    have h3 : Module.finrank ℂ Sv = Fintype.card κ := by
      have hli := horth_v.linearIndependent
      exact finrank_span_eq_card hli
    omega
  have hdim_eq : Module.finrank ℂ (Suᗮ : Submodule ℂ (EuclideanSpace ℂ ι)) =
      Module.finrank ℂ (Svᗮ : Submodule ℂ (EuclideanSpace ℂ ι)) := by omega
  let m := Module.finrank ℂ (Suᗮ : Submodule ℂ (EuclideanSpace ℂ ι))
  let e_fin : Fin (Module.finrank ℂ (Svᗮ : Submodule ℂ (EuclideanSpace ℂ ι))) ≃ Fin m :=
    finCongr hdim_eq.symm
  let U_tot : κ ⊕ Fin m → EuclideanSpace ℂ ι :=
    Sum.elim eu (fun j => (bu_orth j : EuclideanSpace ℂ ι))
  let V_tot : κ ⊕ Fin m → EuclideanSpace ℂ ι :=
    Sum.elim ev (fun j => (bv_orth (e_fin.symm j) : EuclideanSpace ℂ ι))
  have hU_orth : Orthonormal ℂ U_tot := by
    rw [orthonormal_iff_ite]
    intro x y
    rcases x with a | j <;> rcases y with b | k
    · simpa [U_tot] using (orthonormal_iff_ite.mp horth_u) a b
    · simp only [U_tot, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      have hmem : eu a ∈ Su := Submodule.subset_span ⟨a, rfl⟩
      exact (bu_orth k).2 (eu a) hmem
    · simp only [U_tot, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      have hmem : eu b ∈ Su := Submodule.subset_span ⟨b, rfl⟩
      exact inner_eq_zero_symm.mp ((bu_orth j).2 (eu b) hmem)
    · simp only [U_tot, Sum.elim_inr, Sum.inr.injEq]
      simpa using (orthonormal_iff_ite.mp bu_orth.orthonormal) j k
  have hV_orth : Orthonormal ℂ V_tot := by
    rw [orthonormal_iff_ite]
    intro x y
    rcases x with a | j <;> rcases y with b | k
    · simpa [V_tot] using (orthonormal_iff_ite.mp horth_v) a b
    · simp only [V_tot, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      have hmem : ev a ∈ Sv := Submodule.subset_span ⟨a, rfl⟩
      exact (bv_orth (e_fin.symm k)).2 (ev a) hmem
    · simp only [V_tot, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      have hmem : ev b ∈ Sv := Submodule.subset_span ⟨b, rfl⟩
      exact inner_eq_zero_symm.mp ((bv_orth (e_fin.symm j)).2 (ev b) hmem)
    · simp only [V_tot, Sum.elim_inr, Sum.inr.injEq]
      have h := (orthonormal_iff_ite.mp bv_orth.orthonormal) (e_fin.symm j) (e_fin.symm k)
      simpa [e_fin.symm.injective.eq_iff] using h
  have hcard_tot : Fintype.card (κ ⊕ Fin m) = Module.finrank ℂ (EuclideanSpace ℂ ι) := by
    rw [Fintype.card_sum, Fintype.card_fin, finrank_euclideanSpace]
    exact hcard_u
  have : Nonempty (κ ⊕ Fin m) := by
    rw [← Fintype.card_pos_iff, hcard_tot, finrank_euclideanSpace]
    exact Fintype.card_pos
  let bU : Module.Basis (κ ⊕ Fin m) ℂ (EuclideanSpace ℂ ι) :=
    basisOfOrthonormalOfCardEqFinrank hU_orth hcard_tot
  -- Define `U` as `∑ x, |V_tot x⟩⟨U_tot x|`.
  let U : Matrix ι ι ℂ := Matrix.of fun i j => ∑ x : κ ⊕ Fin m, V_tot x i * star (U_tot x j)
  have hU_mulVec : ∀ x : κ ⊕ Fin m, U *ᵥ (fun j => U_tot x j) = (fun i => V_tot x i) := by
    intro x
    ext i
    simp only [Matrix.mulVec, dotProduct, U, Matrix.of_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ y : κ ⊕ Fin m,
        ∑ j : ι, V_tot y i * star (U_tot y j) * U_tot x j =
          V_tot y i * @inner ℂ _ _ (U_tot y) (U_tot x) := by
      intro y
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    simp_rw [hinner, (orthonormal_iff_ite.mp hU_orth)]
    simp
  have hU_unit : IsUnitaryMat U := by
    -- Show `Uᴴ * U = 1` by verifying `(Uᴴ * U) *ᵥ (U_tot x) = U_tot x` on the basis `bU`.
    have hbasis_eq : ∀ x : κ ⊕ Fin m, (Uᴴ * U) *ᵥ (fun j => U_tot x j) = (fun j => U_tot x j) := by
      intro x
      rw [← Matrix.mulVec_mulVec, hU_mulVec x]
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, U, Matrix.of_apply,
        star_sum, star_mul', star_star]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ y : κ ⊕ Fin m,
          ∑ i : ι, star (V_tot y i) * U_tot y j * V_tot x i =
            U_tot y j * @inner ℂ _ _ (V_tot y) (V_tot x) := by
        intro y
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      simp_rw [hinner, (orthonormal_iff_ite.mp hV_orth)]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hne; simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro w
    have hw : (WithLp.equiv 2 (ι → ℂ)).symm w =
        ∑ x : κ ⊕ Fin m, bU.repr ((WithLp.equiv 2 (ι → ℂ)).symm w) x • bU x :=
      (bU.sum_repr _).symm
    have hw' : w = ∑ x : κ ⊕ Fin m, bU.repr ((WithLp.equiv 2 (ι → ℂ)).symm w) x • (fun j => U_tot x j) := by
      ext j
      have hj := congrFun (congrArg (fun f : EuclideanSpace ℂ ι => (f : ι → ℂ)) hw) j
      simp only [bU, coe_basisOfOrthonormalOfCardEqFinrank, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply] at hj ⊢
      exact hj
    change (Uᴴ * U) *ᵥ w = (1 : Matrix ι ι ℂ) *ᵥ w
    rw [Matrix.one_mulVec]
    conv_lhs => rw [hw']
    rw [Matrix.mulVec_sum]
    conv_rhs => rw [hw']
    apply Finset.sum_congr rfl; intro x _
    rw [Matrix.mulVec_smul, hbasis_eq x]
  refine ⟨U, hU_unit, fun a => ?_⟩
  simpa [U_tot, V_tot, eu, ev] using hU_mulVec (Sum.inl a)

/-! ## 3. Spin support, embedding, restriction, and partial trace calculus -/

lemma spinSupportedOn_zero_b1 {Λ S : Finset Site} {d : ℕ} :
    SpinSupportedOn S (0 : SpinOp Λ d) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

lemma spinSupportedOn_one_b1 {Λ S : Finset Site} {d : ℕ} :
    SpinSupportedOn S (1 : SpinOp Λ d) := by
  refine ⟨fun σ τ ⟨x, _, hne⟩ => ?_, fun σ₁ τ₁ σ₂ τ₂ hS hN => ?_⟩
  · have : σ ≠ τ := fun h => hne (by rw [h])
    simp [Matrix.one_apply, this]
  · by_cases h1 : σ₁ = τ₁
    · have h2 : σ₂ = τ₂ := by
        funext x
        by_cases hx : (x : Site) ∈ S
        · have ⟨ha, hb⟩ := hS x hx; rw [← ha, ← hb, h1]
        · exact (hN x hx).2
      simp [Matrix.one_apply, h1, h2]
    · have h2 : σ₂ ≠ τ₂ := by
        intro heq; apply h1; funext x
        by_cases hx : (x : Site) ∈ S
        · have ⟨ha, hb⟩ := hS x hx; rw [ha, hb, heq]
        · exact (hN x hx).1
      simp [Matrix.one_apply, h1, h2]

lemma spinSupportedOn_mono' {Λ S T : Finset Site} {d : ℕ} {A : SpinOp Λ d}
    (hST : S ⊆ T) (hA : SpinSupportedOn S A) : SpinSupportedOn T A := by
  refine ⟨fun σ τ ⟨x, hxT, hne⟩ => hA.1 σ τ ⟨x, fun hxS => hxT (hST hxS), hne⟩,
    fun σ₁ τ₁ σ₂ τ₂ hT hNT => ?_⟩
  by_cases hdiag : ∀ x : Λ, (x : Site) ∉ S → σ₁ x = τ₁ x
  · apply hA.2 σ₁ τ₁ σ₂ τ₂ (fun x hxS => hT x (hST hxS))
    intro x hxNS
    refine ⟨hdiag x hxNS, ?_⟩
    by_cases hxT : (x : Site) ∈ T
    · have ⟨ha, hb⟩ := hT x hxT; rw [← ha, ← hb, hdiag x hxNS]
    · exact (hNT x hxT).2
  · push Not at hdiag
    obtain ⟨x, hxNS, hne⟩ := hdiag
    have h1 : A σ₁ τ₁ = 0 := hA.1 σ₁ τ₁ ⟨x, hxNS, hne⟩
    have hxT : (x : Site) ∈ T := by
      by_contra hxNT; exact hne (hNT x hxNT).1
    have ⟨ha, hb⟩ := hT x hxT
    have h2 : A σ₂ τ₂ = 0 := hA.1 σ₂ τ₂ ⟨x, hxNS, ha ▸ hb ▸ hne⟩
    rw [h1, h2]

lemma spinSupportedOn_add_b1 {Λ S : Finset Site} {d : ℕ} {A B : SpinOp Λ d}
    (hA : SpinSupportedOn S A) (hB : SpinSupportedOn S B) : SpinSupportedOn S (A + B) :=
  ⟨fun σ τ h => by simp [hA.1 σ τ h, hB.1 σ τ h],
   fun σ₁ τ₁ σ₂ τ₂ hS hN => by simp [hA.2 σ₁ τ₁ σ₂ τ₂ hS hN, hB.2 σ₁ τ₁ σ₂ τ₂ hS hN]⟩

lemma spinSupportedOn_sub_b1 {Λ S : Finset Site} {d : ℕ} {A B : SpinOp Λ d}
    (hA : SpinSupportedOn S A) (hB : SpinSupportedOn S B) : SpinSupportedOn S (A - B) :=
  ⟨fun σ τ h => by simp [hA.1 σ τ h, hB.1 σ τ h],
   fun σ₁ τ₁ σ₂ τ₂ hS hN => by simp [hA.2 σ₁ τ₁ σ₂ τ₂ hS hN, hB.2 σ₁ τ₁ σ₂ τ₂ hS hN]⟩

lemma spinSupportedOn_smul_b1 {Λ S : Finset Site} {d : ℕ} (c : ℂ) {A : SpinOp Λ d}
    (hA : SpinSupportedOn S A) : SpinSupportedOn S (c • A) :=
  ⟨fun σ τ h => by simp [hA.1 σ τ h],
   fun σ₁ τ₁ σ₂ τ₂ hS hN => by simp [hA.2 σ₁ τ₁ σ₂ τ₂ hS hN]⟩

lemma spinSupportedOn_conjTranspose_b1 {Λ S : Finset Site} {d : ℕ} {A : SpinOp Λ d}
    (hA : SpinSupportedOn S A) : SpinSupportedOn S Aᴴ :=
  ⟨fun σ τ ⟨x, hx, hne⟩ => by
      simp [Matrix.conjTranspose_apply, hA.1 τ σ ⟨x, hx, hne.symm⟩],
   fun σ₁ τ₁ σ₂ τ₂ hS hN => by
      simp only [Matrix.conjTranspose_apply]
      congr 1
      exact hA.2 τ₁ σ₁ τ₂ σ₂ (fun x hx => ⟨(hS x hx).2, (hS x hx).1⟩)
        (fun x hx => ⟨(hN x hx).1.symm, (hN x hx).2.symm⟩)⟩

lemma spinSupportedOn_mul_b1 {Λ S : Finset Site} {d : ℕ} {A B : SpinOp Λ d}
    (hA : SpinSupportedOn S A) (hB : SpinSupportedOn S B) : SpinSupportedOn S (A * B) := by
  classical
  constructor
  · intro σ τ ⟨x, hxNS, hne⟩
    simp only [Matrix.mul_apply]
    apply Finset.sum_eq_zero; intro η _
    by_cases h1 : σ x = η x
    · have h2 : η x ≠ τ x := h1 ▸ hne
      rw [hB.1 η τ ⟨x, hxNS, h2⟩, mul_zero]
    · rw [hA.1 σ η ⟨x, hxNS, h1⟩, zero_mul]
  · intro σ₁ τ₁ σ₂ τ₂ hS hN
    simp only [Matrix.mul_apply]
    let e : SpinBasis Λ d ≃ SpinBasis Λ d :=
      { toFun := fun η x => if (x : Site) ∈ S then η x else if η x = σ₁ x then σ₂ x else if η x = σ₂ x then σ₁ x else η x
        invFun := fun η x => if (x : Site) ∈ S then η x else if η x = σ₂ x then σ₁ x else if η x = σ₁ x then σ₂ x else η x
        left_inv := fun η => by
          funext x
          by_cases hx : (x : Site) ∈ S
          · simp [hx]
          · simp only [hx, ↓reduceIte]
            by_cases h1 : η x = σ₁ x
            · simp [h1]
            · by_cases h2 : η x = σ₂ x
              · simp only [h1, h2, ↓reduceIte]
                by_cases h12 : σ₁ x = σ₂ x
                · exact (h1 (h2.trans h12.symm)).elim
                · simp [h12, Ne.symm h12]
              · simp [h1, h2]
        right_inv := fun η => by
          funext x
          by_cases hx : (x : Site) ∈ S
          · simp [hx]
          · simp only [hx, ↓reduceIte]
            by_cases h1 : η x = σ₂ x
            · simp [h1]
            · by_cases h2 : η x = σ₁ x
              · simp only [h1, h2, ↓reduceIte]
                by_cases h12 : σ₂ x = σ₁ x
                · exact (h1 (h2.trans h12.symm)).elim
                · simp [h12, Ne.symm h12]
              · simp [h1, h2] }
    conv_rhs => rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl; intro η _
    by_cases hη : ∀ x : Λ, (x : Site) ∉ S → η x = σ₁ x
    · have hAeq : A σ₁ η = A σ₂ (e η) :=
        hA.2 σ₁ η σ₂ (e η) (fun x hx => ⟨(hS x hx).1, by simp [e, hx]⟩)
          (fun x hx => ⟨(hη x hx).symm, by simp [e, hx, hη x hx]⟩)
      have hBeq : B η τ₁ = B (e η) τ₂ :=
        hB.2 η τ₁ (e η) τ₂ (fun x hx => ⟨by simp [e, hx], (hS x hx).2⟩)
          (fun x hx => ⟨by rw [hη x hx, (hN x hx).1], by simp [e, hx, hη x hx, (hN x hx).2]⟩)
      rw [hAeq, hBeq]
    · push Not at hη
      obtain ⟨x, hxNS, hne⟩ := hη
      have h1 : A σ₁ η = 0 := hA.1 σ₁ η ⟨x, hxNS, Ne.symm hne⟩
      have hne2 : σ₂ x ≠ e η x := by
        change σ₂ x ≠ if (x : Site) ∈ S then η x else if η x = σ₁ x then σ₂ x else if η x = σ₂ x then σ₁ x else η x
        rw [if_neg hxNS, if_neg hne]
        by_cases h2 : η x = σ₂ x
        · rw [if_pos h2]; exact fun h => hne (h2.trans h)
        · rw [if_neg h2]; exact Ne.symm h2
      have h2 : A σ₂ (e η) = 0 := hA.1 σ₂ (e η) ⟨x, hxNS, hne2⟩
      rw [h1, h2, zero_mul, zero_mul]

lemma spinSupportedOn_sum_b1 {α : Type*} {Λ S : Finset Site} {d : ℕ}
    (s : Finset α) (f : α → SpinOp Λ d) (hf : ∀ x ∈ s, SpinSupportedOn S (f x)) :
    SpinSupportedOn S (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spinSupportedOn_zero_b1]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact spinSupportedOn_add_b1 (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma spinSupportedOn_foldr_b1 {α : Type*} {Λ S : Finset Site} {d : ℕ}
    (f : α → SpinOp Λ d) (l : List α) (hf : ∀ x ∈ l, SpinSupportedOn S (f x)) :
    SpinSupportedOn S (l.foldr (fun x acc => f x * acc) 1) := by
  induction l with
  | nil => exact spinSupportedOn_one_b1
  | cons x xs ih =>
    simp only [List.foldr_cons]
    exact spinSupportedOn_mul_b1 (hf x (List.mem_cons_self ..))
      (ih fun y hy => hf y (List.mem_cons_of_mem x hy))

lemma spinSupportedOn_pow_b1 {Λ S : Finset Site} {d : ℕ} {A : SpinOp Λ d}
    (hA : SpinSupportedOn S A) (n : ℕ) : SpinSupportedOn S (A ^ n) := by
  induction n with
  | zero => exact spinSupportedOn_one_b1
  | succ n ih => rw [pow_succ]; exact spinSupportedOn_mul_b1 ih hA

lemma spinSupportedOn_matExp_b1 {Λ S : Finset Site} {d : ℕ} {A : SpinOp Λ d}
    (hA : SpinSupportedOn S A) : SpinSupportedOn S (matExp A) := by
  unfold matExp
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  dsimp only
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • A ^ n) :=
    NormedSpace.expSeries_summable' A
  have heval : ∀ σ τ : SpinBasis Λ d,
      (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • A ^ n) σ τ =
        ∑' n : ℕ, (((n.factorial : ℂ)⁻¹) • A ^ n) σ τ := by
    intro σ τ
    have hcont : Continuous (fun M : SpinOp Λ d => M σ τ) :=
      (continuous_apply τ).comp (continuous_apply σ)
    exact (hsum.hasSum.map (AddMonoidHom.mk' (fun M : SpinOp Λ d => M σ τ) (fun _ _ => rfl))
      hcont).tsum_eq.symm
  constructor
  · intro σ τ h
    rw [heval σ τ]
    convert tsum_zero with n
    exact (spinSupportedOn_smul_b1 _ (spinSupportedOn_pow_b1 hA n)).1 σ τ h
  · intro σ₁ τ₁ σ₂ τ₂ hS hN
    rw [heval σ₁ τ₁, heval σ₂ τ₂]
    congr 1; ext n
    exact (spinSupportedOn_smul_b1 _ (spinSupportedOn_pow_b1 hA n)).2 σ₁ τ₁ σ₂ τ₂ hS hN

lemma spinSupportedOn_comm_b1 {Λ S₁ S₂ : Finset Site} {d : ℕ} {A B : SpinOp Λ d}
    (hA : SpinSupportedOn S₁ A) (hB : SpinSupportedOn S₂ B) (hdisj : Disjoint S₁ S₂) :
    A * B = B * A := by
  classical
  ext σ τ
  simp only [Matrix.mul_apply]
  by_cases hrest : ∀ x : Λ, (x : Site) ∉ S₁ → (x : Site) ∉ S₂ → σ x = τ x
  · let η₁ : SpinBasis Λ d := fun x => if (x : Site) ∈ S₁ then τ x else σ x
    let η₂ : SpinBasis Λ d := fun x => if (x : Site) ∈ S₂ then τ x else σ x
    have hL : ∑ η : SpinBasis Λ d, A σ η * B η τ = A σ η₁ * B η₁ τ := by
      rw [Finset.sum_eq_single η₁]
      · intro η _ hne
        have hex : ∃ x : Λ, η x ≠ η₁ x := by
          by_contra h; push Not at h; exact hne (funext h)
        obtain ⟨x, hx⟩ := hex
        by_cases hx1 : (x : Site) ∈ S₁
        · have hx2 : (x : Site) ∉ S₂ := Finset.disjoint_left.mp hdisj hx1
          have hητ : η x ≠ τ x := by simpa [η₁, hx1] using hx
          rw [hB.1 η τ ⟨x, hx2, hητ⟩, mul_zero]
        · have hση : σ x ≠ η x := by simpa [η₁, hx1] using hx.symm
          rw [hA.1 σ η ⟨x, hx1, hση⟩, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hR : ∑ η : SpinBasis Λ d, B σ η * A η τ = B σ η₂ * A η₂ τ := by
      rw [Finset.sum_eq_single η₂]
      · intro η _ hne
        have hex : ∃ x : Λ, η x ≠ η₂ x := by
          by_contra h; push Not at h; exact hne (funext h)
        obtain ⟨x, hx⟩ := hex
        by_cases hx2 : (x : Site) ∈ S₂
        · have hx1 : (x : Site) ∉ S₁ := Finset.disjoint_right.mp hdisj hx2
          have hητ : η x ≠ τ x := by simpa [η₂, hx2] using hx
          rw [hA.1 η τ ⟨x, hx1, hητ⟩, mul_zero]
        · have hση : σ x ≠ η x := by simpa [η₂, hx2] using hx.symm
          rw [hB.1 σ η ⟨x, hx2, hση⟩, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hL, hR, mul_comm]
    congr 1
    · apply hB.2 η₁ τ σ η₂
      · intro x hx2
        have hx1 : (x : Site) ∉ S₁ := Finset.disjoint_right.mp hdisj hx2
        simp [η₁, η₂, hx1, hx2]
      · intro x hx2
        by_cases hx1 : (x : Site) ∈ S₁
        · simp [η₁, η₂, hx1, hx2]
        · simp [η₁, η₂, hx1, hx2, hrest x hx1 hx2]
    · apply hA.2 σ η₁ η₂ τ
      · intro x hx1
        have hx2 : (x : Site) ∉ S₂ := Finset.disjoint_left.mp hdisj hx1
        simp [η₁, η₂, hx1, hx2]
      · intro x hx1
        by_cases hx2 : (x : Site) ∈ S₂
        · simp [η₁, η₂, hx1, hx2]
        · simp [η₁, η₂, hx1, hx2, hrest x hx1 hx2]
  · push Not at hrest
    obtain ⟨x, hx1, hx2, hne⟩ := hrest
    have hL : ∑ η : SpinBasis Λ d, A σ η * B η τ = 0 := by
      apply Finset.sum_eq_zero; intro η _
      by_cases h : σ x = η x
      · rw [hB.1 η τ ⟨x, hx2, h ▸ hne⟩, mul_zero]
      · rw [hA.1 σ η ⟨x, hx1, h⟩, zero_mul]
    have hR : ∑ η : SpinBasis Λ d, B σ η * A η τ = 0 := by
      apply Finset.sum_eq_zero; intro η _
      by_cases h : σ x = η x
      · rw [hA.1 η τ ⟨x, hx1, h ▸ hne⟩, mul_zero]
      · rw [hB.1 σ η ⟨x, hx2, h⟩, zero_mul]
    rw [hL, hR]

lemma spinSupportedOn_empty_eq_smul_one {Λ : Finset Site} {d : ℕ} (hd : 0 < d)
    {A : SpinOp Λ d} (hA : SpinSupportedOn ∅ A) :
    ∃ c : ℂ, A = c • (1 : SpinOp Λ d) := by
  let σ₀ : SpinBasis Λ d := fun _ => ⟨0, hd⟩
  refine ⟨A σ₀ σ₀, ?_⟩
  ext σ τ
  by_cases hστ : σ = τ
  · subst hστ
    have heq := hA.2 σ σ σ₀ σ₀ (fun _ hx => False.elim (Finset.notMem_empty _ hx))
      (fun _ _ => ⟨rfl, rfl⟩)
    simp [heq]
  · have hex : ∃ x : Λ, σ x ≠ τ x := by
      by_contra h; push Not at h; exact hστ (funext h)
    obtain ⟨x, hx⟩ := hex
    simp [Matrix.one_apply, hστ, hA.1 σ τ ⟨x, Finset.notMem_empty _, hx⟩]

lemma spinSupportedOn_univ_b1 {Λ : Finset Site} {d : ℕ} (A : SpinOp Λ d) :
    SpinSupportedOn Λ A :=
  ⟨fun _ _ ⟨x, hx, _⟩ => False.elim (hx x.2),
   fun σ₁ τ₁ σ₂ τ₂ hS _ => by
    have h1 : σ₁ = σ₂ := funext fun x => (hS x x.2).1
    have h2 : τ₁ = τ₂ := funext fun x => (hS x x.2).2
    rw [h1, h2]⟩

/-! ### `embedSpinOp`, `restrictSpinOp`, and `partialTraceSpin` lemmas -/

lemma restrictSpin_mergeSpin {Λ S : Finset Site} {d : ℕ} (hS : S ⊆ Λ)
    (σ : SpinBasis S d) (η : SpinBasis (Λ \ S) d) :
    restrictSpin hS (mergeSpin σ η) = σ := by
  funext ⟨x, hx⟩
  simp [restrictSpin, mergeSpin, hx]

lemma mergeSpin_restrict {Λ S : Finset Site} {d : ℕ} (hS : S ⊆ Λ) (σ : SpinBasis Λ d) :
    mergeSpin (restrictSpin hS σ) (restrictSpin Finset.sdiff_subset σ) = σ := by
  funext ⟨x, hx⟩
  by_cases hxS : x ∈ S <;> simp [mergeSpin, restrictSpin, hxS]

/-- Basis equivalence `SpinBasis Λ d ≃ SpinBasis S d × SpinBasis (Λ \ S) d` for `S ⊆ Λ`. -/
def spinBasisSplitEquiv {Λ S : Finset Site} {d : ℕ} (hS : S ⊆ Λ) :
    SpinBasis Λ d ≃ SpinBasis S d × SpinBasis (Λ \ S) d where
  toFun σ := (restrictSpin hS σ, restrictSpin Finset.sdiff_subset σ)
  invFun p := mergeSpin p.1 p.2
  left_inv σ := mergeSpin_restrict hS σ
  right_inv p := by
    ext ⟨x, hx⟩
    · simp [restrictSpin, mergeSpin, hx]
    · have hxNS : x ∉ S := (Finset.mem_sdiff.mp hx).2
      simp [restrictSpin, mergeSpin, hxNS]

lemma embedSpinOp_supported {Λ S : Finset Site} {d : ℕ} (hS : S ⊆ Λ) (A : SpinOp S d) :
    SpinSupportedOn S (embedSpinOp hS A) := by
  constructor
  · intro σ τ ⟨x, hxNS, hne⟩
    simp only [embedSpinOp]
    rw [if_neg]; push Not; exact ⟨x, hxNS, hne⟩
  · intro σ₁ τ₁ σ₂ τ₂ hIn hOut
    simp only [embedSpinOp]
    have h1 : ∀ x : Λ, (x : Site) ∉ S → σ₁ x = τ₁ x := fun x hx => (hOut x hx).1
    have h2 : ∀ x : Λ, (x : Site) ∉ S → σ₂ x = τ₂ x := fun x hx => (hOut x hx).2
    rw [if_pos h1, if_pos h2]
    congr 1
    · funext ⟨x, hx⟩; exact (hIn ⟨x, hS hx⟩ hx).1
    · funext ⟨x, hx⟩; exact (hIn ⟨x, hS hx⟩ hx).2

lemma embedSpinOp_one {Λ S : Finset Site} {d : ℕ} (hS : S ⊆ Λ) :
    embedSpinOp hS (1 : SpinOp S d) = 1 := by
  ext σ τ
  simp only [embedSpinOp, Matrix.one_apply]
  by_cases hOut : ∀ x : Λ, (x : Site) ∉ S → σ x = τ x
  · rw [if_pos hOut]
    by_cases hστ : σ = τ
    · subst hστ; simp
    · have hne : restrictSpin hS σ ≠ restrictSpin hS τ := by
        intro heq; apply hστ; funext x
        by_cases hx : (x : Site) ∈ S
        · exact congrFun heq ⟨x.1, hx⟩
        · exact hOut x hx
      simp [hστ, hne]
  · rw [if_neg hOut]
    have hne : σ ≠ τ := by
      intro heq; subst heq; exact hOut fun _ _ => rfl
    simp [hne]

lemma embedSpinOp_add {Λ S : Finset Site} {d : ℕ} (hS : S ⊆ Λ) (A B : SpinOp S d) :
    embedSpinOp hS (A + B) = embedSpinOp hS A + embedSpinOp hS B := by
  ext σ τ
  simp only [embedSpinOp, Matrix.add_apply]
  by_cases h : ∀ x : Λ, (x : Site) ∉ S → σ x = τ x
  · rw [if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h, add_zero]

lemma embedSpinOp_smul {Λ S : Finset Site} {d : ℕ} (hS : S ⊆ Λ) (c : ℂ) (A : SpinOp S d) :
    embedSpinOp hS (c • A) = c • embedSpinOp hS A := by
  ext σ τ
  simp only [embedSpinOp, Matrix.smul_apply, smul_eq_mul]
  by_cases h : ∀ x : Λ, (x : Site) ∉ S → σ x = τ x
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, mul_zero]

lemma embedSpinOp_conjTranspose {Λ S : Finset Site} {d : ℕ} (hS : S ⊆ Λ) (A : SpinOp S d) :
    (embedSpinOp hS A)ᴴ = embedSpinOp hS Aᴴ := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, embedSpinOp]
  by_cases h : ∀ x : Λ, (x : Site) ∉ S → σ x = τ x
  · have h' : ∀ x : Λ, (x : Site) ∉ S → τ x = σ x := fun x hx => (h x hx).symm
    rw [if_pos h', if_pos h]
  · have h' : ¬ ∀ x : Λ, (x : Site) ∉ S → τ x = σ x := fun h' => h fun x hx => (h' x hx).symm
    rw [if_neg h', if_neg h, star_zero]

lemma embedSpinOp_mul {Λ S : Finset Site} {d : ℕ} (hS : S ⊆ Λ) (A B : SpinOp S d) :
    embedSpinOp hS (A * B) = embedSpinOp hS A * embedSpinOp hS B := by
  classical
  ext σ τ
  simp only [embedSpinOp, Matrix.mul_apply]
  rw [← Equiv.sum_comp (spinBasisSplitEquiv hS).symm, Fintype.sum_prod_type]
  by_cases hOut : ∀ x : Λ, (x : Site) ∉ S → σ x = τ x
  · rw [if_pos hOut]
    apply Finset.sum_congr rfl; intro α _
    rw [Finset.sum_eq_single (restrictSpin Finset.sdiff_subset σ)]
    · have h1 : ∀ x : Λ, (x : Site) ∉ S → σ x = mergeSpin α (restrictSpin Finset.sdiff_subset σ) x := by
        intro x hx; simp [mergeSpin, restrictSpin, hx]
      have h2 : ∀ x : Λ, (x : Site) ∉ S → mergeSpin α (restrictSpin Finset.sdiff_subset σ) x = τ x := by
        intro x hx; simp [mergeSpin, restrictSpin, hx, hOut x hx]
      change A (restrictSpin hS σ) α * B α (restrictSpin hS τ) =
        (if ∀ x : Λ, (x : Site) ∉ S → σ x = mergeSpin α (restrictSpin Finset.sdiff_subset σ) x then
          A (restrictSpin hS σ) (restrictSpin hS (mergeSpin α (restrictSpin Finset.sdiff_subset σ))) else 0) *
        (if ∀ x : Λ, (x : Site) ∉ S → mergeSpin α (restrictSpin Finset.sdiff_subset σ) x = τ x then
          B (restrictSpin hS (mergeSpin α (restrictSpin Finset.sdiff_subset σ))) (restrictSpin hS τ) else 0)
      rw [if_pos h1, if_pos h2, restrictSpin_mergeSpin]
    · intro η _ hne
      have hex : ∃ x : ↥(Λ \ S), η x ≠ restrictSpin Finset.sdiff_subset σ x := by
        by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨⟨x, hx⟩, hxe⟩ := hex
      have hxNS : x ∉ S := (Finset.mem_sdiff.mp hx).2
      have h1 : ¬ ∀ y : Λ, (y : Site) ∉ S → σ y = mergeSpin α η y := by
        intro hall
        have := hall ⟨x, (Finset.mem_sdiff.mp hx).1⟩ hxNS
        simp only [mergeSpin, hxNS, ↓reduceIte] at this
        exact hxe this.symm
      change (if ∀ y : Λ, (y : Site) ∉ S → σ y = mergeSpin α η y then _ else 0) * _ = 0
      rw [if_neg h1, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · rw [if_neg hOut]
    symm
    apply Finset.sum_eq_zero; intro α _
    apply Finset.sum_eq_zero; intro η _
    change (if ∀ x : Λ, (x : Site) ∉ S → σ x = mergeSpin α η x then _ else 0) *
      (if ∀ x : Λ, (x : Site) ∉ S → mergeSpin α η x = τ x then _ else 0) = 0
    by_cases h1 : ∀ x : Λ, (x : Site) ∉ S → σ x = mergeSpin α η x
    · have h2 : ¬ ∀ x : Λ, (x : Site) ∉ S → mergeSpin α η x = τ x := by
        intro hall; exact hOut fun x hx => (h1 x hx).trans (hall x hx)
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma embedSpinOp_isUnitary {Λ S : Finset Site} {d : ℕ} (hS : S ⊆ Λ) {U : SpinOp S d}
    (hU : IsUnitaryMat U) : IsUnitaryMat (embedSpinOp hS U) := by
  unfold IsUnitaryMat at *
  rw [embedSpinOp_conjTranspose, ← embedSpinOp_mul, hU, embedSpinOp_one]

lemma embedSpinOp_posSemidef {Λ S : Finset Site} {d : ℕ} (hS : S ⊆ Λ) {A : SpinOp S d}
    (hA : A.PosSemidef) : (embedSpinOp hS A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hHerm : (embedSpinOp hS A).IsHermitian := by
    rw [Matrix.IsHermitian, embedSpinOp_conjTranspose, hA.isHermitian.eq]
  refine ⟨hHerm, fun v => ?_⟩
  have hquad : star v ⬝ᵥ (embedSpinOp hS A *ᵥ v) =
      ∑ η : SpinBasis (Λ \ S) d,
        star (fun α => v (mergeSpin α η)) ⬝ᵥ (A *ᵥ fun α => v (mergeSpin α η)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Equiv.sum_comp (spinBasisSplitEquiv hS).symm, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro η _
    apply Finset.sum_congr rfl; intro α _
    rw [← Equiv.sum_comp (spinBasisSplitEquiv hS).symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro β _
    rw [Finset.sum_eq_single η]
    · have hOut : ∀ x : Λ, (x : Site) ∉ S → mergeSpin α η x = mergeSpin β η x := by
        intro x hx; simp [mergeSpin, hx]
      change star (v (mergeSpin α η)) * (embedSpinOp hS A (mergeSpin α η) (mergeSpin β η) * v (mergeSpin β η)) = _
      simp only [embedSpinOp]
      rw [if_pos hOut, restrictSpin_mergeSpin, restrictSpin_mergeSpin]; rfl
    · intro η' _ hne
      have hex : ∃ x : ↥(Λ \ S), η x ≠ η' x := by
        by_contra h; push Not at h; exact hne (funext h).symm
      obtain ⟨⟨x, hx⟩, hxe⟩ := hex
      have hxNS : x ∉ S := (Finset.mem_sdiff.mp hx).2
      have hOut : ¬ ∀ y : Λ, (y : Site) ∉ S → mergeSpin α η y = mergeSpin β η' y := by
        intro hall
        have := hall ⟨x, (Finset.mem_sdiff.mp hx).1⟩ hxNS
        simp only [mergeSpin, hxNS, ↓reduceIte] at this
        exact hxe this
      change star (v (mergeSpin α η)) * (embedSpinOp hS A (mergeSpin α η) (mergeSpin β η') * v (mergeSpin β η')) = 0
      simp only [embedSpinOp]
      rw [if_neg hOut, zero_mul, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hquad]
  exact Finset.sum_nonneg fun η _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 _

lemma embedSpinOp_restrictSpinOp {Λ D : Finset Site} {d : ℕ} (hd : 0 < d) (hD : D ⊆ Λ)
    {A : SpinOp Λ d} (hA : SpinSupportedOn D A) :
    embedSpinOp hD (restrictSpinOp (D := D) hd A) = A := by
  ext σ τ
  simp only [embedSpinOp, restrictSpinOp]
  by_cases hOut : ∀ x : Λ, (x : Site) ∉ D → σ x = τ x
  · rw [if_pos hOut]
    apply hA.2 _ _ σ τ
    · intro x hxD; simp [mergeSpin, restrictSpin, hxD]
    · intro x hxND; simp [mergeSpin, hxND, hOut x hxND]
  · rw [if_neg hOut]
    push Not at hOut
    obtain ⟨x, hxND, hne⟩ := hOut
    exact (hA.1 σ τ ⟨x, hxND, hne⟩).symm

lemma restrictSpinOp_embedSpinOp {Λ D : Finset Site} {d : ℕ} (hd : 0 < d) (hD : D ⊆ Λ)
    (A : SpinOp D d) :
    restrictSpinOp (D := D) hd (embedSpinOp hD A) = A := by
  ext σ τ
  have hOut : ∀ x : Λ, (x : Site) ∉ D →
      mergeSpin σ (fun _ : ↥(Λ \ D) => (⟨0, hd⟩ : Fin d)) x =
        mergeSpin τ (fun _ : ↥(Λ \ D) => (⟨0, hd⟩ : Fin d)) x := by
    intro x hx; simp [mergeSpin, hx]
  simp only [restrictSpinOp, embedSpinOp]
  rw [if_pos hOut, restrictSpin_mergeSpin, restrictSpin_mergeSpin]

lemma restrictSpinOp_add {Λ D : Finset Site} {d : ℕ} (hd : 0 < d) (A B : SpinOp Λ d) :
    restrictSpinOp (D := D) hd (A + B) = restrictSpinOp (D := D) hd A + restrictSpinOp (D := D) hd B := rfl

lemma restrictSpinOp_smul {Λ D : Finset Site} {d : ℕ} (hd : 0 < d) (c : ℂ) (A : SpinOp Λ d) :
    restrictSpinOp (D := D) hd (c • A) = c • restrictSpinOp (D := D) hd A := rfl

lemma restrictSpinOp_conjTranspose {Λ D : Finset Site} {d : ℕ} (hd : 0 < d) (A : SpinOp Λ d) :
    (restrictSpinOp (D := D) hd A)ᴴ = restrictSpinOp (D := D) hd Aᴴ := rfl

lemma restrictSpinOp_isHermitian {Λ D : Finset Site} {d : ℕ} (hd : 0 < d)
    {A : SpinOp Λ d} (hA : A.IsHermitian) : (restrictSpinOp (D := D) hd A).IsHermitian := by
  rw [Matrix.IsHermitian, restrictSpinOp_conjTranspose, hA.eq]

lemma restrictSpinOp_mul_of_supp {Λ D : Finset Site} {d : ℕ} (hd : 0 < d) (hD : D ⊆ Λ)
    {A B : SpinOp Λ d} (hA : SpinSupportedOn D A) (hB : SpinSupportedOn D B) :
    restrictSpinOp (D := D) hd (A * B) = restrictSpinOp (D := D) hd A * restrictSpinOp (D := D) hd B := by
  have h1 := embedSpinOp_restrictSpinOp hd hD hA
  have h2 := embedSpinOp_restrictSpinOp hd hD hB
  conv_lhs => rw [← h1, ← h2, ← embedSpinOp_mul]
  exact restrictSpinOp_embedSpinOp hd hD _

lemma restrictSpinOp_supp {Λ D Y : Finset Site} {d : ℕ} (hd : 0 < d) (hD : D ⊆ Λ)
    (hYD : Y ⊆ D) {A : SpinOp Λ d} (hA : SpinSupportedOn Y A) :
    SpinSupportedOn Y (restrictSpinOp (D := D) hd A) := by
  constructor
  · intro σ τ ⟨x, hxNY, hne⟩
    apply hA.1
    refine ⟨⟨x.1, hD x.2⟩, hxNY, ?_⟩
    simpa [mergeSpin, x.2] using hne
  · intro σ₁ τ₁ σ₂ τ₂ hIn hOut
    apply hA.2
    · intro x hxY
      have hxD : (x : Site) ∈ D := hYD hxY
      simpa [mergeSpin, hxD] using hIn ⟨x.1, hxD⟩ hxY
    · intro x hxNY
      by_cases hxD : (x : Site) ∈ D
      · simpa [mergeSpin, hxD] using hOut ⟨x.1, hxD⟩ hxNY
      · simp [mergeSpin, hxD]

lemma restrictSpinOp_opNorm_le {Λ D : Finset Site} {d : ℕ} (hd : 0 < d) (hD : D ⊆ Λ)
    (A : SpinOp Λ d) : opNorm (restrictSpinOp (D := D) hd A) ≤ opNorm A := by
  change ‖(Matrix.toEuclideanLin (restrictSpinOp (D := D) hd A)).toContinuousLinearMap‖ ≤ opNorm A
  rw [ContinuousLinearMap.opNorm_le_iff (opNorm_nonneg A)]
  intro v
  let z0 : SpinBasis (Λ \ D) d := fun _ => ⟨0, hd⟩
  let w : EuclideanSpace ℂ (SpinBasis Λ d) :=
    (WithLp.equiv 2 _).symm fun σ =>
      if restrictSpin Finset.sdiff_subset σ = z0 then v (restrictSpin hD σ) else 0
  have hw_norm : ‖w‖ = ‖v‖ := by
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Equiv.sum_comp (spinBasisSplitEquiv hD).symm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro σ _
      rw [Finset.sum_eq_single z0]
      · have hz : restrictSpin Finset.sdiff_subset (mergeSpin σ z0) = z0 := by
          funext ⟨x, hx⟩; have hxND : x ∉ D := (Finset.mem_sdiff.mp hx).2
          simp [restrictSpin, mergeSpin, hxND]
        simp [w, spinBasisSplitEquiv, hz, restrictSpin_mergeSpin]
      · intro η _ hne
        have hz : restrictSpin Finset.sdiff_subset (mergeSpin σ η) = η := by
          funext ⟨x, hx⟩; have hxND : x ∉ D := (Finset.mem_sdiff.mp hx).2
          simp [restrictSpin, mergeSpin, hxND]
        simp [w, spinBasisSplitEquiv, hz, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    nlinarith [norm_nonneg w, norm_nonneg v]
  have hproj : ‖(Matrix.toEuclideanLin (restrictSpinOp (D := D) hd A)) v‖ ≤
      ‖(Matrix.toEuclideanLin A) w‖ := by
    have hsq : ‖(Matrix.toEuclideanLin (restrictSpinOp (D := D) hd A)) v‖ ^ 2 ≤
        ‖(Matrix.toEuclideanLin A) w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Equiv.sum_comp (spinBasisSplitEquiv hD).symm, Fintype.sum_prod_type]
      apply Finset.sum_le_sum; intro σ _
      refine le_trans ?_ (Finset.single_le_sum (fun η _ => sq_nonneg _) (Finset.mem_univ z0))
      have heq : (Matrix.toEuclideanLin (restrictSpinOp (D := D) hd A) v) σ =
          (Matrix.toEuclideanLin A w) (mergeSpin σ z0) := by
        change (restrictSpinOp (D := D) hd A *ᵥ fun α => v α) σ =
          (A *ᵥ fun τ => w τ) (mergeSpin σ z0)
        simp only [Matrix.mulVec, dotProduct, restrictSpinOp]
        rw [← Equiv.sum_comp (spinBasisSplitEquiv hD).symm, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro τ _
        rw [Finset.sum_eq_single z0]
        · have hz : restrictSpin Finset.sdiff_subset (mergeSpin τ z0) = z0 := by
            funext ⟨x, hx⟩; have hxND : x ∉ D := (Finset.mem_sdiff.mp hx).2
            simp [restrictSpin, mergeSpin, hxND]
          simp [w, spinBasisSplitEquiv, hz, restrictSpin_mergeSpin, z0]
        · intro η _ hne
          have hz : restrictSpin Finset.sdiff_subset (mergeSpin τ η) = η := by
            funext ⟨x, hx⟩; have hxND : x ∉ D := (Finset.mem_sdiff.mp hx).2
            simp [restrictSpin, mergeSpin, hxND]
          simp [w, spinBasisSplitEquiv, hz, hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      simp [spinBasisSplitEquiv, heq]
    nlinarith [norm_nonneg ((Matrix.toEuclideanLin (restrictSpinOp (D := D) hd A)) v),
      norm_nonneg ((Matrix.toEuclideanLin A) w)]
  have hLw : ‖(Matrix.toEuclideanLin A) w‖ ≤ opNorm A * ‖w‖ := by
    let L := (Matrix.toEuclideanLin A).toContinuousLinearMap
    have hL : ‖L‖ = opNorm A := by
      change ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ = ‖A‖
      rw [Matrix.l2_opNorm_def]; rfl
    rw [← hL]
    exact ContinuousLinearMap.le_opNorm L w
  rw [hw_norm] at hLw
  exact le_trans hproj hLw

lemma restrictSpinOp_posSemidef {Λ D : Finset Site} {d : ℕ} (hd : 0 < d) (hD : D ⊆ Λ)
    {A : SpinOp Λ d} (hA : A.PosSemidef) : (restrictSpinOp (D := D) hd A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨restrictSpinOp_isHermitian hd hA.isHermitian, fun v => ?_⟩
  let z0 : SpinBasis (Λ \ D) d := fun _ => ⟨0, hd⟩
  let w : SpinBasis Λ d → ℂ := fun σ =>
    if restrictSpin Finset.sdiff_subset σ = z0 then v (restrictSpin hD σ) else 0
  have heq : star v ⬝ᵥ (restrictSpinOp (D := D) hd A *ᵥ v) = star w ⬝ᵥ (A *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, restrictSpinOp]
    rw [← Equiv.sum_comp (spinBasisSplitEquiv hD).symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro σ _
    rw [Finset.sum_eq_single z0]
    · have hz1 : restrictSpin Finset.sdiff_subset (mergeSpin σ z0) = z0 := by
        funext ⟨x, hx⟩; have hxND : x ∉ D := (Finset.mem_sdiff.mp hx).2
        simp [restrictSpin, mergeSpin, hxND]
      simp only [spinBasisSplitEquiv, Equiv.coe_fn_symm_mk, Pi.star_apply, w, hz1, ↓reduceIte,
        restrictSpin_mergeSpin]
      congr 1
      rw [← Equiv.sum_comp (spinBasisSplitEquiv hD).symm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro τ _
      rw [Finset.sum_eq_single z0]
      · have hz2 : restrictSpin Finset.sdiff_subset (mergeSpin τ z0) = z0 := by
          funext ⟨x, hx⟩; have hxND : x ∉ D := (Finset.mem_sdiff.mp hx).2
          simp [restrictSpin, mergeSpin, hxND]
        simp [spinBasisSplitEquiv, hz2, restrictSpin_mergeSpin, z0]
      · intro η _ hne
        have hz2 : restrictSpin Finset.sdiff_subset (mergeSpin τ η) = η := by
          funext ⟨x, hx⟩; have hxND : x ∉ D := (Finset.mem_sdiff.mp hx).2
          simp [restrictSpin, mergeSpin, hxND]
        simp [spinBasisSplitEquiv, hz2, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro η _ hne
      have hz1 : restrictSpin Finset.sdiff_subset (mergeSpin σ η) = η := by
        funext ⟨x, hx⟩; have hxND : x ∉ D := (Finset.mem_sdiff.mp hx).2
        simp [restrictSpin, mergeSpin, hxND]
      simp [spinBasisSplitEquiv, w, hz1, hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [heq]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 w

lemma partialTraceSpin_add {Λ S : Finset Site} {d : ℕ} (A B : SpinOp Λ d) :
    partialTraceSpin (Λ := Λ) (S := S) (A + B) =
      partialTraceSpin (Λ := Λ) (S := S) A + partialTraceSpin (Λ := Λ) (S := S) B := by
  ext σ τ; simp [partialTraceSpin, Finset.sum_add_distrib]

lemma partialTraceSpin_sub {Λ S : Finset Site} {d : ℕ} (A B : SpinOp Λ d) :
    partialTraceSpin (Λ := Λ) (S := S) (A - B) =
      partialTraceSpin (Λ := Λ) (S := S) A - partialTraceSpin (Λ := Λ) (S := S) B := by
  ext σ τ; simp [partialTraceSpin, Finset.sum_sub_distrib]

lemma partialTraceSpin_smul {Λ S : Finset Site} {d : ℕ} (c : ℂ) (A : SpinOp Λ d) :
    partialTraceSpin (Λ := Λ) (S := S) (c • A) = c • partialTraceSpin (Λ := Λ) (S := S) A := by
  ext σ τ; simp [partialTraceSpin, Finset.mul_sum]

lemma partialTraceSpin_sum {α : Type*} {Λ S : Finset Site} {d : ℕ}
    (s : Finset α) (f : α → SpinOp Λ d) :
    partialTraceSpin (Λ := Λ) (S := S) (∑ x ∈ s, f x) =
      ∑ x ∈ s, partialTraceSpin (Λ := Λ) (S := S) (f x) := by
  ext σ τ; simp [partialTraceSpin]; rw [Finset.sum_comm]

lemma partialTraceSpin_posSemidef {Λ S : Finset Site} {d : ℕ} (hS : S ⊆ Λ)
    {A : SpinOp Λ d} (hA : A.PosSemidef) :
    (partialTraceSpin (Λ := Λ) (S := S) A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hHerm : (partialTraceSpin (Λ := Λ) (S := S) A).IsHermitian := by
    ext σ τ
    simp only [Matrix.conjTranspose_apply, partialTraceSpin, star_sum]
    apply Finset.sum_congr rfl; intro η _
    exact congrFun (congrFun hA.isHermitian.eq (mergeSpin σ η)) (mergeSpin τ η)
  refine ⟨hHerm, fun v => ?_⟩
  have heq : star v ⬝ᵥ (partialTraceSpin (Λ := Λ) (S := S) A *ᵥ v) =
      ∑ η : SpinBasis (Λ \ S) d,
        star (fun α => if restrictSpin Finset.sdiff_subset α = η then v (restrictSpin hS α) else 0) ⬝ᵥ
          (A *ᵥ fun α => if restrictSpin Finset.sdiff_subset α = η then v (restrictSpin hS α) else 0) := by
    simp only [dotProduct, Matrix.mulVec, partialTraceSpin]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      arg 2; ext σ
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro η _
    symm
    rw [← Equiv.sum_comp (spinBasisSplitEquiv hS).symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro σ _
    rw [Finset.sum_eq_single η]
    · have hz1 : restrictSpin Finset.sdiff_subset (mergeSpin σ η) = η := by
        funext ⟨x, hx⟩; have hxNS : x ∉ S := (Finset.mem_sdiff.mp hx).2
        simp [restrictSpin, mergeSpin, hxNS]
      simp only [spinBasisSplitEquiv, Equiv.coe_fn_symm_mk, Pi.star_apply, hz1, ↓reduceIte,
        restrictSpin_mergeSpin]
      rw [← Equiv.sum_comp (spinBasisSplitEquiv hS).symm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro τ _
      rw [Finset.sum_eq_single η]
      · have hz2 : restrictSpin Finset.sdiff_subset (mergeSpin τ η) = η := by
          funext ⟨x, hx⟩; have hxNS : x ∉ S := (Finset.mem_sdiff.mp hx).2
          simp [restrictSpin, mergeSpin, hxNS]
        simp [spinBasisSplitEquiv, hz2, restrictSpin_mergeSpin]
      · intro η' _ hne
        have hz2 : restrictSpin Finset.sdiff_subset (mergeSpin τ η') = η' := by
          funext ⟨x, hx⟩; have hxNS : x ∉ S := (Finset.mem_sdiff.mp hx).2
          simp [restrictSpin, mergeSpin, hxNS]
        simp [spinBasisSplitEquiv, hz2, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro η' _ hne
      have hz1 : restrictSpin Finset.sdiff_subset (mergeSpin σ η') = η' := by
        funext ⟨x, hx⟩; have hxNS : x ∉ S := (Finset.mem_sdiff.mp hx).2
        simp [restrictSpin, mergeSpin, hxNS]
      simp [spinBasisSplitEquiv, hz1, hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [heq]
  exact Finset.sum_nonneg fun η _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 _

lemma partialTraceSpin_loewnerLe {Λ S : Finset Site} {d : ℕ} (hS : S ⊆ Λ)
    {A B : SpinOp Λ d} (hAB : loewnerLe A B) :
    loewnerLe (partialTraceSpin (Λ := Λ) (S := S) A) (partialTraceSpin (Λ := Λ) (S := S) B) := by
  unfold loewnerLe at *
  rw [← partialTraceSpin_sub]
  exact partialTraceSpin_posSemidef hS hAB

lemma partialTraceSpin_conj_unitary_outside {Λ S : Finset Site} {d : ℕ} (hS : S ⊆ Λ)
    (U : SpinOp (Λ \ S) d) (hU : IsUnitaryMat U) (A : SpinOp Λ d) :
    let Uemb := embedSpinOp Finset.sdiff_subset U
    partialTraceSpin (Λ := Λ) (S := S) (Uemb * A * Uembᴴ) =
      partialTraceSpin (Λ := Λ) (S := S) A := by
  intro Uemb
  have hUU' : U * Uᴴ = 1 := isUnitaryMat_mul_conjTranspose hU
  ext σ τ
  simp only [partialTraceSpin]
  have hterm : ∀ η : SpinBasis (Λ \ S) d,
      (Uemb * A * Uembᴴ) (mergeSpin σ η) (mergeSpin τ η) =
        ∑ η₁ : SpinBasis (Λ \ S) d, ∑ η₂ : SpinBasis (Λ \ S) d,
          U η η₁ * A (mergeSpin σ η₁) (mergeSpin τ η₂) * star (U η η₂) := by
    intro η
    simp only [Matrix.mul_apply, Uemb, embedSpinOp_conjTranspose]
    have hL : ∀ ζ : SpinBasis Λ d,
        (∑ ξ : SpinBasis Λ d, embedSpinOp Finset.sdiff_subset U (mergeSpin σ η) ξ * A ξ ζ) =
          ∑ η₁ : SpinBasis (Λ \ S) d, U η η₁ * A (mergeSpin σ η₁) ζ := by
      intro ζ
      rw [← Equiv.sum_comp (spinBasisSplitEquiv hS).symm, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single σ]
      · apply Finset.sum_congr rfl; intro η₁ _
        have hOut : ∀ x : Λ, (x : Site) ∉ Λ \ S → mergeSpin σ η x = mergeSpin σ η₁ x := by
          intro x hx
          have hxS : (x : Site) ∈ S := by
            by_contra hxNS; exact hx (Finset.mem_sdiff.mpr ⟨x.2, hxNS⟩)
          simp [mergeSpin, hxS]
        have hr1 : restrictSpin Finset.sdiff_subset (mergeSpin σ η) = η := by
          funext ⟨x, hx⟩; have hxNS : x ∉ S := (Finset.mem_sdiff.mp hx).2
          simp [restrictSpin, mergeSpin, hxNS]
        have hr2 : restrictSpin Finset.sdiff_subset (mergeSpin σ η₁) = η₁ := by
          funext ⟨x, hx⟩; have hxNS : x ∉ S := (Finset.mem_sdiff.mp hx).2
          simp [restrictSpin, mergeSpin, hxNS]
        change (if ∀ x : Λ, (x : Site) ∉ Λ \ S → mergeSpin σ η x = mergeSpin σ η₁ x then
          U (restrictSpin Finset.sdiff_subset (mergeSpin σ η)) (restrictSpin Finset.sdiff_subset (mergeSpin σ η₁)) else 0) * _ = _
        rw [if_pos hOut, hr1, hr2]; rfl
      · intro σ' _ hne
        apply Finset.sum_eq_zero; intro η₁ _
        have hex : ∃ x : S, σ x ≠ σ' x := by
          by_contra h; push Not at h; exact hne (funext h).symm
        obtain ⟨⟨x, hxS⟩, hxe⟩ := hex
        have hOut : ¬ ∀ y : Λ, (y : Site) ∉ Λ \ S → mergeSpin σ η y = mergeSpin σ' η₁ y := by
          intro hall
          have hxnot : x ∉ Λ \ S := fun h => (Finset.mem_sdiff.mp h).2 hxS
          have := hall ⟨x, hS hxS⟩ hxnot
          simp only [mergeSpin, hxS, ↓reduceIte] at this
          exact hxe this
        change (if ∀ y : Λ, (y : Site) ∉ Λ \ S → mergeSpin σ η y = mergeSpin σ' η₁ y then _ else 0) * _ = 0
        rw [if_neg hOut, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hL]
    rw [← Equiv.sum_comp (spinBasisSplitEquiv hS).symm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single τ]
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro η₁ _
      apply Finset.sum_congr rfl; intro η₂ _
      have hOut : ∀ x : Λ, (x : Site) ∉ Λ \ S → mergeSpin τ η₂ x = mergeSpin τ η x := by
        intro x hx
        have hxS : (x : Site) ∈ S := by
          by_contra hxNS; exact hx (Finset.mem_sdiff.mpr ⟨x.2, hxNS⟩)
        simp [mergeSpin, hxS]
      have hr1 : restrictSpin Finset.sdiff_subset (mergeSpin τ η₂) = η₂ := by
        funext ⟨x, hx⟩; have hxNS : x ∉ S := (Finset.mem_sdiff.mp hx).2
        simp [restrictSpin, mergeSpin, hxNS]
      have hr2 : restrictSpin Finset.sdiff_subset (mergeSpin τ η) = η := by
        funext ⟨x, hx⟩; have hxNS : x ∉ S := (Finset.mem_sdiff.mp hx).2
        simp [restrictSpin, mergeSpin, hxNS]
      change U η η₁ * A (mergeSpin σ η₁) (mergeSpin τ η₂) *
        embedSpinOp Finset.sdiff_subset Uᴴ (mergeSpin τ η₂) (mergeSpin τ η) = _
      simp only [embedSpinOp]
      rw [if_pos hOut, hr1, hr2, Matrix.conjTranspose_apply]
    · intro τ' _ hne
      apply Finset.sum_eq_zero; intro η₂ _
      have hex : ∃ x : S, τ' x ≠ τ x := by
        by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨⟨x, hxS⟩, hxe⟩ := hex
      have hOut : ¬ ∀ y : Λ, (y : Site) ∉ Λ \ S → mergeSpin τ' η₂ y = mergeSpin τ η y := by
        intro hall
        have hxnot : x ∉ Λ \ S := fun h => (Finset.mem_sdiff.mp h).2 hxS
        have := hall ⟨x, hS hxS⟩ hxnot
        simp only [mergeSpin, hxS, ↓reduceIte] at this
        exact hxe this
      change _ * (if ∀ y : Λ, (y : Site) ∉ Λ \ S → mergeSpin τ' η₂ y = mergeSpin τ η y then _ else 0) = 0
      rw [if_neg hOut, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simp_rw [hterm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext η₁; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro η₁ _
  rw [Finset.sum_eq_single η₁]
  · have hcol : ∑ η : SpinBasis (Λ \ S) d, U η η₁ * star (U η η₁) = 1 := by
      have h := congrFun (congrFun hU η₁) η₁
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
      simpa [mul_comm] using h
    calc ∑ η : SpinBasis (Λ \ S) d, U η η₁ * A (mergeSpin σ η₁) (mergeSpin τ η₁) * star (U η η₁)
        = A (mergeSpin σ η₁) (mergeSpin τ η₁) * ∑ η : SpinBasis (Λ \ S) d, U η η₁ * star (U η η₁) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro η _; ring
      _ = A (mergeSpin σ η₁) (mergeSpin τ η₁) := by rw [hcol, mul_one]
  · intro η₂ _ hne
    have hcol : ∑ η : SpinBasis (Λ \ S) d, U η η₁ * star (U η η₂) = 0 := by
      have h := congrFun (congrFun hU η₂) η₁
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne hne] at h
      simpa [mul_comm] using h
    calc ∑ η : SpinBasis (Λ \ S) d, U η η₁ * A (mergeSpin σ η₁) (mergeSpin τ η₂) * star (U η η₂)
        = A (mergeSpin σ η₁) (mergeSpin τ η₂) * ∑ η : SpinBasis (Λ \ S) d, U η η₁ * star (U η η₂) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro η _; ring
      _ = 0 := by rw [hcol, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Entry formula for `prodSpinContacts` when `Ki` are pairwise disjoint and cover `K`. -/
lemma prodSpinContacts_apply_of_partition {K : Finset Site} {p d : ℕ} {Ki : Fin p → Finset Site}
    (hKsub : ∀ i : Fin p, Ki i ⊆ K)
    (hKeq : K = Finset.univ.biUnion Ki)
    (hDisj : ∀ i j : Fin p, i ≠ j → Disjoint (Ki i) (Ki j))
    (σ : (i : Fin p) → SpinOp (Ki i) d)
    (α β : SpinBasis K d) :
    prodSpinContacts hKsub σ α β =
      ∏ i : Fin p, σ i (restrictSpin (hKsub i) α) (restrictSpin (hKsub i) β) := by
  classical
  -- Prove a more general statement for any nodup list `l : List (Fin p)`.
  suffices hgen : ∀ (l : List (Fin p)), l.Nodup → ∀ (α β : SpinBasis K d),
      (l.foldr (fun i acc => embedSpinOp (hKsub i) (σ i) * acc) 1) α β =
        if ∀ x : K, (∀ i ∈ l, (x : Site) ∉ Ki i) → α x = β x then
          (l.map fun i => σ i (restrictSpin (hKsub i) α) (restrictSpin (hKsub i) β)).prod
        else 0 by
    have h := hgen (List.finRange p) (List.nodup_finRange p) α β
    have hcond : ∀ x : K, (∀ i ∈ List.finRange p, (x : Site) ∉ Ki i) → α x = β x := by
      intro x hall
      exfalso
      have hx : (x : Site) ∈ Finset.univ.biUnion Ki := hKeq ▸ x.2
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
      exact hall i (List.mem_finRange i) hxi
    rw [prodSpinContacts, h, if_pos hcond]
    rw [Fin.prod_univ_def]
  intro l
  induction l with
  | nil =>
    intro _ α β
    simp only [List.foldr_nil, List.map_nil, List.prod_nil, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, forall_const, Matrix.one_apply]
    by_cases h : α = β
    · subst h; simp
    · have h' : ¬ ∀ x : K, α x = β x := fun hall => h (funext hall)
      rw [if_neg h, if_neg h']
  | cons i xs ih =>
    intro hnodup α β
    obtain ⟨hi_not, hxs_nodup⟩ := List.nodup_cons.mp hnodup
    simp only [List.foldr_cons, Matrix.mul_apply, List.map_cons, List.prod_cons]
    let γ₀ : SpinBasis K d := fun x => if (x : Site) ∈ Ki i then β x else α x
    rw [Finset.sum_eq_single γ₀]
    · rw [ih hxs_nodup γ₀ β]
      have hOut_i : ∀ x : K, (x : Site) ∉ Ki i → α x = γ₀ x := by
        intro x hx; simp [γ₀, hx]
      have hr_γ₀ : restrictSpin (hKsub i) γ₀ = restrictSpin (hKsub i) β := by
        funext ⟨x, hx⟩; simp [restrictSpin, γ₀, hx]
      simp only [embedSpinOp]
      rw [if_pos hOut_i, hr_γ₀]
      have hcond_iff : (∀ x : K, (∀ j ∈ xs, (x : Site) ∉ Ki j) → γ₀ x = β x) ↔
          (∀ x : K, (∀ j ∈ i :: xs, (x : Site) ∉ Ki j) → α x = β x) := by
        constructor
        · intro h x hall
          have hxni : (x : Site) ∉ Ki i := hall i (List.mem_cons_self ..)
          have h1 := h x (fun j hj => hall j (List.mem_cons_of_mem i hj))
          simpa [γ₀, hxni] using h1
        · intro h x hall
          by_cases hxi : (x : Site) ∈ Ki i
          · simp [γ₀, hxi]
          · simp only [γ₀, hxi, ↓reduceIte]
            exact h x fun j hj => by
              rcases List.mem_cons.mp hj with rfl | hj'
              · exact hxi
              · exact hall j hj'
      by_cases hc : ∀ x : K, (∀ j ∈ i :: xs, (x : Site) ∉ Ki j) → α x = β x
      · rw [if_pos (hcond_iff.mpr hc), if_pos hc]
        congr 1
        apply congrArg List.prod
        apply List.map_congr_left
        intro j hj
        have hij : i ≠ j := fun heq => hi_not (heq ▸ hj)
        have hdisj := hDisj i j hij
        have hr : restrictSpin (hKsub j) γ₀ = restrictSpin (hKsub j) α := by
          funext ⟨x, hxj⟩
          have hxni : x ∉ Ki i := Finset.disjoint_right.mp hdisj hxj
          simp [restrictSpin, γ₀, hxni]
        rw [hr]
      · rw [if_neg (mt hcond_iff.mp hc), if_neg hc, mul_zero]
    · intro γ _ hne
      have hex : ∃ x : K, γ x ≠ γ₀ x := by
        by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨x, hx⟩ := hex
      by_cases hxi : (x : Site) ∈ Ki i
      · rw [ih hxs_nodup γ β]
        have hnot : ¬ ∀ y : K, (∀ j ∈ xs, (y : Site) ∉ Ki j) → γ y = β y := by
          intro hall
          have h1 : γ x = β x := hall x fun j hj =>
            Finset.disjoint_left.mp (hDisj i j (fun heq => hi_not (heq ▸ hj))) hxi
          simp [γ₀, hxi] at hx
          exact hx h1
        rw [if_neg hnot, mul_zero]
      · have hnot : ¬ ∀ y : K, (y : Site) ∉ Ki i → α y = γ y := by
          intro hall
          have h1 := hall x hxi
          simp [γ₀, hxi] at hx
          exact hx h1.symm
        simp only [embedSpinOp]
        rw [if_neg hnot, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))

/-! ## 4. Commuting-factor polymer decomposition (`b1_commuting_factor_decomposition`) -/

/-- Full commuting-factor polymer decomposition of `gibbsUnnorm β sys.H` for any
`CommutingPerturbedSpinHam Λ d R J lam` with `0 < β` and `lam ≤ b1Lambda0 β J R`.
Unites `b1_dyson_polymer_activities` and `b1_polymer_expansion_engine_exact` into
a positive sum of commuting-factor words `ω ℱ` with exact tail inequality `(5.2)`. -/
theorem b1_commuting_factor_decomposition
    {Λ : Finset Site} {d R : ℕ} {β J lam : ℝ}
    (sys : CommutingPerturbedSpinHam Λ d R J lam)
    (hβ : 0 < β) (hlam : lam ≤ b1Lambda0 β J R) :
    open Classical in
    let valid : Finset (Finset (Finset Site)) :=
      Λ.powerset.powerset.filter (IsB1ValidFamily R Λ)
    let L2 : Finset Site → Finset Site := fun P => P.biUnion fun x => linfBall Λ (2 * R) x
    let L3 : Finset Site → Finset Site := fun P => P.biUnion fun x => linfBall Λ (3 * R) x
    let unassigned : Finset (Finset Site) → Finset (Finset Site) :=
      fun ℱ => Λ.powerset.filter fun Y => sys.h Y ≠ 0 ∧ ∀ P ∈ ℱ, Disjoint Y (L2 P)
    let ν : ℝ := 3 * Real.exp 1 * b1ParamA R / 2
    ∃ (C : Finset Site → SpinOp Λ d)
      (w_scalar : Finset (Finset Site) → ℝ)
      (ω : Finset (Finset Site) → SpinOp Λ d),
      (∀ ℱ ∈ valid, 0 < w_scalar ℱ) ∧
      (∀ P : Finset Site, IsB1Connected R P →
        (C P).PosSemidef ∧ SpinSupportedOn (L3 P) (C P)) ∧
      (∀ P Q : Finset Site, B1Compatible R P Q → C P * C Q = C Q * C P) ∧
      (∀ ℱ ∈ valid, ∀ P ∈ ℱ, ∀ Y ∈ unassigned ℱ,
        C P * matExp ((-β : ℂ) • sys.h Y) = matExp ((-β : ℂ) • sys.h Y) * C P) ∧
      (∀ Y₁ Y₂ : Finset Site,
        matExp ((-β : ℂ) • sys.h Y₁) * matExp ((-β : ℂ) • sys.h Y₂) =
          matExp ((-β : ℂ) • sys.h Y₂) * matExp ((-β : ℂ) • sys.h Y₁)) ∧
      (∀ ℱ ∈ valid,
        ω ℱ = (w_scalar ℱ : ℂ) •
          ((ℱ.toList.foldr (fun P acc => C P * acc) 1) *
           ((unassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1))) ∧
      (∀ ℱ ∈ valid, (ω ℱ).PosSemidef) ∧
      gibbsUnnorm β sys.H = ∑ ℱ ∈ valid, ω ℱ ∧
      (∀ ℱ₀ ∈ valid,
        loewnerLe
          (∑ ℱ ∈ valid.filter (fun ℱ => ℱ₀ ⊆ ℱ), ω ℱ)
          (((ν ^ (∑ P ∈ ℱ₀, P.card) : ℝ) : ℂ) • gibbsUnnorm β sys.H)) := by
  classical
  dsimp only
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one sys.hd
  haveI : Nonempty (SpinBasis Λ d) := ⟨fun _ => ⟨0, hd_pos⟩⟩
  set a : ℝ := b1ParamA R
  set ν : ℝ := 3 * Real.exp 1 * a / 2
  set valid : Finset (Finset (Finset Site)) :=
    Λ.powerset.powerset.filter (IsB1ValidFamily R Λ)
  let L2 : Finset Site → Finset Site := fun P => P.biUnion fun x => linfBall Λ (2 * R) x
  let L3 : Finset Site → Finset Site := fun P => P.biUnion fun x => linfBall Λ (3 * R) x
  let assigned : Finset Site → Finset (Finset Site) :=
    fun P => Λ.powerset.filter fun Y => sys.h Y ≠ 0 ∧ ¬ Disjoint Y (L2 P)
  let unassigned : Finset (Finset Site) → Finset (Finset Site) :=
    fun ℱ => Λ.powerset.filter fun Y => sys.h Y ≠ 0 ∧ ∀ P ∈ ℱ, Disjoint Y (L2 P)
  -- Step 1: Dyson polymer activities and positive expansion engine.
  obtain ⟨K, hK_herm, hK_supp, hK_norm, hK_Z⟩ := b1_dyson_polymer_activities sys hβ hlam
  have hL2_disj : ∀ P Q : Finset Site, B1Compatible R P Q → Disjoint (L2 P) (L2 Q) := by
    intro P Q hcomp
    rw [Finset.disjoint_left]
    intro w hwP hwQ
    obtain ⟨x, hxP, hwx⟩ := Finset.mem_biUnion.mp hwP
    obtain ⟨y, hyQ, hwy⟩ := Finset.mem_biUnion.mp hwQ
    have h1 : linfDist x w ≤ 2 * R := (Finset.mem_filter.mp hwx).2
    have h2 : linfDist y w ≤ 2 * R := (Finset.mem_filter.mp hwy).2
    have h3 : linfDist x y ≤ linfDist x w + linfDist w y := linfDist_triangle_b1 x w y
    rw [linfDist_symm_b1 w y] at h3
    have h4 := hcomp x hxP y hyQ
    omega
  have hL3_disj : ∀ P Q : Finset Site, B1Compatible R P Q → Disjoint (L3 P) (L3 Q) := by
    intro P Q hcomp
    rw [Finset.disjoint_left]
    intro w hwP hwQ
    obtain ⟨x, hxP, hwx⟩ := Finset.mem_biUnion.mp hwP
    obtain ⟨y, hyQ, hwy⟩ := Finset.mem_biUnion.mp hwQ
    have h1 : linfDist x w ≤ 3 * R := (Finset.mem_filter.mp hwx).2
    have h2 : linfDist y w ≤ 3 * R := (Finset.mem_filter.mp hwy).2
    have h3 : linfDist x y ≤ linfDist x w + linfDist w y := linfDist_triangle_b1 x w y
    rw [linfDist_symm_b1 w y] at h3
    have h4 := hcomp x hxP y hyQ
    omega
  have hK_comm : ∀ P Q : Finset Site, B1Compatible R P Q → K P * K Q = K Q * K P :=
    fun P Q hcomp => spinSupportedOn_comm_b1 (hK_supp P) (hK_supp Q) (hL2_disj P Q hcomp)
  obtain ⟨Z, z, hB_bounds, hzZ_pos, hZ_mix, _, hZ_tail, hZ_exact⟩ :=
    b1_polymer_expansion_engine_exact Λ R sys.hR K hK_herm hK_comm hK_norm
  let B : Finset Site → SpinOp Λ d := fun P => 1 + ((a ^ P.card : ℝ)⁻¹ : ℂ) • K P
  obtain ⟨Z_Λ_dyson, hZ_dyson_eq, hZ_gibbs⟩ := hK_Z Λ (Finset.Subset.refl Λ)
  obtain ⟨c_scalar, hc_pos, hgibbs_eq⟩ := hZ_gibbs rfl
  have hZ_match : Z Λ = Z_Λ_dyson := by
    rw [hZ_exact Λ (Finset.Subset.refl Λ), hZ_dyson_eq]
  rw [← hZ_match] at hgibbs_eq
  -- Step 2: Define `H_P`, `C_P`, `w_scalar`, `ω`.
  let HP : Finset Site → SpinOp Λ d := fun P => ∑ Y ∈ assigned P, sys.h Y
  let C : Finset Site → SpinOp Λ d := fun P =>
    matExp (((-β / 2 : ℝ) : ℂ) • HP P) * B P * matExp (((-β / 2 : ℝ) : ℂ) • HP P)
  let E0 : SpinOp Λ d := matExp (((-β / 2 : ℝ) : ℂ) • sys.H0)
  have hH0_herm : sys.H0.IsHermitian := by
    simp only [CommutingPerturbedSpinHam.H0, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun Y _ => (sys.h_herm Y).eq
  have hE0_herm : E0.IsHermitian := matExp_real_smul_isHermitian hH0_herm (-β / 2)
  have hHP_herm : ∀ P : Finset Site, (HP P).IsHermitian := by
    intro P
    simp only [HP, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun Y _ => (sys.h_herm Y).eq
  have hHP_supp : ∀ P : Finset Site, SpinSupportedOn (L3 P) (HP P) := by
    intro P
    apply spinSupportedOn_sum_b1
    intro Y hY
    obtain ⟨hYΛ, hhne, hnd⟩ := Finset.mem_filter.mp hY
    apply spinSupportedOn_mono' _ (sys.h_supp Y)
    intro y hyY
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨u, huY, huL2⟩ := hnd
    obtain ⟨x, hxP, hux⟩ := Finset.mem_biUnion.mp huL2
    refine Finset.mem_biUnion.mpr ⟨x, hxP, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hYΛ hyY, ?_⟩⟩
    have h1 : linfDist x u ≤ 2 * R := (Finset.mem_filter.mp hux).2
    have h2 : linfDist u y ≤ R := le_trans (linfDist_le_linfDiam huY hyY) (sys.h_diam Y hhne)
    exact le_trans (linfDist_triangle_b1 x u y) (by omega)
  have hB_supp : ∀ P : Finset Site, SpinSupportedOn (L2 P) (B P) := fun P =>
    spinSupportedOn_add_b1 spinSupportedOn_one_b1 (spinSupportedOn_smul_b1 _ (hK_supp P))
  have hL2_sub_L3 : ∀ P : Finset Site, L2 P ⊆ L3 P := by
    intro P y hy
    obtain ⟨x, hxP, hyb⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨hyΛ, hdist⟩ := Finset.mem_filter.mp hyb
    exact Finset.mem_biUnion.mpr ⟨x, hxP, Finset.mem_filter.mpr ⟨hyΛ, by omega⟩⟩
  have hC_supp : ∀ P : Finset Site, SpinSupportedOn (L3 P) (C P) := by
    intro P
    have hE := spinSupportedOn_matExp_b1 (spinSupportedOn_smul_b1 (((-β / 2 : ℝ) : ℂ)) (hHP_supp P))
    exact spinSupportedOn_mul_b1 (spinSupportedOn_mul_b1 hE (spinSupportedOn_mono' (hL2_sub_L3 P) (hB_supp P))) hE
  have hC_pos : ∀ P : Finset Site, IsB1Connected R P → (C P).PosSemidef := by
    intro P hP
    have hBpos : (B P).PosSemidef := by
      have h1 : loewnerLe (((1 : ℝ) / 2 : ℂ) • (1 : SpinOp Λ d)) (B P) := (hB_bounds P hP).1
      have h2 : loewnerLe (0 : SpinOp Λ d) (((1 : ℝ) / 2 : ℂ) • (1 : SpinOp Λ d)) := by
        unfold loewnerLe; rw [sub_zero]
        have hc : (0 : ℂ) ≤ ((1 : ℝ) / 2 : ℂ) := by
          simpa using complex_ofReal_nonneg_b1 (show (0 : ℝ) ≤ (1 : ℝ) / 2 by norm_num)
        exact Matrix.PosSemidef.one.smul hc
      have h3 := loewnerLe_trans h2 h1
      simpa [loewnerLe] using h3
    have hEherm := matExp_real_smul_isHermitian (hHP_herm P) (-β / 2)
    have h := hBpos.conjTranspose_mul_mul_same (matExp (((-β / 2 : ℝ) : ℂ) • HP P))
    simpa only [C, hEherm.eq] using h
  have hC_comm : ∀ P Q : Finset Site, B1Compatible R P Q → C P * C Q = C Q * C P :=
    fun P Q hcomp => spinSupportedOn_comm_b1 (hC_supp P) (hC_supp Q) (hL3_disj P Q hcomp)
  have hh_exp_comm : ∀ Y₁ Y₂ : Finset Site,
      matExp ((-β : ℂ) • sys.h Y₁) * matExp ((-β : ℂ) • sys.h Y₂) =
        matExp ((-β : ℂ) • sys.h Y₂) * matExp ((-β : ℂ) • sys.h Y₁) := by
    intro Y₁ Y₂
    apply matExp_comm_of_comm_b1
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, sys.h_comm Y₁ Y₂]
  have hCY_comm : ∀ ℱ ∈ valid, ∀ P ∈ ℱ, ∀ Y ∈ unassigned ℱ,
      C P * matExp ((-β : ℂ) • sys.h Y) = matExp ((-β : ℂ) • sys.h Y) * C P := by
    intro ℱ _ P hP Y hY
    have hdisjY : Disjoint Y (L2 P) := (Finset.mem_filter.mp hY).2.2 P hP
    have hB_Y : B P * matExp ((-β : ℂ) • sys.h Y) = matExp ((-β : ℂ) • sys.h Y) * B P :=
      spinSupportedOn_comm_b1 (hB_supp P)
        (spinSupportedOn_matExp_b1 (spinSupportedOn_smul_b1 _ (sys.h_supp Y))) hdisjY.symm
    have hHP_Y : HP P * sys.h Y = sys.h Y * HP P := by
      simp only [HP, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun Y' _ => sys.h_comm Y' Y
    have hE_Y : matExp (((-β / 2 : ℝ) : ℂ) • HP P) * matExp ((-β : ℂ) • sys.h Y) =
        matExp ((-β : ℂ) • sys.h Y) * matExp (((-β / 2 : ℝ) : ℂ) • HP P) := by
      apply matExp_comm_of_comm_b1
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hHP_Y, smul_comm]
    simp only [C, Matrix.mul_assoc]
    rw [hE_Y, ← Matrix.mul_assoc (B P), hB_Y, Matrix.mul_assoc, ← Matrix.mul_assoc (matExp _),
      hE_Y, Matrix.mul_assoc]
  -- Disjointness of `assigned P` across `P ∈ ℱ` and decomposition of `sys.H0`.
  have hassigned_disj : ∀ ℱ ∈ valid, ∀ P ∈ ℱ, ∀ Q ∈ ℱ, P ≠ Q → Disjoint (assigned P) (assigned Q) := by
    intro ℱ hℱ P hP Q hQ hPQ
    have hval := (Finset.mem_filter.mp hℱ).2
    rw [Finset.disjoint_left]
    intro Y hYP hYQ
    obtain ⟨_, hhne, hndP⟩ := Finset.mem_filter.mp hYP
    obtain ⟨_, _, hndQ⟩ := Finset.mem_filter.mp hYQ
    rw [Finset.not_disjoint_iff] at hndP hndQ
    obtain ⟨u, huY, huP⟩ := hndP
    obtain ⟨v, hvY, hvQ⟩ := hndQ
    obtain ⟨x, hxP, hux⟩ := Finset.mem_biUnion.mp huP
    obtain ⟨y, hyQ, hvy⟩ := Finset.mem_biUnion.mp hvQ
    have h1 : linfDist x u ≤ 2 * R := (Finset.mem_filter.mp hux).2
    have h2 : linfDist y v ≤ 2 * R := (Finset.mem_filter.mp hvy).2
    have h3 : linfDist u v ≤ R := le_trans (linfDist_le_linfDiam huY hvY) (sys.h_diam Y hhne)
    have ht1 := linfDist_triangle_b1 x u v
    have ht2 := linfDist_triangle_b1 x v y
    rw [linfDist_symm_b1 v y] at ht2
    have h4 := hval.2 P hP Q hQ hPQ x hxP y hyQ
    omega
  have hH0_split : ∀ ℱ ∈ valid,
      sys.H0 = (∑ P ∈ ℱ, HP P) + ∑ Y ∈ unassigned ℱ, sys.h Y := by
    intro ℱ hℱ
    have hH0_nz : sys.H0 = ∑ Y ∈ Λ.powerset.filter (fun Y => sys.h Y ≠ 0), sys.h Y := by
      unfold CommutingPerturbedSpinHam.H0
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro Y _ hnot
      simp only [Finset.mem_filter, not_and, not_not] at hnot
      exact hnot ‹_›
    rw [hH0_nz, ← Finset.sum_biUnion (fun P hP Q hQ hPQ => hassigned_disj ℱ hℱ P hP Q hQ hPQ)]
    have hdisj_au : Disjoint (ℱ.biUnion assigned) (unassigned ℱ) := by
      rw [Finset.disjoint_left]
      intro Y hYa hYu
      obtain ⟨P, hPℱ, hYP⟩ := Finset.mem_biUnion.mp hYa
      exact (Finset.mem_filter.mp hYP).2.2 ((Finset.mem_filter.mp hYu).2.2 P hPℱ)
    rw [← Finset.sum_union hdisj_au]
    congr 1
    ext Y
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, assigned, unassigned]
    constructor
    · rintro ⟨hYΛ, hhne⟩
      by_cases hex : ∃ P ∈ ℱ, ¬ Disjoint Y (L2 P)
      · obtain ⟨P, hP, hnd⟩ := hex; exact Or.inl ⟨P, hP, hYΛ, hhne, hnd⟩
      · push Not at hex; exact Or.inr ⟨hYΛ, hhne, hex⟩
    · rintro (⟨_, _, hYΛ, hhne, _⟩ | ⟨hYΛ, hhne, _⟩) <;> exact ⟨hYΛ, hhne⟩
  -- Key identity: `E0 * (∏_{P ∈ ℱ} B P) * E0 = (∏_{P ∈ ℱ} C P) * (∏_{Y ∈ unassigned ℱ} e^{-β h_Y})`.
  have hword_eq : ∀ ℱ ∈ valid,
      E0 * (ℱ.toList.foldr (fun P acc => B P * acc) 1) * E0 =
        (ℱ.toList.foldr (fun P acc => C P * acc) 1) *
          ((unassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1) := by
    intro ℱ hℱ
    have hval := (Finset.mem_filter.mp hℱ).2
    let HU := ∑ Y ∈ unassigned ℱ, sys.h Y
    have hE0_fac : E0 =
        (ℱ.toList.foldr (fun P acc => matExp (((-β / 2 : ℝ) : ℂ) • HP P) * acc) 1) *
          matExp (((-β / 2 : ℝ) : ℂ) • HU) := by
      simp only [E0, hH0_split ℱ hℱ, smul_add]
      have hsum_comm : (∑ P ∈ ℱ, HP P) * HU = HU * (∑ P ∈ ℱ, HP P) := by
        simp only [HP, HU, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro P _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro Y₁ _
        apply Finset.sum_congr rfl; intro Y₂ _
        exact sys.h_comm Y₁ Y₂
      have hcomm1 : (((-β / 2 : ℝ) : ℂ) • ∑ P ∈ ℱ, HP P) * (((-β / 2 : ℝ) : ℂ) • HU) =
          (((-β / 2 : ℝ) : ℂ) • HU) * (((-β / 2 : ℝ) : ℂ) • ∑ P ∈ ℱ, HP P) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hsum_comm]
      rw [matExp_add_comm_b1 hcomm1, Finset.smul_sum, matExp_sum_comm_b1]
      intro P _ Q _
      have hPQ_comm : HP P * HP Q = HP Q * HP P := by
        simp only [HP, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro Y₁ _
        apply Finset.sum_congr rfl; intro Y₂ _
        exact sys.h_comm Y₁ Y₂
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hPQ_comm]
    have hEU_sq : matExp (((-β / 2 : ℝ) : ℂ) • HU) * matExp (((-β / 2 : ℝ) : ℂ) • HU) =
        (unassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1 := by
      rw [← matExp_smul_add_b1]
      have hsc : (((-β / 2 : ℝ) : ℂ) + ((-β / 2 : ℝ) : ℂ)) = (-β : ℂ) := by push_cast; ring
      rw [hsc, Finset.smul_sum, matExp_sum_comm_b1]
      intro Y₁ _ Y₂ _
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, sys.h_comm Y₁ Y₂]
    have hEU_comm_B : ∀ P ∈ ℱ,
        matExp (((-β / 2 : ℝ) : ℂ) • HU) * B P = B P * matExp (((-β / 2 : ℝ) : ℂ) • HU) := by
      intro P hP
      have hHU_supp : SpinSupportedOn ((unassigned ℱ).biUnion id) HU :=
        spinSupportedOn_sum_b1 _ _ fun Y hY =>
          spinSupportedOn_mono' (Finset.subset_biUnion_of_mem id hY) (sys.h_supp Y)
      have hdisj : Disjoint ((unassigned ℱ).biUnion id) (L2 P) := by
        rw [Finset.disjoint_biUnion_left]
        intro Y hY; exact (Finset.mem_filter.mp hY).2.2 P hP
      exact spinSupportedOn_comm_b1
        (spinSupportedOn_matExp_b1 (spinSupportedOn_smul_b1 _ hHU_supp)) (hB_supp P) hdisj
    have hEU_comm_EP : ∀ P ∈ ℱ,
        matExp (((-β / 2 : ℝ) : ℂ) • HU) * matExp (((-β / 2 : ℝ) : ℂ) • HP P) =
          matExp (((-β / 2 : ℝ) : ℂ) • HP P) * matExp (((-β / 2 : ℝ) : ℂ) • HU) := by
      intro P _
      apply matExp_comm_of_comm_b1
      have hHUP : HU * HP P = HP P * HU := by
        simp only [HU, HP, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro Y₁ _
        apply Finset.sum_congr rfl; intro Y₂ _
        exact sys.h_comm Y₁ Y₂
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hHUP]
    -- Prove `(∏_{P ∈ l} E_P) * (∏_{P ∈ l} B_P) * (∏_{P ∈ l} E_P) = ∏_{P ∈ l} C_P` for pairwise compatible `l`.
    have hC_merge : ∀ l : List (Finset Site), l.Nodup → (∀ P ∈ l, P ∈ ℱ) →
        (l.foldr (fun P acc => matExp (((-β / 2 : ℝ) : ℂ) • HP P) * acc) 1) *
        (l.foldr (fun P acc => B P * acc) 1) *
        (l.foldr (fun P acc => matExp (((-β / 2 : ℝ) : ℂ) • HP P) * acc) 1) =
        l.foldr (fun P acc => C P * acc) 1 := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons P Ps ih =>
        intro hnod hsub
        obtain ⟨hPnot, hPs_nod⟩ := List.nodup_cons.mp hnod
        have hPℱ : P ∈ ℱ := hsub P (List.mem_cons_self ..)
        have hPsℱ : ∀ Q ∈ Ps, Q ∈ ℱ := fun Q hQ => hsub Q (List.mem_cons_of_mem P hQ)
        have hEP_comm_EQ : ∀ Q ∈ Ps,
            matExp (((-β / 2 : ℝ) : ℂ) • HP P) * matExp (((-β / 2 : ℝ) : ℂ) • HP Q) =
              matExp (((-β / 2 : ℝ) : ℂ) • HP Q) * matExp (((-β / 2 : ℝ) : ℂ) • HP P) := by
          intro Q hQ
          exact spinSupportedOn_comm_b1
            (spinSupportedOn_matExp_b1 (spinSupportedOn_smul_b1 _ (hHP_supp P)))
            (spinSupportedOn_matExp_b1 (spinSupportedOn_smul_b1 _ (hHP_supp Q)))
            (hL3_disj P Q (hval.2 P hPℱ Q (hPsℱ Q hQ) (fun h => hPnot (h ▸ hQ))))
        have hEP_comm_BQ : ∀ Q ∈ Ps,
            matExp (((-β / 2 : ℝ) : ℂ) • HP P) * B Q = B Q * matExp (((-β / 2 : ℝ) : ℂ) • HP P) := by
          intro Q hQ
          exact spinSupportedOn_comm_b1
            (spinSupportedOn_matExp_b1 (spinSupportedOn_smul_b1 _ (hHP_supp P)))
            (spinSupportedOn_mono' (hL2_sub_L3 Q) (hB_supp Q))
            (hL3_disj P Q (hval.2 P hPℱ Q (hPsℱ Q hQ) (fun h => hPnot (h ▸ hQ))))
        have hBP_comm_EQ : ∀ Q ∈ Ps,
            B P * matExp (((-β / 2 : ℝ) : ℂ) • HP Q) = matExp (((-β / 2 : ℝ) : ℂ) • HP Q) * B P := by
          intro Q hQ
          exact spinSupportedOn_comm_b1
            (spinSupportedOn_mono' (hL2_sub_L3 P) (hB_supp P))
            (spinSupportedOn_matExp_b1 (spinSupportedOn_smul_b1 _ (hHP_supp Q)))
            (hL3_disj P Q (hval.2 P hPℱ Q (hPsℱ Q hQ) (fun h => hPnot (h ▸ hQ))))
        let EPs := Ps.foldr (fun Q acc => matExp (((-β / 2 : ℝ) : ℂ) • HP Q) * acc) 1
        let BPs := Ps.foldr (fun Q acc => B Q * acc) 1
        have hc1 : B P * EPs = EPs * B P := foldr_mul_comm_left_b1 _ Ps (B P) hBP_comm_EQ
        have hc2 : matExp (((-β / 2 : ℝ) : ℂ) • HP P) * BPs = BPs * matExp (((-β / 2 : ℝ) : ℂ) • HP P) :=
          foldr_mul_comm_left_b1 _ Ps _ hEP_comm_BQ
        have hc3 : matExp (((-β / 2 : ℝ) : ℂ) • HP P) * EPs = EPs * matExp (((-β / 2 : ℝ) : ℂ) • HP P) :=
          foldr_mul_comm_left_b1 _ Ps _ hEP_comm_EQ
        simp only [List.foldr_cons]
        change (matExp (((-β / 2 : ℝ) : ℂ) • HP P) * EPs) * (B P * BPs) *
            (matExp (((-β / 2 : ℝ) : ℂ) • HP P) * EPs) =
            C P * Ps.foldr (fun Q acc => C Q * acc) 1
        rw [← ih hPs_nod hPsℱ]
        calc (matExp (((-β / 2 : ℝ) : ℂ) • HP P) * EPs) * (B P * BPs) *
              (matExp (((-β / 2 : ℝ) : ℂ) • HP P) * EPs)
            = matExp (((-β / 2 : ℝ) : ℂ) • HP P) * (EPs * B P) *
              (BPs * matExp (((-β / 2 : ℝ) : ℂ) • HP P)) * EPs := by simp only [Matrix.mul_assoc]
          _ = matExp (((-β / 2 : ℝ) : ℂ) • HP P) * (B P * EPs) *
              (matExp (((-β / 2 : ℝ) : ℂ) • HP P) * BPs) * EPs := by rw [← hc1, ← hc2]
          _ = matExp (((-β / 2 : ℝ) : ℂ) • HP P) * B P *
              (EPs * matExp (((-β / 2 : ℝ) : ℂ) • HP P)) * BPs * EPs := by simp only [Matrix.mul_assoc]
          _ = matExp (((-β / 2 : ℝ) : ℂ) • HP P) * B P *
              (matExp (((-β / 2 : ℝ) : ℂ) • HP P) * EPs) * BPs * EPs := by rw [← hc3]
          _ = C P * (EPs * BPs * EPs) := by simp only [C, Matrix.mul_assoc]
    rw [hE0_fac]
    let EP := ℱ.toList.foldr (fun P acc => matExp (((-β / 2 : ℝ) : ℂ) • HP P) * acc) 1
    let EU := matExp (((-β / 2 : ℝ) : ℂ) • HU)
    let BF := ℱ.toList.foldr (fun P acc => B P * acc) 1
    have hc_EU_BF : EU * BF = BF * EU :=
      foldr_mul_comm_left_b1 B ℱ.toList EU (fun P hP => hEU_comm_B P (Finset.mem_toList.mp hP))
    have hc_EU_EP : EU * EP = EP * EU :=
      foldr_mul_comm_left_b1 _ ℱ.toList EU (fun P hP => hEU_comm_EP P (Finset.mem_toList.mp hP))
    calc (EP * EU) * BF * (EP * EU)
        = EP * (EU * BF) * EP * EU := by simp only [Matrix.mul_assoc]
      _ = EP * (BF * EU) * EP * EU := by rw [hc_EU_BF]
      _ = EP * BF * (EU * EP) * EU := by simp only [Matrix.mul_assoc]
      _ = EP * BF * (EP * EU) * EU := by rw [hc_EU_EP]
      _ = (EP * BF * EP) * (EU * EU) := by simp only [Matrix.mul_assoc]
      _ = (ℱ.toList.foldr (fun P acc => C P * acc) 1) *
            ((unassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1) := by
          rw [hC_merge ℱ.toList (Finset.nodup_toList ℱ) (fun P hP => Finset.mem_toList.mp hP), hEU_sq]
  -- Step 3: Define `w_scalar` and `ω` and verify all properties.
  let w_scalar : Finset (Finset Site) → ℝ := fun ℱ =>
    c_scalar * z (Λ \ b1ClosedNbhd Λ R (ℱ.biUnion id)) * ∏ P ∈ ℱ, a ^ P.card
  let ω : Finset (Finset Site) → SpinOp Λ d := fun ℱ =>
    (w_scalar ℱ : ℂ) •
      ((ℱ.toList.foldr (fun P acc => C P * acc) 1) *
       ((unassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1))
  have ha_pos : 0 < a := b1ParamA_pos_b1 R
  have hw_pos : ∀ ℱ ∈ valid, 0 < w_scalar ℱ := by
    intro ℱ _
    have hz : 0 < z (Λ \ b1ClosedNbhd Λ R (ℱ.biUnion id)) :=
      (hzZ_pos _ Finset.sdiff_subset).1
    have hprod : 0 < ∏ P ∈ ℱ, a ^ P.card :=
      Finset.prod_pos fun P _ => pow_pos ha_pos _
    exact mul_pos (mul_pos hc_pos hz) hprod
  have hω_from_Z : ∀ ℱ ∈ valid,
      ω ℱ = (c_scalar : ℂ) • (E0 * ((z (Λ \ b1ClosedNbhd Λ R (ℱ.biUnion id)) : ℂ) •
        (ℱ.toList.foldr (fun P acc => ((a ^ P.card : ℝ) : ℂ) • B P * acc) 1)) * E0) := by
    intro ℱ hℱ
    have hprod_map : (ℱ.toList.map fun P => ((a ^ P.card : ℝ) : ℂ)).prod =
        ((∏ P ∈ ℱ, a ^ P.card : ℝ) : ℂ) := by
      have h1 : (ℱ.toList.map fun P => ((a ^ P.card : ℝ) : ℂ)).prod =
          ∏ P ∈ ℱ, ((a ^ P.card : ℝ) : ℂ) := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [h1, Complex.ofReal_prod]
    rw [finset_foldr_smul_b1 (fun P => ((a ^ P.card : ℝ) : ℂ)) B ℱ.toList, hprod_map]
    simp only [ω, w_scalar, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hword_eq ℱ hℱ]
    congr 1; push_cast; ring
  have hω_pos : ∀ ℱ ∈ valid, (ω ℱ).PosSemidef := by
    intro ℱ hℱ
    have hval := (Finset.mem_filter.mp hℱ).2
    have h1 : (ℱ.toList.foldr (fun P acc => C P * acc) 1).PosSemidef :=
      posSemidef_foldr_mul_b1 C ℱ.toList
        (fun P hP => hC_pos P (hval.1 P (Finset.mem_toList.mp hP)).2)
        (fun P hP Q hQ => by
          by_cases hPQ : P = Q
          · subst hPQ; rfl
          · exact hC_comm P Q (hval.2 P (Finset.mem_toList.mp hP) Q (Finset.mem_toList.mp hQ) hPQ))
    have h2 : ((unassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1).PosSemidef :=
      posSemidef_foldr_mul_b1 (fun Y => matExp ((-β : ℂ) • sys.h Y)) (unassigned ℱ).toList
        (fun Y _ => by simpa [Complex.ofReal_neg] using matExp_real_smul_posSemidef (sys.h_herm Y) (-β))
        (fun Y₁ _ Y₂ _ => hh_exp_comm Y₁ Y₂)
    have hcomm12 : (ℱ.toList.foldr (fun P acc => C P * acc) 1) *
        ((unassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1) =
        ((unassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1) *
        (ℱ.toList.foldr (fun P acc => C P * acc) 1) := by
      apply foldr_mul_comm_left_b1
      intro Y hY
      symm
      apply foldr_mul_comm_left_b1
      intro P hP
      exact (hCY_comm ℱ hℱ P (Finset.mem_toList.mp hP) Y (Finset.mem_toList.mp hY)).symm
    exact (posSemidef_mul_comm_b1 h1 h2 hcomm12).smul (complex_ofReal_nonneg_b1 (hw_pos ℱ hℱ).le)
  have hgibbs_sum : gibbsUnnorm β sys.H = ∑ ℱ ∈ valid, ω ℱ := by
    rw [hgibbs_eq, hZ_mix Λ (Finset.Subset.refl Λ)]
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun ℱ hℱ => (hω_from_Z ℱ hℱ).symm
  -- Step 4: Tail bound for any `ℱ₀ ∈ valid`.
  have htail : ∀ ℱ₀ ∈ valid,
      loewnerLe
        (∑ ℱ ∈ valid.filter (fun ℱ => ℱ₀ ⊆ ℱ), ω ℱ)
        (((ν ^ (∑ P ∈ ℱ₀, P.card) : ℝ) : ℂ) • gibbsUnnorm β sys.H) := by
    intro ℱ₀ hℱ₀
    have hval₀ := (Finset.mem_filter.mp hℱ₀).2
    let W : Finset Site := Λ \ b1ClosedNbhd Λ R (ℱ₀.biUnion id)
    have hWΛ : W ⊆ Λ := Finset.sdiff_subset
    let g : Finset Site → SpinOp Λ d := fun P => ((a ^ P.card : ℝ) : ℂ) • B P
    have hg_comm : ∀ P Q : Finset Site, B1Compatible R P Q → g P * g Q = g Q * g P := fun P Q hcomp =>
      spinSupportedOn_comm_b1 (spinSupportedOn_smul_b1 _ (hB_supp P))
        (spinSupportedOn_smul_b1 _ (hB_supp Q)) (hL2_disj P Q hcomp)
    -- Show `∑_{ℱ ∈ valid, ℱ₀ ⊆ ℱ} z(Λ \ N[ℱ]) • ∏_{P ∈ ℱ} g P = (∏_{P ∈ ℱ₀} g P) * Z W`.
    have hsub_eq :
        ∑ ℱ ∈ valid.filter (fun ℱ => ℱ₀ ⊆ ℱ),
          (z (Λ \ b1ClosedNbhd Λ R (ℱ.biUnion id)) : ℂ) • (ℱ.toList.foldr (fun P acc => g P * acc) 1) =
        (ℱ₀.toList.foldr (fun P acc => g P * acc) 1) * Z W := by
      rw [hZ_mix W hWΛ, Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun ℋ _ => ℱ₀ ∪ ℋ) ?_ ?_ ?_ ?_
      · intro ℋ hℋ
        have hℋval := (Finset.mem_filter.mp hℋ).2
        have hcompat : ∀ P ∈ ℱ₀, ∀ Q ∈ ℋ, B1Compatible R P Q ∧ B1Compatible R Q P := by
          intro P hP Q hQ
          have h1 : B1Compatible R P Q := by
            intro x hx y hy
            have hyW := (hℋval.1 Q hQ).1 hy
            have hyN : y ∉ b1ClosedNbhd Λ R (ℱ₀.biUnion id) := (Finset.mem_sdiff.mp hyW).2
            by_contra hle; push Not at hle
            exact hyN (Finset.mem_filter.mpr ⟨hWΛ hyW, x, Finset.mem_biUnion.mpr ⟨P, hP, hx⟩, hle⟩)
          exact ⟨h1, fun y hy x hx => by rw [linfDist_symm_b1]; exact h1 x hx y hy⟩
        simp only [valid, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨⟨fun P hP => ?_, ?_, ?_⟩, Finset.subset_union_left⟩
        · rcases Finset.mem_union.mp hP with h | h
          · exact Finset.mem_powerset.mpr (hval₀.1 P h).1
          · exact Finset.mem_powerset.mpr (Finset.Subset.trans (hℋval.1 P h).1 hWΛ)
        · intro P hP
          rcases Finset.mem_union.mp hP with h | h
          · exact hval₀.1 P h
          · exact ⟨Finset.Subset.trans (hℋval.1 P h).1 hWΛ, (hℋval.1 P h).2⟩
        · intro P hP Q hQ hPQ
          rcases Finset.mem_union.mp hP with hP' | hP' <;>
            rcases Finset.mem_union.mp hQ with hQ' | hQ'
          · exact hval₀.2 P hP' Q hQ' hPQ
          · exact (hcompat P hP' Q hQ').1
          · exact (hcompat Q hQ' P hP').2
          · exact hℋval.2 P hP' Q hQ' hPQ
      · intro ℋ₁ hℋ₁ ℋ₂ hℋ₂ heq
        have hdisj1 : Disjoint ℱ₀ ℋ₁ := by
          rw [Finset.disjoint_left]
          intro P hP hP1
          obtain ⟨x, hx⟩ := (hval₀.1 P hP).2.1
          have hxW := ((Finset.mem_filter.mp hℋ₁).2.1 P hP1).1 hx
          exact (Finset.mem_sdiff.mp hxW).2 (Finset.mem_filter.mpr
            ⟨hWΛ hxW, x, Finset.mem_biUnion.mpr ⟨P, hP, hx⟩, by simp [linfDist_self_b1]⟩)
        have hdisj2 : Disjoint ℱ₀ ℋ₂ := by
          rw [Finset.disjoint_left]
          intro P hP hP2
          obtain ⟨x, hx⟩ := (hval₀.1 P hP).2.1
          have hxW := ((Finset.mem_filter.mp hℋ₂).2.1 P hP2).1 hx
          exact (Finset.mem_sdiff.mp hxW).2 (Finset.mem_filter.mpr
            ⟨hWΛ hxW, x, Finset.mem_biUnion.mpr ⟨P, hP, hx⟩, by simp [linfDist_self_b1]⟩)
        have h1 := congrArg (fun S => S \ ℱ₀) heq
        simpa [Finset.union_sdiff_cancel_left hdisj1, Finset.union_sdiff_cancel_left hdisj2] using h1
      · intro ℱ hℱ
        obtain ⟨hℱval', hsub⟩ := Finset.mem_filter.mp hℱ
        have hℱval := (Finset.mem_filter.mp hℱval').2
        refine ⟨ℱ \ ℱ₀, ?_, Finset.union_sdiff_of_subset hsub⟩
        simp only [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨fun Q hQ => Finset.mem_powerset.mpr (hℱval.1 Q (Finset.mem_sdiff.mp hQ).1).1, ?_, ?_⟩
        · intro Q hQ
          obtain ⟨hQℱ, hQnot⟩ := Finset.mem_sdiff.mp hQ
          refine ⟨fun y hy => Finset.mem_sdiff.mpr ⟨(hℱval.1 Q hQℱ).1 hy, ?_⟩, (hℱval.1 Q hQℱ).2⟩
          intro hyN
          obtain ⟨_, x, hxbi, hdist⟩ := Finset.mem_filter.mp hyN
          obtain ⟨P, hPℱ₀, hxP⟩ := Finset.mem_biUnion.mp hxbi
          have hPQ : P ≠ Q := fun h => hQnot (h ▸ hPℱ₀)
          have hlt := hℱval.2 P (hsub hPℱ₀) Q hQℱ hPQ x hxP y hy
          omega
        · intro Q₁ hQ₁ Q₂ hQ₂ hne
          exact hℱval.2 Q₁ (Finset.mem_sdiff.mp hQ₁).1 Q₂ (Finset.mem_sdiff.mp hQ₂).1 hne
      · intro ℋ hℋ
        have hℋval := (Finset.mem_filter.mp hℋ).2
        have hdisj : Disjoint ℱ₀ ℋ := by
          rw [Finset.disjoint_left]
          intro P hP hP1
          obtain ⟨x, hx⟩ := (hval₀.1 P hP).2.1
          have hxW := (hℋval.1 P hP1).1 hx
          exact (Finset.mem_sdiff.mp hxW).2 (Finset.mem_filter.mpr
            ⟨hWΛ hxW, x, Finset.mem_biUnion.mpr ⟨P, hP, hx⟩, by simp [linfDist_self_b1]⟩)
        have hcompat : ∀ P ∈ ℱ₀, ∀ Q ∈ ℋ, B1Compatible R P Q ∧ B1Compatible R Q P := by
          intro P hP Q hQ
          have h1 : B1Compatible R P Q := by
            intro x hx y hy
            have hyW := (hℋval.1 Q hQ).1 hy
            by_contra hle; push Not at hle
            exact (Finset.mem_sdiff.mp hyW).2 (Finset.mem_filter.mpr
              ⟨hWΛ hyW, x, Finset.mem_biUnion.mpr ⟨P, hP, hx⟩, hle⟩)
          exact ⟨h1, fun y hy x hx => by rw [linfDist_symm_b1]; exact h1 x hx y hy⟩
        have hset : W \ b1ClosedNbhd Λ R (ℋ.biUnion id) =
            Λ \ b1ClosedNbhd Λ R ((ℱ₀ ∪ ℋ).biUnion id) := by
          ext y
          simp only [W, Finset.mem_sdiff, b1ClosedNbhd, Finset.mem_filter, Finset.mem_biUnion,
            Finset.mem_union, id]
          constructor
          · rintro ⟨⟨hyΛ, h1⟩, h2⟩
            refine ⟨hyΛ, ?_⟩
            rintro ⟨_, x, ⟨P, hP | hP, hxP⟩, hd⟩
            · exact h1 ⟨hyΛ, x, ⟨P, hP, hxP⟩, hd⟩
            · exact h2 ⟨hyΛ, x, ⟨P, hP, hxP⟩, hd⟩
          · rintro ⟨hyΛ, h⟩
            exact ⟨⟨hyΛ, fun ⟨_, x, ⟨P, hP, hxP⟩, hd⟩ => h ⟨hyΛ, x, ⟨P, Or.inl hP, hxP⟩, hd⟩⟩,
              fun ⟨_, x, ⟨P, hP, hxP⟩, hd⟩ => h ⟨hyΛ, x, ⟨P, Or.inr hP, hxP⟩, hd⟩⟩
        rw [hset, Matrix.mul_smul]
        congr 1
        symm
        apply finset_foldr_union_b1 g hdisj
        intro P hP Q hQ
        by_cases hPQ : P = Q
        · subst hPQ; rfl
        · rcases Finset.mem_union.mp hP with hP' | hP' <;>
            rcases Finset.mem_union.mp hQ with hQ' | hQ'
          · exact hg_comm P Q (hval₀.2 P hP' Q hQ' hPQ)
          · exact hg_comm P Q (hcompat P hP' Q hQ').1
          · exact hg_comm P Q (hcompat Q hQ' P hP').2
          · exact hg_comm P Q (hℋval.2 P hP' Q hQ' hPQ)
    have hsum_eq : ∑ ℱ ∈ valid.filter (fun ℱ => ℱ₀ ⊆ ℱ), ω ℱ =
        (c_scalar : ℂ) • (E0 * ((ℱ₀.toList.foldr (fun P acc => g P * acc) 1) * Z W) * E0) := by
      calc ∑ ℱ ∈ valid.filter (fun ℱ => ℱ₀ ⊆ ℱ), ω ℱ
          = ∑ ℱ ∈ valid.filter (fun ℱ => ℱ₀ ⊆ ℱ),
              (c_scalar : ℂ) • (E0 * ((z (Λ \ b1ClosedNbhd Λ R (ℱ.biUnion id)) : ℂ) •
                (ℱ.toList.foldr (fun P acc => g P * acc) 1)) * E0) :=
            Finset.sum_congr rfl fun ℱ hℱ => hω_from_Z ℱ (Finset.mem_filter.mp hℱ).1
        _ = (c_scalar : ℂ) • (E0 * (∑ ℱ ∈ valid.filter (fun ℱ => ℱ₀ ⊆ ℱ),
              (z (Λ \ b1ClosedNbhd Λ R (ℱ.biUnion id)) : ℂ) •
                (ℱ.toList.foldr (fun P acc => g P * acc) 1)) * E0) := by
            simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
        _ = (c_scalar : ℂ) • (E0 * ((ℱ₀.toList.foldr (fun P acc => g P * acc) 1) * Z W) * E0) := by
            rw [hsub_eq]
    rw [hsum_eq, hgibbs_eq]
    have hcore := hZ_tail Λ ℱ₀ (Finset.Subset.refl Λ) hval₀
    have hconj := loewnerLe_conj hcore E0
    rw [hE0_herm.eq] at hconj
    have hsc := loewnerLe_smul_real hc_pos.le hconj
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm] at hsc
    exact hsc
  exact ⟨C, w_scalar, ω, hw_pos, fun P hP => ⟨hC_pos P hP, hC_supp P⟩, hC_comm, hCY_comm,
    hh_exp_comm, fun _ _ => rfl, hω_pos, hgibbs_sum, htail⟩

/-! ## 5. Successive `[BV05]` decomposition for `r` pairwise-commuting `*`-subalgebras -/

/-- Successive `[BV05]` decomposition: given `r` pairwise-commuting unital `*`-subalgebras
`𝒜 : Fin r → StarSubalgebra ℂ (Matrix ι ι ℂ)`, there exist joint sectors `α : Fin K`,
virtual dimensions `n α j` and `m α`, a basis equivalence
`e : ι ≃ Σ α : Fin K, ((j : Fin r) → Fin (n α j)) × Fin (m α)`, and a unitary `U`
such that every `A ∈ 𝒜 j` acts on the `j`-th slot inside each sector `α` (and as identity
on all other slots and on `Fin (m α)`), while every `B` commuting with all `𝒜 j` acts
solely on `Fin (m α)` inside each sector `α`. -/
theorem bv05_multi_commuting_algebras
    (hBV : BravyiVyalyi2005Structure)
    (r : ℕ) :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (𝒜 : Fin r → StarSubalgebra ℂ (Matrix ι ι ℂ))
      (_hComm : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → ∀ A ∈ 𝒜 j₁, ∀ B ∈ 𝒜 j₂, A * B = B * A),
      ∃ (K : ℕ) (n : Fin K → Fin r → ℕ) (m : Fin K → ℕ)
        (e : ι ≃ Σ α : Fin K, ((j : Fin r) → Fin (n α j)) × Fin (m α))
        (U : Matrix ι ι ℂ),
        IsUnitaryMat U ∧
        (∀ (j : Fin r) (A : Matrix ι ι ℂ), A ∈ 𝒜 j →
          ∃ M : (α : Fin K) → Matrix (Fin (n α j)) (Fin (n α j)) ℂ,
            ∀ (α β : Fin K) (f₁ : (k : Fin r) → Fin (n α k)) (g₁ : Fin (m α))
              (f₂ : (k : Fin r) → Fin (n β k)) (g₂ : Fin (m β)),
              (U * A * Uᴴ) (e.symm ⟨α, (f₁, g₁)⟩) (e.symm ⟨β, (f₂, g₂)⟩) =
                if h : α = β then
                  if (∀ k : Fin r, k ≠ j → f₁ k = h ▸ f₂ k) ∧ g₁ = h ▸ g₂ then
                    M α (f₁ j) (h ▸ f₂ j)
                  else 0
                else 0) ∧
        (∀ B : Matrix ι ι ℂ, (∀ (j : Fin r) (A : Matrix ι ι ℂ), A ∈ 𝒜 j → A * B = B * A) →
          ∃ N : (α : Fin K) → Matrix (Fin (m α)) (Fin (m α)) ℂ,
            ∀ (α β : Fin K) (f₁ : (k : Fin r) → Fin (n α k)) (g₁ : Fin (m α))
              (f₂ : (k : Fin r) → Fin (n β k)) (g₂ : Fin (m β)),
              (U * B * Uᴴ) (e.symm ⟨α, (f₁, g₁)⟩) (e.symm ⟨β, (f₂, g₂)⟩) =
                if h : α = β then
                  if f₁ = h ▸ f₂ then N α g₁ (h ▸ g₂) else 0
                else 0) := by
  induction r with
  | zero =>
    intro ι _ _ 𝒜 _
    let eFin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let e : ι ≃ Σ _α : Fin 1, ((j : Fin 0) → Fin (0)) × Fin (Fintype.card ι) :=
      { toFun := fun x => ⟨0, (fun j => Fin.elim0 j, eFin x)⟩
        invFun := fun p => eFin.symm p.2.2
        left_inv := fun x => eFin.symm_apply_apply x
        right_inv := fun ⟨α, f, g⟩ => by
          have hα : α = 0 := Subsingleton.elim α 0
          subst hα
          have hf : f = fun j => Fin.elim0 j := funext fun j => Fin.elim0 j
          subst hf
          simp [eFin.apply_symm_apply] }
    refine ⟨1, fun _ _ => 0, fun _ => Fintype.card ι, e, 1, by simp [IsUnitaryMat],
      fun j => Fin.elim0 j, fun B _ => ?_⟩
    refine ⟨fun _ g₁ g₂ => B (eFin.symm g₁) (eFin.symm g₂), ?_⟩
    intro α β f₁ g₁ f₂ g₂
    have hα : α = β := Subsingleton.elim α β
    subst hα
    have hf : f₁ = f₂ := funext fun j => Fin.elim0 j
    simp [e, hf]
  | succ r ih =>
    intro ι _ _ 𝒜 hComm
    classical
    obtain ⟨k₀, n₀, m₀, e₀, U₀, hU₀_unit, hU₀_A, hU₀_B⟩ := hBV ι (𝒜 0)
    have hU₀_UU' : U₀ * U₀ᴴ = 1 := isUnitaryMat_mul_conjTranspose hU₀_unit
    -- Helper: for any `α₀` with `0 < n₀ α₀`, extract the `Fin (m₀ α₀)` block of a commutant element.
    let ValidIdx := {α₀ : Fin k₀ // 0 < n₀ α₀}
    let projBlock : ∀ (v : ValidIdx), Matrix ι ι ℂ → Matrix (Fin (m₀ v.1)) (Fin (m₀ v.1)) ℂ :=
      fun v B j₁ j₂ =>
        (U₀ * B * U₀ᴴ) (e₀.symm ⟨v.1, (⟨0, v.2⟩, j₁)⟩) (e₀.symm ⟨v.1, (⟨0, v.2⟩, j₂)⟩)
    -- Show `projBlock v` gives the exact `N v.1` for any `B` commuting with `𝒜 0`.
    have hproj_eq : ∀ (v : ValidIdx) (B : Matrix ι ι ℂ),
        (∀ A ∈ 𝒜 0, A * B = B * A) →
        ∀ (i₁ : Fin (n₀ v.1)) (j₁ : Fin (m₀ v.1)) (i₂ : Fin (n₀ v.1)) (j₂ : Fin (m₀ v.1)),
          (U₀ * B * U₀ᴴ) (e₀.symm ⟨v.1, (i₁, j₁)⟩) (e₀.symm ⟨v.1, (i₂, j₂)⟩) =
            if i₁ = i₂ then projBlock v B j₁ j₂ else 0 := by
      intro v B hB i₁ j₁ i₂ j₂
      obtain ⟨N, hN⟩ := hU₀_B B hB
      have h1 := hN v.1 v.1 i₁ j₁ i₂ j₂
      have h0 := hN v.1 v.1 ⟨0, v.2⟩ j₁ ⟨0, v.2⟩ j₂
      simp only [↓reduceDIte, ↓reduceIte] at h1 h0
      simp only [projBlock, h0, h1]
    have hproj_off : ∀ (B : Matrix ι ι ℂ), (∀ A ∈ 𝒜 0, A * B = B * A) →
        ∀ (α₀ β₀ : Fin k₀), α₀ ≠ β₀ →
        ∀ i₁ j₁ i₂ j₂,
          (U₀ * B * U₀ᴴ) (e₀.symm ⟨α₀, (i₁, j₁)⟩) (e₀.symm ⟨β₀, (i₂, j₂)⟩) = 0 := by
      intro B hB α₀ β₀ hne i₁ j₁ i₂ j₂
      obtain ⟨N, hN⟩ := hU₀_B B hB
      have h := hN α₀ β₀ i₁ j₁ i₂ j₂
      simp only [hne, ↓reduceDIte] at h
      exact h
    -- Show `projBlock v` is a `*`-homomorphism on the commutant of `𝒜 0`.
    have hproj_one : ∀ v : ValidIdx, projBlock v 1 = 1 := by
      intro v; ext j₁ j₂
      simp only [projBlock, Matrix.mul_one, hU₀_UU', Matrix.one_apply]
      by_cases h : j₁ = j₂
      · subst h; simp
      · have hne : e₀.symm ⟨v.1, (⟨0, v.2⟩, j₁)⟩ ≠ e₀.symm ⟨v.1, (⟨0, v.2⟩, j₂)⟩ := by
          intro heq
          have := e₀.symm.injective heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at this
          exact h this
        simp [h, hne]
    have hproj_add : ∀ v : ValidIdx, ∀ B₁ B₂ : Matrix ι ι ℂ,
        projBlock v (B₁ + B₂) = projBlock v B₁ + projBlock v B₂ := by
      intro v B₁ B₂; ext j₁ j₂
      change (U₀ * (B₁ + B₂) * U₀ᴴ) _ _ = (U₀ * B₁ * U₀ᴴ) _ _ + (U₀ * B₂ * U₀ᴴ) _ _
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    have hproj_smul : ∀ v : ValidIdx, ∀ (c : ℂ) (B : Matrix ι ι ℂ),
        projBlock v (c • B) = c • projBlock v B := by
      intro v c B; ext j₁ j₂
      change (U₀ * (c • B) * U₀ᴴ) _ _ = c * (U₀ * B * U₀ᴴ) _ _
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    have hproj_star : ∀ v : ValidIdx, ∀ B : Matrix ι ι ℂ,
        projBlock v Bᴴ = (projBlock v B)ᴴ := by
      intro v B; ext j₁ j₂
      change (U₀ * Bᴴ * U₀ᴴ) _ _ = star ((U₀ * B * U₀ᴴ) _ _)
      have h : (U₀ * Bᴴ * U₀ᴴ) = (U₀ * B * U₀ᴴ)ᴴ := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [h, Matrix.conjTranspose_apply]
    have hproj_mul : ∀ (v : ValidIdx) (B₁ B₂ : Matrix ι ι ℂ),
        (∀ A ∈ 𝒜 0, A * B₁ = B₁ * A) → (∀ A ∈ 𝒜 0, A * B₂ = B₂ * A) →
        projBlock v (B₁ * B₂) = projBlock v B₁ * projBlock v B₂ := by
      intro v B₁ B₂ hB₁ hB₂
      ext j₁ j₂
      have hconj : U₀ * (B₁ * B₂) * U₀ᴴ = (U₀ * B₁ * U₀ᴴ) * (U₀ * B₂ * U₀ᴴ) := by
        calc U₀ * (B₁ * B₂) * U₀ᴴ = U₀ * B₁ * (U₀ᴴ * U₀) * B₂ * U₀ᴴ := by
                rw [hU₀_unit, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = (U₀ * B₁ * U₀ᴴ) * (U₀ * B₂ * U₀ᴴ) := by simp [Matrix.mul_assoc]
      change (U₀ * (B₁ * B₂) * U₀ᴴ) (e₀.symm ⟨v.1, (⟨0, v.2⟩, j₁)⟩) (e₀.symm ⟨v.1, (⟨0, v.2⟩, j₂)⟩) =
        ∑ j : Fin (m₀ v.1), projBlock v B₁ j₁ j * projBlock v B₂ j j₂
      rw [hconj, Matrix.mul_apply, ← Equiv.sum_comp e₀.symm, Fintype.sum_sigma]
      rw [Finset.sum_eq_single v.1]
      · rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (⟨0, v.2⟩ : Fin (n₀ v.1))]
        · intro i _ hne
          apply Finset.sum_eq_zero; intro j _
          rw [hproj_eq v B₁ hB₁]
          simp [hne.symm]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro β _ hne
        apply Finset.sum_eq_zero; intro ⟨i, j⟩ _
        rw [hproj_off B₁ hB₁ v.1 β hne.symm]
        simp
      · intro h; exact False.elim (h (Finset.mem_univ _))
    -- For each `v : ValidIdx`, build the `r` projected `StarSubalgebra`s on `Fin (m₀ v.1)`.
    let 𝒜' : (v : ValidIdx) → Fin r → StarSubalgebra ℂ (Matrix (Fin (m₀ v.1)) (Fin (m₀ v.1)) ℂ) :=
      fun v j =>
        { carrier := projBlock v '' (𝒜 j.succ : Set (Matrix ι ι ℂ))
          mul_mem' := by
            rintro _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩
            refine ⟨A₁ * A₂, mul_mem hA₁ hA₂, ?_⟩
            exact hproj_mul v A₁ A₂
              (fun X hX => hComm 0 j.succ (Fin.succ_ne_zero j).symm X hX A₁ hA₁)
              (fun X hX => hComm 0 j.succ (Fin.succ_ne_zero j).symm X hX A₂ hA₂)
          one_mem' := ⟨1, one_mem _, hproj_one v⟩
          add_mem' := by
            rintro _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩
            exact ⟨A₁ + A₂, add_mem hA₁ hA₂, hproj_add v A₁ A₂⟩
          zero_mem' := ⟨0, zero_mem _, by ext i j; simp [projBlock]⟩
          algebraMap_mem' := fun c => ⟨algebraMap ℂ _ c, algebraMap_mem _ c, by
            simp [Algebra.algebraMap_eq_smul_one, hproj_smul, hproj_one]⟩
          star_mem' := by
            rintro _ ⟨A, hA, rfl⟩
            exact ⟨Aᴴ, star_mem hA, hproj_star v A⟩ }
    have hComm' : ∀ (v : ValidIdx) (j₁ j₂ : Fin r), j₁ ≠ j₂ →
        ∀ X ∈ 𝒜' v j₁, ∀ Y ∈ 𝒜' v j₂, X * Y = Y * X := by
      rintro v j₁ j₂ hne _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩
      have hc1 : ∀ X ∈ 𝒜 0, X * A₁ = A₁ * X := fun X hX =>
        hComm 0 j₁.succ (Fin.succ_ne_zero j₁).symm X hX A₁ hA₁
      have hc2 : ∀ X ∈ 𝒜 0, X * A₂ = A₂ * X := fun X hX =>
        hComm 0 j₂.succ (Fin.succ_ne_zero j₂).symm X hX A₂ hA₂
      rw [← hproj_mul v A₁ A₂ hc1 hc2, ← hproj_mul v A₂ A₁ hc2 hc1,
        hComm j₁.succ j₂.succ (fun h => hne (Fin.succ_injective _ h)) A₁ hA₁ A₂ hA₂]
    -- Apply inductive hypothesis for each `v : ValidIdx`.
    have hIH : ∀ v : ValidIdx,
        ∃ (Kv : ℕ) (nv : Fin Kv → Fin r → ℕ) (mv : Fin Kv → ℕ)
          (ev : Fin (m₀ v.1) ≃ Σ γ : Fin Kv, ((j : Fin r) → Fin (nv γ j)) × Fin (mv γ))
          (Uv : Matrix (Fin (m₀ v.1)) (Fin (m₀ v.1)) ℂ),
          IsUnitaryMat Uv ∧
          (∀ (j : Fin r) (A : Matrix (Fin (m₀ v.1)) (Fin (m₀ v.1)) ℂ), A ∈ 𝒜' v j →
            ∃ M : (γ : Fin Kv) → Matrix (Fin (nv γ j)) (Fin (nv γ j)) ℂ,
              ∀ (γ₁ γ₂ : Fin Kv) (f₁ : (k : Fin r) → Fin (nv γ₁ k)) (g₁ : Fin (mv γ₁))
                (f₂ : (k : Fin r) → Fin (nv γ₂ k)) (g₂ : Fin (mv γ₂)),
                (Uv * A * Uvᴴ) (ev.symm ⟨γ₁, (f₁, g₁)⟩) (ev.symm ⟨γ₂, (f₂, g₂)⟩) =
                  if h : γ₁ = γ₂ then
                    if (∀ k : Fin r, k ≠ j → f₁ k = h ▸ f₂ k) ∧ g₁ = h ▸ g₂ then
                      M γ₁ (f₁ j) (h ▸ f₂ j)
                    else 0
                  else 0) ∧
          (∀ B : Matrix (Fin (m₀ v.1)) (Fin (m₀ v.1)) ℂ,
            (∀ (j : Fin r) (A : Matrix (Fin (m₀ v.1)) (Fin (m₀ v.1)) ℂ), A ∈ 𝒜' v j → A * B = B * A) →
            ∃ N : (γ : Fin Kv) → Matrix (Fin (mv γ)) (Fin (mv γ)) ℂ,
              ∀ (γ₁ γ₂ : Fin Kv) (f₁ : (k : Fin r) → Fin (nv γ₁ k)) (g₁ : Fin (mv γ₁))
                (f₂ : (k : Fin r) → Fin (nv γ₂ k)) (g₂ : Fin (mv γ₂)),
                (Uv * B * Uvᴴ) (ev.symm ⟨γ₁, (f₁, g₁)⟩) (ev.symm ⟨γ₂, (f₂, g₂)⟩) =
                  if h : γ₁ = γ₂ then
                    if f₁ = h ▸ f₂ then N γ₁ g₁ (h ▸ g₂) else 0
                  else 0) :=
      fun v => ih (Fin (m₀ v.1)) (𝒜' v) (hComm' v)
    choose Kv nv mv ev Uv hUv_unit hUv_A hUv_B using hIH
    -- Reindex `Σ v : ValidIdx, Fin (Kv v)` to `Fin K`.
    let SectorType := Σ v : ValidIdx, Fin (Kv v)
    let K : ℕ := Fintype.card SectorType
    let eSec : SectorType ≃ Fin K := Fintype.equivFin SectorType
    let n : Fin K → Fin (r + 1) → ℕ := fun α =>
      let s := eSec.symm α
      Fin.cases (n₀ s.1.1) (fun j => nv s.1 s.2 j)
    let m : Fin K → ℕ := fun α =>
      let s := eSec.symm α
      mv s.1 s.2
    -- Helper equivalence for `((j : Fin (r + 1)) → Fin (n α j)) ≃ Fin (n₀ s.1.1) × ((j : Fin r) → Fin (nv s.1 s.2 j))`.
    let splitF : ∀ α : Fin K,
        ((j : Fin (r + 1)) → Fin (n α j)) ≃
          Fin (n₀ (eSec.symm α).1.1) × ((j : Fin r) → Fin (nv (eSec.symm α).1 (eSec.symm α).2 j)) :=
      fun α =>
        { toFun := fun f => (f 0, fun j => f j.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun f => by
            funext j; refine Fin.cases ?_ (fun k => ?_) j <;> rfl
          right_inv := fun ⟨i, f⟩ => rfl }
    -- Construct the combined basis equivalence `e` cleanly by composing `Equiv`s!
    let e1 : (Σ α : Fin K, ((j : Fin (r + 1)) → Fin (n α j)) × Fin (m α)) ≃
        (Σ s : SectorType, (Fin (n₀ s.1.1) × ((j : Fin r) → Fin (nv s.1 s.2 j))) × Fin (mv s.1 s.2)) :=
      Equiv.sigmaCongr eSec.symm fun α => Equiv.prodCongr (splitF α) (Equiv.refl _)
    let e2 : (Σ s : SectorType, (Fin (n₀ s.1.1) × ((j : Fin r) → Fin (nv s.1 s.2 j))) × Fin (mv s.1 s.2)) ≃
        (Σ v : ValidIdx, Fin (n₀ v.1) × Fin (m₀ v.1)) :=
      { toFun := fun ⟨⟨v, γ⟩, ((i, f), g)⟩ => ⟨v, (i, (ev v).symm ⟨γ, (f, g)⟩)⟩
        invFun := fun ⟨v, (i, j)⟩ =>
          let q := ev v j
          ⟨⟨v, q.1⟩, ((i, q.2.1), q.2.2)⟩
        left_inv := fun ⟨⟨v, γ⟩, ((i, f), g)⟩ => by
          dsimp only
          have h := (ev v).apply_symm_apply ⟨γ, (f, g)⟩
          generalize ev v ((ev v).symm ⟨γ, (f, g)⟩) = q at h ⊢
          subst h; rfl
        right_inv := fun ⟨v, (i, j)⟩ => by simp }
    let e3 : (Σ v : ValidIdx, Fin (n₀ v.1) × Fin (m₀ v.1)) ≃
        (Σ α₀ : Fin k₀, Fin (n₀ α₀) × Fin (m₀ α₀)) :=
      { toFun := fun ⟨v, p⟩ => ⟨v.1, p⟩
        invFun := fun ⟨α₀, (i, j)⟩ =>
          ⟨⟨α₀, Nat.pos_of_ne_zero fun h0 => by have := i.isLt; omega⟩, (i, j)⟩
        left_inv := fun ⟨⟨α₀, h⟩, (i, j)⟩ => rfl
        right_inv := fun ⟨α₀, (i, j)⟩ => rfl }
    let e : ι ≃ Σ α : Fin K, ((j : Fin (r + 1)) → Fin (n α j)) × Fin (m α) :=
      (((e1.trans e2).trans e3).trans e₀.symm).symm
    -- Construct the block-diagonal unitary `U_blk` acting as `I_{n₀ v} ⊗ Uv v` on each `v : ValidIdx`.
    let U_blk : Matrix ι ι ℂ := fun x y =>
      let px := e₀ x
      let py := e₀ y
      if hα : px.1 = py.1 then
        if hx_pos : 0 < n₀ px.1 then
          if px.2.1 = cast (congrArg (fun α => Fin (n₀ α)) hα.symm) py.2.1 then
            Uv ⟨px.1, hx_pos⟩ px.2.2 (cast (congrArg (fun α => Fin (m₀ α)) hα.symm) py.2.2)
          else 0
        else 0
      else 0
    have hU_blk_apply : ∀ (v₁ v₂ : ValidIdx) (i₁ : Fin (n₀ v₁.1)) (j₁ : Fin (m₀ v₁.1))
        (i₂ : Fin (n₀ v₂.1)) (j₂ : Fin (m₀ v₂.1)),
        U_blk (e₀.symm ⟨v₁.1, (i₁, j₁)⟩) (e₀.symm ⟨v₂.1, (i₂, j₂)⟩) =
          if h : v₁ = v₂ then
            if i₁ = h ▸ i₂ then Uv v₁ j₁ (h ▸ j₂) else 0
          else 0 := by
      intro v₁ v₂ i₁ j₁ i₂ j₂
      by_cases h : v₁ = v₂
      · subst h
        dsimp only [U_blk]
        have he1 := e₀.apply_symm_apply ⟨v₁.1, (i₁, j₁)⟩
        have he2 := e₀.apply_symm_apply ⟨v₁.1, (i₂, j₂)⟩
        generalize e₀ (e₀.symm ⟨v₁.1, (i₁, j₁)⟩) = p1 at he1 ⊢
        generalize e₀ (e₀.symm ⟨v₁.1, (i₂, j₂)⟩) = p2 at he2 ⊢
        subst he1 he2
        simp only [v₁.2, ↓reduceDIte, cast_eq]; cases v₁; rfl
      · have hne : v₁.1 ≠ v₂.1 := fun heq => h (Subtype.ext heq)
        simp only [U_blk, Equiv.apply_symm_apply, h, hne, ↓reduceDIte]
    have hU_blk_unit : IsUnitaryMat U_blk := by
      ext x y
      have hx : x = e₀.symm (e₀ x) := (e₀.symm_apply_apply x).symm
      have hy : y = e₀.symm (e₀ y) := (e₀.symm_apply_apply y).symm
      rw [hx, hy]
      rcases e₀ x with ⟨α₁, i₁, j₁⟩
      rcases e₀ y with ⟨α₂, i₂, j₂⟩
      have hv₁ : 0 < n₀ α₁ := Nat.pos_of_ne_zero fun h0 => by have := i₁.isLt; omega
      have hv₂ : 0 < n₀ α₂ := Nat.pos_of_ne_zero fun h0 => by have := i₂.isLt; omega
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [← Equiv.sum_comp e₀.symm, Fintype.sum_sigma]
      by_cases hα : α₁ = α₂
      · subst hα
        rw [Finset.sum_eq_single α₁]
        · rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single i₁]
          · by_cases hi : i₁ = i₂
            · subst hi
              have hunit := congrFun (congrFun (hUv_unit ⟨α₁, hv₁⟩) j₁) j₂
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hunit
              have hlhs : ∑ j : Fin (m₀ α₁),
                  star (U_blk (e₀.symm ⟨α₁, (i₁, j)⟩) (e₀.symm ⟨α₁, (i₁, j₁)⟩)) *
                    U_blk (e₀.symm ⟨α₁, (i₁, j)⟩) (e₀.symm ⟨α₁, (i₁, j₂)⟩) =
                  ∑ j : Fin (m₀ α₁), star (Uv ⟨α₁, hv₁⟩ j j₁) * Uv ⟨α₁, hv₁⟩ j j₂ := by
                apply Finset.sum_congr rfl; intro j _
                rw [hU_blk_apply ⟨α₁, hv₁⟩ ⟨α₁, hv₁⟩, hU_blk_apply ⟨α₁, hv₁⟩ ⟨α₁, hv₁⟩]
                simp
              rw [hlhs, hunit]
              by_cases hj : j₁ = j₂
              · subst hj; simp
              · have hne : e₀.symm ⟨α₁, (i₁, j₁)⟩ ≠ e₀.symm ⟨α₁, (i₁, j₂)⟩ := by
                  intro heq
                  have := e₀.symm.injective heq
                  simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at this
                  exact hj this
                simp [hj, hne]
            · have hne : e₀.symm ⟨α₁, (i₁, j₁)⟩ ≠ e₀.symm ⟨α₁, (i₂, j₂)⟩ := by
                intro heq
                have := e₀.symm.injective heq
                simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at this
                exact hi this.1
              rw [Matrix.one_apply_ne hne]
              apply Finset.sum_eq_zero; intro j _
              rw [hU_blk_apply ⟨α₁, hv₁⟩ ⟨α₁, hv₁⟩ i₁ j i₂ j₂]
              simp [hi]
          · intro i _ hne
            apply Finset.sum_eq_zero; intro j _
            rw [hU_blk_apply ⟨α₁, hv₁⟩ ⟨α₁, hv₁⟩ i j i₁ j₁]
            simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro β _ hne
          apply Finset.sum_eq_zero; intro ⟨i, j⟩ _
          have hvβ : 0 < n₀ β := Nat.pos_of_ne_zero fun h0 => by have := i.isLt; omega
          have hvne : (⟨β, hvβ⟩ : ValidIdx) ≠ ⟨α₁, hv₁⟩ := fun h => hne (congrArg Subtype.val h)
          rw [hU_blk_apply ⟨β, hvβ⟩ ⟨α₁, hv₁⟩]
          simp [hvne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · have hne : e₀.symm ⟨α₁, (i₁, j₁)⟩ ≠ e₀.symm ⟨α₂, (i₂, j₂)⟩ := by
          intro heq; exact hα (congrArg Sigma.fst (e₀.symm.injective heq))
        rw [Matrix.one_apply_ne hne]
        apply Finset.sum_eq_zero; intro β _
        apply Finset.sum_eq_zero; intro ⟨i, j⟩ _
        have hvβ : 0 < n₀ β := Nat.pos_of_ne_zero fun h0 => by have := i.isLt; omega
        by_cases h1 : β = α₁
        · subst h1
          have hvne : (⟨β, hvβ⟩ : ValidIdx) ≠ ⟨α₂, hv₂⟩ := fun h => hα (congrArg Subtype.val h)
          rw [hU_blk_apply ⟨β, hvβ⟩ ⟨α₂, hv₂⟩]
          simp [hvne]
        · have hvne : (⟨β, hvβ⟩ : ValidIdx) ≠ ⟨α₁, hv₁⟩ := fun h => h1 (congrArg Subtype.val h)
          rw [hU_blk_apply ⟨β, hvβ⟩ ⟨α₁, hv₁⟩]
          simp [hvne]
    -- Combined unitary `U := U_blk * U₀`.
    let U : Matrix ι ι ℂ := U_blk * U₀
    have hU_unit : IsUnitaryMat U := by
      unfold IsUnitaryMat at *
      calc Uᴴ * U = U₀ᴴ * (U_blkᴴ * U_blk) * U₀ := by simp [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = U₀ᴴ * U₀ := by rw [hU_blk_unit, Matrix.mul_one]
        _ = 1 := hU₀_unit
    have hUv_UU' : ∀ v : ValidIdx, Uv v * (Uv v)ᴴ = 1 := fun v => isUnitaryMat_mul_conjTranspose (hUv_unit v)
    -- Formula for `U * X * Uᴴ = U_blk * (U₀ * X * U₀ᴴ) * U_blkᴴ`.
    have hconj_eq : ∀ X : Matrix ι ι ℂ, U * X * Uᴴ = U_blk * (U₀ * X * U₀ᴴ) * U_blkᴴ := by
      intro X; simp [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    -- Helper: matrix entry of `U_blk * Y * U_blkᴴ` at `e₀.symm ⟨v₁, i₁, j₁⟩, e₀.symm ⟨v₂, i₂, j₂⟩`.
    have hblk_conj : ∀ (Y : Matrix ι ι ℂ) (v₁ v₂ : ValidIdx)
        (i₁ : Fin (n₀ v₁.1)) (j₁ : Fin (m₀ v₁.1)) (i₂ : Fin (n₀ v₂.1)) (j₂ : Fin (m₀ v₂.1)),
        (U_blk * Y * U_blkᴴ) (e₀.symm ⟨v₁.1, (i₁, j₁)⟩) (e₀.symm ⟨v₂.1, (i₂, j₂)⟩) =
          ∑ k₁ : Fin (m₀ v₁.1), ∑ k₂ : Fin (m₀ v₂.1),
            Uv v₁ j₁ k₁ * Y (e₀.symm ⟨v₁.1, (i₁, k₁)⟩) (e₀.symm ⟨v₂.1, (i₂, k₂)⟩) * star (Uv v₂ j₂ k₂) := by
      intro Y v₁ v₂ i₁ j₁ i₂ j₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [← Equiv.sum_comp e₀.symm, Fintype.sum_sigma]
      rw [Finset.sum_eq_single v₂.1]
      · rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i₂]
        · rw [Finset.sum_comm]
          have hL : ∀ k₂ : Fin (m₀ v₂.1),
              (∑ x : ι, U_blk (e₀.symm ⟨v₁.1, (i₁, j₁)⟩) x * Y x (e₀.symm ⟨v₂.1, (i₂, k₂)⟩)) =
                ∑ k₁ : Fin (m₀ v₁.1), Uv v₁ j₁ k₁ * Y (e₀.symm ⟨v₁.1, (i₁, k₁)⟩) (e₀.symm ⟨v₂.1, (i₂, k₂)⟩) := by
            intro k₂
            rw [← Equiv.sum_comp e₀.symm, Fintype.sum_sigma]
            rw [Finset.sum_eq_single v₁.1]
            · rw [Fintype.sum_prod_type]
              rw [Finset.sum_eq_single i₁]
              · apply Finset.sum_congr rfl; intro k₁ _
                rw [hU_blk_apply v₁ v₁]; simp
              · intro i _ hne
                apply Finset.sum_eq_zero; intro k₁ _
                rw [hU_blk_apply v₁ v₁]; simp [hne.symm]
              · intro h; exact False.elim (h (Finset.mem_univ _))
            · intro β _ hne
              apply Finset.sum_eq_zero; intro ⟨i, k₁⟩ _
              have hvβ : 0 < n₀ β := Nat.pos_of_ne_zero fun h0 => by have := i.isLt; omega
              have hvne : v₁ ≠ ⟨β, hvβ⟩ := fun h => hne (congrArg Subtype.val h).symm
              rw [hU_blk_apply v₁ ⟨β, hvβ⟩]; simp [hvne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          conv_lhs =>
            arg 2; ext k₂
            rw [hL k₂, hU_blk_apply v₂ v₂]
            simp only [↓reduceDIte, ↓reduceIte, Finset.sum_mul]
        · intro i _ hne
          apply Finset.sum_eq_zero; intro k₂ _
          rw [hU_blk_apply v₂ v₂]; simp [hne.symm]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro β _ hne
        apply Finset.sum_eq_zero; intro ⟨i, k₂⟩ _
        have hvβ : 0 < n₀ β := Nat.pos_of_ne_zero fun h0 => by have := i.isLt; omega
        have hvne : v₂ ≠ ⟨β, hvβ⟩ := fun h => hne (congrArg Subtype.val h).symm
        rw [hU_blk_apply v₂ ⟨β, hvβ⟩]; simp [hvne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    refine ⟨K, n, m, e, U, hU_unit, ?_, ?_⟩
    · -- Property (1): Action of `A ∈ 𝒜 j`.
      intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · -- Case `j = 0`: `A ∈ 𝒜 0`.
        intro A hA
        obtain ⟨M₀, hM₀⟩ := hU₀_A A hA
        refine ⟨fun α => M₀ (eSec.symm α).1.1, ?_⟩
        intro α β f₁ g₁ f₂ g₂
        rw [hconj_eq]
        change (U_blk * (U₀ * A * U₀ᴴ) * U_blkᴴ)
            (e₀.symm ⟨(eSec.symm α).1.1, ((splitF α f₁).1, (ev (eSec.symm α).1).symm ⟨(eSec.symm α).2, ((splitF α f₁).2, g₁)⟩)⟩)
            (e₀.symm ⟨(eSec.symm β).1.1, ((splitF β f₂).1, (ev (eSec.symm β).1).symm ⟨(eSec.symm β).2, ((splitF β f₂).2, g₂)⟩)⟩) = _
        rw [hblk_conj (U₀ * A * U₀ᴴ) (eSec.symm α).1 (eSec.symm β).1]
        by_cases hv : (eSec.symm α).1 = (eSec.symm β).1
        · have hv1 : (eSec.symm α).1.1 = (eSec.symm β).1.1 := congrArg Subtype.val hv
          have hsum_gen : ∀ (v₁ v₂ : ValidIdx) (hv' : v₁ = v₂)
              (i₁ : Fin (n₀ v₁.1)) (j₁ : Fin (m₀ v₁.1)) (i₂ : Fin (n₀ v₂.1)) (j₂ : Fin (m₀ v₂.1)),
              (∑ k₁ : Fin (m₀ v₁.1), ∑ k₂ : Fin (m₀ v₂.1),
                Uv v₁ j₁ k₁ * (U₀ * A * U₀ᴴ) (e₀.symm ⟨v₁.1, (i₁, k₁)⟩) (e₀.symm ⟨v₂.1, (i₂, k₂)⟩) *
                  star (Uv v₂ j₂ k₂)) =
              M₀ v₁.1 i₁ (congrArg Subtype.val hv' ▸ i₂) *
                (if j₁ = congrArg Subtype.val hv' ▸ j₂ then 1 else 0) := by
            intro v₁ v₂ hv' i₁ j₁ i₂ j₂; subst hv'
            have hstep : ∀ k₁ : Fin (m₀ v₁.1),
                (∑ k₂ : Fin (m₀ v₁.1),
                  Uv v₁ j₁ k₁ * (U₀ * A * U₀ᴴ) (e₀.symm ⟨v₁.1, (i₁, k₁)⟩) (e₀.symm ⟨v₁.1, (i₂, k₂)⟩) *
                    star (Uv v₁ j₂ k₂)) =
                M₀ v₁.1 i₁ i₂ * (Uv v₁ j₁ k₁ * star (Uv v₁ j₂ k₁)) := by
              intro k₁
              rw [Finset.sum_eq_single k₁]
              · rw [hM₀]; simp only [↓reduceDIte, ↓reduceIte]; ring
              · intro k₂ _ hne; rw [hM₀]; simp [hne.symm]
              · intro h; exact False.elim (h (Finset.mem_univ _))
            simp_rw [hstep, ← Finset.mul_sum]
            congr 1
            have hU := congrFun (congrFun (hUv_UU' v₁) j₁) j₂
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hU
          rw [hsum_gen (eSec.symm α).1 (eSec.symm β).1 hv]
          by_cases hαβ : α = β
          · subst hαβ
            simp only [↓reduceDIte, Equiv.symm_apply_eq, Equiv.apply_symm_apply, splitF, Equiv.coe_fn_mk]
            have hiff : ((⟨(eSec.symm α).2, (fun k : Fin r => f₁ k.succ, g₁)⟩ :
                  Σ γ : Fin (Kv (eSec.symm α).1), ((k : Fin r) → Fin (nv (eSec.symm α).1 γ k)) × Fin (mv (eSec.symm α).1 γ)) =
                  ⟨(eSec.symm α).2, (fun k : Fin r => f₂ k.succ, g₂)⟩) ↔
                ((∀ k : Fin (r + 1), k ≠ 0 → f₁ k = f₂ k) ∧ g₁ = g₂) := by
              constructor
              · intro h
                have hpair : ((fun k : Fin r => f₁ k.succ, g₁) :
                    ((k : Fin r) → Fin (nv (eSec.symm α).1 (eSec.symm α).2 k)) ×
                      Fin (mv (eSec.symm α).1 (eSec.symm α).2)) =
                    (fun k : Fin r => f₂ k.succ, g₂) :=
                  eq_of_heq (Sigma.mk.inj_iff.mp h).2
                have ⟨hf, hg⟩ := Prod.mk.inj hpair
                refine ⟨fun k hk => ?_, hg⟩
                obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hk
                exact congrFun hf k'
              · rintro ⟨hf, hg⟩
                have hfun : (fun k : Fin r => f₁ k.succ) = (fun k : Fin r => f₂ k.succ) :=
                  funext fun k' => hf k'.succ (Fin.succ_ne_zero k')
                rw [hfun, hg]
            split_ifs with h1 h2 h2
            · exact mul_one _
            · exact absurd (hiff.mp h1) h2
            · exact absurd (hiff.mpr h2) h1
            · exact mul_zero _
          · rw [dif_neg hαβ]
            have hne_sec : (eSec.symm α).2 ≠ hv ▸ (eSec.symm β).2 := by
              intro h2; apply hαβ; apply eSec.symm.injective
              exact Sigma.ext hv (by
                have hgen : ∀ (a b : SectorType) (h1 : a.1 = b.1), a.2 = h1 ▸ b.2 → HEq a.2 b.2 := by
                  rintro ⟨v₁, γ₁⟩ ⟨v₂, γ₂⟩ h1 h2; dsimp at h1 h2; subst h1; exact heq_of_eq h2
                exact hgen _ _ hv h2)
            have hne_ev : (ev (eSec.symm α).1).symm ⟨(eSec.symm α).2, ((splitF α f₁).2, g₁)⟩ ≠
                hv1 ▸ (ev (eSec.symm β).1).symm ⟨(eSec.symm β).2, ((splitF β f₂).2, g₂)⟩ := by
              have hgen : ∀ (v₁ v₂ : ValidIdx) (hv' : v₁ = v₂)
                  (γ₁ : Fin (Kv v₁)) (p₁ : ((k : Fin r) → Fin (nv v₁ γ₁ k)) × Fin (mv v₁ γ₁))
                  (γ₂ : Fin (Kv v₂)) (p₂ : ((k : Fin r) → Fin (nv v₂ γ₂ k)) × Fin (mv v₂ γ₂)),
                  γ₁ ≠ hv' ▸ γ₂ → (ev v₁).symm ⟨γ₁, p₁⟩ ≠ congrArg Subtype.val hv' ▸ (ev v₂).symm ⟨γ₂, p₂⟩ := by
                intro v₁ v₂ hv' γ₁ p₁ γ₂ p₂ hne heq; subst hv'
                exact hne (congrArg Sigma.fst ((ev v₁).symm.injective heq))
              exact hgen (eSec.symm α).1 (eSec.symm β).1 hv _ _ _ _ hne_sec
            rw [if_neg hne_ev, mul_zero]
        · have hne_αβ : α ≠ β := fun h => hv (by rw [h])
          rw [dif_neg hne_αβ]
          apply Finset.sum_eq_zero; intro k₁ _
          apply Finset.sum_eq_zero; intro k₂ _
          have hv1 : (eSec.symm α).1.1 ≠ (eSec.symm β).1.1 := fun h => hv (Subtype.ext h)
          rw [hM₀, dif_neg hv1]; simp
      · -- Case `j = j'.succ`: `A ∈ 𝒜 j'.succ`.
        intro A hA
        have hA_comm0 : ∀ X ∈ 𝒜 0, X * A = A * X := fun X hX =>
          hComm 0 j'.succ (Fin.succ_ne_zero j').symm X hX A hA
        have hM_exists : ∀ v : ValidIdx,
            ∃ Mv : (γ : Fin (Kv v)) → Matrix (Fin (nv v γ j')) (Fin (nv v γ j')) ℂ,
              ∀ (γ₁ γ₂ : Fin (Kv v)) (f₁ : (k : Fin r) → Fin (nv v γ₁ k)) (g₁ : Fin (mv v γ₁))
                (f₂ : (k : Fin r) → Fin (nv v γ₂ k)) (g₂ : Fin (mv v γ₂)),
                (Uv v * projBlock v A * (Uv v)ᴴ) (ev v |>.symm ⟨γ₁, (f₁, g₁)⟩)
                  (ev v |>.symm ⟨γ₂, (f₂, g₂)⟩) =
                  if h : γ₁ = γ₂ then
                    if (∀ k : Fin r, k ≠ j' → f₁ k = h ▸ f₂ k) ∧ g₁ = h ▸ g₂ then
                      Mv γ₁ (f₁ j') (h ▸ f₂ j')
                    else 0
                  else 0 :=
          fun v => hUv_A v j' (projBlock v A) ⟨A, hA, rfl⟩
        choose Mv hMv using hM_exists
        refine ⟨fun α => Mv (eSec.symm α).1 (eSec.symm α).2, ?_⟩
        intro α β f₁ g₁ f₂ g₂
        rw [hconj_eq]
        change (U_blk * (U₀ * A * U₀ᴴ) * U_blkᴴ)
            (e₀.symm ⟨(eSec.symm α).1.1, ((splitF α f₁).1, (ev (eSec.symm α).1).symm ⟨(eSec.symm α).2, ((splitF α f₁).2, g₁)⟩)⟩)
            (e₀.symm ⟨(eSec.symm β).1.1, ((splitF β f₂).1, (ev (eSec.symm β).1).symm ⟨(eSec.symm β).2, ((splitF β f₂).2, g₂)⟩)⟩) = _
        rw [hblk_conj (U₀ * A * U₀ᴴ) (eSec.symm α).1 (eSec.symm β).1]
        by_cases hv : (eSec.symm α).1 = (eSec.symm β).1
        · have hstep_gen : ∀ (v₁ v₂ : ValidIdx) (hv' : v₁ = v₂)
              (i₁ : Fin (n₀ v₁.1)) (j₁ : Fin (m₀ v₁.1)) (i₂ : Fin (n₀ v₂.1)) (j₂ : Fin (m₀ v₂.1)),
              (∑ k₁ : Fin (m₀ v₁.1), ∑ k₂ : Fin (m₀ v₂.1),
                Uv v₁ j₁ k₁ * (U₀ * A * U₀ᴴ) (e₀.symm ⟨v₁.1, (i₁, k₁)⟩) (e₀.symm ⟨v₂.1, (i₂, k₂)⟩) *
                  star (Uv v₂ j₂ k₂)) =
              if i₁ = congrArg Subtype.val hv' ▸ i₂ then
                (Uv v₁ * projBlock v₁ A * (Uv v₁)ᴴ) j₁ (congrArg Subtype.val hv' ▸ j₂)
              else 0 := by
            intro v₁ v₂ hv' i₁ j₁ i₂ j₂; subst hv'
            by_cases hi : i₁ = i₂
            · rw [if_pos hi]
              simp_rw [hproj_eq v₁ A hA_comm0, if_pos hi]
              symm
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            · rw [if_neg hi]
              apply Finset.sum_eq_zero; intro k₁ _
              apply Finset.sum_eq_zero; intro k₂ _
              rw [hproj_eq v₁ A hA_comm0, if_neg hi]; simp
          rw [hstep_gen (eSec.symm α).1 (eSec.symm β).1 hv]
          by_cases hαβ : α = β
          · subst hαβ
            simp only [↓reduceDIte]
            rw [hMv (eSec.symm α).1 (eSec.symm α).2 (eSec.symm α).2]
            simp only [↓reduceDIte, splitF, Equiv.coe_fn_mk]
            split_ifs with h0 hrest hgoal1 hgoal2 hgoal3
            · rfl
            · exfalso; apply hgoal1
              exact ⟨fun k hk => Fin.cases (fun _ => h0) (fun k' hk' => hrest.1 k' (fun heq => hk' (by rw [heq]))) k hk, hrest.2⟩
            · exfalso; apply hrest
              exact ⟨fun k' hk' => hgoal2.1 k'.succ (fun heq => hk' (Fin.succ_injective _ heq)), hgoal2.2⟩
            · rfl
            · exfalso; exact h0 (hgoal3.1 0 (Fin.succ_ne_zero j').symm)
            · rfl
          · rw [dif_neg hαβ]
            have hne2 : (eSec.symm α).2 ≠ hv ▸ (eSec.symm β).2 := by
              intro h2; apply hαβ; apply eSec.symm.injective
              exact Sigma.ext hv (by
                have hgen : ∀ (a b : SectorType) (h1 : a.1 = b.1), a.2 = h1 ▸ b.2 → HEq a.2 b.2 := by
                  rintro ⟨v₁, γ₁⟩ ⟨v₂, γ₂⟩ h1 h2; dsimp at h1 h2; subst h1; exact heq_of_eq h2
                exact hgen _ _ hv h2)
            have hzero : ∀ (v₁ v₂ : ValidIdx) (hv' : v₁ = v₂)
                (γ₁ : Fin (Kv v₁)) (p₁ : ((k : Fin r) → Fin (nv v₁ γ₁ k)) × Fin (mv v₁ γ₁))
                (γ₂ : Fin (Kv v₂)) (p₂ : ((k : Fin r) → Fin (nv v₂ γ₂ k)) × Fin (mv v₂ γ₂)),
                γ₁ ≠ hv' ▸ γ₂ →
                (Uv v₁ * projBlock v₁ A * (Uv v₁)ᴴ) ((ev v₁).symm ⟨γ₁, p₁⟩)
                  (congrArg Subtype.val hv' ▸ (ev v₂).symm ⟨γ₂, p₂⟩) = 0 := by
              intro v₁ v₂ hv' γ₁ p₁ γ₂ p₂ hne; subst hv'
              rw [hMv v₁ γ₁ γ₂, dif_neg hne]
            split_ifs
            · exact hzero (eSec.symm α).1 (eSec.symm β).1 hv _ _ _ _ hne2
            · rfl
        · have hne_αβ : α ≠ β := fun h => hv (by rw [h])
          rw [dif_neg hne_αβ]
          apply Finset.sum_eq_zero; intro k₁ _
          apply Finset.sum_eq_zero; intro k₂ _
          have hv1 : (eSec.symm α).1.1 ≠ (eSec.symm β).1.1 := fun h => hv (Subtype.ext h)
          rw [hproj_off A hA_comm0 _ _ hv1]; simp
    · -- Property (2): Action of `B` commuting with all `𝒜 j`.
      intro B hB
      have hB0 : ∀ A ∈ 𝒜 0, A * B = B * A := fun A hA => hB 0 A hA
      have hN_exists : ∀ v : ValidIdx,
          ∃ Nv : (γ : Fin (Kv v)) → Matrix (Fin (mv v γ)) (Fin (mv v γ)) ℂ,
            ∀ (γ₁ γ₂ : Fin (Kv v)) (f₁ : (k : Fin r) → Fin (nv v γ₁ k)) (g₁ : Fin (mv v γ₁))
              (f₂ : (k : Fin r) → Fin (nv v γ₂ k)) (g₂ : Fin (mv v γ₂)),
              (Uv v * projBlock v B * (Uv v)ᴴ) (ev v |>.symm ⟨γ₁, (f₁, g₁)⟩)
                (ev v |>.symm ⟨γ₂, (f₂, g₂)⟩) =
                if h : γ₁ = γ₂ then
                  if f₁ = h ▸ f₂ then Nv γ₁ g₁ (h ▸ g₂) else 0
                else 0 := by
        intro v
        apply hUv_B v (projBlock v B)
        rintro j _ ⟨A, hA, rfl⟩
        have hA0 : ∀ X ∈ 𝒜 0, X * A = A * X := fun X hX =>
          hComm 0 j.succ (Fin.succ_ne_zero j).symm X hX A hA
        rw [← hproj_mul v A B hA0 hB0, ← hproj_mul v B A hB0 hA0, hB j.succ A hA]
      choose Nv hNv using hN_exists
      refine ⟨fun α => Nv (eSec.symm α).1 (eSec.symm α).2, ?_⟩
      intro α β f₁ g₁ f₂ g₂
      rw [hconj_eq]
      change (U_blk * (U₀ * B * U₀ᴴ) * U_blkᴴ)
          (e₀.symm ⟨(eSec.symm α).1.1, ((splitF α f₁).1, (ev (eSec.symm α).1).symm ⟨(eSec.symm α).2, ((splitF α f₁).2, g₁)⟩)⟩)
          (e₀.symm ⟨(eSec.symm β).1.1, ((splitF β f₂).1, (ev (eSec.symm β).1).symm ⟨(eSec.symm β).2, ((splitF β f₂).2, g₂)⟩)⟩) = _
      rw [hblk_conj (U₀ * B * U₀ᴴ) (eSec.symm α).1 (eSec.symm β).1]
      by_cases hv : (eSec.symm α).1 = (eSec.symm β).1
      · have hstep_gen : ∀ (v₁ v₂ : ValidIdx) (hv' : v₁ = v₂)
            (i₁ : Fin (n₀ v₁.1)) (j₁ : Fin (m₀ v₁.1)) (i₂ : Fin (n₀ v₂.1)) (j₂ : Fin (m₀ v₂.1)),
            (∑ k₁ : Fin (m₀ v₁.1), ∑ k₂ : Fin (m₀ v₂.1),
              Uv v₁ j₁ k₁ * (U₀ * B * U₀ᴴ) (e₀.symm ⟨v₁.1, (i₁, k₁)⟩) (e₀.symm ⟨v₂.1, (i₂, k₂)⟩) *
                star (Uv v₂ j₂ k₂)) =
            if i₁ = congrArg Subtype.val hv' ▸ i₂ then
              (Uv v₁ * projBlock v₁ B * (Uv v₁)ᴴ) j₁ (congrArg Subtype.val hv' ▸ j₂)
            else 0 := by
          intro v₁ v₂ hv' i₁ j₁ i₂ j₂; subst hv'
          by_cases hi : i₁ = i₂
          · rw [if_pos hi]
            simp_rw [hproj_eq v₁ B hB0, if_pos hi]
            symm
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          · rw [if_neg hi]
            apply Finset.sum_eq_zero; intro k₁ _
            apply Finset.sum_eq_zero; intro k₂ _
            rw [hproj_eq v₁ B hB0, if_neg hi]; simp
        rw [hstep_gen (eSec.symm α).1 (eSec.symm β).1 hv]
        by_cases hαβ : α = β
        · subst hαβ
          simp only [↓reduceDIte]
          rw [hNv (eSec.symm α).1 (eSec.symm α).2 (eSec.symm α).2]
          simp only [↓reduceDIte, splitF, Equiv.coe_fn_mk]
          split_ifs with h0 hs hf1 hf2 hf3
          · rfl
          · exfalso; apply hf1; funext k; exact Fin.cases h0 (fun k' => congrFun hs k') k
          · exfalso; apply hs; funext k'; exact congrFun hf2 k'.succ
          · rfl
          · exfalso; exact h0 (congrFun hf3 0)
          · rfl
        · rw [dif_neg hαβ]
          have hne2 : (eSec.symm α).2 ≠ hv ▸ (eSec.symm β).2 := by
            intro h2; apply hαβ; apply eSec.symm.injective
            exact Sigma.ext hv (by
              have hgen : ∀ (a b : SectorType) (h1 : a.1 = b.1), a.2 = h1 ▸ b.2 → HEq a.2 b.2 := by
                rintro ⟨v₁, γ₁⟩ ⟨v₂, γ₂⟩ h1 h2; dsimp at h1 h2; subst h1; exact heq_of_eq h2
              exact hgen _ _ hv h2)
          have hzero : ∀ (v₁ v₂ : ValidIdx) (hv' : v₁ = v₂)
              (γ₁ : Fin (Kv v₁)) (p₁ : ((k : Fin r) → Fin (nv v₁ γ₁ k)) × Fin (mv v₁ γ₁))
              (γ₂ : Fin (Kv v₂)) (p₂ : ((k : Fin r) → Fin (nv v₂ γ₂ k)) × Fin (mv v₂ γ₂)),
              γ₁ ≠ hv' ▸ γ₂ →
              (Uv v₁ * projBlock v₁ B * (Uv v₁)ᴴ) ((ev v₁).symm ⟨γ₁, p₁⟩)
                (congrArg Subtype.val hv' ▸ (ev v₂).symm ⟨γ₂, p₂⟩) = 0 := by
            intro v₁ v₂ hv' γ₁ p₁ γ₂ p₂ hne; subst hv'
            rw [hNv v₁ γ₁ γ₂, dif_neg hne]
          split_ifs
          · exact hzero (eSec.symm α).1 (eSec.symm β).1 hv _ _ _ _ hne2
          · rfl
      · have hne_αβ : α ≠ β := fun h => hv (by rw [h])
        rw [dif_neg hne_αβ]
        apply Finset.sum_eq_zero; intro k₁ _
        apply Finset.sum_eq_zero; intro k₂ _
        have hv1 : (eSec.symm α).1.1 ≠ (eSec.symm β).1.1 := fun h => hv (Subtype.ext h)
        rw [hproj_off B hB0 _ _ hv1]; simp

end PerturbedThermalTriviality
