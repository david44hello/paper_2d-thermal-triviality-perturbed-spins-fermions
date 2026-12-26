-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.MatrixBasics
public import PerturbedThermalTriviality.Proofs.CornerGeometry
public import PerturbedThermalTriviality.Proofs.MajoranaCAR
public import PerturbedThermalTriviality.Proofs.B2_CombesThomas
public import PerturbedThermalTriviality.Proofs.B2_Dilation
public import PerturbedThermalTriviality.Proofs.B2_Decay
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Connected.Basic

/-!
# Section 6.3 (Part 2): Free-Fermion Spin-Lift Intertwiner and Corner `ℓ₁` Bound (Lemma 6.4)

Proves `lemma_6_3_spin_lift_loewner_proof`:
1. `embedFerm` is a unital `*`-algebra homomorphism sending `majorana u ↦ majorana (liftMode hS u)`
   and commuting with `matExp`, identifying `ρ_prod = gibbsState 1 (quadOp X_0)`.
2. `det (matExp A) = Complex.exp A.trace` and Spin-lift identity:
   `matExp ((1/2) • quadOp X_0) * matExp (-(1/2) • quadOp X_K) = matExp (quadOp Y)`
   via 2-Lipschitz continuity of the principal matrix logarithm on `opNorm ≤ 1/4`.
3. Corner `ℓ₁` bound on `ΔG = G_KK - G_0` via `[GoI, Lemma 2.6]`, lifted to `ΔX = X_K - X_0`
   via `twoAtanhMat` and `tilted_power_decay`, and to `Y` via `duhamel_exp_product_sub_one`
   and `principal_log_entry_l1_bound`.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

attribute [local instance] Classical.propDecidable

namespace PerturbedThermalTriviality

/-! ### 0. Shared continuity, calculus, transpose, and ordered-list helpers -/

lemma continuous_sum_aux {α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {ι : Type*} (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuous_mat_entry {κ : Type*} [Fintype κ] [DecidableEq κ] (i j : κ) :
    Continuous (fun M : Matrix κ κ ℂ => M i j) := by
  rw [Metric.continuous_iff]
  intro A ε hε
  refine ⟨ε, hε, fun B hB => ?_⟩
  rw [dist_eq_norm] at hB ⊢
  exact lt_of_le_of_lt (norm_entry_le_opNorm_d (B - A) i j) hB

lemma continuous_matExp {κ : Type*} [Fintype κ] [DecidableEq κ] :
    Continuous (matExp (ι := κ)) := by
  rw [Metric.continuous_iff]
  intro A ε hε
  let M : ℝ := Real.exp (opNorm A + 1)
  have hM : 0 < M := Real.exp_pos _
  refine ⟨min 1 (ε / (2 * M)), lt_min zero_lt_one (by positivity), fun B hB => ?_⟩
  rw [dist_eq_norm] at hB ⊢
  have hBA1 : opNorm (B - A) < 1 := lt_of_lt_of_le hB (min_le_left _ _)
  have hBA2 : opNorm (B - A) < ε / (2 * M) := lt_of_lt_of_le hB (min_le_right _ _)
  have hsplit : B = A + (B - A) := by abel
  calc ‖matExp B - matExp A‖
      = opNorm (matExp (A + (B - A)) - matExp A) := by rw [← hsplit]; rfl
    _ ≤ opNorm (B - A) * Real.exp (opNorm A + opNorm (B - A)) := norm_matExp_add_sub_le A (B - A)
    _ ≤ opNorm (B - A) * M :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (opNorm_nonneg _)
    _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hBA2 hM
    _ = ε / 2 := by field_simp [ne_of_gt hM]
    _ < ε := by linarith

lemma matExp_transpose_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) :
    (matExp A)ᵀ = matExp Aᵀ := by
  have hsum' : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) A
  have hsumT : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • Aᵀ ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) Aᵀ
  ext i j
  let φ1 : Matrix κ κ ℂ →+ ℂ := ⟨⟨fun M => M j i, rfl⟩, fun _ _ => rfl⟩
  let φ2 : Matrix κ κ ℂ →+ ℂ := ⟨⟨fun M => M i j, rfl⟩, fun _ _ => rfl⟩
  have h1 : (matExp A) j i = ∑' k : ℕ, (((k.factorial : ℂ)⁻¹) • A ^ k) j i := by
    change φ1 (matExp A) = _
    unfold matExp; rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    exact (hsum'.hasSum.map φ1 (continuous_mat_entry j i)).tsum_eq.symm
  have h2 : (matExp Aᵀ) i j = ∑' k : ℕ, (((k.factorial : ℂ)⁻¹) • Aᵀ ^ k) i j := by
    change φ2 (matExp Aᵀ) = _
    unfold matExp; rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    exact (hsumT.hasSum.map φ2 (continuous_mat_entry i j)).tsum_eq.symm
  rw [Matrix.transpose_apply, h1, h2]
  refine tsum_congr fun k => by simp [← Matrix.transpose_pow]

private lemma hasDerivAt_finset_prod_c {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℂ) (f' : ι → ℂ) (x : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) * f' i) x := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul := hfa.mul hfs
    have heq_fn : (fun t => ∏ i ∈ insert a s, f i t) = fun t => f a t * ∏ i ∈ s, f i t := by
      ext t; exact Finset.prod_insert ha
    have heq_d : f' a * (∏ i ∈ s, f i x) + f a x * (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) * f' i) =
        ∑ i ∈ insert a s, (∏ j ∈ (insert a s).erase i, f j x) * f' i := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl; intro i hi
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        have herase : (insert a s).erase i = insert a (s.erase i) := by
          ext j; simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hji, rfl | hjs⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hji, hjs⟩
          · rintro (rfl | ⟨hji, hjs⟩)
            · exact ⟨Ne.symm hia, Or.inl rfl⟩
            · exact ⟨hji, Or.inr hjs⟩
        have ha_not : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
        rw [herase, Finset.prod_insert ha_not]; ring
    rw [heq_fn, ← heq_d]
    exact hmul

/-! ### 1. Basic `embedFerm`, `IsFermSupportedOn`, and `blockDiagContacts` lemmas -/

lemma liftMode_inj {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) :
    Function.Injective (liftMode (k₀ := k₀) hS) := by
  intro u v h
  rcases u with ⟨⟨⟨ux, hux⟩, ui⟩, us⟩
  rcases v with ⟨⟨⟨vx, hvx⟩, vi⟩, vs⟩
  simp only [liftMode, Prod.mk.injEq, Subtype.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl

private lemma liftMode_majoranaLe {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (a b : MajoranaIdx S k₀) :
    majoranaLe (liftMode hS a) (liftMode hS b) ↔ majoranaLe a b := by
  rcases a with ⟨⟨⟨ax, hax⟩, ai⟩, as⟩
  rcases b with ⟨⟨⟨bx, hbx⟩, bi⟩, bs⟩
  simp only [majoranaLe, fermPairLt, liftMode, Prod.mk.injEq, Subtype.mk.injEq]

private lemma majoranaLe_refl_l {Λ : Finset Site} {k₀ : ℕ} (a : MajoranaIdx Λ k₀) :
    majoranaLe a a := Or.inl rfl

private lemma majoranaLe_antisymm_l {Λ : Finset Site} {k₀ : ℕ} {a b : MajoranaIdx Λ k₀}
    (h1 : majoranaLe a b) (h2 : majoranaLe b a) : a = b := by
  have siteLt_irrefl : ∀ x : Site, ¬ siteLt x x := fun x => by simp [siteLt]
  have siteLt_asymm : ∀ {x y : Site}, siteLt x y → ¬ siteLt y x := fun {x y} h => by
    rcases h with h | ⟨h1, h2⟩ <;> rintro (h' | ⟨h1', _⟩) <;> omega
  have fp_irrefl : ∀ p : FermPairIdx Λ k₀, ¬ fermPairLt p p := fun p => by
    rintro (h | ⟨_, h⟩)
    · exact siteLt_irrefl _ h
    · exact lt_irrefl _ h
  have fp_asymm : ∀ {p q : FermPairIdx Λ k₀}, fermPairLt p q → ¬ fermPairLt q p := fun {p q} h => by
    rcases h with h | ⟨h1, h2⟩
    · rintro (h' | ⟨h1', _⟩)
      · exact siteLt_asymm h h'
      · rw [h1'] at h; exact siteLt_irrefl _ h
    · rintro (h' | ⟨_, h2'⟩)
      · rw [h1] at h'; exact siteLt_irrefl _ h'
      · exact lt_asymm h2 h2'
  rcases h1 with rfl | h1 | ⟨h1a, h1b⟩
  · rfl
  · rcases h2 with rfl | h2 | ⟨h2a, _⟩
    · rfl
    · exact absurd h2 (fp_asymm h1)
    · rw [h2a] at h1; exact absurd h1 (fp_irrefl _)
  · rcases h2 with rfl | h2 | ⟨_, h2b⟩
    · rfl
    · rw [h1a] at h2; exact absurd h2 (fp_irrefl _)
    · exact absurd h2b (lt_asymm h1b)

private lemma majoranaLe_trans_l {Λ : Finset Site} {k₀ : ℕ} {a b c : MajoranaIdx Λ k₀}
    (h1 : majoranaLe a b) (h2 : majoranaLe b c) : majoranaLe a c := by
  have siteLt_trans : ∀ {x y z : Site}, siteLt x y → siteLt y z → siteLt x z := fun {x y z} h1 h2 => by
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
    · left; omega
    · left; omega
    · left; omega
    · right; exact ⟨by omega, by omega⟩
  have fp_trans : ∀ {p q r : FermPairIdx Λ k₀}, fermPairLt p q → fermPairLt q r → fermPairLt p r :=
    fun {p q r} h1 h2 => by
      rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
      · left; exact siteLt_trans h1 h2
      · left; rw [← h2a]; exact h1
      · left; rw [h1a]; exact h2
      · right; exact ⟨h1a.trans h2a, lt_trans h1b h2b⟩
  rcases h1 with rfl | h1 | ⟨h1a, h1b⟩
  · exact h2
  · rcases h2 with rfl | h2 | ⟨h2a, _⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inl (fp_trans h1 h2))
    · exact Or.inr (Or.inl (by rwa [← h2a]))
  · rcases h2 with rfl | h2 | ⟨h2a, h2b⟩
    · exact Or.inr (Or.inr ⟨h1a, h1b⟩)
    · exact Or.inr (Or.inl (by rwa [h1a]))
    · exact Or.inr (Or.inr ⟨h1a.trans h2a, lt_trans h1b h2b⟩)

private lemma majoranaLe_total_l {Λ : Finset Site} {k₀ : ℕ} (a b : MajoranaIdx Λ k₀) :
    majoranaLe a b ∨ majoranaLe b a := by
  have site_tri : ∀ x y : Site, siteLt x y ∨ x = y ∨ siteLt y x := fun ⟨x1, x2⟩ ⟨y1, y2⟩ => by
    rcases lt_trichotomy x1 y1 with h1 | rfl | h1
    · left; left; exact h1
    · rcases lt_trichotomy x2 y2 with h2 | rfl | h2
      · left; right; exact ⟨rfl, h2⟩
      · right; left; rfl
      · right; right; right; exact ⟨rfl, h2⟩
    · right; right; left; exact h1
  have fp_tri : ∀ p q : FermPairIdx Λ k₀, fermPairLt p q ∨ p = q ∨ fermPairLt q p := fun p q => by
    rcases site_tri p.1.1 q.1.1 with h | h | h
    · left; left; exact h
    · have hpq1 : p.1 = q.1 := Subtype.ext h
      rcases lt_trichotomy p.2 q.2 with h2 | h2 | h2
      · left; right; exact ⟨hpq1, h2⟩
      · right; left; exact Prod.ext hpq1 h2
      · right; right; right; exact ⟨hpq1.symm, h2⟩
    · right; right; left; exact h
  rcases fp_tri a.1 b.1 with h | h | h
  · left; exact Or.inr (Or.inl h)
  · rcases lt_trichotomy a.2 b.2 with h2 | h2 | h2
    · left; exact Or.inr (Or.inr ⟨h, h2⟩)
    · left; exact Or.inl (Prod.ext h h2)
    · right; exact Or.inr (Or.inr ⟨h.symm, h2⟩)
  · right; exact Or.inr (Or.inl h)

private lemma eq_of_perm_pairwise_l {Λ : Finset Site} {k₀ : ℕ}
    {l₁ l₂ : List (MajoranaIdx Λ k₀)} (hp : l₁.Perm l₂)
    (h₁ : l₁.Pairwise majoranaLe) (h₂ : l₂.Pairwise majoranaLe) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact List.Perm.nil_eq hp
  | cons a t₁ ih =>
    cases l₂ with
    | nil => cases List.Perm.nil_eq hp.symm
    | cons b t₂ =>
      have hab : majoranaLe a b := by
        have hb : b ∈ a :: t₁ := hp.mem_iff.mpr List.mem_cons_self
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact majoranaLe_refl_l _
        · exact (List.pairwise_cons.mp h₁).1 b hb'
      have hba : majoranaLe b a := by
        have ha : a ∈ b :: t₂ := hp.mem_iff.mp List.mem_cons_self
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact majoranaLe_refl_l _
        · exact (List.pairwise_cons.mp h₂).1 a ha'
      have heq : a = b := majoranaLe_antisymm_l hab hba
      subst heq
      congr 1
      exact ih hp.cons_inv (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2

lemma mol_perm {Λ : Finset Site} {k₀ : ℕ} (I : Finset (MajoranaIdx Λ k₀)) :
    (majoranaOrderedList I).Perm I.toList :=
  List.mergeSort_perm _ _

lemma mol_nodup {Λ : Finset Site} {k₀ : ℕ} (I : Finset (MajoranaIdx Λ k₀)) :
    (majoranaOrderedList I).Nodup :=
  (mol_perm I).nodup_iff.mpr I.nodup_toList

lemma mol_length {Λ : Finset Site} {k₀ : ℕ} (I : Finset (MajoranaIdx Λ k₀)) :
    (majoranaOrderedList I).length = I.card := by
  rw [(mol_perm I).length_eq, Finset.length_toList]

lemma mol_mem {Λ : Finset Site} {k₀ : ℕ} {I : Finset (MajoranaIdx Λ k₀)} {x : MajoranaIdx Λ k₀} :
    x ∈ majoranaOrderedList I ↔ x ∈ I := by
  rw [(mol_perm I).mem_iff, Finset.mem_toList]

lemma mol_pairwise {Λ : Finset Site} {k₀ : ℕ} (I : Finset (MajoranaIdx Λ k₀)) :
    (majoranaOrderedList I).Pairwise majoranaLe :=
  (List.pairwise_mergeSort
    (le := fun a b : MajoranaIdx Λ k₀ => decide (majoranaLe a b))
    (fun a b c h1 h2 => decide_eq_true (majoranaLe_trans_l (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact majoranaLe_total_l a b)
    I.toList).imp fun h' => of_decide_eq_true h'

private lemma majoranaOrderedList_eq_of_perm {Λ : Finset Site} {k₀ : ℕ}
    (I : Finset (MajoranaIdx Λ k₀)) (l : List (MajoranaIdx Λ k₀))
    (hnd : l.Nodup) (hmem : ∀ x, x ∈ l ↔ x ∈ I) (hpw : l.Pairwise majoranaLe) :
    majoranaOrderedList I = l := by
  apply eq_of_perm_pairwise_l
  · refine (mol_perm I).trans ?_
    rw [List.perm_ext_iff_of_nodup I.nodup_toList hnd]
    intro x; rw [Finset.mem_toList, hmem]
  · exact mol_pairwise I
  · exact hpw

lemma majoranaOrderedList_liftModes_eq {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (I : Finset (MajoranaIdx S k₀)) :
    majoranaOrderedList (liftModes hS I) = (majoranaOrderedList I).map (liftMode hS) := by
  apply majoranaOrderedList_eq_of_perm
  · exact (mol_nodup I).map (liftMode_inj hS)
  · intro x; simp only [List.mem_map, liftModes, Finset.mem_image, mol_mem]
  · exact (mol_pairwise I).map (liftMode hS) (fun _ _ h => (liftMode_majoranaLe hS _ _).mpr h)

lemma embedFerm_add {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) (X Y : ClOp S k₀) :
    embedFerm hS (X + Y) = embedFerm hS X + embedFerm hS Y := by
  unfold embedFerm
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1; apply Finset.sum_congr rfl; intro I _
  rw [Matrix.mul_add, Matrix.trace_add, add_smul]

lemma embedFerm_smul {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) (c : ℂ) (X : ClOp S k₀) :
    embedFerm hS (c • X) = c • embedFerm hS X := by
  unfold embedFerm
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro I _
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_smul]

lemma embedFerm_sum {Λ S : Finset Site} {k₀ : ℕ} {ι : Type*} (hS : S ⊆ Λ)
    (s : Finset ι) (f : ι → ClOp S k₀) :
    embedFerm hS (∑ i ∈ s, f i) = ∑ i ∈ s, embedFerm hS (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [embedFerm]
  | insert a s ha ih => rw [Finset.sum_insert ha, embedFerm_add, ih, Finset.sum_insert ha]

lemma embedFerm_majoranaMonomial {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (I : Finset (MajoranaIdx S k₀)) :
    embedFerm hS (majoranaMonomial I) = majoranaMonomial (liftModes hS I) := by
  unfold embedFerm
  have hmem : I ∈ (Finset.univ : Finset (MajoranaIdx S k₀)).powerset :=
    Finset.mem_powerset.mpr (Finset.subset_univ _)
  rw [Finset.sum_eq_single I]
  · rw [majoranaMonomial_trace_ortho, ite_eq_left_iff.mpr (fun h => absurd rfl h), smul_smul,
      inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), one_smul]
  · intro J _ hJI
    rw [majoranaMonomial_trace_ortho, ite_eq_right_iff.mpr (fun h => absurd h hJI), zero_smul]
  · intro h; exact absurd hmem h

lemma embedFerm_one {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) :
    embedFerm hS (1 : ClOp S k₀) = 1 := by
  have h0 : majoranaMonomial (∅ : Finset (MajoranaIdx S k₀)) = 1 := by
    simp [majoranaMonomial, majoranaOrderedList]
  have h0' : majoranaMonomial (∅ : Finset (MajoranaIdx Λ k₀)) = 1 := by
    simp [majoranaMonomial, majoranaOrderedList]
  rw [← h0, embedFerm_majoranaMonomial, show liftModes hS ∅ = ∅ by simp [liftModes], h0']

lemma embedFerm_majorana {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (a : MajoranaIdx S k₀) :
    embedFerm hS (majorana a) = majorana (liftMode hS a) := by
  have hs : majoranaMonomial ({a} : Finset (MajoranaIdx S k₀)) = majorana a := by
    simp [majoranaMonomial, majoranaOrderedList]
  have hs' : majoranaMonomial ({liftMode hS a} : Finset (MajoranaIdx Λ k₀)) = majorana (liftMode hS a) := by
    simp [majoranaMonomial, majoranaOrderedList]
  rw [← hs, embedFerm_majoranaMonomial, show liftModes hS {a} = {liftMode hS a} by simp [liftModes], hs']

private lemma majorana_mul_orderedList_formula {Λ : Finset Site} {k₀ : ℕ}
    (a : MajoranaIdx Λ k₀) :
    ∀ (L : List (MajoranaIdx Λ k₀)),
      L.Nodup → L.Pairwise majoranaLe →
      majorana a * L.foldr (fun b acc => majorana b * acc) 1 =
        ((-1 : ℂ) ^ (L.countP fun b => decide (majoranaLe b a ∧ b ≠ a))) •
          majoranaMonomial (symmDiff {a} L.toFinset) := by
  intro L
  induction L with
  | nil =>
    intro _ _
    simp only [List.foldr_nil, Matrix.mul_one, List.countP_nil, pow_zero, one_smul, List.toFinset_nil]
    have hsym : symmDiff ({a} : Finset (MajoranaIdx Λ k₀)) ∅ = {a} := by simp
    rw [hsym]; simp [majoranaMonomial, majoranaOrderedList]
  | cons b t ih =>
    intro hnd hpw
    rcases List.nodup_cons.mp hnd with ⟨hbt, hndt⟩
    rcases List.pairwise_cons.mp hpw with ⟨hbt_le, hpwt⟩
    simp only [List.foldr_cons]
    by_cases hab : a = b
    · subst hab
      have hcnt_t : t.countP (fun c => decide (majoranaLe c a ∧ c ≠ a)) = 0 := by
        rw [List.countP_eq_zero]
        intro c hc hdec
        rcases of_decide_eq_true hdec with ⟨hca, hne⟩
        exact hne (majoranaLe_antisymm_l hca (hbt_le c hc))
      rw [List.countP_cons, ite_eq_right_iff.mpr (by simp), hcnt_t, pow_zero, one_smul]
      rw [← Matrix.mul_assoc, majorana_sq, Matrix.one_mul]
      have hsym : symmDiff {a} (a :: t).toFinset = t.toFinset := by
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, List.toFinset_cons,
          Finset.mem_insert, List.mem_toFinset]
        by_cases hxa : x = a
        · subst hxa; simp [hbt]
        · simp [hxa]
      rw [hsym]
      have hord : majoranaOrderedList t.toFinset = t :=
        majoranaOrderedList_eq_of_perm t.toFinset t hndt (fun x => by simp) hpwt
      unfold majoranaMonomial; rw [hord]
    · rcases majoranaLe_total_l a b with hab_le | hba_le
      · have hba_false : ¬ (majoranaLe b a ∧ b ≠ a) := fun h => hab (majoranaLe_antisymm_l hab_le h.1)
        have hcnt_t : t.countP (fun c => decide (majoranaLe c a ∧ c ≠ a)) = 0 := by
          rw [List.countP_eq_zero]
          intro c hc hdec
          rcases of_decide_eq_true hdec with ⟨hca, hne⟩
          exact hne (majoranaLe_antisymm_l hca (majoranaLe_trans_l hab_le (hbt_le c hc)))
        rw [List.countP_cons, ite_eq_right_iff.mpr (by simp [hba_false]), hcnt_t, pow_zero, one_smul]
        have ha_not_t : a ∉ t := fun hat => hab (majoranaLe_antisymm_l hab_le (hbt_le a hat))
        have hsym : symmDiff {a} (b :: t).toFinset = (a :: b :: t).toFinset := by
          ext x
          simp only [Finset.mem_symmDiff, Finset.mem_singleton, List.toFinset_cons,
            Finset.mem_insert, List.mem_toFinset]
          by_cases hxa : x = a
          · subst hxa; simp [hab, ha_not_t]
          · simp [hxa]
        rw [hsym]
        have hnd' : (a :: b :: t).Nodup :=
          List.nodup_cons.mpr ⟨by simp [hab, ha_not_t], List.nodup_cons.mpr ⟨hbt, hndt⟩⟩
        have hpw' : (a :: b :: t).Pairwise majoranaLe :=
          List.pairwise_cons.mpr ⟨fun c hc => by
            rcases List.mem_cons.mp hc with rfl | hct
            · exact hab_le
            · exact majoranaLe_trans_l hab_le (hbt_le c hct),
            List.pairwise_cons.mpr ⟨hbt_le, hpwt⟩⟩
        have hord : majoranaOrderedList (a :: b :: t).toFinset = a :: b :: t :=
          majoranaOrderedList_eq_of_perm _ _ hnd' (fun x => by simp) hpw'
        unfold majoranaMonomial; rw [hord]; rfl
      · have hba_true : majoranaLe b a ∧ b ≠ a := ⟨hba_le, Ne.symm hab⟩
        rw [List.countP_cons, ite_eq_left_iff.mpr (fun h => absurd (decide_eq_true hba_true) h)]
        have hanti : majorana a * majorana b = -(majorana b * majorana a) := by
          have h := majorana_anticomm a b
          rw [ite_eq_right_iff.mpr (fun h => absurd h hab)] at h
          exact eq_neg_of_add_eq_zero_left h
        rw [← Matrix.mul_assoc, hanti, Matrix.neg_mul, Matrix.mul_assoc, ih hndt hpwt,
          Matrix.mul_smul, ← neg_smul, pow_succ, mul_neg_one]
        congr 1
        have hsym_eq : symmDiff {a} (b :: t).toFinset = insert b (symmDiff {a} t.toFinset) := by
          ext x
          simp only [Finset.mem_symmDiff, Finset.mem_singleton, List.toFinset_cons,
            Finset.mem_insert, List.mem_toFinset]
          by_cases hxb : x = b
          · subst hxb; simp [Ne.symm hab, hbt]
          · simp [hxb]
        rw [hsym_eq]
        have hb_not_sym : b ∉ symmDiff {a} t.toFinset := by
          simp [Finset.mem_symmDiff, Ne.symm hab, hbt]
        have hlt_all : ∀ c ∈ majoranaOrderedList (symmDiff {a} t.toFinset), majoranaLe b c := by
          intro c hc
          have hc' := mol_mem.mp hc
          simp only [Finset.mem_symmDiff, Finset.mem_singleton, List.mem_toFinset] at hc'
          rcases hc' with ⟨rfl, _⟩ | ⟨hct, _⟩
          · exact hba_le
          · exact hbt_le c hct
        have hb_not_L : b ∉ majoranaOrderedList (symmDiff {a} t.toFinset) := fun hbL =>
          hb_not_sym (mol_mem.mp hbL)
        have hord_ins : majoranaOrderedList (insert b (symmDiff {a} t.toFinset)) =
            b :: majoranaOrderedList (symmDiff {a} t.toFinset) := by
          apply majoranaOrderedList_eq_of_perm
          · exact List.nodup_cons.mpr ⟨hb_not_L, mol_nodup _⟩
          · intro x; simp only [List.mem_cons, Finset.mem_insert, mol_mem]
          · exact List.pairwise_cons.mpr ⟨hlt_all, mol_pairwise _⟩
        unfold majoranaMonomial; rw [hord_ins]; rfl

private lemma embedFerm_majorana_mul_monomial {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (a : MajoranaIdx S k₀) (I : Finset (MajoranaIdx S k₀)) :
    embedFerm hS (majorana a * majoranaMonomial I) =
      majorana (liftMode hS a) * majoranaMonomial (liftModes hS I) := by
  have htoFin : (majoranaOrderedList I).toFinset = I := by ext x; simp [mol_mem]
  have h1 := majorana_mul_orderedList_formula a (majoranaOrderedList I) (mol_nodup I) (mol_pairwise I)
  rw [htoFin] at h1
  have h2 := majorana_mul_orderedList_formula (liftMode hS a)
    ((majoranaOrderedList I).map (liftMode hS))
    ((mol_nodup I).map (liftMode_inj hS))
    ((mol_pairwise I).map (liftMode hS) (fun _ _ h => (liftMode_majoranaLe hS _ _).mpr h))
  have htoFin2 : ((majoranaOrderedList I).map (liftMode hS)).toFinset = liftModes hS I := by
    ext x; simp [liftModes, mol_mem]
  rw [htoFin2] at h2
  have hsym_lift : liftModes hS (symmDiff {a} I) = symmDiff {liftMode hS a} (liftModes hS I) := by
    ext x
    simp only [liftModes, Finset.mem_image, Finset.mem_symmDiff, Finset.mem_singleton]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rcases hb with ⟨rfl, hbI⟩ | ⟨hbI, hba⟩
      · left; exact ⟨rfl, fun ⟨c, hcI, hcb⟩ => hbI (liftMode_inj hS hcb ▸ hcI)⟩
      · right; exact ⟨⟨b, hbI, rfl⟩, fun h => hba (liftMode_inj hS h)⟩
    · rintro (⟨rfl, hnot⟩ | ⟨⟨b, hbI, rfl⟩, hne⟩)
      · exact ⟨a, Or.inl ⟨rfl, fun haI => hnot ⟨a, haI, rfl⟩⟩, rfl⟩
      · exact ⟨b, Or.inr ⟨hbI, fun h => hne (congrArg _ h)⟩, rfl⟩
  have hcnt_eq : ((majoranaOrderedList I).map (liftMode hS)).countP
      (fun b => decide (majoranaLe b (liftMode hS a) ∧ b ≠ liftMode hS a)) =
      (majoranaOrderedList I).countP (fun b => decide (majoranaLe b a ∧ b ≠ a)) := by
    rw [List.countP_map]
    congr 1; ext b
    simp only [Function.comp_apply, liftMode_majoranaLe, ne_eq, (liftMode_inj hS).eq_iff]
  change embedFerm hS (majorana a * (majoranaOrderedList I).foldr (fun b acc => majorana b * acc) 1) =
    majorana (liftMode hS a) * (majoranaOrderedList (liftModes hS I)).foldr (fun b acc => majorana b * acc) 1
  rw [h1, embedFerm_smul, embedFerm_majoranaMonomial, hsym_lift,
    majoranaOrderedList_liftModes_eq, h2, hcnt_eq]

lemma embedFerm_mul {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) (X Y : ClOp S k₀) :
    embedFerm hS (X * Y) = embedFerm hS X * embedFerm hS Y := by
  have hmajorana_mul : ∀ (a : MajoranaIdx S k₀) (Z : ClOp S k₀),
      embedFerm hS (majorana a * Z) = majorana (liftMode hS a) * embedFerm hS Z := by
    intro a Z
    conv_lhs => rw [clOp_monomial_expansion Z]
    conv_rhs => rw [clOp_monomial_expansion Z]
    simp only [Matrix.mul_smul, Matrix.mul_sum, embedFerm_smul, embedFerm_sum]
    congr 1; apply Finset.sum_congr rfl; intro I _
    rw [embedFerm_majorana_mul_monomial, embedFerm_majoranaMonomial]
  have hlist_mul : ∀ (L : List (MajoranaIdx S k₀)) (Z : ClOp S k₀),
      embedFerm hS (L.foldr (fun a acc => majorana a * acc) 1 * Z) =
        (L.map (liftMode hS)).foldr (fun a acc => majorana a * acc) 1 * embedFerm hS Z := by
    intro L Z
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldr_cons, List.map_cons, Matrix.mul_assoc]
      rw [hmajorana_mul, ih]
  conv_lhs => rw [clOp_monomial_expansion X]
  conv_rhs => rw [clOp_monomial_expansion X]
  simp only [Matrix.smul_mul, Matrix.sum_mul, embedFerm_smul, embedFerm_sum]
  congr 1; apply Finset.sum_congr rfl; intro I _
  rw [embedFerm_majoranaMonomial]
  congr 1
  change embedFerm hS ((majoranaOrderedList I).foldr (fun a acc => majorana a * acc) 1 * Y) =
    (majoranaOrderedList (liftModes hS I)).foldr (fun a acc => majorana a * acc) 1 * embedFerm hS Y
  rw [majoranaOrderedList_liftModes_eq]
  exact hlist_mul (majoranaOrderedList I) Y

lemma embedFerm_matExp {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) (A : ClOp S k₀) :
    embedFerm hS (matExp A) = matExp (embedFerm hS A) := by
  have hpow : ∀ n : ℕ, embedFerm hS (A ^ n) = (embedFerm hS A) ^ n := fun n => by
    induction n with
    | zero => simpa using embedFerm_one hS
    | succ n ih => rw [pow_succ, pow_succ, embedFerm_mul, ih]
  have hcont : Continuous (embedFerm (k₀ := k₀) hS) := by
    unfold embedFerm
    refine Continuous.const_smul (continuous_sum_aux Finset.univ
      (fun (I : Finset (MajoranaIdx S k₀)) (X : ClOp S k₀) =>
        ((majoranaMonomial I)ᴴ * X).trace • majoranaMonomial (liftModes hS I))
      fun I _ => ?_) (((2 : ℂ) ^ (k₀ * S.card))⁻¹)
    have htr : Continuous (fun X : ClOp S k₀ => ((majoranaMonomial I)ᴴ * X).trace) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_sum_aux Finset.univ (fun σ (X : ClOp S k₀) => ∑ τ, (majoranaMonomial I)ᴴ σ τ * X τ σ)
        fun σ _ => continuous_sum_aux Finset.univ (fun τ (X : ClOp S k₀) => (majoranaMonomial I)ᴴ σ τ * X τ σ)
        fun τ _ => continuous_const.mul (continuous_mat_entry τ σ)
    exact htr.smul continuous_const
  let φ : ClOp S k₀ →+ ClOp Λ k₀ := ⟨⟨embedFerm hS, by simp [embedFerm]⟩, embedFerm_add hS⟩
  have hsumA : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) A
  unfold matExp
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  change φ (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • A ^ k) = ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • (embedFerm hS A) ^ k
  rw [← (hsumA.hasSum.map φ hcont).tsum_eq]
  refine tsum_congr fun k => ?_
  change embedFerm hS (((k.factorial : ℂ)⁻¹) • A ^ k) = _
  rw [embedFerm_smul, hpow k]

lemma embedFerm_isFermSupportedOn {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) (X : ClOp S k₀) :
    IsFermSupportedOn S (embedFerm hS X) := by
  unfold IsFermSupportedOn embedFerm
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun I _ => Submodule.smul_mem _ _ ?_)
  refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ?_))
  rw [Finset.mem_powerset]
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨b, _, rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.1.1.2⟩

lemma isFermSupportedOn_mono {Λ A B : Finset Site} {k₀ : ℕ} {Z : ClOp Λ k₀}
    (hAB : A ⊆ B) (hZ : IsFermSupportedOn A Z) : IsFermSupportedOn B Z := by
  refine Submodule.span_mono ?_ hZ
  intro M hM
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hM) with ⟨I, hI, rfl⟩
  refine Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr ?_))
  intro a ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB (Finset.mem_filter.mp (Finset.mem_powerset.mp hI ha)).2⟩

lemma isFermSupportedOn_mul {Λ S : Finset Site} {k₀ : ℕ} {U V : ClOp Λ k₀}
    (hU : IsFermSupportedOn S U) (hV : IsFermSupportedOn S V) :
    IsFermSupportedOn S (U * V) := by
  have hlist_in : ∀ (L : List (MajoranaIdx Λ k₀)), (∀ a ∈ L, a ∈ modesOf Λ k₀ S) →
      ∀ (J₀ : Finset (MajoranaIdx Λ k₀)), J₀ ⊆ modesOf Λ k₀ S →
      L.foldr (fun a acc => majorana a * acc) 1 * majoranaMonomial J₀ ∈
        Submodule.span ℂ ((modesOf Λ k₀ S).powerset.image majoranaMonomial : Set (ClOp Λ k₀)) := by
    intro L hL
    induction L with
    | nil =>
      intro J₀ hJ₀; rw [List.foldr_nil, Matrix.one_mul]
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr hJ₀)))
    | cons a t' iht' =>
      intro J₀ hJ₀
      have haS : a ∈ modesOf Λ k₀ S := hL a List.mem_cons_self
      have htS : ∀ b ∈ t', b ∈ modesOf Λ k₀ S := fun b hb => hL b (List.mem_cons_of_mem _ hb)
      simp only [List.foldr_cons, Matrix.mul_assoc]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ (iht' htS J₀ hJ₀)
      · intro P hP
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hP) with ⟨R, hR, rfl⟩
        have hRsub : R ⊆ modesOf Λ k₀ S := Finset.mem_powerset.mp hR
        have htoR : (majoranaOrderedList R).toFinset = R := by ext x; simp [mol_mem]
        have hm := majorana_mul_orderedList_formula a (majoranaOrderedList R) (mol_nodup R) (mol_pairwise R)
        rw [htoR] at hm
        change majorana a * (majoranaOrderedList R).foldr (fun b acc => majorana b * acc) 1 ∈ _
        rw [hm]
        refine Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ?_)))
        rw [Finset.mem_powerset]; intro x hx
        rcases Finset.mem_symmDiff.mp hx with ⟨hx1, _⟩ | ⟨hx2, _⟩
        · rw [Finset.mem_singleton.mp hx1]; exact haS
        · exact hRsub hx2
      · simp
      · intro x y _ _ hx hy; rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hU
  · intro M hM
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hM) with ⟨I, hI, rfl⟩
    have hIsub : I ⊆ modesOf Λ k₀ S := Finset.mem_powerset.mp hI
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hV
    · intro N hN
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hN) with ⟨J, hJ, rfl⟩
      exact hlist_in (majoranaOrderedList I) (fun a ha => hIsub (mol_mem.mp ha)) J (Finset.mem_powerset.mp hJ)
    · rw [Matrix.mul_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hx
  · rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c hx

lemma embedFerm_isParityEven {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) {X : ClOp S k₀}
    (hX : IsParityEven X) : IsParityEven (embedFerm hS X) := by
  unfold IsParityEven embedFerm
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  apply Finset.sum_congr rfl; intro I _
  by_cases hI : Even I.card
  · congr 1
    have hcard : (liftModes hS I).card = I.card := Finset.card_image_of_injective I (liftMode_inj hS)
    have hconj := parityOp_conj_monomial (liftModes hS I)
    rw [hcard, hI.neg_one_pow, one_smul] at hconj
    have hP2 : (parityOp (Λ := Λ) (k₀ := k₀)) * parityOp = 1 := by
      by_cases hne : Nonempty (MajoranaIdx Λ k₀)
      · exact (parityOp_props (Classical.arbitrary _)).2.1
      · ext σ τ
        have hemp : (Finset.univ : Finset (FermPairIdx Λ k₀)) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun p _ => hne ⟨(p, 0)⟩
        simp [parityOp, Matrix.mul_apply, Matrix.one_apply, hemp]
    calc parityOp * majoranaMonomial (liftModes hS I)
        = (parityOp * majoranaMonomial (liftModes hS I) * parityOp) * parityOp := by
          rw [Matrix.mul_assoc, hP2, Matrix.mul_one]
      _ = majoranaMonomial (liftModes hS I) * parityOp := by rw [hconj]
  · have hodd : Odd I.card := Nat.not_even_iff_odd.mp hI
    have htr0 : ((majoranaMonomial I)ᴴ * X).trace = 0 := by
      have hP2 : (parityOp (Λ := S) (k₀ := k₀)) * parityOp = 1 := by
        by_cases hne : Nonempty (MajoranaIdx S k₀)
        · exact (parityOp_props (Classical.arbitrary _)).2.1
        · ext σ τ
          have hemp : (Finset.univ : Finset (FermPairIdx S k₀)) = ∅ :=
            Finset.eq_empty_of_forall_notMem fun p _ => hne ⟨(p, 0)⟩
          simp [parityOp, Matrix.mul_apply, Matrix.one_apply, hemp]
      have hPherm : (parityOp (Λ := S) (k₀ := k₀))ᴴ = parityOp := by
        by_cases hne : Nonempty (MajoranaIdx S k₀)
        · exact (parityOp_props (Classical.arbitrary _)).1.eq
        · ext σ τ
          have hemp : (Finset.univ : Finset (FermPairIdx S k₀)) = ∅ :=
            Finset.eq_empty_of_forall_notMem fun p _ => hne ⟨(p, 0)⟩
          simp only [parityOp, Matrix.conjTranspose_apply, hemp, Finset.prod_empty]
          by_cases h : σ = τ
          · subst h; simp
          · simp [h, Ne.symm h]
      have h1 : ((majoranaMonomial I)ᴴ * X).trace = -((majoranaMonomial I)ᴴ * X).trace := by
        calc ((majoranaMonomial I)ᴴ * X).trace
            = ((parityOp * parityOp) * ((majoranaMonomial I)ᴴ * X)).trace := by rw [hP2, Matrix.one_mul]
          _ = (parityOp * ((majoranaMonomial I)ᴴ * X) * parityOp).trace := by
              rw [Matrix.mul_assoc parityOp parityOp, Matrix.trace_mul_comm parityOp]
          _ = ((parityOp * majoranaMonomial I * parityOp)ᴴ * (parityOp * X * parityOp)).trace := by
              simp only [Matrix.conjTranspose_mul, hPherm, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc parityOp parityOp, hP2, Matrix.one_mul]
          _ = ((((-1 : ℂ) ^ I.card) • majoranaMonomial I)ᴴ * X).trace := by
              rw [parityOp_conj_monomial, hX, Matrix.mul_assoc, hP2, Matrix.mul_one]
          _ = -((majoranaMonomial I)ᴴ * X).trace := by
              rw [hodd.neg_one_pow, neg_one_smul, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg]
      have h2 : (2 : ℂ) * ((majoranaMonomial I)ᴴ * X).trace = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    simp [htr0]

lemma embedFerm_trace {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) (X : ClOp S k₀) :
    (2 : ℂ) ^ (k₀ * S.card) * (embedFerm hS X).trace = (2 : ℂ) ^ (k₀ * Λ.card) * X.trace := by
  unfold embedFerm
  rw [Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul, Matrix.trace_sum]
  have htr_m : ∀ J : Finset (MajoranaIdx Λ k₀),
      (majoranaMonomial J).trace = if J = ∅ then (2 : ℂ) ^ (k₀ * Λ.card) else 0 := by
    intro J
    have h0 := majoranaMonomial_trace_ortho (∅ : Finset (MajoranaIdx Λ k₀)) J
    have hm0 : majoranaMonomial (∅ : Finset (MajoranaIdx Λ k₀)) = 1 := by
      simp [majoranaMonomial, majoranaOrderedList]
    rw [hm0, Matrix.conjTranspose_one, Matrix.one_mul] at h0
    simpa [eq_comm] using h0
  rw [Finset.sum_eq_single ∅]
  · have hm0 : majoranaMonomial (∅ : Finset (MajoranaIdx S k₀)) = 1 := by
      simp [majoranaMonomial, majoranaOrderedList]
    simp only [Matrix.trace_smul, smul_eq_mul, hm0, Matrix.conjTranspose_one, Matrix.one_mul,
      show liftModes hS ∅ = ∅ by simp [liftModes], htr_m, ↓reduceIte, mul_comm]
  · intro I _ hIne
    have hne : liftModes hS I ≠ ∅ := by
      intro hemp; apply hIne
      exact Finset.eq_empty_of_forall_notMem fun a ha => by
        have : liftMode hS a ∈ liftModes hS I := Finset.mem_image_of_mem _ ha
        rw [hemp] at this; exact Finset.notMem_empty _ this
    simp [Matrix.trace_smul, htr_m, hne]
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset _)) h

private lemma trace_majoranaMonomial_mul_disjoint {Λ : Finset Site} {k₀ : ℕ}
    {I J : Finset (MajoranaIdx Λ k₀)} (hIJ : Disjoint I J) :
    (majoranaMonomial I * majoranaMonomial J).trace =
      if I = ∅ ∧ J = ∅ then (2 : ℂ) ^ (k₀ * Λ.card) else 0 := by
  by_cases h0 : I = ∅ ∧ J = ∅
  · rcases h0 with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    have hm0 : majoranaMonomial (∅ : Finset (MajoranaIdx Λ k₀)) = 1 := by
      simp [majoranaMonomial, majoranaOrderedList]
    have h := majoranaMonomial_trace_ortho (∅ : Finset (MajoranaIdx Λ k₀)) ∅
    simpa [hm0] using h
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]
    have hIneJ : I ≠ J := by
      intro heq; subst heq; have hemp : I = ∅ := disjoint_self.mp hIJ; exact h0 ⟨hemp, hemp⟩
    have hconj : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ (majoranaMonomial I)ᴴ = ε • majoranaMonomial I := by
      have hlist : ∀ (L : List (MajoranaIdx Λ k₀)), L.Nodup →
          ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
            (L.foldr (fun a acc => majorana a * acc) 1)ᴴ =
              ε • L.foldr (fun a acc => majorana a * acc) 1 := by
        intro L
        induction L with
        | nil => intro _; exact ⟨1, Or.inl rfl, by simp⟩
        | cons a t ih =>
          intro hnd
          rcases List.nodup_cons.mp hnd with ⟨hat, hndt⟩
          obtain ⟨ε, hε, heq⟩ := ih hndt
          have hswap : ∀ (M : List (MajoranaIdx Λ k₀)), a ∉ M →
              M.foldr (fun b acc => majorana b * acc) 1 * majorana a =
                ((-1 : ℂ) ^ M.length) • (majorana a * M.foldr (fun b acc => majorana b * acc) 1) := by
            intro M
            induction M with
            | nil => intro _; simp
            | cons b m ihm =>
              intro haM
              have hab : a ≠ b := fun h => haM (h ▸ List.mem_cons_self)
              have ham : a ∉ m := fun h => haM (List.mem_cons_of_mem _ h)
              have hanti : majorana b * majorana a = -(majorana a * majorana b) := by
                have h := majorana_anticomm b a
                rw [ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hab))] at h
                exact eq_neg_of_add_eq_zero_left h
              simp only [List.foldr_cons, List.length_cons, pow_succ']
              calc (majorana b * m.foldr (fun b acc => majorana b * acc) 1) * majorana a
                  = majorana b * (m.foldr (fun b acc => majorana b * acc) 1 * majorana a) := Matrix.mul_assoc ..
                _ = majorana b * (((-1 : ℂ) ^ m.length) • (majorana a * m.foldr (fun b acc => majorana b * acc) 1)) := by
                    rw [ihm ham]
                _ = ((-1 : ℂ) ^ m.length) • ((majorana b * majorana a) * m.foldr (fun b acc => majorana b * acc) 1) := by
                    rw [Matrix.mul_smul, Matrix.mul_assoc]
                _ = ((-1 : ℂ) * (-1 : ℂ) ^ m.length) • (majorana a * (majorana b * m.foldr (fun b acc => majorana b * acc) 1)) := by
                    rw [hanti, Matrix.neg_mul, Matrix.mul_assoc, smul_neg, ← neg_smul, neg_one_mul]
          refine ⟨ε * (-1 : ℂ) ^ t.length, ?_, ?_⟩
          · rcases hε with rfl | rfl <;> rcases neg_one_pow_eq_or ℂ t.length with h | h <;> simp [h]
          · simp only [List.foldr_cons, Matrix.conjTranspose_mul, (majorana_isHermitian a).eq, heq,
              Matrix.smul_mul, hswap t hat, smul_smul]
      exact hlist (majoranaOrderedList I) (mol_nodup I)
    obtain ⟨ε, hε, hI_conj⟩ := hconj
    have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have htr := majoranaMonomial_trace_ortho I J
    rw [ite_eq_right_iff.mpr (fun h => absurd h hIneJ), hI_conj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at htr
    exact (mul_eq_zero.mp htr).resolve_left hε_ne

lemma trace_mul_of_disjoint_supp {Λ A B : Finset Site} {k₀ : ℕ}
    {X Y : ClOp Λ k₀} (hDisj : Disjoint A B)
    (hX : IsFermSupportedOn A X) (hY : IsFermSupportedOn B Y) :
    (2 : ℂ) ^ (k₀ * Λ.card) * (X * Y).trace = X.trace * Y.trace := by
  have htr_zero : ∀ {S : Finset Site} {Z : ClOp Λ k₀}, IsFermSupportedOn S Z →
      ∀ I : Finset (MajoranaIdx Λ k₀), ¬ I ⊆ modesOf Λ k₀ S → ((majoranaMonomial I)ᴴ * Z).trace = 0 := by
    intro S Z hZ I hI
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
    · intro M hM
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hM) with ⟨J, hJ, rfl⟩
      have hne : I ≠ J := fun h => hI (h ▸ Finset.mem_powerset.mp hJ)
      rw [majoranaMonomial_trace_ortho, ite_eq_right_iff.mpr (fun h => absurd h hne)]
    · simp
    · intro u v _ _ hu hv; rw [Matrix.mul_add, Matrix.trace_add, hu, hv, add_zero]
    · intro c u _ hu; rw [Matrix.mul_smul, Matrix.trace_smul, hu, smul_zero]
  conv_lhs =>
    arg 2; arg 1
    rw [clOp_monomial_expansion X, clOp_monomial_expansion Y]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.sum_mul, Matrix.trace_sum]
  have h2ne : (2 : ℂ) ^ (k₀ * Λ.card) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hdouble :
      ∑ I ∈ (Finset.univ : Finset (MajoranaIdx Λ k₀)).powerset,
        (((majoranaMonomial I)ᴴ * X).trace • majoranaMonomial I *
          ∑ J ∈ (Finset.univ : Finset (MajoranaIdx Λ k₀)).powerset,
            ((majoranaMonomial J)ᴴ * Y).trace • majoranaMonomial J).trace =
      X.trace * Y.trace * (2 : ℂ) ^ (k₀ * Λ.card) := by
    rw [Finset.sum_eq_single ∅]
    · rw [Matrix.smul_mul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, Finset.sum_eq_single ∅]
      · have hm0 : majoranaMonomial (∅ : Finset (MajoranaIdx Λ k₀)) = 1 := by
          simp [majoranaMonomial, majoranaOrderedList]
        have htr1 : (1 : ClOp Λ k₀).trace = (2 : ℂ) ^ (k₀ * Λ.card) := by
          have h := majoranaMonomial_trace_ortho (∅ : Finset (MajoranaIdx Λ k₀)) ∅
          simpa [hm0] using h
        simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hm0, Matrix.conjTranspose_one,
          Matrix.one_mul, htr1]
        ring
      · intro J _ hJne
        have hm0 : majoranaMonomial (∅ : Finset (MajoranaIdx Λ k₀)) = 1 := by
          simp [majoranaMonomial, majoranaOrderedList]
        have htr0 := majoranaMonomial_trace_ortho (∅ : Finset (MajoranaIdx Λ k₀)) J
        rw [hm0, Matrix.conjTranspose_one, Matrix.one_mul, ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hJne))] at htr0
        simp [Matrix.trace_smul, hm0, htr0]
      · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset _)) h
    · intro I _ hIne
      rw [Matrix.smul_mul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum]
      by_cases hIsub : I ⊆ modesOf Λ k₀ A
      · have hzero : ∑ J ∈ (Finset.univ : Finset (MajoranaIdx Λ k₀)).powerset,
            (majoranaMonomial I * (((majoranaMonomial J)ᴴ * Y).trace • majoranaMonomial J)).trace = 0 := by
          apply Finset.sum_eq_zero; intro J _
          by_cases hJsub : J ⊆ modesOf Λ k₀ B
          · have hIJ : Disjoint I J := by
              rw [Finset.disjoint_left]; intro a haI haJ
              exact Finset.disjoint_left.mp hDisj (Finset.mem_filter.mp (hIsub haI)).2
                (Finset.mem_filter.mp (hJsub haJ)).2
            rw [Matrix.mul_smul, Matrix.trace_smul, trace_majoranaMonomial_mul_disjoint hIJ,
              ite_eq_right_iff.mpr (fun h => absurd h.1 hIne), smul_zero]
          · rw [htr_zero hY J hJsub, zero_smul, Matrix.mul_zero, Matrix.trace_zero]
        rw [hzero, smul_zero]
      · rw [htr_zero hX I hIsub, zero_smul]
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset _)) h
  rw [hdouble]
  field_simp [h2ne]

/-- Zero-extended single contact block on `MajoranaIdx K k₀` (computable, zero `Classical.choose`). -/
def extendBlock {p k₀ : ℕ} {Ki : Fin p → Finset Site} {K : Finset Site}
    (_hKsub : ∀ i : Fin p, Ki i ⊆ K) (i : Fin p)
    (M : Matrix (MajoranaIdx (Ki i) k₀) (MajoranaIdx (Ki i) k₀) ℂ) :
    Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ :=
  fun u v =>
    if hu : u.1.1.1 ∈ Ki i then
      if hv : v.1.1.1 ∈ Ki i then
        M ((⟨u.1.1.1, hu⟩, u.1.2), u.2) ((⟨v.1.1.1, hv⟩, v.1.2), v.2)
      else 0
    else 0

/-- Block-diagonal matrix `∑ i, extendBlock i (M i)` on `MajoranaIdx K k₀`. -/
def blockDiagContacts {p k₀ : ℕ} {Ki : Fin p → Finset Site} {K : Finset Site}
    (hKsub : ∀ i : Fin p, Ki i ⊆ K)
    (M : (i : Fin p) → Matrix (MajoranaIdx (Ki i) k₀) (MajoranaIdx (Ki i) k₀) ℂ) :
    Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ :=
  ∑ i : Fin p, extendBlock hKsub i (M i)

private lemma extendBlock_mul {p k₀ : ℕ} {Ki : Fin p → Finset Site} {K : Finset Site}
    (hKsub : ∀ i : Fin p, Ki i ⊆ K)
    (hDisj : ∀ i j : Fin p, i ≠ j → Disjoint (Ki i) (Ki j))
    (i j : Fin p)
    (M : Matrix (MajoranaIdx (Ki i) k₀) (MajoranaIdx (Ki i) k₀) ℂ)
    (N : Matrix (MajoranaIdx (Ki j) k₀) (MajoranaIdx (Ki j) k₀) ℂ) :
    extendBlock hKsub i M * extendBlock hKsub j N =
      if h : i = j then extendBlock hKsub i (M * (h ▸ N)) else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceDIte]
    ext u v
    simp only [Matrix.mul_apply, extendBlock]
    by_cases hu : u.1.1.1 ∈ Ki i
    · by_cases hv : v.1.1.1 ∈ Ki i
      · simp only [hu, hv, ↓reduceDIte]
        let emb : MajoranaIdx (Ki i) k₀ ↪ MajoranaIdx K k₀ := ⟨liftMode (hKsub i), liftMode_inj (hKsub i)⟩
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
        · rw [Finset.sum_image (fun _ _ _ _ h => emb.injective h)]
          apply Finset.sum_congr rfl; intro w _
          simp [emb, liftMode, w.1.1.2]
        · intro w _ hw
          have hwnot : w.1.1.1 ∉ Ki i := fun hwi =>
            hw (Finset.mem_image.mpr ⟨((⟨w.1.1.1, hwi⟩, w.1.2), w.2), Finset.mem_univ _, rfl⟩)
          simp [hwnot]
      · simp only [hu, hv, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro w _; simp [hv]
    · simp only [hu, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro w _; simp [hu]
  · rw [dite_eq_right_iff.mpr (fun h => absurd h hij)]
    ext u v
    simp only [Matrix.mul_apply, Matrix.zero_apply, extendBlock]
    apply Finset.sum_eq_zero; intro w _
    by_cases hwi : w.1.1.1 ∈ Ki i
    · have hwj : w.1.1.1 ∉ Ki j := Finset.disjoint_left.mp (hDisj i j hij) hwi
      simp [hwj]
    · simp [hwi]

private lemma blockDiagContacts_apply_same {p k₀ : ℕ} {Ki : Fin p → Finset Site} {K : Finset Site}
    (hKsub : ∀ i : Fin p, Ki i ⊆ K)
    (hDisj : ∀ i j : Fin p, i ≠ j → Disjoint (Ki i) (Ki j))
    (M : (i : Fin p) → Matrix (MajoranaIdx (Ki i) k₀) (MajoranaIdx (Ki i) k₀) ℂ)
    (i : Fin p) (u v : MajoranaIdx (Ki i) k₀) :
    blockDiagContacts hKsub M (liftMode (hKsub i) u) (liftMode (hKsub i) v) = M i u v := by
  unfold blockDiagContacts
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · simp [extendBlock, liftMode, u.1.1.2, v.1.1.2]
  · intro j _ hji
    have hnot : u.1.1.1 ∉ Ki j := Finset.disjoint_left.mp (hDisj i j (Ne.symm hji)) u.1.1.2
    simp [extendBlock, liftMode, hnot]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma blockDiagContacts_apply_diff {p k₀ : ℕ} {Ki : Fin p → Finset Site} {K : Finset Site}
    (hKsub : ∀ i : Fin p, Ki i ⊆ K)
    (hDisj : ∀ i j : Fin p, i ≠ j → Disjoint (Ki i) (Ki j))
    (M : (i : Fin p) → Matrix (MajoranaIdx (Ki i) k₀) (MajoranaIdx (Ki i) k₀) ℂ)
    (i j : Fin p) (hij : i ≠ j) (u : MajoranaIdx (Ki i) k₀) (v : MajoranaIdx (Ki j) k₀) :
    blockDiagContacts hKsub M (liftMode (hKsub i) u) (liftMode (hKsub j) v) = 0 := by
  unfold blockDiagContacts
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero; intro l _
  by_cases hli : l = i
  · subst hli
    have hvnot : v.1.1.1 ∉ Ki l := Finset.disjoint_left.mp (hDisj j l (Ne.symm hij)) v.1.1.2
    simp [extendBlock, liftMode, hvnot]
  · have hunot : u.1.1.1 ∉ Ki l := Finset.disjoint_left.mp (hDisj i l (Ne.symm hli)) u.1.1.2
    simp [extendBlock, liftMode, hunot]

private lemma blockDiagContacts_pow {p k₀ : ℕ} {Ki : Fin p → Finset Site}
    (hDisj : ∀ i j : Fin p, i ≠ j → Disjoint (Ki i) (Ki j))
    (M : (i : Fin p) → Matrix (MajoranaIdx (Ki i) k₀) (MajoranaIdx (Ki i) k₀) ℂ) :
    let K : Finset Site := Finset.univ.biUnion Ki
    have hKsub : ∀ i : Fin p, Ki i ⊆ K := fun i _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
    ∀ n : ℕ, (blockDiagContacts hKsub M) ^ n = blockDiagContacts hKsub (fun i => (M i) ^ n) := by
  intro K hKsub n
  induction n with
  | zero =>
    ext u v
    rcases Finset.mem_biUnion.mp u.1.1.2 with ⟨i, _, hui⟩
    rcases Finset.mem_biUnion.mp v.1.1.2 with ⟨j, _, hvj⟩
    let u' : MajoranaIdx (Ki i) k₀ := ((⟨u.1.1.1, hui⟩, u.1.2), u.2)
    let v' : MajoranaIdx (Ki j) k₀ := ((⟨v.1.1.1, hvj⟩, v.1.2), v.2)
    change (1 : Matrix (MajoranaIdx K k₀) _ ℂ) (liftMode (hKsub i) u') (liftMode (hKsub j) v') =
      blockDiagContacts hKsub (fun l => 1) (liftMode (hKsub i) u') (liftMode (hKsub j) v')
    by_cases hij : i = j
    · subst hij
      rw [blockDiagContacts_apply_same hKsub hDisj]
      simp only [Matrix.one_apply, (liftMode_inj (hKsub i)).eq_iff]
    · rw [blockDiagContacts_apply_diff hKsub hDisj _ i j hij]
      have hne : liftMode (hKsub i) u' ≠ liftMode (hKsub j) v' := fun h => by
        have hsite : u'.1.1.1 = v'.1.1.1 := congrArg (fun x : MajoranaIdx K k₀ => x.1.1.1) h
        exact Finset.disjoint_left.mp (hDisj i j hij) u'.1.1.2 (hsite ▸ v'.1.1.2)
      simp [hne]
  | succ n ih =>
    rw [pow_succ, ih]
    unfold blockDiagContacts
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [extendBlock_mul hKsub hDisj i i]; simp only [↓reduceDIte, pow_succ]
    · intro j _ hji
      rw [extendBlock_mul hKsub hDisj i j, dite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hji))]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- `prodFermContacts` of single-contact Gaussian Gibbs states equals the block-diagonal Gibbs state. -/
private lemma prodFermContacts_gibbsState_eq_block
    {p k₀ : ℕ} {Ki : Fin p → Finset Site}
    (hDisj : ∀ i j : Fin p, i ≠ j → Disjoint (Ki i) (Ki j))
    (Xi : (i : Fin p) → Matrix (MajoranaIdx (Ki i) k₀) (MajoranaIdx (Ki i) k₀) ℂ)
    (hXi_herm : ∀ i, (Xi i).IsHermitian) (hXi_skew : ∀ i, (Xi i)ᵀ = -Xi i) :
    let K : Finset Site := Finset.univ.biUnion Ki
    have hKsub : ∀ i : Fin p, Ki i ⊆ K := fun i _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
    let X₀ := blockDiagContacts hKsub Xi
    X₀.IsHermitian ∧ X₀ᵀ = -X₀ ∧
    prodFermContacts hKsub (fun i => gibbsState 1 (quadOp (Xi i))) = gibbsState 1 (quadOp X₀) := by
  intro K hKsub X₀
  have hX₀_herm : X₀.IsHermitian := by
    change (∑ i : Fin p, extendBlock hKsub i (Xi i))ᴴ = ∑ i : Fin p, extendBlock hKsub i (Xi i)
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl; intro i _
    ext u v
    simp only [Matrix.conjTranspose_apply, extendBlock]
    by_cases hu : u.1.1.1 ∈ Ki i <;> by_cases hv : v.1.1.1 ∈ Ki i <;> simp only [hu, hv, ↓reduceDIte, star_zero]
    exact congrFun (congrFun (hXi_herm i).eq _) _
  have hX₀_skew : X₀ᵀ = -X₀ := by
    change (∑ i : Fin p, extendBlock hKsub i (Xi i))ᵀ = -(∑ i : Fin p, extendBlock hKsub i (Xi i))
    rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    ext u v
    simp only [Matrix.transpose_apply, Matrix.neg_apply, extendBlock]
    by_cases hu : u.1.1.1 ∈ Ki i <;> by_cases hv : v.1.1.1 ∈ Ki i <;> simp only [hu, hv, ↓reduceDIte, neg_zero]
    exact congrFun (congrFun (hXi_skew i) _) _
  refine ⟨hX₀_herm, hX₀_skew, ?_⟩
  have hquad_ext : ∀ i : Fin p,
      embedFerm (hKsub i) (quadOp (Xi i)) = quadOp (extendBlock hKsub i (Xi i)) := by
    intro i
    unfold quadOp
    rw [embedFerm_smul, embedFerm_sum]
    congr 1
    let emb : MajoranaIdx (Ki i) k₀ ↪ MajoranaIdx K k₀ := ⟨liftMode (hKsub i), liftMode_inj (hKsub i)⟩
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image (fun _ _ _ _ h => emb.injective h)]
      apply Finset.sum_congr rfl; intro u _
      rw [embedFerm_sum, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
      · rw [Finset.sum_image (fun _ _ _ _ h => emb.injective h)]
        apply Finset.sum_congr rfl; intro v _
        rw [embedFerm_smul, embedFerm_mul, embedFerm_majorana, embedFerm_majorana]
        simp [emb, extendBlock, liftMode, u.1.1.2, v.1.1.2]
      · intro v _ hv
        have hvnot : v.1.1.1 ∉ Ki i := fun hvi =>
          hv (Finset.mem_image.mpr ⟨((⟨v.1.1.1, hvi⟩, v.1.2), v.2), Finset.mem_univ _, rfl⟩)
        simp [extendBlock, hvnot]
    · intro u _ hu
      have hunot : u.1.1.1 ∉ Ki i := fun hui =>
        hu (Finset.mem_image.mpr ⟨((⟨u.1.1.1, hui⟩, u.1.2), u.2), Finset.mem_univ _, rfl⟩)
      apply Finset.sum_eq_zero; intro v _; simp [extendBlock, hunot]
  have hquad_sum : quadOp X₀ = ∑ i : Fin p, embedFerm (hKsub i) (quadOp (Xi i)) := by
    simp_rw [hquad_ext]
    unfold quadOp X₀ blockDiagContacts
    rw [← Finset.smul_sum]; congr 1
    simp only [Matrix.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
  have hquad_even : ∀ i : Fin p, IsParityEven (quadOp (Xi i)) := fun i => by
    unfold IsParityEven quadOp
    rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _; congr 1
    rw [← Matrix.mul_assoc, (parityOp_props a).2.2, Matrix.neg_mul, Matrix.mul_assoc,
      (parityOp_props b).2.2, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have hcomm_H : ∀ i j : Fin p,
      Commute (-(embedFerm (hKsub i) (quadOp (Xi i)))) (-(embedFerm (hKsub j) (quadOp (Xi j)))) := by
    intro i j
    by_cases hij : i = j
    · subst hij; exact Commute.refl _
    · have hc : Commute (embedFerm (hKsub i) (quadOp (Xi i))) (embedFerm (hKsub j) (quadOp (Xi j))) :=
        lemma_C_2_part1_disjoint_even_comm (Ki i) (Ki j) _ _ (hDisj i j hij)
          (embedFerm_isFermSupportedOn _ _) (embedFerm_isParityEven _ (hquad_even i))
          (embedFerm_isFermSupportedOn _ _) (embedFerm_isParityEven _ (hquad_even j))
      exact hc.neg_left.neg_right
  have hprod_exp : ∀ (l : List (Fin p)),
      l.foldr (fun i acc => embedFerm (hKsub i) (gibbsUnnorm 1 (quadOp (Xi i))) * acc) 1 =
      matExp (-(l.foldr (fun i acc => embedFerm (hKsub i) (quadOp (Xi i)) + acc) 0)) := by
    intro l
    induction l with
    | nil => simp [matExp, NormedSpace.exp_zero]
    | cons i t ih =>
      simp only [List.foldr_cons]
      rw [ih]
      have hgU : gibbsUnnorm 1 (quadOp (Xi i)) = matExp (-quadOp (Xi i)) := by unfold gibbsUnnorm; simp
      rw [hgU, embedFerm_matExp, show embedFerm (hKsub i) (-quadOp (Xi i)) = -embedFerm (hKsub i) (quadOp (Xi i)) by
        simpa using embedFerm_smul (hKsub i) (-1 : ℂ) (quadOp (Xi i))]
      have hcomm : Commute (-embedFerm (hKsub i) (quadOp (Xi i)))
          (-(t.foldr (fun j acc => embedFerm (hKsub j) (quadOp (Xi j)) + acc) 0)) := by
        clear ih
        induction t with
        | nil => simp [Commute, SemiconjBy]
        | cons j t' iht =>
          simp only [List.foldr_cons, neg_add]
          exact (hcomm_H i j).add_right iht
      unfold matExp; rw [← Matrix.exp_add_of_commute _ _ hcomm]; congr 1; abel
  have hfold_sum : (List.finRange p).foldr (fun i acc => embedFerm (hKsub i) (quadOp (Xi i)) + acc) 0 =
      ∑ i : Fin p, embedFerm (hKsub i) (quadOp (Xi i)) := by
    have h1 : ∀ (l : List (Fin p)),
        l.foldr (fun i acc => embedFerm (hKsub i) (quadOp (Xi i)) + acc) 0 =
        (l.map fun i => embedFerm (hKsub i) (quadOp (Xi i))).sum := fun l => by
      induction l with | nil => rfl | cons a t ih => simp [ih]
    rw [h1]
    have hnodup_sum : ∀ (l : List (Fin p)), l.Nodup →
        (l.map fun i => embedFerm (hKsub i) (quadOp (Xi i))).sum =
        ∑ i ∈ l.toFinset, embedFerm (hKsub i) (quadOp (Xi i)) := fun l => by
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hnd
        rcases List.nodup_cons.mp hnd with ⟨hat, hndt⟩
        simp only [List.map_cons, List.sum_cons, List.toFinset_cons, ih hndt,
          Finset.sum_insert (show a ∉ t.toFinset from fun h => hat (List.mem_toFinset.mp h))]
    rw [hnodup_sum _ (List.nodup_finRange p)]
    congr 1; ext i; simp [List.mem_finRange]
  let Zprod : ℂ := ((List.finRange p).map fun i => ((gibbsUnnorm 1 (quadOp (Xi i))).trace)⁻¹).prod
  have hprod_eq : prodFermContacts hKsub (fun i => gibbsState 1 (quadOp (Xi i))) =
      Zprod • gibbsUnnorm 1 (quadOp X₀) := by
    have hpull : ∀ (l : List (Fin p)),
        l.foldr (fun i acc => embedFerm (hKsub i) (gibbsState 1 (quadOp (Xi i))) * acc) 1 =
        ((l.map fun i => ((gibbsUnnorm 1 (quadOp (Xi i))).trace)⁻¹).prod) •
          l.foldr (fun i acc => embedFerm (hKsub i) (gibbsUnnorm 1 (quadOp (Xi i))) * acc) 1 := by
      intro l
      induction l with
      | nil => simp
      | cons i t ih =>
        simp only [List.foldr_cons, List.map_cons, List.prod_cons]
        rw [ih, gibbsState, embedFerm_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    unfold prodFermContacts
    rw [hpull, hprod_exp, hfold_sum, ← hquad_sum]
    conv_rhs => unfold gibbsUnnorm; simp
  have htr_prod : (prodFermContacts hKsub (fun i => gibbsState 1 (quadOp (Xi i)))).trace = 1 := by
    have hsupp_fold : ∀ (t : List (Fin p)),
        IsFermSupportedOn (t.toFinset.biUnion Ki)
          (t.foldr (fun j acc => embedFerm (hKsub j) (gibbsState 1 (quadOp (Xi j))) * acc) 1) := by
      intro t
      induction t with
      | nil =>
        simp only [List.foldr_nil]
        have hm0 : majoranaMonomial (∅ : Finset (MajoranaIdx K k₀)) = 1 := by
          simp [majoranaMonomial, majoranaOrderedList]
        rw [← hm0]
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr (Finset.empty_subset _))))
      | cons j t' iht =>
        simp only [List.foldr_cons, List.toFinset_cons, Finset.biUnion_insert]
        exact isFermSupportedOn_mul
          (isFermSupportedOn_mono Finset.subset_union_left (embedFerm_isFermSupportedOn _ _))
          (isFermSupportedOn_mono Finset.subset_union_right iht)
    have hgen : ∀ (l : List (Fin p)), l.Nodup →
        (2 : ℂ) ^ (k₀ * (l.toFinset.biUnion Ki).card) *
          (l.foldr (fun i acc => embedFerm (hKsub i) (gibbsState 1 (quadOp (Xi i))) * acc) 1).trace =
        (2 : ℂ) ^ (k₀ * K.card) := by
      intro l
      induction l with
      | nil =>
        intro _
        simp only [List.toFinset_nil, Finset.biUnion_empty, Finset.card_empty, mul_zero, pow_zero,
          one_mul, List.foldr_nil]
        have hm0 : majoranaMonomial (∅ : Finset (MajoranaIdx K k₀)) = 1 := by
          simp [majoranaMonomial, majoranaOrderedList]
        have h := majoranaMonomial_trace_ortho (∅ : Finset (MajoranaIdx K k₀)) ∅
        simpa [hm0] using h
      | cons i t ih =>
        intro hnd
        rcases List.nodup_cons.mp hnd with ⟨hit, hndt⟩
        simp only [List.foldr_cons]
        have hdisj_it : Disjoint (Ki i) (t.toFinset.biUnion Ki) := by
          rw [Finset.disjoint_biUnion_right]
          intro j hj; exact hDisj i j (fun heq => hit (heq ▸ List.mem_toFinset.mp hj))
        have htr_i : (gibbsState 1 (quadOp (Xi i))).trace = 1 :=
          (gaussian_wick_theorem (hXi_herm i) (hXi_skew i)).2.1.2
        have htr_em := embedFerm_trace (hKsub i) (gibbsState 1 (quadOp (Xi i)))
        rw [htr_i, mul_one] at htr_em
        have hmul_tr := trace_mul_of_disjoint_supp hdisj_it
          (embedFerm_isFermSupportedOn (hKsub i) (gibbsState 1 (quadOp (Xi i)))) (hsupp_fold t)
        have hcard_u : ((i :: t).toFinset.biUnion Ki).card = (Ki i).card + (t.toFinset.biUnion Ki).card := by
          rw [List.toFinset_cons, Finset.biUnion_insert, Finset.card_union_of_disjoint hdisj_it]
        have h2ne : (2 : ℂ) ^ (k₀ * K.card) ≠ 0 := pow_ne_zero _ (by norm_num)
        have hstep : (2 : ℂ) ^ (k₀ * K.card) *
            ((2 : ℂ) ^ (k₀ * ((i :: t).toFinset.biUnion Ki).card) *
              (embedFerm (hKsub i) (gibbsState 1 (quadOp (Xi i))) *
                t.foldr (fun j acc => embedFerm (hKsub j) (gibbsState 1 (quadOp (Xi j))) * acc) 1).trace) =
            (2 : ℂ) ^ (k₀ * K.card) * (2 : ℂ) ^ (k₀ * K.card) := by
          calc (2 : ℂ) ^ (k₀ * K.card) *
                ((2 : ℂ) ^ (k₀ * ((i :: t).toFinset.biUnion Ki).card) *
                  (embedFerm (hKsub i) (gibbsState 1 (quadOp (Xi i))) *
                    t.foldr (fun j acc => embedFerm (hKsub j) (gibbsState 1 (quadOp (Xi j))) * acc) 1).trace)
              = (2 : ℂ) ^ (k₀ * ((i :: t).toFinset.biUnion Ki).card) *
                  ((2 : ℂ) ^ (k₀ * K.card) *
                    (embedFerm (hKsub i) (gibbsState 1 (quadOp (Xi i))) *
                      t.foldr (fun j acc => embedFerm (hKsub j) (gibbsState 1 (quadOp (Xi j))) * acc) 1).trace) := by ring
            _ = (2 : ℂ) ^ (k₀ * ((Ki i).card + (t.toFinset.biUnion Ki).card)) *
                  ((embedFerm (hKsub i) (gibbsState 1 (quadOp (Xi i)))).trace *
                    (t.foldr (fun j acc => embedFerm (hKsub j) (gibbsState 1 (quadOp (Xi j))) * acc) 1).trace) := by
                  rw [hcard_u, hmul_tr]
            _ = ((2 : ℂ) ^ (k₀ * (Ki i).card) * (embedFerm (hKsub i) (gibbsState 1 (quadOp (Xi i)))).trace) *
                  ((2 : ℂ) ^ (k₀ * (t.toFinset.biUnion Ki).card) *
                    (t.foldr (fun j acc => embedFerm (hKsub j) (gibbsState 1 (quadOp (Xi j))) * acc) 1).trace) := by
                  rw [mul_add, pow_add]; ring
            _ = (2 : ℂ) ^ (k₀ * K.card) * (2 : ℂ) ^ (k₀ * K.card) := by rw [htr_em, ih hndt]
        exact mul_left_cancel₀ h2ne hstep
    have hfin := hgen (List.finRange p) (List.nodup_finRange p)
    have huniv : (List.finRange p).toFinset = Finset.univ := by ext i; simp
    rw [huniv] at hfin
    have h2ne : (2 : ℂ) ^ (k₀ * K.card) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_left_cancel₀ h2ne (by simpa [K, prodFermContacts] using hfin)
  have htr_gU := htr_prod
  rw [hprod_eq, Matrix.trace_smul, smul_eq_mul] at htr_gU
  rw [hprod_eq, eq_inv_of_mul_eq_one_left htr_gU]; rfl

/-! ### 2. `det (matExp A) = exp (trace A)`, `Cl(Λ)` center, and Spin-lift identity -/

/-- For any finite complex matrix `A`, `det (matExp A) = Complex.exp A.trace`. -/
theorem det_matExp_eq_exp_trace {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℂ) :
    (matExp A).det = Complex.exp A.trace := by
  let g : ℝ → ℂ := fun t => (matExp ((t : ℂ) • A)).det
  have hExp_deriv0 : HasDerivAt (fun t : ℝ => matExp ((t : ℂ) • A)) A 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have h0 : matExp ((0 : ℂ) • A) = 1 := by simp [matExp, NormedSpace.exp_zero]
    have hrem_tend : Filter.Tendsto (fun t : ℝ => t⁻¹ • (matExp ((t : ℂ) • A) - 1 - (t : ℂ) • A))
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hupper : Filter.Tendsto (fun t : ℝ => |t| * (‖A‖ ^ 2 * Real.exp ‖A‖))
          (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have hcont : ContinuousAt (fun t : ℝ => |t| * (‖A‖ ^ 2 * Real.exp ‖A‖)) 0 :=
          continuous_abs.continuousAt.mul continuousAt_const
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hupper
      have hev : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, |t| ≤ 1 := by
        have hcont : ContinuousAt (fun t : ℝ => |t|) 0 := continuous_abs.continuousAt
        have h01 : |(0 : ℝ)| < 1 := by simp
        exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iic_mem_nhds h01)
      filter_upwards [hev, self_mem_nhdsWithin] with t ht hne
      have ht_ne : |t| ≠ 0 := abs_ne_zero.mpr hne
      have hbd : ‖matExp ((t : ℂ) • A) - 1 - (t : ℂ) • A‖ ≤ |t| ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖) := by
        have hsum : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • ((t : ℂ) • A) ^ k) := by
          simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) ((t : ℂ) • A)
        have hs1 := hsum.tsum_eq_zero_add
        have hsum1 : Summable (fun k : ℕ => (((k + 1).factorial : ℂ)⁻¹) • ((t : ℂ) • A) ^ (k + 1)) :=
          (summable_nat_add_iff 1).mpr hsum
        have hs2 := hsum1.tsum_eq_zero_add
        have hsum2 : Summable (fun k : ℕ => (((k + 2).factorial : ℂ)⁻¹) • ((t : ℂ) • A) ^ (k + 2)) :=
          (summable_nat_add_iff 2).mpr hsum
        have hrem_eq : matExp ((t : ℂ) • A) - 1 - (t : ℂ) • A =
            ∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹) • ((t : ℂ) • A) ^ (k + 2) := by
          unfold matExp; rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
          change (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • ((t : ℂ) • A) ^ k) - 1 - (t : ℂ) • A = _
          rw [hs1, hs2]
          simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, zero_add,
            Nat.factorial_one, pow_one]; abel
        have hdom : Summable (fun k : ℕ => |t| ^ 2 * ‖A‖ ^ 2 * (((k.factorial : ℝ)⁻¹) * ‖A‖ ^ k)) :=
          ((Real.summable_pow_div_factorial ‖A‖).congr fun k => by rw [div_eq_inv_mul]).mul_left _
        have hterm : ∀ k : ℕ, ‖(((k + 2).factorial : ℂ)⁻¹) • ((t : ℂ) • A) ^ (k + 2)‖ ≤
            |t| ^ 2 * ‖A‖ ^ 2 * (((k.factorial : ℝ)⁻¹) * ‖A‖ ^ k) := by
          intro k
          rw [norm_smul, norm_inv, Complex.norm_natCast]
          have hpow : ‖((t : ℂ) • A) ^ (k + 2)‖ ≤ |t| ^ 2 * ‖A‖ ^ 2 * ‖A‖ ^ k := by
            have h1 : ‖(t : ℂ) • A‖ = |t| * ‖A‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            calc ‖((t : ℂ) • A) ^ (k + 2)‖ ≤ ‖(t : ℂ) • A‖ ^ (k + 2) := opNorm_pow_le_d _ _
              _ = (|t| * ‖A‖) ^ (k + 2) := by rw [h1]
              _ = |t| ^ 2 * ‖A‖ ^ 2 * (|t| ^ k * ‖A‖ ^ k) := by rw [mul_pow, pow_add, pow_add]; ring
              _ ≤ |t| ^ 2 * ‖A‖ ^ 2 * (1 * ‖A‖ ^ k) := by
                  gcongr; exact pow_le_one₀ (abs_nonneg t) ht
              _ = |t| ^ 2 * ‖A‖ ^ 2 * ‖A‖ ^ k := by ring
          have hfac : ((k + 2).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (by omega))
          calc (((k + 2).factorial : ℝ))⁻¹ * ‖((t : ℂ) • A) ^ (k + 2)‖
              ≤ (k.factorial : ℝ)⁻¹ * (|t| ^ 2 * ‖A‖ ^ 2 * ‖A‖ ^ k) :=
                mul_le_mul hfac hpow (norm_nonneg _) (by positivity)
            _ = |t| ^ 2 * ‖A‖ ^ 2 * (((k.factorial : ℝ)⁻¹) * ‖A‖ ^ k) := by ring
        rw [hrem_eq]
        calc ‖∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹) • ((t : ℂ) • A) ^ (k + 2)‖
            ≤ ∑' k : ℕ, ‖(((k + 2).factorial : ℂ)⁻¹) • ((t : ℂ) • A) ^ (k + 2)‖ := norm_tsum_le_tsum_norm hsum2.norm
          _ ≤ ∑' k : ℕ, |t| ^ 2 * ‖A‖ ^ 2 * (((k.factorial : ℝ)⁻¹) * ‖A‖ ^ k) :=
              Summable.tsum_le_tsum hterm hsum2.norm hdom
          _ = |t| ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖) := by
              rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
              simp only [smul_eq_mul]; ring
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
      calc |t|⁻¹ * ‖matExp ((t : ℂ) • A) - 1 - (t : ℂ) • A‖
          ≤ |t|⁻¹ * (|t| ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖)) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = |t| * (‖A‖ ^ 2 * Real.exp ‖A‖) := by field_simp [ht_ne]
    have hfinal := hrem_tend.add_const A
    rw [zero_add] at hfinal
    refine hfinal.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t hne
    have hinv_cancel : (t : ℝ)⁻¹ • ((t : ℂ) • A) = A := by
      ext i j
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one, one_mul]
    rw [slope_def_module, sub_zero, show matExp (((0 : ℝ) : ℂ) • A) = 1 from by simp [matExp, NormedSpace.exp_zero],
      smul_sub, hinv_cancel, sub_add_cancel]
  have hEntry_deriv : ∀ i j : κ, HasDerivAt (fun t : ℝ => matExp ((t : ℂ) • A) i j) (A i j) 0 := by
    intro i j
    let ev : Matrix κ κ ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun r M => by simp [Complex.real_smul] }
    exact ev.hasFDerivAt.comp_hasDerivAt 0 hExp_deriv0
  have hg_deriv0 : HasDerivAt g A.trace 0 := by
    have hdet_eq : g = fun t : ℝ => ∑ σ : Equiv.Perm κ, ((σ.sign : ℤ) : ℂ) *
        ∏ i : κ, matExp ((t : ℂ) • A) (σ i) i := by
      ext t; simp [g, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hdet_eq]
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Equiv.Perm κ)))
      (fun σ _ => (hasDerivAt_finset_prod_c Finset.univ (fun i t => matExp ((t : ℂ) • A) (σ i) i)
        (fun i => A (σ i) i) 0 (fun i _ => hEntry_deriv (σ i) i)).const_mul ((σ.sign : ℤ) : ℂ))
    simp only [Complex.ofReal_zero] at hsum
    have hval : (∑ σ : Equiv.Perm κ, ((σ.sign : ℤ) : ℂ) *
        ∑ i : κ, (∏ j ∈ Finset.univ.erase i, matExp ((0 : ℂ) • A) (σ j) j) * A (σ i) i) =
        A.trace := by
      rw [Finset.sum_eq_single (1 : Equiv.Perm κ)]
      · simp [matExp, NormedSpace.exp_zero, Matrix.trace, Matrix.diag_apply]
      · intro σ _ hσne
        have hzero : ∑ i : κ, (∏ j ∈ Finset.univ.erase i, matExp ((0 : ℂ) • A) (σ j) j) * A (σ i) i = 0 := by
          apply Finset.sum_eq_zero; intro i _
          have hex : ∃ j ∈ Finset.univ.erase i, σ j ≠ j := by
            by_contra hall; push Not at hall; apply hσne; ext k
            by_cases hki : k = i
            · rw [hki]; by_contra hne
              exact hne (σ.injective (hall (σ i) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)))
            · exact hall k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩)
          rcases hex with ⟨j, hj, hσj⟩
          have hprod0 : ∏ k ∈ Finset.univ.erase i, matExp ((0 : ℂ) • A) (σ k) k = 0 :=
            Finset.prod_eq_zero hj (by simp [matExp, NormedSpace.exp_zero, Matrix.one_apply_ne hσj])
          rw [hprod0, zero_mul]
        rw [hzero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval] at hsum
    convert hsum using 1; ext t; simp [Finset.sum_apply]
  have hg_add : ∀ t h : ℝ, g (t + h) = g t * g h := by
    intro t h
    simp only [g, Complex.ofReal_add, add_smul]
    have hc : Commute ((t : ℂ) • A) ((h : ℂ) • A) := ((Commute.refl A).smul_left _).smul_right _
    unfold matExp; rw [Matrix.exp_add_of_commute _ _ hc, Matrix.det_mul]
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g t * A.trace) t := by
    intro t
    have hshift : HasDerivAt (fun h : ℝ => g t * g h) (g t * A.trace) ((fun s : ℝ => s - t) t) := by
      change HasDerivAt (fun h : ℝ => g t * g h) (g t * A.trace) (t - t)
      rw [sub_self]; exact hg_deriv0.const_mul (g t)
    have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have hcomp := HasDerivAt.scomp (h := fun s : ℝ => s - t) t hshift hsub
    simp only [one_smul] at hcomp
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    change g s = g t * g (s - t)
    have : s = t + (s - t) := by ring
    conv_lhs => rw [this, hg_add t (s - t)]
  let φ : ℝ → ℂ := fun t => Complex.exp (-(t : ℂ) * A.trace) * g t
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ 0 t := by
    intro t
    have he1 : HasDerivAt (fun s : ℝ => -(s : ℂ) * A.trace) (-A.trace) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.neg.mul_const A.trace)
    have hprod := he1.cexp.mul (hg_deriv t)
    have hzero : Complex.exp (-(t : ℂ) * A.trace) * -A.trace * g t +
        Complex.exp (-(t : ℂ) * A.trace) * (g t * A.trace) = 0 := by ring
    rwa [hzero] at hprod
  have hconst : φ 1 = φ 0 :=
    is_const_of_deriv_eq_zero (fun t => (hφ_deriv t).differentiableAt) (fun t => (hφ_deriv t).deriv) 1 0
  have hφ0 : φ 0 = 1 := by
    simp only [φ, g, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul, zero_smul]
    rw [show matExp (0 : Matrix κ κ ℂ) = 1 from NormedSpace.exp_zero, Matrix.det_one]
  have hφ1 : Complex.exp (-A.trace) * (matExp A).det = 1 := by
    rw [hφ0] at hconst; simpa [φ, g] using hconst
  calc (matExp A).det = Complex.exp A.trace * (Complex.exp (-A.trace) * (matExp A).det) := by
        rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp A.trace := by rw [hφ1, mul_one]

/-- Every `quadOp A` with skew-symmetric `A` (`Aᵀ = -A`) is traceless. -/
lemma quadOp_trace_zero {Λ : Finset Site} {k₀ : ℕ}
    {A : Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℂ} (hSkew : Aᵀ = -A) :
    (quadOp A).trace = 0 := by
  unfold quadOp
  rw [Matrix.trace_smul, Matrix.trace_sum]
  have hzero : ∑ a : MajoranaIdx Λ k₀, (∑ b : MajoranaIdx Λ k₀, A a b • (majorana a * majorana b)).trace = 0 := by
    apply Finset.sum_eq_zero; intro a _
    rw [Matrix.trace_sum]
    apply Finset.sum_eq_zero; intro b _
    rw [Matrix.trace_smul, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      have hdiag : A a a = 0 := by
        have h := congrFun (congrFun hSkew a) a
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        have h2 : (2 : ℂ) * A a a = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hdiag, zero_mul]
    · have htr0 : (majorana a * majorana b).trace = 0 := by
        have hanti := majorana_anticomm a b
        rw [ite_eq_right_iff.mpr (fun h => absurd h hab)] at hanti
        have h1 : (majorana a * majorana b).trace + (majorana b * majorana a).trace = 0 := by
          rw [← Matrix.trace_add, hanti, Matrix.trace_zero]
        rw [Matrix.trace_mul_comm (majorana b) (majorana a)] at h1
        have h2 : (2 : ℂ) * (majorana a * majorana b).trace = 0 := by linear_combination h1
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [htr0, mul_zero]
  rw [hzero, smul_zero]

/-- Any operator in `Cl(Λ)` commuting with every Majorana generator `majorana a` is a scalar multiple of `1`. -/
lemma clOp_center_eq_smul_one {Λ : Finset Site} {k₀ : ℕ} {U : ClOp Λ k₀}
    (hComm : ∀ a : MajoranaIdx Λ k₀, U * majorana a = majorana a * U) :
    U = (((2 : ℂ) ^ (k₀ * Λ.card))⁻¹ * U.trace) • (1 : ClOp Λ k₀) := by
  conv_lhs => rw [clOp_monomial_expansion U]
  have htr0 : ∀ I : Finset (MajoranaIdx Λ k₀), I ≠ ∅ → ((majoranaMonomial I)ᴴ * U).trace = 0 := by
    intro I hIne
    have hconj_neg : ∃ a : MajoranaIdx Λ k₀,
        majorana a * majoranaMonomial I * majorana a = -majoranaMonomial I := by
      by_cases hEven : Even I.card
      · obtain ⟨a, haI⟩ := Finset.ne_empty_iff_nonempty.mp hIne
        refine ⟨a, ?_⟩
        have hcomm_mem : ∀ (L : List (MajoranaIdx Λ k₀)), L.Nodup → a ∈ L →
            majorana a * L.foldr (fun b acc => majorana b * acc) 1 * majorana a =
              ((-1 : ℂ) ^ (L.length - 1)) • L.foldr (fun b acc => majorana b * acc) 1 := by
          intro L
          induction L with
          | nil => intro _ h; simp at h
          | cons b t ih =>
            intro hnd hm
            rcases List.nodup_cons.mp hnd with ⟨hbt, hndt⟩
            rcases List.mem_cons.mp hm with rfl | hat
            · have hnot : ∀ (M : List (MajoranaIdx Λ k₀)), a ∉ M →
                  M.foldr (fun c acc => majorana c * acc) 1 * majorana a =
                    ((-1 : ℂ) ^ M.length) • (majorana a * M.foldr (fun c acc => majorana c * acc) 1) := by
                intro M
                induction M with
                | nil => intro _; simp
                | cons c m ihm =>
                  intro haM
                  have hac : a ≠ c := fun h => haM (h ▸ List.mem_cons_self)
                  have ham : a ∉ m := fun h => haM (List.mem_cons_of_mem _ h)
                  have hanti : majorana c * majorana a = -(majorana a * majorana c) := by
                    have h := majorana_anticomm c a
                    rw [ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hac))] at h
                    exact eq_neg_of_add_eq_zero_left h
                  simp only [List.foldr_cons, List.length_cons, pow_succ']
                  calc (majorana c * m.foldr (fun c acc => majorana c * acc) 1) * majorana a
                      = majorana c * (m.foldr (fun c acc => majorana c * acc) 1 * majorana a) := Matrix.mul_assoc ..
                    _ = majorana c * (((-1 : ℂ) ^ m.length) • (majorana a * m.foldr (fun c acc => majorana c * acc) 1)) := by rw [ihm ham]
                    _ = ((-1 : ℂ) * (-1 : ℂ) ^ m.length) • (majorana a * (majorana c * m.foldr (fun c acc => majorana c * acc) 1)) := by
                        rw [Matrix.mul_smul, ← Matrix.mul_assoc, hanti, Matrix.neg_mul, Matrix.mul_assoc, smul_neg, ← neg_smul, neg_one_mul]
              simp only [List.foldr_cons, List.length_cons, Nat.add_sub_cancel]
              rw [← Matrix.mul_assoc (majorana a) (majorana a), majorana_sq, Matrix.one_mul, hnot t hbt]
            · have hab : a ≠ b := fun h => hbt (h ▸ hat)
              have hanti : majorana a * majorana b = -(majorana b * majorana a) := by
                have h := majorana_anticomm a b
                rw [ite_eq_right_iff.mpr (fun h => absurd h hab)] at h; exact eq_neg_of_add_eq_zero_left h
              have ht1 : 1 ≤ t.length := List.length_pos_of_mem hat
              simp only [List.foldr_cons, List.length_cons, Nat.add_sub_cancel]
              calc majorana a * (majorana b * t.foldr (fun c acc => majorana c * acc) 1) * majorana a
                  = (majorana a * majorana b) * (t.foldr (fun c acc => majorana c * acc) 1 * majorana a) := by simp only [Matrix.mul_assoc]
                _ = -(majorana b * (majorana a * t.foldr (fun c acc => majorana c * acc) 1 * majorana a)) := by
                    rw [hanti, Matrix.neg_mul]; simp only [Matrix.mul_assoc]
                _ = -(majorana b * (((-1 : ℂ) ^ (t.length - 1)) • t.foldr (fun c acc => majorana c * acc) 1)) := by
                    rw [ih hndt hat]
                _ = ((-1 : ℂ) ^ t.length) • (majorana b * t.foldr (fun c acc => majorana c * acc) 1) := by
                    rw [Matrix.mul_smul, ← neg_smul]; congr 1
                    conv_rhs => rw [← Nat.sub_add_cancel ht1, pow_succ]
                    ring
        change majorana a * (majoranaOrderedList I).foldr (fun b acc => majorana b * acc) 1 * majorana a = _
        rw [hcomm_mem (majoranaOrderedList I) (mol_nodup I) (mol_mem.mpr haI), mol_length I]
        have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨a, haI⟩
        have hodd : Odd (I.card - 1) := by rcases hEven with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
        rw [hodd.neg_one_pow, neg_one_smul]; rfl
      · have hOdd : Odd I.card := Nat.not_even_iff_odd.mp hEven
        have hcard_univ : (Finset.univ : Finset (MajoranaIdx Λ k₀)).card = 2 * (k₀ * Λ.card) := by
          simp only [Finset.card_univ, MajoranaIdx, FermPairIdx, Fintype.card_prod, Fintype.card_coe,
            Fintype.card_fin]; ring
        have hne_univ : I ≠ Finset.univ := by
          intro h; rw [h, hcard_univ] at hOdd; rcases hOdd with ⟨m, hm⟩; omega
        obtain ⟨a, haI⟩ : ∃ a : MajoranaIdx Λ k₀, a ∉ I := by
          by_contra hall; push Not at hall; exact hne_univ (Finset.eq_univ_of_forall hall)
        refine ⟨a, ?_⟩
        have hnot : ∀ (M : List (MajoranaIdx Λ k₀)), a ∉ M →
            majorana a * M.foldr (fun c acc => majorana c * acc) 1 * majorana a =
              ((-1 : ℂ) ^ M.length) • M.foldr (fun c acc => majorana c * acc) 1 := by
          intro M
          induction M with
          | nil => intro _; simp [majorana_sq]
          | cons c m ihm =>
            intro haM
            have hac : a ≠ c := fun h => haM (h ▸ List.mem_cons_self)
            have ham : a ∉ m := fun h => haM (List.mem_cons_of_mem _ h)
            have hanti : majorana a * majorana c = -(majorana c * majorana a) := by
              have h := majorana_anticomm a c
              rw [ite_eq_right_iff.mpr (fun h => absurd h hac)] at h; exact eq_neg_of_add_eq_zero_left h
            simp only [List.foldr_cons, List.length_cons, pow_succ']
            calc majorana a * (majorana c * m.foldr (fun c acc => majorana c * acc) 1) * majorana a
                = (majorana a * majorana c) * (m.foldr (fun c acc => majorana c * acc) 1 * majorana a) := by simp only [Matrix.mul_assoc]
              _ = -(majorana c * (majorana a * m.foldr (fun c acc => majorana c * acc) 1 * majorana a)) := by
                  rw [hanti, Matrix.neg_mul]; simp only [Matrix.mul_assoc]
              _ = ((-1 : ℂ) * (-1 : ℂ) ^ m.length) • (majorana c * m.foldr (fun c acc => majorana c * acc) 1) := by
                  rw [ihm ham, Matrix.mul_smul, ← neg_smul, neg_one_mul]
        change majorana a * (majoranaOrderedList I).foldr (fun b acc => majorana b * acc) 1 * majorana a = _
        rw [hnot (majoranaOrderedList I) (fun h => haI (mol_mem.mp h)), mol_length I, hOdd.neg_one_pow, neg_one_smul]; rfl
    rcases hconj_neg with ⟨a, ha⟩
    have h1 : ((majoranaMonomial I)ᴴ * U).trace = -((majoranaMonomial I)ᴴ * U).trace := by
      calc ((majoranaMonomial I)ᴴ * U).trace
          = ((majorana a * majorana a) * ((majoranaMonomial I)ᴴ * U)).trace := by rw [majorana_sq, Matrix.one_mul]
        _ = (majorana a * ((majoranaMonomial I)ᴴ * U) * majorana a).trace := by
            rw [Matrix.mul_assoc (majorana a) (majorana a), Matrix.trace_mul_comm (majorana a)]
        _ = ((majorana a * majoranaMonomial I * majorana a)ᴴ * (majorana a * U * majorana a)).trace := by
            simp only [Matrix.conjTranspose_mul, (majorana_isHermitian a).eq, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (majorana a) (majorana a), majorana_sq, Matrix.one_mul]
        _ = ((-majoranaMonomial I)ᴴ * U).trace := by
            rw [ha, ← hComm a, Matrix.mul_assoc, majorana_sq, Matrix.mul_one]
        _ = -((majoranaMonomial I)ᴴ * U).trace := by
            rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg]
    have h2 : (2 : ℂ) * ((majoranaMonomial I)ᴴ * U).trace = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [Finset.sum_eq_single ∅]
  · have hm0 : majoranaMonomial (∅ : Finset (MajoranaIdx Λ k₀)) = 1 := by
      simp [majoranaMonomial, majoranaOrderedList]
    rw [hm0, Matrix.conjTranspose_one, Matrix.one_mul, smul_smul]
  · intro I _ hIne; rw [htr0 I hIne, zero_smul]
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset _)) h

/-- `matExp` is 2-bi-Lipschitz on the ball `opNorm ≤ 1/4`: `opNorm (A - B) ≤ 2 * opNorm (matExp A - matExp B)`. -/
lemma matExp_lipschitz_small {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A B : Matrix κ κ ℂ} (hA : opNorm A ≤ (1 : ℝ) / 4) (hB : opNorm B ≤ (1 : ℝ) / 4) :
    opNorm (A - B) ≤ 2 * opNorm (matExp A - matExp B) := by
  have hpow : ∀ k : ℕ, ‖A ^ k - B ^ k‖ ≤ (k : ℝ) * ((1 : ℝ) / 4) ^ (k - 1) * ‖A - B‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rcases k with _ | k
      · simp
      · have hsplit : A ^ (k + 2) - B ^ (k + 2) = (A ^ (k + 1) - B ^ (k + 1)) * A + B ^ (k + 1) * (A - B) := by
          rw [pow_succ, pow_succ, Matrix.sub_mul, Matrix.mul_sub]; abel
        rw [hsplit]
        have h1 : ‖(A ^ (k + 1) - B ^ (k + 1)) * A‖ ≤
            ((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / 4) ^ (k + 1) * ‖A - B‖ := by
          calc ‖(A ^ (k + 1) - B ^ (k + 1)) * A‖
              ≤ ‖A ^ (k + 1) - B ^ (k + 1)‖ * ‖A‖ := norm_mul_le _ _
            _ ≤ (((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / 4) ^ k * ‖A - B‖) * ((1 : ℝ) / 4) :=
                mul_le_mul ih hA (norm_nonneg _) (by positivity)
            _ = ((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / 4) ^ (k + 1) * ‖A - B‖ := by rw [pow_succ]; ring
        have h2 : ‖B ^ (k + 1) * (A - B)‖ ≤ ((1 : ℝ) / 4) ^ (k + 1) * ‖A - B‖ := by
          calc ‖B ^ (k + 1) * (A - B)‖
              ≤ ‖B ^ (k + 1)‖ * ‖A - B‖ := norm_mul_le _ _
            _ ≤ ((1 : ℝ) / 4) ^ (k + 1) * ‖A - B‖ :=
                mul_le_mul_of_nonneg_right
                  (le_trans (opNorm_pow_le_d B (k + 1)) (pow_le_pow_left₀ (opNorm_nonneg B) hB _))
                  (norm_nonneg _)
        calc ‖(A ^ (k + 1) - B ^ (k + 1)) * A + B ^ (k + 1) * (A - B)‖
            ≤ ‖(A ^ (k + 1) - B ^ (k + 1)) * A‖ + ‖B ^ (k + 1) * (A - B)‖ := norm_add_le _ _
          _ ≤ ((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / 4) ^ (k + 1) * ‖A - B‖ +
                ((1 : ℝ) / 4) ^ (k + 1) * ‖A - B‖ := add_le_add h1 h2
          _ = ((k + 2 : ℕ) : ℝ) * ((1 : ℝ) / 4) ^ (k + 1) * ‖A - B‖ := by push_cast; ring
  have hsumA : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) A
  have hsumB : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • B ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) B
  have hsumD : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (A ^ k - B ^ k)) :=
    (hsumA.sub hsumB).congr fun k => by rw [smul_sub]
  have hsplit1 := hsumD.tsum_eq_zero_add
  have hsumD1 : Summable (fun k : ℕ => (((k + 1).factorial : ℂ)⁻¹) • (A ^ (k + 1) - B ^ (k + 1))) :=
    (summable_nat_add_iff 1).mpr hsumD
  have hsplit2 := hsumD1.tsum_eq_zero_add
  have hrem : matExp A - matExp B - (A - B) =
      ∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹) • (A ^ (k + 2) - B ^ (k + 2)) := by
    have hdiff : matExp A - matExp B = ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • (A ^ k - B ^ k) := by
      unfold matExp; rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      change (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • A ^ k) - (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • B ^ k) = _
      rw [← hsumA.tsum_sub hsumB]; refine tsum_congr fun k => by rw [smul_sub]
    rw [hdiff, hsplit1, hsplit2]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, sub_self, smul_zero, zero_add,
      Nat.factorial_one, pow_one, one_smul]; abel
  have hsumD2 : Summable (fun k : ℕ => (((k + 2).factorial : ℂ)⁻¹) • (A ^ (k + 2) - B ^ (k + 2))) :=
    (summable_nat_add_iff 2).mpr hsumD
  have hgeom : Summable (fun k : ℕ => (‖A - B‖ * (1 / 4 : ℝ)) * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left _
  have hterm : ∀ k : ℕ,
      ‖(((k + 2).factorial : ℂ)⁻¹) • (A ^ (k + 2) - B ^ (k + 2))‖ ≤
        (‖A - B‖ * (1 / 4 : ℝ)) * (1 / 4 : ℝ) ^ k := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hfac : ((k + 2 : ℕ) : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      have h1 : (k + 2) * 1 ≤ (k + 2) * (k + 1).factorial :=
        Nat.mul_le_mul_left _ (Nat.factorial_pos _)
      rw [mul_one, ← Nat.factorial_succ] at h1; exact_mod_cast h1
    have hinv_mul : (((k + 2).factorial : ℝ))⁻¹ * ((k + 2 : ℕ) : ℝ) ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact hfac
    calc (((k + 2).factorial : ℝ))⁻¹ * ‖A ^ (k + 2) - B ^ (k + 2)‖
        ≤ (((k + 2).factorial : ℝ))⁻¹ * (((k + 2 : ℕ) : ℝ) * ((1 : ℝ) / 4) ^ (k + 1) * ‖A - B‖) :=
          mul_le_mul_of_nonneg_left (by simpa using hpow (k + 2)) (by positivity)
      _ = ((((k + 2).factorial : ℝ))⁻¹ * ((k + 2 : ℕ) : ℝ)) * ((‖A - B‖ * (1 / 4 : ℝ)) * (1 / 4 : ℝ) ^ k) := by
          rw [pow_succ']; ring
      _ ≤ 1 * ((‖A - B‖ * (1 / 4 : ℝ)) * (1 / 4 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hinv_mul (by positivity)
      _ = (‖A - B‖ * (1 / 4 : ℝ)) * (1 / 4 : ℝ) ^ k := one_mul _
  have hrem_norm : ‖matExp A - matExp B - (A - B)‖ ≤ (1 / 2 : ℝ) * ‖A - B‖ := by
    rw [hrem]
    calc ‖∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹) • (A ^ (k + 2) - B ^ (k + 2))‖
        ≤ ∑' k : ℕ, ‖(((k + 2).factorial : ℂ)⁻¹) • (A ^ (k + 2) - B ^ (k + 2))‖ := norm_tsum_le_tsum_norm hsumD2.norm
      _ ≤ ∑' k : ℕ, (‖A - B‖ * (1 / 4 : ℝ)) * (1 / 4 : ℝ) ^ k :=
          Summable.tsum_le_tsum hterm hsumD2.norm hgeom
      _ = (‖A - B‖ * (1 / 4 : ℝ)) * (1 - (1 / 4 : ℝ))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * ‖A - B‖ := by norm_num; linarith [norm_nonneg (A - B)]
  have htri : ‖A - B‖ - ‖matExp A - matExp B‖ ≤ ‖matExp A - matExp B - (A - B)‖ := by
    have h1 := norm_sub_norm_le (A - B) (matExp A - matExp B)
    rw [norm_sub_rev (A - B) (matExp A - matExp B)] at h1; exact h1
  change ‖A - B‖ ≤ 2 * ‖matExp A - matExp B‖
  linarith

/-- Helper: conjugation of `majorana a` by `matExp ((1/2) quadOp X₀) * matExp (-(1/2) quadOp X) * matExp (-quadOp Y)`. -/
private lemma spin_lift_comm_majorana {K : Finset Site} {k₀ : ℕ}
    {X₀ X Y : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ}
    (hX₀ : X₀ᵀ = -X₀) (hX : Xᵀ = -X) (hY : Yᵀ = -Y)
    (hEq : matExp Y = matExp (((1 : ℝ) / 2 : ℂ) • X₀) * matExp (((-(1 : ℝ) / 2) : ℂ) • X))
    (a : MajoranaIdx K k₀) :
    (matExp (((1 : ℝ) / 2 : ℂ) • quadOp X₀) * matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X) * matExp (-quadOp Y)) *
      majorana a =
    majorana a *
      (matExp (((1 : ℝ) / 2 : ℂ) • quadOp X₀) * matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X) * matExp (-quadOp Y)) := by
  let E₁ := matExp (((1 : ℝ) / 2 : ℂ) • quadOp X₀)
  let E₁i := matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X₀)
  let E₂ := matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X)
  let E₂i := matExp (((1 : ℝ) / 2 : ℂ) • quadOp X)
  let E₃ := matExp (-quadOp Y)
  let E₃i := matExp (quadOp Y)
  have hneg_half : -((1 : ℝ) / 2 : ℂ) = ((-(1 : ℝ) / 2) : ℂ) := by push_cast; ring
  have hneg_neg_half : -((-(1 : ℝ) / 2) : ℂ) = ((1 : ℝ) / 2 : ℂ) := by push_cast; ring
  have hE₁i : E₁i * E₁ = 1 := by
    have hc : Commute (((-(1 : ℝ) / 2) : ℂ) • quadOp X₀) (((1 : ℝ) / 2 : ℂ) • quadOp X₀) := ((Commute.refl _).smul_left _).smul_right _
    have hs : (((-(1 : ℝ) / 2) : ℂ) • quadOp X₀) + (((1 : ℝ) / 2 : ℂ) • quadOp X₀) = 0 := by rw [← add_smul]; norm_num
    unfold E₁ E₁i matExp; rw [← Matrix.exp_add_of_commute _ _ hc, hs, NormedSpace.exp_zero]
  have hE₂i : E₂i * E₂ = 1 := by
    have hc : Commute (((1 : ℝ) / 2 : ℂ) • quadOp X) (((-(1 : ℝ) / 2) : ℂ) • quadOp X) := ((Commute.refl _).smul_left _).smul_right _
    have hs : (((1 : ℝ) / 2 : ℂ) • quadOp X) + (((-(1 : ℝ) / 2) : ℂ) • quadOp X) = 0 := by rw [← add_smul]; norm_num
    unfold E₂ E₂i matExp; rw [← Matrix.exp_add_of_commute _ _ hc, hs, NormedSpace.exp_zero]
  have hE₃i : E₃i * E₃ = 1 := by
    have hc : Commute (quadOp Y) (-quadOp Y) := (Commute.refl _).neg_right
    unfold E₃ E₃i matExp; rw [← Matrix.exp_add_of_commute _ _ hc, add_neg_cancel, NormedSpace.exp_zero]
  have h3 : E₃ * majorana a * E₃i = ∑ b, (matExp Y a b) • majorana b := by
    simpa [E₃, E₃i] using quadOp_conj_majorana hY (-1 : ℂ) a
  have h2 : ∀ b, E₂ * majorana b * E₂i = ∑ c, (matExp (((1 : ℝ) / 2 : ℂ) • X) b c) • majorana c := fun b => by
    have h := quadOp_conj_majorana hX ((-(1 : ℝ) / 2) : ℂ) b; rwa [hneg_neg_half] at h
  have h1 : ∀ c, E₁ * majorana c * E₁i = ∑ d, (matExp (((-(1 : ℝ) / 2) : ℂ) • X₀) c d) • majorana d := fun c => by
    have h := quadOp_conj_majorana hX₀ ((1 : ℝ) / 2 : ℂ) c; rwa [hneg_half] at h
  have hprod_mat : matExp Y * matExp (((1 : ℝ) / 2 : ℂ) • X) * matExp (((-(1 : ℝ) / 2) : ℂ) • X₀) = 1 := by
    rw [hEq]
    have hc1 : Commute (((-(1 : ℝ) / 2) : ℂ) • X) (((1 : ℝ) / 2 : ℂ) • X) := ((Commute.refl _).smul_left _).smul_right _
    have hc2 : Commute (((1 : ℝ) / 2 : ℂ) • X₀) (((-(1 : ℝ) / 2) : ℂ) • X₀) := ((Commute.refl _).smul_left _).smul_right _
    have hs1 : (((-(1 : ℝ) / 2) : ℂ) • X) + (((1 : ℝ) / 2 : ℂ) • X) = 0 := by rw [← add_smul]; norm_num
    have hs2 : (((1 : ℝ) / 2 : ℂ) • X₀) + (((-(1 : ℝ) / 2) : ℂ) • X₀) = 0 := by rw [← add_smul]; norm_num
    calc matExp (((1 : ℝ) / 2 : ℂ) • X₀) * matExp (((-(1 : ℝ) / 2) : ℂ) • X) *
          matExp (((1 : ℝ) / 2 : ℂ) • X) * matExp (((-(1 : ℝ) / 2) : ℂ) • X₀)
        = matExp (((1 : ℝ) / 2 : ℂ) • X₀) *
          (matExp (((-(1 : ℝ) / 2) : ℂ) • X) * matExp (((1 : ℝ) / 2 : ℂ) • X)) *
          matExp (((-(1 : ℝ) / 2) : ℂ) • X₀) := by simp only [Matrix.mul_assoc]
      _ = matExp (((1 : ℝ) / 2 : ℂ) • X₀) * matExp (((-(1 : ℝ) / 2) : ℂ) • X₀) := by
          unfold matExp; rw [← Matrix.exp_add_of_commute _ _ hc1, hs1, NormedSpace.exp_zero, Matrix.mul_one]
      _ = 1 := by unfold matExp; rw [← Matrix.exp_add_of_commute _ _ hc2, hs2, NormedSpace.exp_zero]
  have hconj : (E₁ * E₂ * E₃) * majorana a * (E₃i * E₂i * E₁i) = majorana a := by
    calc (E₁ * E₂ * E₃) * majorana a * (E₃i * E₂i * E₁i)
        = E₁ * (E₂ * (E₃ * majorana a * E₃i) * E₂i) * E₁i := by simp only [Matrix.mul_assoc]
      _ = ∑ b, (matExp Y a b) • (E₁ * (E₂ * majorana b * E₂i) * E₁i) := by
          rw [h3]; simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = ∑ b, (matExp Y a b) • ∑ c, (matExp (((1 : ℝ) / 2 : ℂ) • X) b c) •
            (∑ d, (matExp (((-(1 : ℝ) / 2) : ℂ) • X₀) c d) • majorana d) := by
          apply Finset.sum_congr rfl; intro b _
          rw [h2 b]; simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h1]
      _ = ∑ d, ((matExp Y * matExp (((1 : ℝ) / 2 : ℂ) • X) * matExp (((-(1 : ℝ) / 2) : ℂ) • X₀)) a d) • majorana d := by
          simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_mul, Finset.sum_smul]
          conv_lhs => enter [2, b]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro d _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro c _
          apply Finset.sum_congr rfl; intro b _
          rw [mul_assoc]
      _ = majorana a := by rw [hprod_mat]; simp [Matrix.one_apply]
  have hinv : (E₃i * E₂i * E₁i) * (E₁ * E₂ * E₃) = 1 := by
    calc (E₃i * E₂i * E₁i) * (E₁ * E₂ * E₃)
        = E₃i * E₂i * (E₁i * E₁) * E₂ * E₃ := by simp only [Matrix.mul_assoc]
      _ = E₃i * (E₂i * E₂) * E₃ := by rw [hE₁i, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hE₂i, Matrix.mul_one, hE₃i]
  calc (E₁ * E₂ * E₃) * majorana a
      = ((E₁ * E₂ * E₃) * majorana a) * ((E₃i * E₂i * E₁i) * (E₁ * E₂ * E₃)) := by rw [hinv, Matrix.mul_one]
    _ = ((E₁ * E₂ * E₃) * majorana a * (E₃i * E₂i * E₁i)) * (E₁ * E₂ * E₃) := by simp only [Matrix.mul_assoc]
    _ = majorana a * (E₁ * E₂ * E₃) := by rw [hconj]

/-- Spin-lift identity along `X(t) = (1-t) X₀ + t X_K`. -/
private lemma spin_lift_exp_product
    {K : Finset Site} {k₀ : ℕ}
    {X₀ X_K : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ}
    (hX₀_skew : X₀ᵀ = -X₀) (hXK_skew : X_Kᵀ = -X_K)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ (1 : ℝ) / 8)
    (hPath : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let Xt := ((1 - t : ℝ) : ℂ) • X₀ + (t : ℂ) • X_K
      let Mt := matExp (((1 : ℝ) / 2 : ℂ) • X₀) * matExp (((-(1 : ℝ) / 2) : ℂ) • Xt)
      ∑ u : MajoranaIdx K k₀, ∑ v : MajoranaIdx K k₀, ‖(Mt - 1) u v‖ ≤ δ) :
    ∃ Y : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ,
      Yᵀ = -Y ∧
      (∑ u : MajoranaIdx K k₀, ∑ v : MajoranaIdx K k₀, ‖Y u v‖ ≤ 2 * δ) ∧
      matExp (((1 : ℝ) / 2 : ℂ) • quadOp X₀) * matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X_K) =
        matExp (quadOp Y) := by
  let Xt : ℝ → Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ :=
    fun t => ((1 - t : ℝ) : ℂ) • X₀ + (t : ℂ) • X_K
  let Mt : ℝ → Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ :=
    fun t => matExp (((1 : ℝ) / 2 : ℂ) • X₀) * matExp (((-(1 : ℝ) / 2) : ℂ) • Xt t)
  have hXt_skew : ∀ t : ℝ, (Xt t)ᵀ = -Xt t := fun t => by
    simp only [Xt, Matrix.transpose_add, Matrix.transpose_smul, hX₀_skew, hXK_skew, smul_neg]; abel
  have hMt_orth : ∀ t : ℝ, Mt t * (Mt t)ᵀ = 1 := by
    intro t
    have hM_tr : (Mt t)ᵀ = matExp (((1 : ℝ) / 2 : ℂ) • Xt t) * matExp (((-(1 : ℝ) / 2) : ℂ) • X₀) := by
      simp only [Mt, Matrix.transpose_mul, matExp_transpose_eq, Matrix.transpose_smul, hX₀_skew, hXt_skew, smul_neg]
      congr 2
      · rw [← neg_smul]; congr 1; push_cast; ring
      · rw [← neg_smul]; congr 1; push_cast; ring
    have hc1 : Commute (((-(1 : ℝ) / 2) : ℂ) • Xt t) (((1 : ℝ) / 2 : ℂ) • Xt t) := ((Commute.refl _).smul_left _).smul_right _
    have hc2 : Commute (((1 : ℝ) / 2 : ℂ) • X₀) (((-(1 : ℝ) / 2) : ℂ) • X₀) := ((Commute.refl _).smul_left _).smul_right _
    have hs1 : (((-(1 : ℝ) / 2) : ℂ) • Xt t) + (((1 : ℝ) / 2 : ℂ) • Xt t) = 0 := by rw [← add_smul]; norm_num
    have hs2 : (((1 : ℝ) / 2 : ℂ) • X₀) + (((-(1 : ℝ) / 2) : ℂ) • X₀) = 0 := by rw [← add_smul]; norm_num
    rw [hM_tr]
    calc Mt t * (matExp (((1 : ℝ) / 2 : ℂ) • Xt t) * matExp (((-(1 : ℝ) / 2) : ℂ) • X₀))
        = matExp (((1 : ℝ) / 2 : ℂ) • X₀) *
          (matExp (((-(1 : ℝ) / 2) : ℂ) • Xt t) * matExp (((1 : ℝ) / 2 : ℂ) • Xt t)) *
          matExp (((-(1 : ℝ) / 2) : ℂ) • X₀) := by simp only [Mt, Matrix.mul_assoc]
      _ = matExp (((1 : ℝ) / 2 : ℂ) • X₀) * matExp (((-(1 : ℝ) / 2) : ℂ) • X₀) := by
          unfold matExp; rw [← Matrix.exp_add_of_commute _ _ hc1, hs1, NormedSpace.exp_zero, Matrix.mul_one]
      _ = 1 := by unfold matExp; rw [← Matrix.exp_add_of_commute _ _ hc2, hs2, NormedSpace.exp_zero]
  have hExY : ∀ t : Set.Icc (0 : ℝ) 1,
      ∃ Y : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ,
        matExp Y = Mt t.1 ∧ (∑ u, ∑ v, ‖Y u v‖ ≤ 2 * δ) ∧ Yᵀ = -Y := fun t => by
    obtain ⟨Y, h1, h2, h3⟩ := principal_log_entry_l1_bound (Mt t.1) δ hδ0 (by linarith) (hPath t.1 t.2)
    exact ⟨Y, h1, h2, h3 (hMt_orth t.1)⟩
  let Yt : Set.Icc (0 : ℝ) 1 → Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ :=
    fun t => Classical.choose (hExY t)
  have hYt_spec : ∀ t : Set.Icc (0 : ℝ) 1,
      matExp (Yt t) = Mt t.1 ∧ (∑ u, ∑ v, ‖Yt t u v‖ ≤ 2 * δ) ∧ (Yt t)ᵀ = -(Yt t) :=
    fun t => Classical.choose_spec (hExY t)
  have hYt_opNorm : ∀ t : Set.Icc (0 : ℝ) 1, opNorm (Yt t) ≤ (1 : ℝ) / 4 := by
    intro t
    have hrow : ∀ u, ∑ v, ‖Yt t u v‖ ≤ 2 * δ := fun u =>
      le_trans (Finset.single_le_sum (f := fun u' => ∑ v, ‖Yt t u' v‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ u)) (hYt_spec t).2.1
    have hcol : ∀ v, ∑ u, ‖Yt t u v‖ ≤ 2 * δ := fun v => by
      have h := (hYt_spec t).2.1; rw [Finset.sum_comm] at h
      exact le_trans (Finset.single_le_sum (f := fun v' => ∑ u, ‖Yt t u v'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ v)) h
    have hs := schur_test_opNorm (Yt t) (2 * δ) (2 * δ) (by linarith) (by linarith) hrow hcol
    rw [Real.sqrt_mul_self (by linarith)] at hs; linarith
  have hMt_cont : Continuous Mt := by
    have hXt_cont : Continuous Xt :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id) |>.smul continuous_const).add
        (Complex.continuous_ofReal.smul continuous_const)
    have hsm : Continuous (fun t : ℝ => (((-(1 : ℝ) / 2) : ℂ) • Xt t)) :=
      hXt_cont.const_smul ((-(1 : ℝ) / 2) : ℂ)
    exact continuous_const.mul (continuous_matExp.comp hsm)
  have hYt_cont : Continuous Yt := by
    rw [Metric.continuous_iff]
    intro t ε hε
    rcases Metric.continuous_iff.mp (hMt_cont.comp continuous_subtypeVal) t (ε / 2) (by linarith) with ⟨η, hη, hMη⟩
    refine ⟨η, hη, fun s hs => ?_⟩
    have hdist : dist (Yt s) (Yt t) ≤ 2 * dist (Mt s.1) (Mt t.1) := by
      rw [dist_eq_norm, dist_eq_norm, ← (hYt_spec s).1, ← (hYt_spec t).1]
      exact matExp_lipschitz_small (hYt_opNorm s) (hYt_opNorm t)
    have hMs : dist (Mt s.1) (Mt t.1) < ε / 2 := hMη s hs
    linarith
  let Ut : Set.Icc (0 : ℝ) 1 → ClOp K k₀ := fun t =>
    matExp (((1 : ℝ) / 2 : ℂ) • quadOp X₀) *
    matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp (Xt t.1)) *
    matExp (-quadOp (Yt t))
  let c : Set.Icc (0 : ℝ) 1 → ℂ := fun t => ((2 : ℂ) ^ (k₀ * K.card))⁻¹ * (Ut t).trace
  have hUt_eq : ∀ t : Set.Icc (0 : ℝ) 1, Ut t = c t • (1 : ClOp K k₀) := fun t =>
    clOp_center_eq_smul_one (fun a => spin_lift_comm_majorana hX₀_skew (hXt_skew t.1) (hYt_spec t).2.2 (hYt_spec t).1 a)
  have hc_pow : ∀ t : Set.Icc (0 : ℝ) 1, (c t) ^ (2 ^ (k₀ * K.card)) = 1 := by
    intro t
    have hcard : Fintype.card (FockBasis K k₀) = 2 ^ (k₀ * K.card) := by
      simp only [FockBasis, FermPairIdx, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod,
        Fintype.card_coe, Fintype.card_fin, mul_comm]
    have hdet1 : (Ut t).det = (c t) ^ (2 ^ (k₀ * K.card)) := by
      rw [hUt_eq t, Matrix.det_smul, Matrix.det_one, mul_one, hcard]
    have hdet2 : (Ut t).det = 1 := by
      simp only [Ut, Matrix.det_mul, det_matExp_eq_exp_trace]
      rw [Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_neg,
        quadOp_trace_zero hX₀_skew, quadOp_trace_zero (hXt_skew t.1),
        quadOp_trace_zero (hYt_spec t).2.2]; simp
    exact hdet1.symm.trans hdet2
  have hc_cont : Continuous c := by
    have hquad_cont : Continuous (quadOp (Λ := K) (k₀ := k₀)) := by
      unfold quadOp
      refine Continuous.const_smul
        (continuous_sum_aux Finset.univ
          (fun a (X : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ) =>
            ∑ b, X a b • (majorana a * majorana b))
          fun a _ => continuous_sum_aux Finset.univ
            (fun b (X : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ) =>
              X a b • (majorana a * majorana b))
            fun b _ => (continuous_mat_entry a b).smul continuous_const)
        ((1 : ℂ) / 4)
    have hXt_cont : Continuous (fun t : Set.Icc (0 : ℝ) 1 => Xt t.1) :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtypeVal)).smul continuous_const).add
        ((Complex.continuous_ofReal.comp continuous_subtypeVal).smul continuous_const)
    have hUt_cont : Continuous Ut := by
      have h1 : Continuous (fun t : Set.Icc (0 : ℝ) 1 => matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp (Xt t.1))) :=
        continuous_matExp.comp ((hquad_cont.comp hXt_cont).const_smul ((-(1 : ℝ) / 2) : ℂ))
      have h2 : Continuous (fun t : Set.Icc (0 : ℝ) 1 => matExp (-quadOp (Yt t))) :=
        continuous_matExp.comp (hquad_cont.comp hYt_cont).neg
      exact (continuous_const.mul h1).mul h2
    have htr_cont : Continuous (fun M : ClOp K k₀ => M.trace) := by
      simp only [Matrix.trace, Matrix.diag_apply]
      exact continuous_sum_aux Finset.univ (fun σ (M : ClOp K k₀) => M σ σ)
        fun σ _ => continuous_mat_entry σ σ
    exact continuous_const.mul (htr_cont.comp hUt_cont)
  have ht0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have ht1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  have hY0 : Yt ⟨0, ht0⟩ = 0 := by
    have hM0 : Mt 0 = 1 := by
      have hX0 : Xt 0 = X₀ := by simp [Xt]
      have hc : Commute (((1 : ℝ) / 2 : ℂ) • X₀) (((-(1 : ℝ) / 2) : ℂ) • X₀) := ((Commute.refl _).smul_left _).smul_right _
      have hs : (((1 : ℝ) / 2 : ℂ) • X₀) + (((-(1 : ℝ) / 2) : ℂ) • X₀) = 0 := by rw [← add_smul]; norm_num
      simp only [Mt, hX0]; unfold matExp; rw [← Matrix.exp_add_of_commute _ _ hc, hs, NormedSpace.exp_zero]
    have h0norm : opNorm (0 : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ) ≤ (1 : ℝ) / 4 := by
      simp [opNorm]
    have hlip := matExp_lipschitz_small (hYt_opNorm ⟨0, ht0⟩) h0norm
    rw [(hYt_spec ⟨0, ht0⟩).1, hM0, show matExp (0 : Matrix _ _ ℂ) = 1 from NormedSpace.exp_zero,
      sub_self, sub_zero] at hlip
    simp only [opNorm, norm_zero, mul_zero] at hlip
    exact norm_le_zero_iff.mp hlip
  have hc0 : c ⟨0, ht0⟩ = 1 := by
    have hU0 : Ut ⟨0, ht0⟩ = 1 := by
      have hX0 : Xt 0 = X₀ := by simp [Xt]
      have hq0 : quadOp (0 : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ) = 0 := by simp [quadOp]
      have hc : Commute (((1 : ℝ) / 2 : ℂ) • quadOp X₀) (((-(1 : ℝ) / 2) : ℂ) • quadOp X₀) := ((Commute.refl _).smul_left _).smul_right _
      have hs : (((1 : ℝ) / 2 : ℂ) • quadOp X₀) + (((-(1 : ℝ) / 2) : ℂ) • quadOp X₀) = 0 := by rw [← add_smul]; norm_num
      simp only [Ut, hX0, hY0, hq0, neg_zero]
      unfold matExp; rw [NormedSpace.exp_zero, Matrix.mul_one, ← Matrix.exp_add_of_commute _ _ hc, hs, NormedSpace.exp_zero]
    have htr1 : (1 : ClOp K k₀).trace = (2 : ℂ) ^ (k₀ * K.card) := by
      have hm0 : majoranaMonomial (∅ : Finset (MajoranaIdx K k₀)) = 1 := by simp [majoranaMonomial, majoranaOrderedList]
      have h := majoranaMonomial_trace_ortho (∅ : Finset (MajoranaIdx K k₀)) ∅
      simpa [hm0] using h
    have h2ne : (2 : ℂ) ^ (k₀ * K.card) ≠ 0 := pow_ne_zero _ (by norm_num)
    simp only [c, hU0, htr1, inv_mul_cancel₀ h2ne]
  have hc1 : c ⟨1, ht1⟩ = 1 := by
    let S : Set (Set.Icc (0 : ℝ) 1) := {t | c t = 1}
    have hS_closed : IsClosed S := isClosed_eq hc_cont continuous_const
    have hS_open : IsOpen S := by
      let N := 2 ^ (k₀ * K.card)
      have hN_pos : 0 < N := by positivity
      have hfin : ({z : ℂ | z ^ N = 1} \ {(1 : ℂ)}).Finite := by
        have hpoly : ({z : ℂ | z ^ N = 1}).Finite := by
          have hne : (Polynomial.X ^ N - 1 : Polynomial ℂ) ≠ 0 := by
            intro h0
            have hev := congrArg (Polynomial.eval (0 : ℂ)) h0
            simp [zero_pow (ne_of_gt hN_pos)] at hev
          refine ((Polynomial.X ^ N - 1 : Polynomial ℂ).roots.toFinset.finite_toSet).subset fun z hz => ?_
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
          simp [Set.mem_ofPred_eq.mp hz]
        exact hpoly.sdiff
      have hSc_closed : IsClosed Sᶜ := by
        have hpre : Sᶜ = c ⁻¹' ({z : ℂ | z ^ N = 1} \ {(1 : ℂ)}) := by
          ext t
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S, Set.mem_preimage, Set.mem_sdiff,
            Set.mem_singleton_iff]
          exact ⟨fun h => ⟨hc_pow t, h⟩, fun h => h.2⟩
        rw [hpre]; exact hfin.isClosed.preimage hc_cont
      exact isClosed_compl_iff.mp hSc_closed
    have : ConnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Icc zero_le_one)
    have hclopen : IsClopen S := ⟨hS_closed, hS_open⟩
    have huniv : S = Set.univ := hclopen.eq_univ ⟨⟨0, ht0⟩, hc0⟩
    have hmem : (⟨1, ht1⟩ : Set.Icc (0 : ℝ) 1) ∈ S := by rw [huniv]; trivial
    exact hmem
  have hU1 : Ut ⟨1, ht1⟩ = 1 := by rw [hUt_eq ⟨1, ht1⟩, hc1, one_smul]
  have hX1 : Xt 1 = X_K := by simp [Xt]
  refine ⟨Yt ⟨1, ht1⟩, (hYt_spec ⟨1, ht1⟩).2.2, (hYt_spec ⟨1, ht1⟩).2.1, ?_⟩
  have hE3 : matExp (-quadOp (Yt ⟨1, ht1⟩)) * matExp (quadOp (Yt ⟨1, ht1⟩)) = 1 := by
    have hc : Commute (-quadOp (Yt ⟨1, ht1⟩)) (quadOp (Yt ⟨1, ht1⟩)) := (Commute.refl _).neg_left
    unfold matExp; rw [← Matrix.exp_add_of_commute _ _ hc, neg_add_cancel, NormedSpace.exp_zero]
  calc matExp (((1 : ℝ) / 2 : ℂ) • quadOp X₀) * matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X_K)
      = matExp (((1 : ℝ) / 2 : ℂ) • quadOp X₀) * matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp (Xt 1)) *
        (matExp (-quadOp (Yt ⟨1, ht1⟩)) * matExp (quadOp (Yt ⟨1, ht1⟩))) := by rw [hX1, hE3, Matrix.mul_one]
    _ = Ut ⟨1, ht1⟩ * matExp (quadOp (Yt ⟨1, ht1⟩)) := by simp only [Ut, Matrix.mul_assoc]
    _ = matExp (quadOp (Yt ⟨1, ht1⟩)) := by rw [hU1, Matrix.one_mul]

/-! ### 3. Entry-`ℓ₁`, row/column sum, square root of Gibbs state, and corner bounds -/

private noncomputable def entryL1_63 {κ : Type*} [Fintype κ] (A : Matrix κ κ ℂ) : ℝ :=
  ∑ u : κ, ∑ v : κ, ‖A u v‖

private lemma entryL1_mul_col_row {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A Δ B : Matrix κ κ ℂ) {C_col C_row : ℝ} (hC : 0 ≤ C_col) (hR : 0 ≤ C_row)
    (hA : ∀ w : κ, ∑ u : κ, ‖A u w‖ ≤ C_col)
    (hB : ∀ w' : κ, ∑ v : κ, ‖B w' v‖ ≤ C_row) :
    entryL1_63 (A * Δ * B) ≤ C_col * entryL1_63 Δ * C_row := by
  unfold entryL1_63
  have hstep : ∀ u v : κ, ‖(A * Δ * B) u v‖ ≤ ∑ w : κ, ∑ w' : κ, ‖A u w‖ * ‖Δ w w'‖ * ‖B w' v‖ := by
    intro u v
    have heq : (A * Δ * B) u v = ∑ w : κ, ∑ w' : κ, A u w * Δ w w' * B w' v := by
      simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [heq]
    calc ‖∑ w : κ, ∑ w' : κ, A u w * Δ w w' * B w' v‖
        ≤ ∑ w : κ, ‖∑ w' : κ, A u w * Δ w w' * B w' v‖ := norm_sum_le _ _
      _ ≤ ∑ w : κ, ∑ w' : κ, ‖A u w * Δ w w' * B w' v‖ := Finset.sum_le_sum fun w _ => norm_sum_le _ _
      _ = ∑ w : κ, ∑ w' : κ, ‖A u w‖ * ‖Δ w w'‖ * ‖B w' v‖ := by simp
  calc ∑ u : κ, ∑ v : κ, ‖(A * Δ * B) u v‖
      ≤ ∑ u : κ, ∑ v : κ, ∑ w : κ, ∑ w' : κ, ‖A u w‖ * ‖Δ w w'‖ * ‖B w' v‖ :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hstep u v
    _ = ∑ w : κ, ∑ w' : κ, (∑ u : κ, ‖A u w‖) * ‖Δ w w'‖ * (∑ v : κ, ‖B w' v‖) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext v; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro w _
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext v; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ ≤ ∑ w : κ, ∑ w' : κ, C_col * ‖Δ w w'‖ * C_row := by
        refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ => ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hA w) (norm_nonneg _)) (hB w')
          (Finset.sum_nonneg fun _ _ => norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
    _ = C_col * (∑ w : κ, ∑ w' : κ, ‖Δ w w'‖) * C_row := by simp only [← Finset.sum_mul, ← Finset.mul_sum]

private lemma col_row_sum_matExp_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hCol : ∀ w : κ, ∑ u : κ, ‖A u w‖ ≤ M)
    (hRow : ∀ u : κ, ∑ w : κ, ‖A u w‖ ≤ M) :
    (∀ w : κ, ∑ u : κ, ‖matExp A u w‖ ≤ Real.exp M) ∧
    (∀ u : κ, ∑ w : κ, ‖matExp A u w‖ ≤ Real.exp M) := by
  have hpow_col : ∀ k : ℕ, ∀ w : κ, ∑ u : κ, ‖(A ^ k) u w‖ ≤ M ^ k := by
    intro k; induction k with
    | zero => intro w; simp [Matrix.one_apply, apply_ite norm]
    | succ k ih =>
      intro w
      calc ∑ u : κ, ‖(A ^ (k + 1)) u w‖
          = ∑ u : κ, ‖∑ v : κ, (A ^ k) u v * A v w‖ := by simp [pow_succ, Matrix.mul_apply]
        _ ≤ ∑ u : κ, ∑ v : κ, ‖(A ^ k) u v‖ * ‖A v w‖ := Finset.sum_le_sum fun u _ => le_trans (norm_sum_le _ _) (by simp)
        _ = ∑ v : κ, (∑ u : κ, ‖(A ^ k) u v‖) * ‖A v w‖ := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro v _; rw [Finset.sum_mul]
        _ ≤ ∑ v : κ, M ^ k * ‖A v w‖ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (ih v) (norm_nonneg _)
        _ = M ^ k * ∑ v : κ, ‖A v w‖ := by rw [← Finset.mul_sum]
        _ ≤ M ^ k * M := mul_le_mul_of_nonneg_left (hCol w) (pow_nonneg hM k)
        _ = M ^ (k + 1) := (pow_succ M k).symm
  have hpow_row : ∀ k : ℕ, ∀ u : κ, ∑ w : κ, ‖(A ^ k) u w‖ ≤ M ^ k := by
    intro k; induction k with
    | zero => intro u; simp [Matrix.one_apply, apply_ite norm]
    | succ k ih =>
      intro u
      calc ∑ w : κ, ‖(A ^ (k + 1)) u w‖
          = ∑ w : κ, ‖∑ v : κ, (A ^ k) u v * A v w‖ := by simp [pow_succ, Matrix.mul_apply]
        _ ≤ ∑ w : κ, ∑ v : κ, ‖(A ^ k) u v‖ * ‖A v w‖ := Finset.sum_le_sum fun w _ => le_trans (norm_sum_le _ _) (by simp)
        _ = ∑ v : κ, ‖(A ^ k) u v‖ * ∑ w : κ, ‖A v w‖ := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro v _; rw [Finset.mul_sum]
        _ ≤ ∑ v : κ, ‖(A ^ k) u v‖ * M := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hRow v) (norm_nonneg _)
        _ = (∑ v : κ, ‖(A ^ k) u v‖) * M := by rw [← Finset.sum_mul]
        _ ≤ M ^ k * M := mul_le_mul_of_nonneg_right (ih u) hM
        _ = M ^ (k + 1) := (pow_succ M k).symm
  have hsumA : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) A
  have hentry : ∀ u w : κ, ‖matExp A u w‖ ≤ ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * ‖(A ^ k) u w‖ := by
    intro u w
    let φ : Matrix κ κ ℂ →+ ℂ := ⟨⟨fun B => B u w, rfl⟩, fun _ _ => rfl⟩
    have hse := (hsumA.hasSum.map φ (continuous_mat_entry u w)).summable
    have heq : matExp A u w = ∑' k : ℕ, (((k.factorial : ℂ)⁻¹) • A ^ k) u w := by
      change φ (matExp A) = _
      unfold matExp; rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      exact (hsumA.hasSum.map φ (continuous_mat_entry u w)).tsum_eq.symm
    rw [heq]
    calc ‖∑' k : ℕ, (((k.factorial : ℂ)⁻¹) • A ^ k) u w‖
        ≤ ∑' k : ℕ, ‖(((k.factorial : ℂ)⁻¹) • A ^ k) u w‖ := norm_tsum_le_tsum_norm hse.norm
      _ = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * ‖(A ^ k) u w‖ := tsum_congr fun k => by simp
  have hsum_e : ∀ u w : κ, Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * ‖(A ^ k) u w‖) := fun u w => by
    let φ : Matrix κ κ ℂ →+ ℂ := ⟨⟨fun B => B u w, rfl⟩, fun _ _ => rfl⟩
    exact (hsumA.hasSum.map φ (continuous_mat_entry u w)).summable.norm.congr fun k => by
      change ‖(((k.factorial : ℂ)⁻¹) • A ^ k) u w‖ = _; simp
  have hsumR : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * M ^ k) :=
    (Real.summable_pow_div_factorial M).congr fun k => by rw [div_eq_inv_mul]
  have hexpM : Real.exp M = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * M ^ k := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]; simp [smul_eq_mul]
  constructor
  · intro w
    calc ∑ u : κ, ‖matExp A u w‖
        ≤ ∑ u : κ, ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * ‖(A ^ k) u w‖ := Finset.sum_le_sum fun u _ => hentry u w
      _ = ∑' k : ℕ, ∑ u : κ, ((k.factorial : ℝ)⁻¹) * ‖(A ^ k) u w‖ :=
          (Summable.tsum_finsetSum (fun u _ => hsum_e u w)).symm
      _ ≤ ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * M ^ k := by
          refine Summable.tsum_le_tsum (fun k => ?_) (summable_sum fun u _ => hsum_e u w) hsumR
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hpow_col k w) (by positivity)
      _ = Real.exp M := hexpM.symm
  · intro u
    calc ∑ w : κ, ‖matExp A u w‖
        ≤ ∑ w : κ, ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * ‖(A ^ k) u w‖ := Finset.sum_le_sum fun w _ => hentry u w
      _ = ∑' k : ℕ, ∑ w : κ, ((k.factorial : ℝ)⁻¹) * ‖(A ^ k) u w‖ :=
          (Summable.tsum_finsetSum (fun w _ => hsum_e u w)).symm
      _ ≤ ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * M ^ k := by
          refine Summable.tsum_le_tsum (fun k => ?_) (summable_sum fun w _ => hsum_e u w) hsumR
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hpow_row k u) (by positivity)
      _ = Real.exp M := hexpM.symm

private lemma sum_cube_exp_tail_le (α : ℝ) (hα : 0 < α) :
    ∃ C_t : ℝ, 0 < C_t ∧ ∀ (g N : ℕ),
      ∑ s ∈ Finset.Icc g N, (s : ℝ) ^ 3 * Real.exp (-α * (s : ℝ)) ≤
        C_t * Real.exp (-(α / 2) * (g : ℝ)) := by
  let K3 : ℝ := (12 / α) ^ 3
  let C_t : ℝ := K3 / (1 - Real.exp (-(α / 4)))
  have h1m : 0 < 1 - Real.exp (-(α / 4)) := by
    have := Real.exp_lt_one_iff.mpr (show -(α / 4) < 0 by linarith); linarith
  refine ⟨C_t, by positivity, fun g N => ?_⟩
  have hterm : ∀ s ∈ Finset.Icc g N,
      (s : ℝ) ^ 3 * Real.exp (-α * (s : ℝ)) ≤
        K3 * Real.exp (-(α / 2) * (g : ℝ)) * (Real.exp (-(α / 4))) ^ s := by
    intro s hs
    have hgs : (g : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hs).1
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have h1 : (α / 12) * (s : ℝ) ≤ Real.exp ((α / 12) * (s : ℝ)) := by
      linarith [Real.add_one_le_exp ((α / 12) * (s : ℝ))]
    have h3 : ((α / 12) * (s : ℝ)) ^ 3 ≤ Real.exp ((α / 4) * (s : ℝ)) := by
      have hpow := pow_le_pow_left₀ (by positivity) h1 3
      rw [← Real.exp_natCast_mul] at hpow
      have harg : ((3 : ℕ) : ℝ) * (α / 12 * (s : ℝ)) = (α / 4) * (s : ℝ) := by push_cast; ring
      rwa [harg] at hpow
    have hscube : (s : ℝ) ^ 3 * Real.exp (-(α / 4) * (s : ℝ)) ≤ K3 := by
      have hm := mul_le_mul_of_nonneg_right h3 (le_of_lt (Real.exp_pos (-(α / 4) * (s : ℝ))))
      rw [← Real.exp_add, show (α / 4) * (s : ℝ) + -(α / 4) * (s : ℝ) = 0 by ring, Real.exp_zero] at hm
      have hfac : ((α / 12) * (s : ℝ)) ^ 3 = (α / 12) ^ 3 * (s : ℝ) ^ 3 := by ring
      rw [hfac, mul_assoc] at hm
      have hα12 : 0 < (α / 12) ^ 3 := by positivity
      have hK3 : K3 = 1 / (α / 12) ^ 3 := by simp only [K3]; field_simp [ne_of_gt hα]
      rw [hK3, le_div_iff₀' hα12]; exact hm
    have hsplit : Real.exp (-α * (s : ℝ)) =
        Real.exp (-(α / 4) * (s : ℝ)) * Real.exp (-(α / 2) * (s : ℝ)) * (Real.exp (-(α / 4))) ^ s := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hg_le : Real.exp (-(α / 2) * (s : ℝ)) ≤ Real.exp (-(α / 2) * (g : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [hsplit]
    calc (s : ℝ) ^ 3 * (Real.exp (-(α / 4) * (s : ℝ)) * Real.exp (-(α / 2) * (s : ℝ)) * (Real.exp (-(α / 4))) ^ s)
        = ((s : ℝ) ^ 3 * Real.exp (-(α / 4) * (s : ℝ))) * Real.exp (-(α / 2) * (s : ℝ)) * (Real.exp (-(α / 4))) ^ s := by ring
      _ ≤ K3 * Real.exp (-(α / 2) * (g : ℝ)) * (Real.exp (-(α / 4))) ^ s := by gcongr
  have hgeom : ∑ s ∈ Finset.Icc g N, (Real.exp (-(α / 4))) ^ s ≤ (1 - Real.exp (-(α / 4)))⁻¹ := by
    have hsub : Finset.Icc g N ⊆ Finset.range (N + 1) := fun s hs =>
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hs).2; omega)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s : ℕ => (Real.exp (-(α / 4))) ^ s)
      hsub (fun s _ _ => pow_nonneg (le_of_lt (Real.exp_pos _)) s)
    have hsum := geom_sum_eq (ne_of_lt (Real.exp_lt_one_iff.mpr (show -(α / 4) < 0 by linarith))) (N + 1)
    rw [hsum] at hle
    have hnum : (Real.exp (-(α / 4))) ^ (N + 1) - 1 = -(1 - (Real.exp (-(α / 4))) ^ (N + 1)) := by ring
    have hden : Real.exp (-(α / 4)) - 1 = -(1 - Real.exp (-(α / 4))) := by ring
    rw [hnum, hden, neg_div_neg_eq, div_eq_mul_inv] at hle
    have hpow0 : 0 ≤ (Real.exp (-(α / 4))) ^ (N + 1) := pow_nonneg (le_of_lt (Real.exp_pos _)) _
    simp only [div_eq_mul_inv] at hle h1m hpow0 ⊢
    nlinarith [inv_pos.mpr h1m]
  calc ∑ s ∈ Finset.Icc g N, (s : ℝ) ^ 3 * Real.exp (-α * (s : ℝ))
      ≤ ∑ s ∈ Finset.Icc g N, K3 * Real.exp (-(α / 2) * (g : ℝ)) * (Real.exp (-(α / 4))) ^ s :=
        Finset.sum_le_sum hterm
    _ = K3 * Real.exp (-(α / 2) * (g : ℝ)) * ∑ s ∈ Finset.Icc g N, (Real.exp (-(α / 4))) ^ s := by rw [← Finset.mul_sum]
    _ ≤ K3 * Real.exp (-(α / 2) * (g : ℝ)) * (1 - Real.exp (-(α / 4)))⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = C_t * Real.exp (-(α / 2) * (g : ℝ)) := by simp only [C_t, div_eq_mul_inv]; ring

/-- Exact square root of a Gaussian Gibbs state `gibbsState 1 (quadOp X)`. -/
lemma sqrt_gibbsState_quadOp {K : Finset Site} {k₀ : ℕ}
    {X : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ}
    (hXh : X.IsHermitian) (hXs : Xᵀ = -X) :
    ∃ Z : ℝ, 0 < Z ∧
      CFC.sqrt (gibbsState 1 (quadOp X)) =
        ((Real.sqrt Z : ℝ) : ℂ)⁻¹ • matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X) := by
  have hH_herm : (quadOp X).IsHermitian := by
    change (quadOp X)ᴴ = quadOp X; unfold quadOp
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    have hsc : star ((1 : ℂ) / 4) = (1 : ℂ) / 4 := by simp
    rw [hsc]; congr 1
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      (majorana_isHermitian _).eq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro a _
    rw [show star (X a b) = Xᴴ b a from rfl, congrFun (congrFun hXh.eq b) a]
  have hgU_pd : (gibbsUnnorm 1 (quadOp X)).PosDef := by
    have h1 : gibbsUnnorm 1 (quadOp X) = matExp (-quadOp X) := by unfold gibbsUnnorm; simp
    rw [h1, hermitian_matExp_neg_spectral hH_herm]
    let U : Matrix (FockBasis K k₀) (FockBasis K k₀) ℂ := hH_herm.eigenvectorUnitary.1
    have hUU' : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH_herm.eigenvectorUnitary
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by
      change (U * Matrix.diagonal _ * Uᴴ)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      congr 2; ext i j; simp [Matrix.diagonal_apply, ← Complex.ofReal_exp], fun v hv => ?_⟩
    let D : Matrix (FockBasis K k₀) (FockBasis K k₀) ℂ :=
      Matrix.diagonal (fun i => (Real.exp (-hH_herm.eigenvalues i) : ℂ))
    have hD_pd : D.PosDef := by
      rw [Matrix.posDef_diagonal_iff]; intro i; exact Complex.pos_iff.mpr ⟨Real.exp_pos _, rfl⟩
    have hUv_ne : Uᴴ *ᵥ v ≠ 0 := fun h0 => hv (by
      have := congrArg (U *ᵥ ·) h0; rwa [Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec, Matrix.mulVec_zero] at this)
    have hquad : star v ⬝ᵥ ((U * D * Uᴴ) *ᵥ v) = star (Uᴴ *ᵥ v) ⬝ᵥ (D *ᵥ (Uᴴ *ᵥ v)) := by
      calc star v ⬝ᵥ ((U * D * Uᴴ) *ᵥ v)
          = star v ⬝ᵥ (U *ᵥ (D *ᵥ (Uᴴ *ᵥ v))) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (star v ᵥ* U) ⬝ᵥ (D *ᵥ (Uᴴ *ᵥ v)) := Matrix.dotProduct_mulVec _ _ _
        _ = star (Uᴴ *ᵥ v) ⬝ᵥ (D *ᵥ (Uᴴ *ᵥ v)) := by
            conv_lhs => arg 1; rw [← Matrix.conjTranspose_conjTranspose U]
            rw [Matrix.vecMul_conjTranspose, star_star]
    change 0 < star v ⬝ᵥ ((U * D * Uᴴ) *ᵥ v)
    rw [hquad]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp hD_pd).2 hUv_ne
  have hZ_pos : 0 < (gibbsUnnorm 1 (quadOp X)).trace.re ∧ (gibbsUnnorm 1 (quadOp X)).trace.im = 0 := by
    have hdiag : ∀ σ : FockBasis K k₀,
        0 < (gibbsUnnorm 1 (quadOp X) σ σ).re ∧ (gibbsUnnorm 1 (quadOp X) σ σ).im = 0 := fun σ => by
      have he : (Pi.single σ (1 : ℂ) : FockBasis K k₀ → ℂ) ≠ 0 := fun h0 => by have := congrFun h0 σ; simp at this
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hgU_pd).2 he
      have hval : star (Pi.single σ (1 : ℂ)) ⬝ᵥ (gibbsUnnorm 1 (quadOp X) *ᵥ Pi.single σ (1 : ℂ)) =
          gibbsUnnorm 1 (quadOp X) σ σ := by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hval, Complex.pos_iff] at hpos; exact ⟨hpos.1, hpos.2.symm⟩
    have hσ₀ : FockBasis K k₀ := fun _ => false
    refine ⟨?_, ?_⟩
    · simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      exact lt_of_lt_of_le (hdiag hσ₀).1 (Finset.single_le_sum (f := fun σ => (gibbsUnnorm 1 (quadOp X) σ σ).re)
        (fun σ _ => le_of_lt (hdiag σ).1) (Finset.mem_univ hσ₀))
    · simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
      exact Finset.sum_eq_zero fun σ _ => (hdiag σ).2
  let Z : ℝ := (gibbsUnnorm 1 (quadOp X)).trace.re
  have hZ_eq : (gibbsUnnorm 1 (quadOp X)).trace = (Z : ℂ) := Complex.ext rfl hZ_pos.2
  refine ⟨Z, hZ_pos.1, ?_⟩
  let S : ClOp K k₀ := ((Real.sqrt Z : ℝ) : ℂ)⁻¹ • matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X)
  have hS_sq : S * S = gibbsState 1 (quadOp X) := by
    have hc : Commute (((-(1 : ℝ) / 2) : ℂ) • quadOp X) (((-(1 : ℝ) / 2) : ℂ) • quadOp X) := Commute.refl _
    have hsum : (((-(1 : ℝ) / 2) : ℂ) • quadOp X) + (((-(1 : ℝ) / 2) : ℂ) • quadOp X) = -quadOp X := by
      rw [← add_smul]; norm_num
    have hsc : ((Real.sqrt Z : ℝ) : ℂ)⁻¹ * ((Real.sqrt Z : ℝ) : ℂ)⁻¹ = ((gibbsUnnorm 1 (quadOp X)).trace)⁻¹ := by
      rw [hZ_eq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hZ_pos.1)]
    simp only [S, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsc]
    unfold gibbsState gibbsUnnorm matExp; rw [← Matrix.exp_add_of_commute _ _ hc, hsum]; simp
  have hS_psd : S.PosSemidef := by
    have hE_psd : (matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X)).PosSemidef := by
      have harg : (((1 : ℝ) / 2 : ℂ) • quadOp X).IsHermitian := by
        change (((1 : ℝ) / 2 : ℂ) • quadOp X)ᴴ = _; rw [Matrix.conjTranspose_smul, hH_herm.eq]; simp
      have hneg : (((-(1 : ℝ) / 2) : ℂ) • quadOp X) = -(((1 : ℝ) / 2 : ℂ) • quadOp X) := by
        rw [← neg_smul]; congr 1; push_cast; ring
      rw [hneg, hermitian_matExp_neg_spectral harg]
      let U : Matrix (FockBasis K k₀) (FockBasis K k₀) ℂ := harg.eigenvectorUnitary.1
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by
        change (U * Matrix.diagonal _ * Uᴴ)ᴴ = _
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
        congr 2; ext i j; simp [Matrix.diagonal_apply, ← Complex.ofReal_exp], fun v => ?_⟩
      let D : Matrix (FockBasis K k₀) (FockBasis K k₀) ℂ :=
        Matrix.diagonal (fun i => (Real.exp (-harg.eigenvalues i) : ℂ))
      have hD : D.PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]; intro i; exact Complex.nonneg_iff.mpr ⟨le_of_lt (Real.exp_pos _), rfl⟩
      have hquad : star v ⬝ᵥ ((U * D * Uᴴ) *ᵥ v) = star (Uᴴ *ᵥ v) ⬝ᵥ (D *ᵥ (Uᴴ *ᵥ v)) := by
        calc star v ⬝ᵥ ((U * D * Uᴴ) *ᵥ v)
            = star v ⬝ᵥ (U *ᵥ (D *ᵥ (Uᴴ *ᵥ v))) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = (star v ᵥ* U) ⬝ᵥ (D *ᵥ (Uᴴ *ᵥ v)) := Matrix.dotProduct_mulVec _ _ _
          _ = star (Uᴴ *ᵥ v) ⬝ᵥ (D *ᵥ (Uᴴ *ᵥ v)) := by
              conv_lhs => arg 1; rw [← Matrix.conjTranspose_conjTranspose U]
              rw [Matrix.vecMul_conjTranspose, star_star]
      change 0 ≤ star v ⬝ᵥ ((U * D * Uᴴ) *ᵥ v)
      rw [hquad]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hD).2 (Uᴴ *ᵥ v)
    exact hE_psd.smul (by rw [← Complex.ofReal_inv, Complex.nonneg_iff]; exact ⟨inv_nonneg.mpr (Real.sqrt_nonneg Z), rfl⟩)
  exact (CFC.sqrt_eq_iff (gibbsState 1 (quadOp X)) S (gaussian_wick_theorem hXh hXs).1.posSemidef.nonneg hS_psd.nonneg).mpr hS_sq

/-- Operator norm bound for a block-diagonal matrix `blockDiagContacts hKsub G_Ki`. -/
private lemma blockDiagContacts_opNorm_le {p k₀ : ℕ} {Ki : Fin p → Finset Site}
    (hDisj : ∀ i j : Fin p, i ≠ j → Disjoint (Ki i) (Ki j))
    (Gi : (i : Fin p) → Matrix (MajoranaIdx (Ki i) k₀) (MajoranaIdx (Ki i) k₀) ℂ)
    {a : ℝ} (ha0 : 0 ≤ a) (hGi : ∀ i, opNorm (Gi i) ≤ a) :
    let K : Finset Site := Finset.univ.biUnion Ki
    have hKsub : ∀ i : Fin p, Ki i ⊆ K := fun i _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
    opNorm (blockDiagContacts hKsub Gi) ≤ a := by
  intro K hKsub
  let G₀ := blockDiagContacts hKsub Gi
  change ‖G₀‖ ≤ a; rw [Matrix.l2_opNorm_def]
  have hnorm_bound : ∀ x : EuclideanSpace ℂ (MajoranaIdx K k₀),
      ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) G₀) x‖ ≤ a * ‖x‖ := by
    intro x
    let y := ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) G₀) x
    have hy_ofLp : ∀ u, y.ofLp u = (G₀ *ᵥ x.ofLp) u := fun _ => rfl
    have hsq : ‖y‖ ^ 2 ≤ (a * ‖x‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hpart : ∀ (f : MajoranaIdx K k₀ → ℝ),
          ∑ u : MajoranaIdx K k₀, f u = ∑ i : Fin p, ∑ u : MajoranaIdx (Ki i) k₀, f (liftMode (hKsub i) u) := by
        intro f
        let emb : (i : Fin p) → MajoranaIdx (Ki i) k₀ ↪ MajoranaIdx K k₀ :=
          fun i => ⟨liftMode (hKsub i), liftMode_inj (hKsub i)⟩
        have huniv : (Finset.univ : Finset (MajoranaIdx K k₀)) =
            Finset.univ.biUnion (fun i : Fin p => Finset.univ.image (emb i)) := by
          ext u; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_image, true_iff, true_and]
          rcases Finset.mem_biUnion.mp u.1.1.2 with ⟨i, _, hui⟩
          exact ⟨i, ((⟨u.1.1.1, hui⟩, u.1.2), u.2), rfl⟩
        have hdisj_img : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin p)) : Set (Fin p))
            (fun i => Finset.univ.image (emb i)) := by
          intro i _ j _ hij
          change Disjoint (Finset.univ.image (emb i)) (Finset.univ.image (emb j))
          rw [Finset.disjoint_left]; intro u hu1 hu2
          rcases Finset.mem_image.mp hu1 with ⟨u₁, _, rfl⟩
          rcases Finset.mem_image.mp hu2 with ⟨u₂, _, heq⟩
          have hsite : u₂.1.1.1 = u₁.1.1.1 := congrArg (fun z : MajoranaIdx K k₀ => z.1.1.1) heq
          exact Finset.disjoint_left.mp (hDisj i j hij) u₁.1.1.2 (hsite ▸ u₂.1.1.2)
        conv_lhs => rw [huniv]
        rw [Finset.sum_biUnion hdisj_img]
        apply Finset.sum_congr rfl; intro i _
        exact Finset.sum_image (fun _ _ _ _ h => (emb i).injective h)
      rw [hpart, hpart, Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      let xi : EuclideanSpace ℂ (MajoranaIdx (Ki i) k₀) :=
        (WithLp.equiv 2 _).symm (fun u => x.ofLp (liftMode (hKsub i) u))
      have hmul_eq : ∀ u : MajoranaIdx (Ki i) k₀,
          (G₀ *ᵥ x.ofLp) (liftMode (hKsub i) u) = (Gi i *ᵥ xi.ofLp) u := by
        intro u
        simp only [Matrix.mulVec, dotProduct]
        have hpartC : ∀ (f : MajoranaIdx K k₀ → ℂ),
            ∑ v : MajoranaIdx K k₀, f v = ∑ j : Fin p, ∑ v : MajoranaIdx (Ki j) k₀, f (liftMode (hKsub j) v) := by
          intro f
          let emb : (j : Fin p) → MajoranaIdx (Ki j) k₀ ↪ MajoranaIdx K k₀ :=
            fun j => ⟨liftMode (hKsub j), liftMode_inj (hKsub j)⟩
          have huniv : (Finset.univ : Finset (MajoranaIdx K k₀)) =
              Finset.univ.biUnion (fun j : Fin p => Finset.univ.image (emb j)) := by
            ext w; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_image, true_iff, true_and]
            rcases Finset.mem_biUnion.mp w.1.1.2 with ⟨j, _, hwj⟩
            exact ⟨j, ((⟨w.1.1.1, hwj⟩, w.1.2), w.2), rfl⟩
          have hdisj_img : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin p)) : Set (Fin p))
              (fun j => Finset.univ.image (emb j)) := by
            intro j₁ _ j₂ _ hij
            change Disjoint (Finset.univ.image (emb j₁)) (Finset.univ.image (emb j₂))
            rw [Finset.disjoint_left]; intro w hw1 hw2
            rcases Finset.mem_image.mp hw1 with ⟨u₁, _, rfl⟩
            rcases Finset.mem_image.mp hw2 with ⟨u₂, _, heq⟩
            have hsite : u₂.1.1.1 = u₁.1.1.1 := congrArg (fun z : MajoranaIdx K k₀ => z.1.1.1) heq
            exact Finset.disjoint_left.mp (hDisj j₁ j₂ hij) u₁.1.1.2 (hsite ▸ u₂.1.1.2)
          conv_lhs => rw [huniv]
          rw [Finset.sum_biUnion hdisj_img]
          apply Finset.sum_congr rfl; intro j _
          exact Finset.sum_image (fun _ _ _ _ h => (emb j).injective h)
        rw [hpartC, Finset.sum_eq_single i]
        · apply Finset.sum_congr rfl; intro v _
          simp only [G₀, blockDiagContacts_apply_same hKsub hDisj]; rfl
        · intro j _ hji
          apply Finset.sum_eq_zero; intro v _
          simp only [G₀, blockDiagContacts_apply_diff hKsub hDisj _ i j (Ne.symm hji), zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      let yi := (Matrix.toEuclideanLin (Gi i)).toContinuousLinearMap xi
      have hyi_ofLp : ∀ u, yi.ofLp u = (Gi i *ᵥ xi.ofLp) u := fun _ => rfl
      have hnorm_i : ‖yi‖ ≤ ‖(Matrix.toEuclideanLin (Gi i)).toContinuousLinearMap‖ * ‖xi‖ :=
        ContinuousLinearMap.le_opNorm _ xi
      have hop_i : ‖(Matrix.toEuclideanLin (Gi i)).toContinuousLinearMap‖ ≤ a := by
        have := hGi i; change ‖Gi i‖ ≤ a at this; rwa [Matrix.l2_opNorm_def] at this
      have hle_i : ‖yi‖ ^ 2 ≤ a ^ 2 * ‖xi‖ ^ 2 := by
        have h1 : ‖yi‖ ≤ a * ‖xi‖ := le_trans hnorm_i (mul_le_mul_of_nonneg_right hop_i (norm_nonneg xi))
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rwa [mul_pow] at h2
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hle_i
      have hxi_ofLp : ∀ u, xi.ofLp u = x.ofLp (liftMode (hKsub i) u) := fun _ => rfl
      simp_rw [hy_ofLp, hmul_eq, ← hyi_ofLp, ← hxi_ofLp]
      exact hle_i
    nlinarith [norm_nonneg y, mul_nonneg ha0 (norm_nonneg x)]
  exact ContinuousLinearMap.opNorm_le_bound _ ha0 hnorm_bound

/-- `twoAtanhMat` commutes with `blockDiagContacts`. -/
private lemma twoAtanhMat_blockDiagContacts {p k₀ : ℕ} {Ki : Fin p → Finset Site}
    (hDisj : ∀ i j : Fin p, i ≠ j → Disjoint (Ki i) (Ki j))
    (Gi : (i : Fin p) → Matrix (MajoranaIdx (Ki i) k₀) (MajoranaIdx (Ki i) k₀) ℂ)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hGi : ∀ i, opNorm (Gi i) ≤ a) :
    let K : Finset Site := Finset.univ.biUnion Ki
    have hKsub : ∀ i : Fin p, Ki i ⊆ K := fun i _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
    blockDiagContacts hKsub (fun i => twoAtanhMat (Gi i)) = twoAtanhMat (blockDiagContacts hKsub Gi) := by
  intro K hKsub
  let G₀ := blockDiagContacts hKsub Gi
  have hG₀_norm : opNorm G₀ ≤ a := blockDiagContacts_opNorm_le hDisj Gi ha0 hGi
  have hsumG₀ : Summable (fun n : ℕ => (((2 * n + 1 : ℕ) : ℂ)⁻¹) • G₀ ^ (2 * n + 1)) := by
    have hgeom : Summable (fun n : ℕ => a ^ (2 * n + 1)) := by
      simpa [pow_succ, pow_mul] using (summable_geometric_of_lt_one (sq_nonneg a) (by nlinarith)).mul_right a
    refine Summable.of_norm_bounded hgeom fun n => ?_
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hinv1 : (((2 * n + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * n + 1))
    exact le_trans (mul_le_mul hinv1 (le_trans (opNorm_pow_le_d G₀ _) (pow_le_pow_left₀ (opNorm_nonneg _) hG₀_norm _))
      (norm_nonneg _) zero_le_one) (by rw [one_mul])
  ext u v
  rcases Finset.mem_biUnion.mp u.1.1.2 with ⟨i, _, hui⟩
  rcases Finset.mem_biUnion.mp v.1.1.2 with ⟨j, _, hvj⟩
  let u' : MajoranaIdx (Ki i) k₀ := ((⟨u.1.1.1, hui⟩, u.1.2), u.2)
  let v' : MajoranaIdx (Ki j) k₀ := ((⟨v.1.1.1, hvj⟩, v.1.2), v.2)
  change blockDiagContacts hKsub (fun l => twoAtanhMat (Gi l)) (liftMode (hKsub i) u') (liftMode (hKsub j) v') =
    (twoAtanhMat G₀) (liftMode (hKsub i) u') (liftMode (hKsub j) v')
  let φ : Matrix (MajoranaIdx K k₀) _ ℂ →+ ℂ :=
    ⟨⟨fun B => B (liftMode (hKsub i) u') (liftMode (hKsub j) v'), rfl⟩, fun _ _ => rfl⟩
  simp only [twoAtanhMat, Matrix.smul_apply, smul_eq_mul]
  rw [show (∑' n : ℕ, (((2 * n + 1 : ℕ) : ℂ)⁻¹) • G₀ ^ (2 * n + 1)) (liftMode (hKsub i) u') (liftMode (hKsub j) v') =
      ∑' n : ℕ, ((((2 * n + 1 : ℕ) : ℂ)⁻¹) • G₀ ^ (2 * n + 1)) (liftMode (hKsub i) u') (liftMode (hKsub j) v') from
    (hsumG₀.hasSum.map φ (continuous_mat_entry _ _)).tsum_eq.symm]
  by_cases hij : i = j
  · subst hij
    rw [blockDiagContacts_apply_same hKsub hDisj]
    simp only [twoAtanhMat, Matrix.smul_apply, smul_eq_mul]; congr 1
    have hsumGi : Summable (fun n : ℕ => (((2 * n + 1 : ℕ) : ℂ)⁻¹) • Gi i ^ (2 * n + 1)) := by
      have hgeom : Summable (fun n : ℕ => a ^ (2 * n + 1)) := by
        simpa [pow_succ, pow_mul] using (summable_geometric_of_lt_one (sq_nonneg a) (by nlinarith)).mul_right a
      refine Summable.of_norm_bounded hgeom fun n => ?_
      rw [norm_smul, norm_inv, Complex.norm_natCast]
      have hinv1 : (((2 * n + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * n + 1))
      exact le_trans (mul_le_mul hinv1 (le_trans (opNorm_pow_le_d _ _) (pow_le_pow_left₀ (opNorm_nonneg _) (hGi i) _))
        (norm_nonneg _) zero_le_one) (by rw [one_mul])
    let φi : Matrix (MajoranaIdx (Ki i) k₀) _ ℂ →+ ℂ := ⟨⟨fun B => B u' v', rfl⟩, fun _ _ => rfl⟩
    rw [show (∑' n : ℕ, (((2 * n + 1 : ℕ) : ℂ)⁻¹) • Gi i ^ (2 * n + 1)) u' v' =
        ∑' n : ℕ, ((((2 * n + 1 : ℕ) : ℂ)⁻¹) • Gi i ^ (2 * n + 1)) u' v' from
      (hsumGi.hasSum.map φi (continuous_mat_entry _ _)).tsum_eq.symm]
    refine tsum_congr fun n => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, G₀, blockDiagContacts_pow hDisj Gi (2 * n + 1),
      blockDiagContacts_apply_same hKsub hDisj]
  · rw [blockDiagContacts_apply_diff hKsub hDisj _ i j hij]
    symm; rw [mul_eq_zero]; right
    have h0 : ∀ n : ℕ, ((((2 * n + 1 : ℕ) : ℂ)⁻¹) • G₀ ^ (2 * n + 1)) (liftMode (hKsub i) u') (liftMode (hKsub j) v') = 0 := fun n => by
      simp only [Matrix.smul_apply, smul_eq_mul, G₀,
        blockDiagContacts_pow hDisj Gi (2 * n + 1),
        blockDiagContacts_apply_diff hKsub hDisj _ i j hij, mul_zero]
    simp_rw [h0]; exact tsum_zero

/-- Lift `entryL1 ΔG` to `entryL1 (twoAtanhMat G_KK - twoAtanhMat G₀)`. -/
private lemma entryL1_deltaX_le {K : Finset Site} {k₀ : ℕ}
    {G_KK G₀ : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ}
    {a α₂ L_α₂ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hL0 : 0 ≤ L_α₂)
    (hGKK_norm : opNorm G_KK ≤ a) (hG₀_norm : opNorm G₀ ≤ a) (hG₀_herm : G₀.IsHermitian)
    (hGKK_col : ∀ n : ℕ, ∀ w : MajoranaIdx K k₀, ∑ u, ‖(G_KK ^ n) u w‖ ≤ L_α₂ * ((1 + a) / 2) ^ n)
    (hG₀_col : ∀ n : ℕ, ∀ w : MajoranaIdx K k₀, ∑ u, ‖(G₀ ^ n) u w‖ ≤ L_α₂ * ((1 + a) / 2) ^ n) :
    entryL1_63 (twoAtanhMat G_KK - twoAtanhMat G₀) ≤
      (2 * L_α₂ ^ 2 / (1 - ((1 + a) / 2) ^ 2)) * entryL1_63 (G_KK - G₀) := by
  let r_a : ℝ := (1 + a) / 2
  have hra0 : 0 ≤ r_a := by positivity
  have hra1 : r_a < 1 := by simp only [r_a]; linarith
  let ΔG := G_KK - G₀
  have hG₀_row : ∀ n : ℕ, ∀ u : MajoranaIdx K k₀, ∑ w, ‖(G₀ ^ n) u w‖ ≤ L_α₂ * r_a ^ n := fun n u => by
    have hG₀n_herm : (G₀ ^ n).IsHermitian := by
      change (G₀ ^ n)ᴴ = G₀ ^ n; rw [Matrix.conjTranspose_pow, hG₀_herm.eq]
    calc ∑ w, ‖(G₀ ^ n) u w‖
        = ∑ w, ‖(G₀ ^ n) w u‖ := Finset.sum_congr rfl fun w _ => by
            have h := congrFun (congrFun hG₀n_herm.eq u) w; rw [← h, Matrix.conjTranspose_apply, norm_star]
      _ ≤ L_α₂ * r_a ^ n := hG₀_col n u
  have hpow_diff : ∀ m : ℕ, G_KK ^ (m + 1) - G₀ ^ (m + 1) =
      ∑ j ∈ Finset.range (m + 1), G_KK ^ j * ΔG * G₀ ^ (m - j) := by
    intro m; induction m with
    | zero => simp [ΔG]
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Matrix.mul_one]
      have hstep : G_KK ^ (m + 2) - G₀ ^ (m + 2) = (G_KK ^ (m + 1) - G₀ ^ (m + 1)) * G₀ + G_KK ^ (m + 1) * ΔG := by
        simp only [ΔG, pow_succ, Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [hstep, ih, Finset.sum_mul]; congr 1
      apply Finset.sum_congr rfl; intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Matrix.mul_assoc, ← pow_succ, show m + 1 - j = (m - j) + 1 by omega]
  have hpow_l1 : ∀ m : ℕ, entryL1_63 (G_KK ^ (m + 1) - G₀ ^ (m + 1)) ≤
      ((m + 1 : ℕ) : ℝ) * L_α₂ ^ 2 * r_a ^ m * entryL1_63 ΔG := by
    intro m; rw [hpow_diff m]
    have htri : entryL1_63 (∑ j ∈ Finset.range (m + 1), G_KK ^ j * ΔG * G₀ ^ (m - j)) ≤
        ∑ j ∈ Finset.range (m + 1), entryL1_63 (G_KK ^ j * ΔG * G₀ ^ (m - j)) := by
      unfold entryL1_63
      calc ∑ u, ∑ v, ‖(∑ j ∈ Finset.range (m + 1), G_KK ^ j * ΔG * G₀ ^ (m - j)) u v‖
          ≤ ∑ u, ∑ v, ∑ j ∈ Finset.range (m + 1), ‖(G_KK ^ j * ΔG * G₀ ^ (m - j)) u v‖ :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by simp only [Matrix.sum_apply]; exact norm_sum_le _ _
        _ = ∑ j ∈ Finset.range (m + 1), ∑ u, ∑ v, ‖(G_KK ^ j * ΔG * G₀ ^ (m - j)) u v‖ := by
            conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
    calc entryL1_63 (∑ j ∈ Finset.range (m + 1), G_KK ^ j * ΔG * G₀ ^ (m - j))
        ≤ ∑ j ∈ Finset.range (m + 1), entryL1_63 (G_KK ^ j * ΔG * G₀ ^ (m - j)) := htri
      _ ≤ ∑ j ∈ Finset.range (m + 1), (L_α₂ * r_a ^ j) * entryL1_63 ΔG * (L_α₂ * r_a ^ (m - j)) :=
          Finset.sum_le_sum fun j _ =>
            entryL1_mul_col_row (G_KK ^ j) ΔG (G₀ ^ (m - j)) (by positivity) (by positivity)
              (hGKK_col j) (hG₀_row (m - j))
      _ = ∑ _j ∈ Finset.range (m + 1), (L_α₂ ^ 2 * r_a ^ m * entryL1_63 ΔG) := by
          apply Finset.sum_congr rfl; intro j hj
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hrp : r_a ^ j * r_a ^ (m - j) = r_a ^ m := by rw [← pow_add, Nat.add_sub_of_le hjm]
          calc (L_α₂ * r_a ^ j) * entryL1_63 ΔG * (L_α₂ * r_a ^ (m - j))
              = L_α₂ ^ 2 * (r_a ^ j * r_a ^ (m - j)) * entryL1_63 ΔG := by ring
            _ = L_α₂ ^ 2 * r_a ^ m * entryL1_63 ΔG := by rw [hrp]
      _ = ((m + 1 : ℕ) : ℝ) * L_α₂ ^ 2 * r_a ^ m * entryL1_63 ΔG := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hsum_of : ∀ (G : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ), opNorm G ≤ a →
      Summable (fun n : ℕ => (((2 * n + 1 : ℕ) : ℂ)⁻¹) • G ^ (2 * n + 1)) := fun G hGn => by
    have hgeom : Summable (fun n : ℕ => a ^ (2 * n + 1)) := by
      simpa [pow_succ, pow_mul] using (summable_geometric_of_lt_one (sq_nonneg a) (by nlinarith)).mul_right a
    refine Summable.of_norm_bounded hgeom fun n => ?_
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hinv1 : (((2 * n + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * n + 1))
    exact le_trans (mul_le_mul hinv1 (le_trans (opNorm_pow_le_d G _) (pow_le_pow_left₀ (opNorm_nonneg _) hGn _))
      (norm_nonneg _) zero_le_one) (by rw [one_mul])
  have hsum1 := hsum_of G_KK hGKK_norm
  have hsum2 := hsum_of G₀ hG₀_norm
  have hΔX_ser : twoAtanhMat G_KK - twoAtanhMat G₀ =
      (2 : ℂ) • ∑' n : ℕ, (((2 * n + 1 : ℕ) : ℂ)⁻¹) • (G_KK ^ (2 * n + 1) - G₀ ^ (2 * n + 1)) := by
    simp only [twoAtanhMat, ← smul_sub]; congr 1
    rw [← hsum1.tsum_sub hsum2]; refine tsum_congr fun n => by rw [smul_sub]
  have hsumD : Summable (fun n : ℕ => (((2 * n + 1 : ℕ) : ℂ)⁻¹) • (G_KK ^ (2 * n + 1) - G₀ ^ (2 * n + 1))) :=
    (hsum1.sub hsum2).congr fun n => by rw [smul_sub]
  have hsum_e : ∀ u v : MajoranaIdx K k₀,
      Summable (fun n : ℕ => ‖((((2 * n + 1 : ℕ) : ℂ)⁻¹) • (G_KK ^ (2 * n + 1) - G₀ ^ (2 * n + 1))) u v‖) := fun u v => by
    let φ : Matrix (MajoranaIdx K k₀) _ ℂ →+ ℂ := ⟨⟨fun B => B u v, rfl⟩, fun _ _ => rfl⟩
    exact (hsumD.hasSum.map φ (continuous_mat_entry u v)).summable.norm
  have hterm_l1 : ∀ n : ℕ,
      entryL1_63 ((((2 * n + 1 : ℕ) : ℂ)⁻¹) • (G_KK ^ (2 * n + 1) - G₀ ^ (2 * n + 1))) ≤
        (L_α₂ ^ 2 * entryL1_63 ΔG) * (r_a ^ 2) ^ n := fun n => by
    have hsmul : entryL1_63 ((((2 * n + 1 : ℕ) : ℂ)⁻¹) • (G_KK ^ (2 * n + 1) - G₀ ^ (2 * n + 1))) =
        (((2 * n + 1 : ℕ) : ℝ))⁻¹ * entryL1_63 (G_KK ^ (2 * n + 1) - G₀ ^ (2 * n + 1)) := by
      unfold entryL1_63
      simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast, ← Finset.mul_sum]
    rw [hsmul]
    have hne : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (((2 * n + 1 : ℕ) : ℝ))⁻¹ * entryL1_63 (G_KK ^ (2 * n + 1) - G₀ ^ (2 * n + 1))
        ≤ (((2 * n + 1 : ℕ) : ℝ))⁻¹ * (((2 * n + 1 : ℕ) : ℝ) * L_α₂ ^ 2 * r_a ^ (2 * n) * entryL1_63 ΔG) :=
          mul_le_mul_of_nonneg_left (hpow_l1 (2 * n)) (by positivity)
      _ = (L_α₂ ^ 2 * entryL1_63 ΔG) * (r_a ^ 2) ^ n := by rw [pow_mul]; field_simp [hne]
  have hgeom : Summable (fun n : ℕ => (L_α₂ ^ 2 * entryL1_63 ΔG) * (r_a ^ 2) ^ n) :=
    (summable_geometric_of_lt_one (sq_nonneg r_a) (by nlinarith)).mul_left _
  have hsum_l1 : Summable (fun n : ℕ => entryL1_63 ((((2 * n + 1 : ℕ) : ℂ)⁻¹) • (G_KK ^ (2 * n + 1) - G₀ ^ (2 * n + 1)))) := by
    unfold entryL1_63; exact summable_sum fun u _ => summable_sum fun v _ => hsum_e u v
  have hentry_ΔX : ∀ u v : MajoranaIdx K k₀,
      ‖(twoAtanhMat G_KK - twoAtanhMat G₀) u v‖ ≤
        2 * ∑' n : ℕ, ‖((((2 * n + 1 : ℕ) : ℂ)⁻¹) • (G_KK ^ (2 * n + 1) - G₀ ^ (2 * n + 1))) u v‖ := fun u v => by
    let φ : Matrix (MajoranaIdx K k₀) _ ℂ →+ ℂ := ⟨⟨fun B => B u v, rfl⟩, fun _ _ => rfl⟩
    rw [hΔX_ser, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_ofNat,
      show (∑' n : ℕ, (((2 * n + 1 : ℕ) : ℂ)⁻¹) • (G_KK ^ (2 * n + 1) - G₀ ^ (2 * n + 1))) u v =
        ∑' n : ℕ, ((((2 * n + 1 : ℕ) : ℂ)⁻¹) • (G_KK ^ (2 * n + 1) - G₀ ^ (2 * n + 1))) u v from
        (hsumD.hasSum.map φ (continuous_mat_entry u v)).tsum_eq.symm]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hsum_e u v)) (by norm_num)
  calc entryL1_63 (twoAtanhMat G_KK - twoAtanhMat G₀)
      ≤ ∑ u, ∑ v, 2 * ∑' n : ℕ, ‖((((2 * n + 1 : ℕ) : ℂ)⁻¹) • (G_KK ^ (2 * n + 1) - G₀ ^ (2 * n + 1))) u v‖ :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hentry_ΔX u v
    _ = 2 * ∑' n : ℕ, entryL1_63 ((((2 * n + 1 : ℕ) : ℂ)⁻¹) • (G_KK ^ (2 * n + 1) - G₀ ^ (2 * n + 1))) := by
        simp_rw [← Finset.mul_sum]; congr 1
        have hswap1 : ∀ u, ∑ v, ∑' n : ℕ, ‖((((2 * n + 1 : ℕ) : ℂ)⁻¹) • (G_KK ^ (2 * n + 1) - G₀ ^ (2 * n + 1))) u v‖ =
            ∑' n : ℕ, ∑ v, ‖((((2 * n + 1 : ℕ) : ℂ)⁻¹) • (G_KK ^ (2 * n + 1) - G₀ ^ (2 * n + 1))) u v‖ :=
          fun u => (Summable.tsum_finsetSum (fun v _ => hsum_e u v)).symm
        simp_rw [hswap1]
        exact (Summable.tsum_finsetSum (fun u _ => summable_sum fun v _ => hsum_e u v)).symm
    _ ≤ 2 * ∑' n : ℕ, (L_α₂ ^ 2 * entryL1_63 ΔG) * (r_a ^ 2) ^ n :=
        mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum hterm_l1 hsum_l1 hgeom) (by norm_num)
    _ = (2 * L_α₂ ^ 2 / (1 - r_a ^ 2)) * entryL1_63 ΔG := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg r_a) (by nlinarith), div_eq_mul_inv]; ring

/-- Duhamel `entryL1` path bound along `Xt = (1 - t) X₀ + t X_K`. -/
private lemma entryL1_duhamel_path_le {K : Finset Site} {k₀ : ℕ}
    {X₀ X_K : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ}
    {M_X : ℝ} (hMX0 : 0 ≤ M_X)
    (hX₀_rc : (∀ w, ∑ u, ‖X₀ u w‖ ≤ M_X) ∧ (∀ u, ∑ w, ‖X₀ u w‖ ≤ M_X))
    (hXK_rc : (∀ w, ∑ u, ‖X_K u w‖ ≤ M_X) ∧ (∀ u, ∑ w, ‖X_K u w‖ ≤ M_X))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let Xt := ((1 - t : ℝ) : ℂ) • X₀ + (t : ℂ) • X_K
    let Mt := matExp (((1 : ℝ) / 2 : ℂ) • X₀) * matExp (((-(1 : ℝ) / 2) : ℂ) • Xt)
    entryL1_63 (Mt - 1) ≤ (1 / 2 : ℝ) * Real.exp ((3 / 2 : ℝ) * M_X) * entryL1_63 (X_K - X₀) := by
  intro Xt Mt
  have hXt_rc : (∀ w, ∑ u, ‖Xt u w‖ ≤ M_X) ∧ (∀ u, ∑ w, ‖Xt u w‖ ≤ M_X) := by
    constructor <;> intro a
    · calc ∑ u, ‖Xt u a‖
          ≤ ∑ u, ((1 - t) * ‖X₀ u a‖ + t * ‖X_K u a‖) := Finset.sum_le_sum fun u _ => by
              simp only [Xt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
              calc ‖((1 - t : ℝ) : ℂ) * X₀ u a + (t : ℂ) * X_K u a‖
                  ≤ ‖((1 - t : ℝ) : ℂ) * X₀ u a‖ + ‖(t : ℂ) * X_K u a‖ := norm_add_le _ _
                _ = (1 - t) * ‖X₀ u a‖ + t * ‖X_K u a‖ := by
                    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                      Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
        _ = (1 - t) * (∑ u, ‖X₀ u a‖) + t * (∑ u, ‖X_K u a‖) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (1 - t) * M_X + t * M_X :=
            add_le_add (mul_le_mul_of_nonneg_left (hX₀_rc.1 a) (by linarith [ht.2]))
              (mul_le_mul_of_nonneg_left (hXK_rc.1 a) ht.1)
        _ = M_X := by ring
    · calc ∑ w, ‖Xt a w‖
          ≤ ∑ w, ((1 - t) * ‖X₀ a w‖ + t * ‖X_K a w‖) := Finset.sum_le_sum fun w _ => by
              simp only [Xt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
              calc ‖((1 - t : ℝ) : ℂ) * X₀ a w + (t : ℂ) * X_K a w‖
                  ≤ ‖((1 - t : ℝ) : ℂ) * X₀ a w‖ + ‖(t : ℂ) * X_K a w‖ := norm_add_le _ _
                _ = (1 - t) * ‖X₀ a w‖ + t * ‖X_K a w‖ := by
                    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                      Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
        _ = (1 - t) * (∑ w, ‖X₀ a w‖) + t * (∑ w, ‖X_K a w‖) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (1 - t) * M_X + t * M_X :=
            add_le_add (mul_le_mul_of_nonneg_left (hX₀_rc.2 a) (by linarith [ht.2]))
              (mul_le_mul_of_nonneg_left (hXK_rc.2 a) ht.1)
        _ = M_X := by ring
  have hduh := duhamel_exp_product_sub_one X₀ Xt
  let F : ℝ → Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ := fun s =>
    matExp (((1 : ℝ) / 2 : ℂ) • X₀) * matExp ((-s : ℂ) • X₀) * (Xt - X₀) *
      matExp ((-(1 / 2 - s) : ℂ) • Xt)
  have hF_l1 : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      entryL1_63 (F s) ≤ Real.exp ((3 / 2 : ℝ) * M_X) * entryL1_63 (X_K - X₀) := by
    intro s hs
    have hA_col : ∀ w, ∑ u, ‖(matExp (((1 : ℝ) / 2 : ℂ) • X₀) * matExp ((-s : ℂ) • X₀)) u w‖ ≤ Real.exp M_X := by
      have hc : Commute (((1 : ℝ) / 2 : ℂ) • X₀) ((-s : ℂ) • X₀) := ((Commute.refl X₀).smul_left _).smul_right _
      have hcomb : matExp (((1 : ℝ) / 2 : ℂ) • X₀) * matExp ((-s : ℂ) • X₀) = matExp (((1 / 2 - s : ℝ) : ℂ) • X₀) := by
        unfold matExp; rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul]; congr 2; push_cast; ring
      rw [hcomb]
      have hhs : 0 ≤ (1 : ℝ) / 2 - s := sub_nonneg.mpr hs.2
      refine (col_row_sum_matExp_le _ hMX0 (fun w => ?_) (fun u => ?_)).1
      · simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hhs, ← Finset.mul_sum]
        calc (1 / 2 - s) * ∑ u, ‖X₀ u w‖ ≤ 1 * M_X :=
              mul_le_mul (by linarith [hs.1]) (hX₀_rc.1 w) (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one
          _ = M_X := one_mul _
      · simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hhs, ← Finset.mul_sum]
        calc (1 / 2 - s) * ∑ w, ‖X₀ u w‖ ≤ 1 * M_X :=
              mul_le_mul (by linarith [hs.1]) (hX₀_rc.2 u) (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one
          _ = M_X := one_mul _
    have hB_row : ∀ u, ∑ w, ‖matExp ((-(1 / 2 - s) : ℂ) • Xt) u w‖ ≤ Real.exp ((1 / 2 : ℝ) * M_X) := by
      have hsc : ‖(-((1 : ℂ) / 2 - (s : ℂ)))‖ = 1 / 2 - s := by
        rw [norm_neg, show (1 : ℂ) / 2 - (s : ℂ) = ((1 / 2 - s : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
      refine (col_row_sum_matExp_le _ (by positivity) (fun w => ?_) (fun u => ?_)).2
      · simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, hsc, ← Finset.mul_sum]
        exact mul_le_mul (by linarith [hs.1]) (hXt_rc.1 w) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by norm_num)
      · simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, hsc, ← Finset.mul_sum]
        exact mul_le_mul (by linarith [hs.1]) (hXt_rc.2 u) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by norm_num)
    have hΔt_eq : Xt - X₀ = (t : ℂ) • (X_K - X₀) := by
      simp only [Xt, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]; abel
    have hΔt_l1 : entryL1_63 (Xt - X₀) ≤ entryL1_63 (X_K - X₀) := by
      rw [hΔt_eq]; unfold entryL1_63
      simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ht.1, ← Finset.mul_sum]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) ht.2
    calc entryL1_63 (F s)
        ≤ Real.exp M_X * entryL1_63 (Xt - X₀) * Real.exp ((1 / 2 : ℝ) * M_X) :=
          entryL1_mul_col_row _ _ _ (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)) hA_col hB_row
      _ ≤ Real.exp M_X * entryL1_63 (X_K - X₀) * Real.exp ((1 / 2 : ℝ) * M_X) := by gcongr
      _ = Real.exp ((3 / 2 : ℝ) * M_X) * entryL1_63 (X_K - X₀) := by
          rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
  have hF_cont : Continuous F := by
    have hc1 : Continuous (fun s : ℝ => matExp ((-s : ℂ) • X₀)) :=
      continuous_matExp.comp ((Complex.continuous_ofReal.neg).smul continuous_const)
    have hc2 : Continuous (fun s : ℝ => matExp ((-(1 / 2 - s) : ℂ) • Xt)) :=
      continuous_matExp.comp (((continuous_const.sub Complex.continuous_ofReal).neg).smul continuous_const)
    exact ((continuous_const.mul hc1).mul continuous_const).mul hc2
  have hentry_int : ∀ u v : MajoranaIdx K k₀, ‖(Mt - 1) u v‖ ≤ ∫ s in (0 : ℝ)..(1 / 2 : ℝ), ‖F s u v‖ := fun u v => by
    let ev : Matrix (MajoranaIdx K k₀) _ ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun B => B u v, map_add' := fun _ _ => rfl, map_smul' := fun r B => by simp [Complex.real_smul] }
    have hev_int : ev (∫ s in (0 : ℝ)..(1 / 2 : ℝ), F s) = ∫ s in (0 : ℝ)..(1 / 2 : ℝ), F s u v :=
      (ev.intervalIntegral_comp_comm (hF_cont.intervalIntegrable 0 (1 / 2))).symm
    change ‖ev (Mt - 1)‖ ≤ _
    rw [hduh, map_neg, norm_neg, hev_int]
    exact intervalIntegral.norm_integral_le_integral_norm (by norm_num)
  have hcont_uv : ∀ u v, Continuous (fun s : ℝ => ‖F s u v‖) := fun u v =>
    ((continuous_mat_entry u v).comp hF_cont).norm
  have hint_sum : ∀ {ι : Type} (S : Finset ι) (g : ι → ℝ → ℝ),
      (∀ i ∈ S, Continuous (g i)) →
      ∑ i ∈ S, ∫ s in (0 : ℝ)..(1 / 2 : ℝ), g i s = ∫ s in (0 : ℝ)..(1 / 2 : ℝ), ∑ i ∈ S, g i s := by
    intro ι S g hg
    induction S using Finset.induction_on with
    | empty => simp [intervalIntegral.integral_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))]
      simp_rw [Finset.sum_insert ha]
      exact (intervalIntegral.integral_add ((hg a (Finset.mem_insert_self a s)).intervalIntegrable 0 (1 / 2))
        ((continuous_sum_aux s g fun i hi => hg i (Finset.mem_insert_of_mem hi)).intervalIntegrable 0 (1 / 2))).symm
  have hinner : ∀ u, ∑ v, ∫ s in (0 : ℝ)..(1 / 2 : ℝ), ‖F s u v‖ =
      ∫ s in (0 : ℝ)..(1 / 2 : ℝ), ∑ v, ‖F s u v‖ :=
    fun u => hint_sum Finset.univ (fun v s => ‖F s u v‖) (fun v _ => hcont_uv u v)
  calc entryL1_63 (Mt - 1)
      ≤ ∑ u, ∑ v, ∫ s in (0 : ℝ)..(1 / 2 : ℝ), ‖F s u v‖ :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hentry_int u v
    _ = ∫ s in (0 : ℝ)..(1 / 2 : ℝ), entryL1_63 (F s) := by
        simp_rw [hinner]
        exact hint_sum Finset.univ (fun u s => ∑ v, ‖F s u v‖)
          (fun u _ => continuous_sum_aux Finset.univ (fun v s => ‖F s u v‖) fun v _ => hcont_uv u v)
    _ ≤ ∫ _s in (0 : ℝ)..(1 / 2 : ℝ), (Real.exp ((3 / 2 : ℝ) * M_X) * entryL1_63 (X_K - X₀)) :=
        intervalIntegral.integral_mono_on (by norm_num)
          ((continuous_sum_aux _ _ fun u _ => continuous_sum_aux _ _ fun v _ => hcont_uv u v).intervalIntegrable 0 (1 / 2))
          intervalIntegrable_const hF_l1
    _ = (1 / 2 : ℝ) * Real.exp ((3 / 2 : ℝ) * M_X) * entryL1_63 (X_K - X₀) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Corner `ℓ₁` bound for `ΔG = G_KK - G₀` using `[GoI, Lemma 2.6]`. -/
private lemma corner_entryL1_deltaG_le
    {k₀ Lx Ly g : ℕ} {H_side C_K C_asp α_dec C_dec C_geom C_tail : ℝ}
    (hCdec_pos : 0 < C_dec) (hCgeom_pos : 0 < C_geom) (hCtail_pos : 0 < C_tail)
    (C : SideAnchoredContacts Lx Ly g H_side C_K C_asp)
    (hDisjC : ∀ i j : Fin C.p, i ≠ j → Disjoint (C.K i) (C.K j))
    (G_KK : Matrix (MajoranaIdx C.union k₀) (MajoranaIdx C.union k₀) ℂ)
    (G_Ki : (i : Fin C.p) → Matrix (MajoranaIdx (C.K i) k₀) (MajoranaIdx (C.K i) k₀) ℂ)
    (hMatch : ∀ (i : Fin C.p) (u v : MajoranaIdx (C.K i) k₀),
      G_KK (liftMode (fun _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩) u)
           (liftMode (fun _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩) v) = G_Ki i u v)
    (hGKK_dec : ∀ u v : MajoranaIdx C.union k₀,
      ‖G_KK u v‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)))
    (hCorner_pair : ∀ (i j : Fin C.p), i ≠ j → ∀ s : ℕ, g ≤ s →
      (((C.K i ×ˢ C.K j).filter fun xy => l1Dist xy.1 xy.2 = s).card : ℝ) ≤ C_geom * (s : ℝ) ^ 3)
    (hTail : ∀ N : ℕ, ∑ s ∈ Finset.Icc g N, (s : ℝ) ^ 3 * Real.exp (-α_dec * (s : ℝ)) ≤
      C_tail * Real.exp (-(α_dec / 2) * (g : ℝ))) :
    let hKsub : ∀ i : Fin C.p, C.K i ⊆ C.union := fun i _ hx =>
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
    entryL1_63 (G_KK - blockDiagContacts hKsub G_Ki) ≤
      (36 * (2 * k₀ : ℝ) ^ 2 * C_dec * C_geom * C_tail) * Real.exp (-(α_dec / 2) * (g : ℝ)) := by
  intro hKsub
  let G₀ := blockDiagContacts hKsub G_Ki
  unfold entryL1_63
  have hpart : ∀ (f : MajoranaIdx C.union k₀ → ℝ),
      ∑ u : MajoranaIdx C.union k₀, f u = ∑ i : Fin C.p, ∑ u : MajoranaIdx (C.K i) k₀, f (liftMode (hKsub i) u) := by
    intro f
    let emb : (i : Fin C.p) → MajoranaIdx (C.K i) k₀ ↪ MajoranaIdx C.union k₀ :=
      fun i => ⟨liftMode (hKsub i), liftMode_inj (hKsub i)⟩
    have huniv : (Finset.univ : Finset (MajoranaIdx C.union k₀)) =
        Finset.univ.biUnion (fun i : Fin C.p => Finset.univ.image (emb i)) := by
      ext u; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_image, true_iff, true_and]
      rcases Finset.mem_biUnion.mp u.1.1.2 with ⟨i, _, hui⟩
      exact ⟨i, ((⟨u.1.1.1, hui⟩, u.1.2), u.2), rfl⟩
    have hdisj_img : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin C.p)) : Set (Fin C.p))
        (fun i => Finset.univ.image (emb i)) := by
      intro i _ j _ hij
      change Disjoint (Finset.univ.image (emb i)) (Finset.univ.image (emb j))
      rw [Finset.disjoint_left]; intro u hu1 hu2
      rcases Finset.mem_image.mp hu1 with ⟨u₁, _, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨u₂, _, heq⟩
      have hsite : u₂.1.1.1 = u₁.1.1.1 := congrArg (fun z : MajoranaIdx C.union k₀ => z.1.1.1) heq
      exact Finset.disjoint_left.mp (hDisjC i j hij) u₁.1.1.2 (hsite ▸ u₂.1.1.2)
    conv_lhs => rw [huniv]
    rw [Finset.sum_biUnion hdisj_img]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_image (fun _ _ _ _ h => (emb i).injective h)
  rw [hpart]
  have hsplit_ij :
      ∑ i : Fin C.p, ∑ u : MajoranaIdx (C.K i) k₀, ∑ v : MajoranaIdx C.union k₀,
        ‖(G_KK - G₀) (liftMode (hKsub i) u) v‖ =
      ∑ i : Fin C.p, ∑ j : Fin C.p, ∑ u : MajoranaIdx (C.K i) k₀, ∑ v : MajoranaIdx (C.K j) k₀,
        ‖(G_KK - G₀) (liftMode (hKsub i) u) (liftMode (hKsub j) v)‖ := by
    apply Finset.sum_congr rfl; intro i _
    conv_lhs => arg 2; ext u; rw [hpart]
    exact Finset.sum_comm
  rw [hsplit_ij]
  have hpair : ∀ i j : Fin C.p,
      ∑ u : MajoranaIdx (C.K i) k₀, ∑ v : MajoranaIdx (C.K j) k₀,
        ‖(G_KK - G₀) (liftMode (hKsub i) u) (liftMode (hKsub j) v)‖ ≤
      (2 * k₀ : ℝ) ^ 2 * C_dec * C_geom * C_tail * Real.exp (-(α_dec / 2) * (g : ℝ)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h0 : ∀ u v : MajoranaIdx (C.K i) k₀, (G_KK - G₀) (liftMode (hKsub i) u) (liftMode (hKsub i) v) = 0 := by
        intro u v; simp only [Matrix.sub_apply, G₀, blockDiagContacts_apply_same hKsub hDisjC, hMatch i u v, sub_self]
      simp_rw [h0, norm_zero, Finset.sum_const_zero]; positivity
    · let N := ((C.K i) ×ˢ (C.K j)).sup fun xy => l1Dist xy.1 xy.2
      have hmode_site :
          ∑ u : MajoranaIdx (C.K i) k₀, ∑ v : MajoranaIdx (C.K j) k₀,
            ‖(G_KK - G₀) (liftMode (hKsub i) u) (liftMode (hKsub j) v)‖ ≤
          (2 * k₀ : ℝ) ^ 2 * ∑ xy ∈ (C.K i) ×ˢ (C.K j), C_dec * Real.exp (-α_dec * (l1Dist xy.1 xy.2 : ℝ)) := by
        calc ∑ u : MajoranaIdx (C.K i) k₀, ∑ v : MajoranaIdx (C.K j) k₀,
              ‖(G_KK - G₀) (liftMode (hKsub i) u) (liftMode (hKsub j) v)‖
            ≤ ∑ u : MajoranaIdx (C.K i) k₀, ∑ v : MajoranaIdx (C.K j) k₀,
                C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := by
              refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
              simp only [Matrix.sub_apply, G₀, blockDiagContacts_apply_diff hKsub hDisjC _ i j hij, sub_zero]
              exact hGKK_dec (liftMode (hKsub i) u) (liftMode (hKsub j) v)
          _ = (2 * k₀ : ℝ) ^ 2 * ∑ xy ∈ (C.K i) ×ˢ (C.K j), C_dec * Real.exp (-α_dec * (l1Dist xy.1 xy.2 : ℝ)) := by
              rw [Finset.sum_product]
              simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, ← Finset.mul_sum]
              have hcoe : (∑ x : C.K i, ∑ y : C.K j, Real.exp (-α_dec * (l1Dist x.1 y.1 : ℝ))) =
                  ∑ x ∈ C.K i, ∑ y ∈ C.K j, Real.exp (-α_dec * (l1Dist x y : ℝ)) := by
                rw [Finset.sum_coe_sort (C.K i) (fun x => ∑ y : C.K j, Real.exp (-α_dec * (l1Dist x y.1 : ℝ)))]
                apply Finset.sum_congr rfl; intro x _
                exact Finset.sum_coe_sort (C.K j) (fun y => Real.exp (-α_dec * (l1Dist x y : ℝ)))
              rw [hcoe]; ring
      have hfiber :
          ∑ xy ∈ (C.K i) ×ˢ (C.K j), C_dec * Real.exp (-α_dec * (l1Dist xy.1 xy.2 : ℝ)) =
          ∑ s ∈ Finset.Icc g N,
            ((((C.K i) ×ˢ (C.K j)).filter fun xy => l1Dist xy.1 xy.2 = s).card : ℝ) *
              (C_dec * Real.exp (-α_dec * (s : ℝ))) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun xy : Site × Site => l1Dist xy.1 xy.2)
          (t := Finset.Icc g N) (fun xy hxy => by
            rw [Finset.mem_Icc]; rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
            exact ⟨C.hSep i j hij xy.1 hx xy.2 hy, Finset.le_sup (f := fun p : Site × Site => l1Dist p.1 p.2) hxy⟩)]
        apply Finset.sum_congr rfl; intro s _
        have hcongr : ∑ xy ∈ ((C.K i) ×ˢ (C.K j)).filter (fun xy => l1Dist xy.1 xy.2 = s),
            C_dec * Real.exp (-α_dec * (l1Dist xy.1 xy.2 : ℝ)) =
            ∑ _xy ∈ ((C.K i) ×ˢ (C.K j)).filter (fun xy => l1Dist xy.1 xy.2 = s),
              C_dec * Real.exp (-α_dec * (s : ℝ)) :=
          Finset.sum_congr rfl fun xy hxy => by rw [(Finset.mem_filter.mp hxy).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      calc ∑ u : MajoranaIdx (C.K i) k₀, ∑ v : MajoranaIdx (C.K j) k₀,
            ‖(G_KK - G₀) (liftMode (hKsub i) u) (liftMode (hKsub j) v)‖
          ≤ (2 * k₀ : ℝ) ^ 2 * ∑ s ∈ Finset.Icc g N,
              ((((C.K i) ×ˢ (C.K j)).filter fun xy => l1Dist xy.1 xy.2 = s).card : ℝ) *
                (C_dec * Real.exp (-α_dec * (s : ℝ))) := by rw [← hfiber]; exact hmode_site
        _ ≤ (2 * k₀ : ℝ) ^ 2 * ∑ s ∈ Finset.Icc g N, (C_geom * (s : ℝ) ^ 3) * (C_dec * Real.exp (-α_dec * (s : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => ?_) (by positivity)
            exact mul_le_mul_of_nonneg_right (hCorner_pair i j hij s (Finset.mem_Icc.mp hs).1) (by positivity)
        _ = (2 * k₀ : ℝ) ^ 2 * C_dec * C_geom * ∑ s ∈ Finset.Icc g N, (s : ℝ) ^ 3 * Real.exp (-α_dec * (s : ℝ)) := by
            have hfac : ∀ s, (C_geom * (s : ℝ) ^ 3) * (C_dec * Real.exp (-α_dec * (s : ℝ))) =
                (C_dec * C_geom) * ((s : ℝ) ^ 3 * Real.exp (-α_dec * (s : ℝ))) := fun s => by ring
            simp_rw [hfac, ← Finset.mul_sum]; ring
        _ ≤ (2 * k₀ : ℝ) ^ 2 * C_dec * C_geom * (C_tail * Real.exp (-(α_dec / 2) * (g : ℝ))) :=
            mul_le_mul_of_nonneg_left (hTail N) (by positivity)
        _ = (2 * k₀ : ℝ) ^ 2 * C_dec * C_geom * C_tail * Real.exp (-(α_dec / 2) * (g : ℝ)) := by ring
  have hp36 : ((C.p : ℝ) * (C.p : ℝ)) ≤ 36 := by
    have : (C.p : ℝ) ≤ 6 := by exact_mod_cast C.hp_le
    nlinarith
  calc ∑ i : Fin C.p, ∑ j : Fin C.p, ∑ u : MajoranaIdx (C.K i) k₀, ∑ v : MajoranaIdx (C.K j) k₀,
        ‖(G_KK - G₀) (liftMode (hKsub i) u) (liftMode (hKsub j) v)‖
      ≤ ∑ _i : Fin C.p, ∑ _j : Fin C.p, ((2 * k₀ : ℝ) ^ 2 * C_dec * C_geom * C_tail * Real.exp (-(α_dec / 2) * (g : ℝ))) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = ((C.p : ℝ) * (C.p : ℝ)) * ((2 * k₀ : ℝ) ^ 2 * C_dec * C_geom * C_tail * Real.exp (-(α_dec / 2) * (g : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ 36 * ((2 * k₀ : ℝ) ^ 2 * C_dec * C_geom * C_tail * Real.exp (-(α_dec / 2) * (g : ℝ))) :=
        mul_le_mul_of_nonneg_right hp36 (by positivity)
    _ = (36 * (2 * k₀ : ℝ) ^ 2 * C_dec * C_geom * C_tail) * Real.exp (-(α_dec / 2) * (g : ℝ)) := by ring

/-- Basic Hermitian, skew-symmetric, and norm properties of `G_TT = 2(1 + e^{-X_T})⁻¹ - 1`. -/
private lemma G_TT_basic_props {T : Finset Site} {k₀ r : ℕ} {β J lam : ℝ}
    (hβ : 0 < β) (sys : QuadraticMajoranaHam T k₀ r J lam) :
    let A0C := sys.A₀.map Complex.ofReal
    let X_T := (β : ℂ) • (Complex.I • A0C)
    let E_T := matExp (-X_T)
    let W_TT := (2 : ℂ) • (1 + E_T)⁻¹
    let G_TT := W_TT - 1
    G_TT.IsHermitian ∧ G_TTᵀ = -G_TT ∧ opNorm G_TT ≤ Real.tanh (β * J / 2) := by
  intro A0C X_T E_T W_TT G_TT
  have hM0 : 0 ≤ β * J := mul_nonneg (le_of_lt hβ) sys.hJ
  have hA0C_skew : A0Cᵀ = -A0C := by
    ext u v; have h := congrFun (congrFun sys.hSkew u) v
    simp only [A0C, Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply] at h ⊢; exact_mod_cast h
  have hXT_skew : X_Tᵀ = -X_T := by simp only [X_T, Matrix.transpose_smul, hA0C_skew, smul_neg]
  have hXT_herm : X_T.IsHermitian := by
    change X_Tᴴ = X_T; ext u v; have h := congrFun (congrFun hA0C_skew u) v
    simp only [X_T, A0C, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.conj_I]
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    rw [show (sys.A₀ v u : ℂ) = -(sys.A₀ u v : ℂ) from h]; ring
  have hXT_norm : opNorm X_T ≤ β * J := by
    change ‖(β : ℂ) • (Complex.I • A0C)‖ ≤ β * J
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ, Complex.norm_I, one_mul]
    exact mul_le_mul_of_nonneg_left sys.hNorm (le_of_lt hβ)
  have hGTT_herm : G_TT.IsHermitian := by
    have hW := (gaussian_wick_theorem hXT_herm hXT_skew).2.2.2.2.1.isHermitian
    change (W_TT - 1)ᴴ = W_TT - 1; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hW.eq]
  have hGTT_skew : G_TTᵀ = -G_TT := by
    have h1ET_det : IsUnit (1 + E_T).det := (gaussian_wick_theorem hXT_herm hXT_skew).2.2.2.1
    have hET_tr : E_Tᵀ = matExp X_T := by simp only [E_T, matExp_transpose_eq, Matrix.transpose_neg, hXT_skew, neg_neg]
    have hET_mul : E_T * matExp X_T = 1 := by
      have hc : Commute (-X_T) X_T := (Commute.refl X_T).neg_left
      unfold E_T matExp; rw [← Matrix.exp_add_of_commute _ _ hc, neg_add_cancel, NormedSpace.exp_zero]
    have hE_li : matExp X_T * E_T = 1 := by
      have hc : Commute X_T (-X_T) := (Commute.refl X_T).neg_right
      unfold E_T matExp; rw [← Matrix.exp_add_of_commute _ _ hc, add_neg_cancel, NormedSpace.exp_zero]
    have hinv_tr : ((1 + E_T)⁻¹)ᵀ = (1 + E_T)⁻¹ * E_T := by
      have hfac : E_T * (1 + matExp X_T) = 1 + E_T := by rw [Matrix.mul_add, Matrix.mul_one, hET_mul, add_comm]
      have h2 : (1 + matExp X_T) * ((1 + E_T)⁻¹ * E_T) = 1 := by
        calc (1 + matExp X_T) * ((1 + E_T)⁻¹ * E_T)
            = matExp X_T * ((E_T * (1 + matExp X_T)) * ((1 + E_T)⁻¹ * E_T)) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (matExp X_T) E_T, hE_li, Matrix.one_mul]
          _ = matExp X_T * ((1 + E_T) * (1 + E_T)⁻¹ * E_T) := by rw [hfac, Matrix.mul_assoc]
          _ = matExp X_T * E_T := by rw [Matrix.mul_nonsing_inv _ h1ET_det, Matrix.one_mul]
          _ = 1 := hE_li
      have htr_mul : ((1 + E_T)⁻¹)ᵀ * (1 + matExp X_T) = 1 := by
        calc ((1 + E_T)⁻¹)ᵀ * (1 + matExp X_T)
            = ((1 + E_T)⁻¹)ᵀ * (1 + E_T)ᵀ := by rw [Matrix.transpose_add, Matrix.transpose_one, hET_tr]
          _ = ((1 + E_T) * (1 + E_T)⁻¹)ᵀ := (Matrix.transpose_mul _ _).symm
          _ = 1 := by rw [Matrix.mul_nonsing_inv _ h1ET_det, Matrix.transpose_one]
      calc ((1 + E_T)⁻¹)ᵀ = ((1 + E_T)⁻¹)ᵀ * ((1 + matExp X_T) * ((1 + E_T)⁻¹ * E_T)) := by rw [h2, Matrix.mul_one]
        _ = (((1 + E_T)⁻¹)ᵀ * (1 + matExp X_T)) * ((1 + E_T)⁻¹ * E_T) := by rw [Matrix.mul_assoc]
        _ = (1 + E_T)⁻¹ * E_T := by rw [htr_mul, Matrix.one_mul]
    have hW_add : W_TT + W_TTᵀ = (2 : ℂ) • 1 := by
      simp only [W_TT, Matrix.transpose_smul, hinv_tr, ← smul_add]; congr 1
      calc (1 + E_T)⁻¹ + (1 + E_T)⁻¹ * E_T = (1 + E_T)⁻¹ * (1 + E_T) := by rw [Matrix.mul_add, Matrix.mul_one]
        _ = 1 := Matrix.nonsing_inv_mul _ h1ET_det
    exact eq_neg_of_add_eq_zero_right (by
      simp only [G_TT, Matrix.transpose_sub, Matrix.transpose_one]
      have : (W_TT - 1) + (W_TTᵀ - 1) = (W_TT + W_TTᵀ) - (2 : ℂ) • 1 := by rw [two_smul]; abel
      rw [this, hW_add, sub_self])
  exact ⟨hGTT_herm, hGTT_skew, (spectral_opNorm_B0_and_GTT hXT_herm hM0 hXT_norm).2.2⟩

/-- Final assembly of Lemma 6.4: given `entryL1 (G_KK - G₀)` and power decay, lift to
`ΔX = X_K - X₀`, apply Duhamel + principal log + Spin-lift, and identify `(CFC.sqrt ρ_prod)⁻¹ * CFC.sqrt ρK₀`. -/
private lemma lemma_6_3_spin_lift_from_deltaG
    {K : Finset Site} {k₀ g : ℕ}
    {a α_dec C_dec α₂ L_α₂ L_dec M_X c₁ C_Gsum C_Xsum C_Duh C₁ : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hαdec_pos : 0 < α_dec) (hCdec_pos : 0 < C_dec) (hα₂_pos : 0 < α₂)
    (hLα₂_pos : 0 < L_α₂) (hMX_pos : 0 < M_X) (hc₁_pos : 0 < c₁) (hCDuh_pos : 0 < C_Duh)
    (hLα₂_eq : L_α₂ = (2 * k₀ : ℝ) * (2 / (1 - Real.exp (-α₂))) ^ 2)
    (hLdec_eq : L_dec = (2 * k₀ : ℝ) * (2 / (1 - Real.exp (-α_dec))) ^ 2)
    (hMX_eq : M_X = C_dec * L_dec)
    (hCX_eq : C_Xsum = (2 * L_α₂ ^ 2 / (1 - ((1 + a) / 2) ^ 2)) * C_Gsum)
    (hCDuh_eq : C_Duh = (1 / 2 : ℝ) * Real.exp ((3 / 2 : ℝ) * M_X) * C_Xsum)
    (hC₁_ge : 2 * C_Duh ≤ C₁)
    (hg_ge : Real.log (8 * C_Duh + 1) / c₁ ≤ (g : ℝ))
    (G_KK G₀ X_K X₀ : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ)
    (hXK_eq : X_K = twoAtanhMat G_KK) (hX₀_eq : X₀ = twoAtanhMat G₀)
    (hXK_herm : X_K.IsHermitian) (hXK_skew : X_Kᵀ = -X_K)
    (hX₀_herm : X₀.IsHermitian) (hX₀_skew : X₀ᵀ = -X₀)
    (hGKK_norm : opNorm G_KK ≤ a) (hG₀_norm : opNorm G₀ ≤ a) (hG₀_herm : G₀.IsHermitian)
    (hGKK_dec : ∀ u v : MajoranaIdx K k₀, ‖G_KK u v‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)))
    (hG₀_dec : ∀ u v : MajoranaIdx K k₀, ‖G₀ u v‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)))
    (hXK_dec : ∀ u v : MajoranaIdx K k₀, ‖X_K u v‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)))
    (hX₀_dec : ∀ u v : MajoranaIdx K k₀, ‖X₀ u v‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)))
    (hPowDec_K : ∀ (G : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ),
      opNorm G ≤ a →
      (∀ u v : MajoranaIdx K k₀, ‖G u v‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ))) →
      ∀ (u₀ : MajoranaIdx K k₀) (n : ℕ) (v : MajoranaIdx K k₀),
        ‖(G ^ n) v u₀‖ ≤ ((1 + a) / 2) ^ n * Real.exp (-α₂ * (l1Dist v.1.1.1 u₀.1.1.1 : ℝ)))
    (hΔG_l1 : entryL1_63 (G_KK - G₀) ≤ C_Gsum * Real.exp (-c₁ * (g : ℝ))) :
    ∃ (c_L : ℝ) (Y : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ),
      0 < c_L ∧
      (CFC.sqrt (gibbsState 1 (quadOp X₀)))⁻¹ * CFC.sqrt (gibbsState 1 (quadOp X_K)) =
        (c_L : ℂ) • matExp (quadOp Y) ∧
      (∑ u : MajoranaIdx K k₀, ∑ v : MajoranaIdx K k₀, ‖Y u v‖ ≤
        C₁ * Real.exp (-c₁ * (g : ℝ))) := by
  have h1ra : 0 < 1 - ((1 + a) / 2) ^ 2 := by nlinarith
  have hcol_of : ∀ (G : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ),
      opNorm G ≤ a → (∀ u v, ‖G u v‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ))) →
      ∀ (n : ℕ) (w : MajoranaIdx K k₀), ∑ u : MajoranaIdx K k₀, ‖(G ^ n) u w‖ ≤ L_α₂ * ((1 + a) / 2) ^ n := fun G hGn hGd n w => by
    calc ∑ u : MajoranaIdx K k₀, ‖(G ^ n) u w‖
        ≤ ∑ u : MajoranaIdx K k₀, ((1 + a) / 2) ^ n * Real.exp (-α₂ * (l1Dist u.1.1.1 w.1.1.1 : ℝ)) :=
          Finset.sum_le_sum fun u _ => hPowDec_K G hGn hGd w n u
      _ = ((1 + a) / 2) ^ n * ∑ u : MajoranaIdx K k₀, Real.exp (-α₂ * (l1Dist w.1.1.1 u.1.1.1 : ℝ)) := by
          rw [← Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro u _; rw [l1Dist_symm]
      _ ≤ ((1 + a) / 2) ^ n * L_α₂ := by
          rw [hLα₂_eq]
          exact mul_le_mul_of_nonneg_left (sum_exp_neg_l1Dist_majorana_le K k₀ w.1.1.1 hα₂_pos) (by positivity)
      _ = L_α₂ * ((1 + a) / 2) ^ n := mul_comm _ _
  have hΔX_l1 : entryL1_63 (X_K - X₀) ≤ C_Xsum * Real.exp (-c₁ * (g : ℝ)) := by
    rw [hXK_eq, hX₀_eq]
    calc entryL1_63 (twoAtanhMat G_KK - twoAtanhMat G₀)
        ≤ (2 * L_α₂ ^ 2 / (1 - ((1 + a) / 2) ^ 2)) * entryL1_63 (G_KK - G₀) :=
          entryL1_deltaX_le (α₂ := α₂) ha0 ha1 (le_of_lt hLα₂_pos) hGKK_norm hG₀_norm hG₀_herm
            (hcol_of G_KK hGKK_norm hGKK_dec) (hcol_of G₀ hG₀_norm hG₀_dec)
      _ ≤ (2 * L_α₂ ^ 2 / (1 - ((1 + a) / 2) ^ 2)) * (C_Gsum * Real.exp (-c₁ * (g : ℝ))) :=
          mul_le_mul_of_nonneg_left hΔG_l1 (by positivity)
      _ = C_Xsum * Real.exp (-c₁ * (g : ℝ)) := by rw [hCX_eq]; ring
  have hrc_of_dec : ∀ (X : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ),
      (∀ u v, ‖X u v‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ))) →
      (∀ w : MajoranaIdx K k₀, ∑ u : MajoranaIdx K k₀, ‖X u w‖ ≤ M_X) ∧
      (∀ u : MajoranaIdx K k₀, ∑ w : MajoranaIdx K k₀, ‖X u w‖ ≤ M_X) := fun X hXd => by
    constructor <;> intro x
    · calc ∑ u : MajoranaIdx K k₀, ‖X u x‖ ≤ ∑ u : MajoranaIdx K k₀, C_dec * Real.exp (-α_dec * (l1Dist x.1.1.1 u.1.1.1 : ℝ)) :=
            Finset.sum_le_sum fun u _ => by rw [l1Dist_symm]; exact hXd u x
        _ = C_dec * ∑ u : MajoranaIdx K k₀, Real.exp (-α_dec * (l1Dist x.1.1.1 u.1.1.1 : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ M_X := by
            rw [hMX_eq, hLdec_eq]
            exact mul_le_mul_of_nonneg_left (sum_exp_neg_l1Dist_majorana_le K k₀ x.1.1.1 hαdec_pos) (le_of_lt hCdec_pos)
    · calc ∑ w : MajoranaIdx K k₀, ‖X x w‖ ≤ ∑ w : MajoranaIdx K k₀, C_dec * Real.exp (-α_dec * (l1Dist x.1.1.1 w.1.1.1 : ℝ)) :=
            Finset.sum_le_sum fun w _ => hXd x w
        _ = C_dec * ∑ w : MajoranaIdx K k₀, Real.exp (-α_dec * (l1Dist x.1.1.1 w.1.1.1 : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ M_X := by
            rw [hMX_eq, hLdec_eq]
            exact mul_le_mul_of_nonneg_left (sum_exp_neg_l1Dist_majorana_le K k₀ x.1.1.1 hαdec_pos) (le_of_lt hCdec_pos)
  let δ : ℝ := C_Duh * Real.exp (-c₁ * (g : ℝ))
  have hδ0 : 0 ≤ δ := by positivity
  have hδ_le : δ ≤ (1 : ℝ) / 8 := by
    have hexp : 8 * C_Duh + 1 ≤ Real.exp (c₁ * (g : ℝ)) := by
      calc 8 * C_Duh + 1 = Real.exp (Real.log (8 * C_Duh + 1)) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (c₁ * (g : ℝ)) := Real.exp_le_exp.mpr (by rw [mul_comm c₁]; exact (div_le_iff₀ hc₁_pos).mp hg_ge)
    have hinv : Real.exp (-c₁ * (g : ℝ)) ≤ (8 * C_Duh + 1)⁻¹ := by
      rw [show -c₁ * (g : ℝ) = -(c₁ * (g : ℝ)) by ring, Real.exp_neg]; exact inv_anti₀ (by linarith) hexp
    calc δ = C_Duh * Real.exp (-c₁ * (g : ℝ)) := rfl
      _ ≤ C_Duh * (8 * C_Duh + 1)⁻¹ := mul_le_mul_of_nonneg_left hinv (le_of_lt hCDuh_pos)
      _ ≤ (1 : ℝ) / 8 := by rw [mul_inv_le_iff₀ (by linarith)]; linarith
  have hPath : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let Xt := ((1 - t : ℝ) : ℂ) • X₀ + (t : ℂ) • X_K
      let Mt := matExp (((1 : ℝ) / 2 : ℂ) • X₀) * matExp (((-(1 : ℝ) / 2) : ℂ) • Xt)
      ∑ u : MajoranaIdx K k₀, ∑ v : MajoranaIdx K k₀, ‖(Mt - 1) u v‖ ≤ δ := fun t ht => by
    calc entryL1_63 (matExp (((1 : ℝ) / 2 : ℂ) • X₀) * matExp (((-(1 : ℝ) / 2) : ℂ) • (((1 - t : ℝ) : ℂ) • X₀ + (t : ℂ) • X_K)) - 1)
        ≤ (1 / 2 : ℝ) * Real.exp ((3 / 2 : ℝ) * M_X) * entryL1_63 (X_K - X₀) :=
          entryL1_duhamel_path_le (le_of_lt hMX_pos) (hrc_of_dec X₀ hX₀_dec) (hrc_of_dec X_K hXK_dec) ht
      _ ≤ (1 / 2 : ℝ) * Real.exp ((3 / 2 : ℝ) * M_X) * (C_Xsum * Real.exp (-c₁ * (g : ℝ))) :=
          mul_le_mul_of_nonneg_left hΔX_l1 (by positivity)
      _ = δ := by simp only [δ, hCDuh_eq]; ring
  obtain ⟨Y, _, hY_l1, hSpinLift⟩ := spin_lift_exp_product hX₀_skew hXK_skew hδ0 hδ_le hPath
  obtain ⟨Z₀, hZ₀_pos, hsqrt0⟩ := sqrt_gibbsState_quadOp hX₀_herm hX₀_skew
  obtain ⟨Z_K, hZK_pos, hsqrtK⟩ := sqrt_gibbsState_quadOp hXK_herm hXK_skew
  rw [hsqrt0, hsqrtK]
  let c_L : ℝ := Real.sqrt Z₀ / Real.sqrt Z_K
  have hinv_sqrt0 :
      (((Real.sqrt Z₀ : ℝ) : ℂ)⁻¹ • matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X₀))⁻¹ =
      ((Real.sqrt Z₀ : ℝ) : ℂ) • matExp (((1 : ℝ) / 2 : ℂ) • quadOp X₀) := by
    have hmul : (((Real.sqrt Z₀ : ℝ) : ℂ)⁻¹ • matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X₀)) *
        (((Real.sqrt Z₀ : ℝ) : ℂ) • matExp (((1 : ℝ) / 2 : ℂ) • quadOp X₀)) = 1 := by
      have hc : Commute (((-(1 : ℝ) / 2) : ℂ) • quadOp X₀) (((1 : ℝ) / 2 : ℂ) • quadOp X₀) := ((Commute.refl _).smul_left _).smul_right _
      have hs : (((-(1 : ℝ) / 2) : ℂ) • quadOp X₀) + (((1 : ℝ) / 2 : ℂ) • quadOp X₀) = 0 := by rw [← add_smul]; norm_num
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hZ₀_pos))), one_smul]
      unfold matExp; rw [← Matrix.exp_add_of_commute _ _ hc, hs, NormedSpace.exp_zero]
    have hdet : IsUnit (((Real.sqrt Z₀ : ℝ) : ℂ)⁻¹ • matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X₀)).det :=
      isUnit_iff_exists_inv.mpr ⟨(((Real.sqrt Z₀ : ℝ) : ℂ) • matExp (((1 : ℝ) / 2 : ℂ) • quadOp X₀)).det,
        by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
    calc (((Real.sqrt Z₀ : ℝ) : ℂ)⁻¹ • matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X₀))⁻¹
        = (((Real.sqrt Z₀ : ℝ) : ℂ)⁻¹ • matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X₀))⁻¹ *
          ((((Real.sqrt Z₀ : ℝ) : ℂ)⁻¹ • matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X₀)) *
            (((Real.sqrt Z₀ : ℝ) : ℂ) • matExp (((1 : ℝ) / 2 : ℂ) • quadOp X₀))) := by rw [hmul, Matrix.mul_one]
      _ = ((((Real.sqrt Z₀ : ℝ) : ℂ)⁻¹ • matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X₀))⁻¹ *
          (((Real.sqrt Z₀ : ℝ) : ℂ)⁻¹ • matExp (((-(1 : ℝ) / 2) : ℂ) • quadOp X₀))) *
          (((Real.sqrt Z₀ : ℝ) : ℂ) • matExp (((1 : ℝ) / 2 : ℂ) • quadOp X₀)) := by simp only [Matrix.mul_assoc]
      _ = ((Real.sqrt Z₀ : ℝ) : ℂ) • matExp (((1 : ℝ) / 2 : ℂ) • quadOp X₀) := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  refine ⟨c_L, Y, div_pos (Real.sqrt_pos.mpr hZ₀_pos) (Real.sqrt_pos.mpr hZK_pos), ?_, ?_⟩
  · rw [hinv_sqrt0, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hSpinLift]
    congr 1; simp [c_L, div_eq_mul_inv]
  · calc ∑ u, ∑ v, ‖Y u v‖ ≤ 2 * δ := hY_l1
      _ = 2 * C_Duh * Real.exp (-c₁ * (g : ℝ)) := by simp only [δ]; ring
      _ ≤ C₁ * Real.exp (-c₁ * (g : ℝ)) := mul_le_mul_of_nonneg_right hC₁_ge (le_of_lt (Real.exp_pos _))

/-! ### 4. Spin lift in Lemma 6.4 (`lemma_6_3_spin_lift_loewner_proof`) -/

/-- Spin-lift intertwining and exponential entry-sum control used in Lemma 6.4. -/
theorem lemma_6_3_spin_lift_loewner_proof
    (k₀ r : ℕ) (β J : ℝ)
    (hk₀ : 1 ≤ k₀) (hβ : 0 < β) (hJ : 0 ≤ J) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (C_K C_asp : ℝ), 0 < C_K → 1 ≤ C_asp →
        ∃ (C₁ : ℝ) (g₀ : ℕ), 0 < C₁ ∧
          ∀ (Lx Ly g : ℕ) (H_side lam : ℝ)
            (C : SideAnchoredContacts Lx Ly g H_side C_K C_asp)
            (sys : QuadraticMajoranaHam (openRect Lx Ly) k₀ r J lam),
            g₀ ≤ g →
            let K : Finset Site := C.union
            have hKsub : ∀ i : Fin C.p, C.K i ⊆ K := fun i _ hx =>
              Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
            have hKsubT : K ⊆ openRect Lx Ly := Finset.biUnion_subset.mpr fun i _ => C.hSub i
            let ρ₀_full : ClOp (openRect Lx Ly) k₀ := gibbsState β sys.H0
            let ρK₀ : ClOp K k₀ := fermPartialTrace hKsubT ρ₀_full
            let ρ_prod : ClOp K k₀ :=
              prodFermContacts hKsub (fun i => fermPartialTrace (C.hSub i) ρ₀_full)
            ρK₀.PosDef ∧ IsParityEven ρK₀ ∧
            (∀ i : Fin C.p,
              (fermPartialTrace (C.hSub i) ρ₀_full).PosDef ∧
              IsParityEven (fermPartialTrace (C.hSub i) ρ₀_full)) ∧
            ρ_prod.PosDef ∧ IsParityEven ρ_prod ∧
            ∃ (c_L : ℝ) (Y : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ),
              0 < c_L ∧
              (CFC.sqrt ρ_prod)⁻¹ * CFC.sqrt ρK₀ = (c_L : ℂ) • matExp (quadOp Y) ∧
              (∑ u : MajoranaIdx K k₀, ∑ v : MajoranaIdx K k₀, ‖Y u v‖ ≤
                C₁ * Real.exp (-c₁ * (g : ℝ))) := by
  obtain ⟨α_dec, C_dec, hαdec_pos, hCdec_pos, hDecay⟩ :=
    lemma_6_3_part1_decay k₀ r β J hk₀ hβ hJ
  let M : ℝ := β * J
  have hM0 : 0 ≤ M := mul_nonneg (le_of_lt hβ) hJ
  let a : ℝ := Real.tanh (M / 2)
  have ha0 : 0 ≤ a := by
    simp only [a, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    exact div_nonneg (by linarith [Real.exp_le_exp.mpr (by linarith : -(M / 2) ≤ M / 2)]) (by positivity)
  have ha1 : a < 1 := by
    simp only [a, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    rw [div_lt_one (by positivity)]; linarith [Real.exp_pos (-(M / 2))]
  obtain ⟨α₂, hα₂_pos, _, hPowDec⟩ :=
    tilted_power_decay k₀ a C_dec α_dec ha0 ha1 (le_of_lt hCdec_pos) hαdec_pos
  obtain ⟨C_tail, hCtail_pos, hTail⟩ := sum_cube_exp_tail_le α_dec hαdec_pos
  let c₁ : ℝ := α_dec / 2
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨c₁, hc₁_pos, ?_⟩
  intro C_K C_asp hCK hCasp
  obtain ⟨C_geom, hCgeom_pos, hCorner⟩ := goI_lemma_2_6_corner_count_proof C_K C_asp hCK hCasp
  let L_α₂ : ℝ := (2 * k₀ : ℝ) * (2 / (1 - Real.exp (-α₂))) ^ 2
  have hLα₂_pos : 0 < L_α₂ := by
    have : 0 < 1 - Real.exp (-α₂) := by have := Real.exp_lt_one_iff.mpr (show -α₂ < 0 by linarith); linarith
    positivity
  let L_dec : ℝ := (2 * k₀ : ℝ) * (2 / (1 - Real.exp (-α_dec))) ^ 2
  have hLdec_pos : 0 < L_dec := by
    have : 0 < 1 - Real.exp (-α_dec) := by have := Real.exp_lt_one_iff.mpr (show -α_dec < 0 by linarith); linarith
    positivity
  let M_X : ℝ := C_dec * L_dec
  have hMX_pos : 0 < M_X := by positivity
  let r_a : ℝ := (1 + a) / 2
  have hra1 : r_a < 1 := by simp only [r_a]; linarith
  let C_Gsum : ℝ := 36 * (2 * k₀ : ℝ) ^ 2 * C_dec * C_geom * C_tail
  let C_Xsum : ℝ := (2 * L_α₂ ^ 2 / (1 - r_a ^ 2)) * C_Gsum
  let C_Duh : ℝ := (1 / 2 : ℝ) * Real.exp ((3 / 2 : ℝ) * M_X) * C_Xsum
  let C₁ : ℝ := 2 * C_Duh + 1
  have h1ra : 0 < 1 - r_a ^ 2 := by nlinarith [show 0 ≤ r_a by positivity]
  have hCDuh_pos : 0 < C_Duh := by simp only [C_Duh, C_Xsum, C_Gsum]; positivity
  let g₀ : ℕ := Nat.ceil (Real.log (8 * C_Duh + 1) / c₁) + 1
  refine ⟨C₁, g₀, by linarith, ?_⟩
  intro Lx Ly g H_side lam C sys hg K hKsub hKsubT ρ₀_full ρK₀ ρ_prod
  let A0C := sys.A₀.map Complex.ofReal
  let X_T := (β : ℂ) • (Complex.I • A0C)
  let E_T := matExp (-X_T)
  let W_TT := (2 : ℂ) • (1 + E_T)⁻¹
  let G_TT := W_TT - 1
  let G_KK := G_TT.submatrix (liftMode hKsubT) (liftMode hKsubT)
  let X_K := twoAtanhMat G_KK
  let G_Ki : (i : Fin C.p) → Matrix (MajoranaIdx (C.K i) k₀) (MajoranaIdx (C.K i) k₀) ℂ :=
    fun i => G_TT.submatrix (liftMode (C.hSub i)) (liftMode (C.hSub i))
  let X_Ki : (i : Fin C.p) → Matrix (MajoranaIdx (C.K i) k₀) (MajoranaIdx (C.K i) k₀) ℂ :=
    fun i => twoAtanhMat (G_Ki i)
  have hρK₀_eq : ρK₀ = gibbsState 1 (quadOp X_K) :=
    (lemma_6_2_gaussian_stinespring_dilation hKsubT hβ sys).2.2.2.2.1
  have hρKi_eq : ∀ i : Fin C.p, fermPartialTrace (C.hSub i) ρ₀_full = gibbsState 1 (quadOp (X_Ki i)) :=
    fun i => (lemma_6_2_gaussian_stinespring_dilation (C.hSub i) hβ sys).2.2.2.2.1
  have hGTT_dec : ∀ a b : MajoranaIdx (openRect Lx Ly) k₀,
      ‖G_TT a b‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist a.1.1.1 b.1.1.1 : ℝ)) :=
    (hDecay (openRect Lx Ly) K hKsubT lam sys).2.1
  have hXK_dec : ∀ u v : MajoranaIdx K k₀,
      ‖X_K u v‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) :=
    (hDecay (openRect Lx Ly) K hKsubT lam sys).2.2.2.2.1
  have hXKi_dec : ∀ (i : Fin C.p) (u v : MajoranaIdx (C.K i) k₀),
      ‖X_Ki i u v‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) :=
    fun i => (hDecay (openRect Lx Ly) (C.K i) (C.hSub i) lam sys).2.2.2.2.1
  obtain ⟨hGTT_herm, hGTT_skew, hGTT_norm⟩ := G_TT_basic_props hβ sys
  have hGKK_herm : G_KK.IsHermitian := by change G_KKᴴ = G_KK; ext u v; exact congrFun (congrFun hGTT_herm.eq _) _
  have hGKK_skew : G_KKᵀ = -G_KK := by ext u v; exact congrFun (congrFun hGTT_skew _) _
  have hGKK_norm : opNorm G_KK ≤ a := le_trans (opNorm_submatrix_le G_TT ⟨liftMode hKsubT, liftMode_inj hKsubT⟩) hGTT_norm
  have hGKi_herm : ∀ i, (G_Ki i).IsHermitian := fun i => by change (G_Ki i)ᴴ = G_Ki i; ext u v; exact congrFun (congrFun hGTT_herm.eq _) _
  have hGKi_skew : ∀ i, (G_Ki i)ᵀ = -G_Ki i := fun i => by ext u v; exact congrFun (congrFun hGTT_skew _) _
  have hGKi_norm : ∀ i, opNorm (G_Ki i) ≤ a := fun i =>
    le_trans (opNorm_submatrix_le G_TT ⟨liftMode (C.hSub i), liftMode_inj (C.hSub i)⟩) hGTT_norm
  obtain ⟨hXK_herm, hXK_skew, _, _, _⟩ := twoAtanhMat_props hM0 hGKK_herm hGKK_skew hGKK_norm
  have hXKi_props := fun i => twoAtanhMat_props hM0 (hGKi_herm i) (hGKi_skew i) (hGKi_norm i)
  have hDisjC : ∀ i j : Fin C.p, i ≠ j → Disjoint (C.K i) (C.K j) := fun i j hij => by
    rw [Finset.disjoint_left]; intro x hxi hxj
    have hsep := C.hSep i j hij x hxi x hxj; rw [l1Dist_self_eq_zero] at hsep; have := C.hg; omega
  let G₀ := blockDiagContacts hKsub G_Ki
  let X₀ := blockDiagContacts hKsub X_Ki
  obtain ⟨hX₀_herm, hX₀_skew, hρprod_raw⟩ :=
    prodFermContacts_gibbsState_eq_block hDisjC X_Ki (fun i => (hXKi_props i).1) (fun i => (hXKi_props i).2.1)
  have hρprod_eq : ρ_prod = gibbsState 1 (quadOp X₀) := by
    change prodFermContacts hKsub (fun i => fermPartialTrace (C.hSub i) ρ₀_full) = gibbsState 1 (quadOp X₀)
    simp_rw [hρKi_eq]; exact hρprod_raw
  have hρK₀_pd : ρK₀.PosDef := by rw [hρK₀_eq]; exact (gaussian_wick_theorem hXK_herm hXK_skew).1
  have hρK₀_even : IsParityEven ρK₀ := by rw [hρK₀_eq]; exact (gaussian_wick_theorem hXK_herm hXK_skew).2.2.1
  have hρKi_pd_even : ∀ i : Fin C.p,
      (fermPartialTrace (C.hSub i) ρ₀_full).PosDef ∧ IsParityEven (fermPartialTrace (C.hSub i) ρ₀_full) := fun i => by
    rw [hρKi_eq i]
    exact ⟨(gaussian_wick_theorem (hXKi_props i).1 (hXKi_props i).2.1).1,
           (gaussian_wick_theorem (hXKi_props i).1 (hXKi_props i).2.1).2.2.1⟩
  have hρprod_pd : ρ_prod.PosDef := by rw [hρprod_eq]; exact (gaussian_wick_theorem hX₀_herm hX₀_skew).1
  have hρprod_even : IsParityEven ρ_prod := by rw [hρprod_eq]; exact (gaussian_wick_theorem hX₀_herm hX₀_skew).2.2.1
  refine ⟨hρK₀_pd, hρK₀_even, hρKi_pd_even, hρprod_pd, hρprod_even, ?_⟩
  -- Properties of `G₀` and `X₀`
  have hG₀_norm : opNorm G₀ ≤ a := blockDiagContacts_opNorm_le hDisjC G_Ki ha0 hGKi_norm
  have hG₀_herm : G₀.IsHermitian := by
    change (∑ i : Fin C.p, extendBlock hKsub i (G_Ki i))ᴴ = ∑ i : Fin C.p, extendBlock hKsub i (G_Ki i)
    rw [Matrix.conjTranspose_sum]; apply Finset.sum_congr rfl; intro i _; ext u v
    simp only [Matrix.conjTranspose_apply, extendBlock]
    by_cases hu : u.1.1.1 ∈ C.K i <;> by_cases hv : v.1.1.1 ∈ C.K i <;> simp only [hu, hv, ↓reduceDIte, star_zero]
    exact congrFun (congrFun (hGKi_herm i).eq ((⟨u.1.1.1, hu⟩, u.1.2), u.2)) ((⟨v.1.1.1, hv⟩, v.1.2), v.2)
  have hX₀_eq : blockDiagContacts hKsub (fun i => twoAtanhMat (G_Ki i)) =
      twoAtanhMat (blockDiagContacts hKsub G_Ki) :=
    twoAtanhMat_blockDiagContacts hDisjC G_Ki ha0 ha1 hGKi_norm
  have hGKK_dec : ∀ u v : MajoranaIdx K k₀, ‖G_KK u v‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) :=
    fun u v => hGTT_dec (liftMode hKsubT u) (liftMode hKsubT v)
  have hG₀_dec : ∀ u v : MajoranaIdx K k₀, ‖G₀ u v‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := by
    intro u v
    rcases Finset.mem_biUnion.mp u.1.1.2 with ⟨i, _, hui⟩
    rcases Finset.mem_biUnion.mp v.1.1.2 with ⟨j, _, hvj⟩
    let u' : MajoranaIdx (C.K i) k₀ := ((⟨u.1.1.1, hui⟩, u.1.2), u.2)
    let v' : MajoranaIdx (C.K j) k₀ := ((⟨v.1.1.1, hvj⟩, v.1.2), v.2)
    change ‖G₀ (liftMode (hKsub i) u') (liftMode (hKsub j) v')‖ ≤ _
    by_cases hij : i = j
    · subst hij; simp only [G₀, blockDiagContacts_apply_same hKsub hDisjC]
      exact hGTT_dec (liftMode (C.hSub i) u') (liftMode (C.hSub i) v')
    · simp only [G₀, blockDiagContacts_apply_diff hKsub hDisjC _ i j hij, norm_zero]; positivity
  -- Corner `ℓ₁` bound on `ΔG := G_KK - G₀` and `X₀` decay
  have hΔG_l1 : entryL1_63 (G_KK - G₀) ≤ C_Gsum * Real.exp (-c₁ * (g : ℝ)) :=
    corner_entryL1_deltaG_le hCdec_pos hCgeom_pos hCtail_pos C hDisjC G_KK G_Ki
      (fun i u v => rfl) hGKK_dec (hCorner Lx Ly g H_side C).2.1 (hTail g)
  have hX₀_dec : ∀ u v : MajoranaIdx K k₀, ‖X₀ u v‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist u.1.1.1 v.1.1.1 : ℝ)) := by
    intro u v
    rcases Finset.mem_biUnion.mp u.1.1.2 with ⟨i, _, hui⟩
    rcases Finset.mem_biUnion.mp v.1.1.2 with ⟨j, _, hvj⟩
    let u' : MajoranaIdx (C.K i) k₀ := ((⟨u.1.1.1, hui⟩, u.1.2), u.2)
    let v' : MajoranaIdx (C.K j) k₀ := ((⟨v.1.1.1, hvj⟩, v.1.2), v.2)
    change ‖X₀ (liftMode (hKsub i) u') (liftMode (hKsub j) v')‖ ≤ _
    by_cases hij : i = j
    · subst hij; simp only [X₀, blockDiagContacts_apply_same hKsub hDisjC]; exact hXKi_dec i u' v'
    · simp only [X₀, blockDiagContacts_apply_diff hKsub hDisjC _ i j hij, norm_zero]; positivity
  have hg_ge : Real.log (8 * C_Duh + 1) / c₁ ≤ (g : ℝ) := by
    have h1 : Real.log (8 * C_Duh + 1) / c₁ ≤ (Nat.ceil (Real.log (8 * C_Duh + 1) / c₁) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.log (8 * C_Duh + 1) / c₁) : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : Nat.ceil _ ≤ g)
    linarith
  rw [hρprod_eq, hρK₀_eq]
  exact lemma_6_3_spin_lift_from_deltaG ha0 ha1 hαdec_pos hCdec_pos hα₂_pos hLα₂_pos hMX_pos hc₁_pos hCDuh_pos
    rfl rfl rfl rfl rfl (by simp only [C₁]; linarith) hg_ge
    G_KK G₀ X_K X₀ rfl hX₀_eq hXK_herm hXK_skew hX₀_herm hX₀_skew
    hGKK_norm hG₀_norm hG₀_herm hGKK_dec hG₀_dec hXK_dec hX₀_dec
    (fun G hGn hGd w n => (hPowDec K G hGn hGd w n).2) hΔG_l1

end PerturbedThermalTriviality
