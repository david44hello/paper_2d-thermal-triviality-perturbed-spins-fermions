-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.MatrixBasics

/-!
# Concrete Jordan--Wigner Majorana algebra `Cl(Λ)`, `Cl⁺(Λ)`, and CAR conditional expectation

Proves:
1. Canonical anticommutation relations `{γ_a, γ_b} = 2 δ_{ab}` and Hermiticity `γ_a† = γ_a`.
2. Parity operator `P† = P`, `P² = 1`, `P γ_a = -γ_a P`.
3. Majorana monomial unitarity, trace orthogonality, and parity grading.
4. Lemma C.2(1): Disjoint parity-even operators commute identically.
5. Lemma C.2(2): `carCondExp S` is unital, Hermiticity-preserving, parity-even, supported
   on `S`, operator-norm-contractive, satisfies `ℰ_{S₁} ℰ_{S₂} = ℰ_{S₁ ∩ S₂}`, and obeys
   the commutator bound `‖X - ℰ_S(X)‖ ≤ sup_{I ⊆ modes(Λ \ S)} ‖[X, γ_I]‖`.
6. Lemma C.3: `Cl⁺(Λ)` with `carCondExp` forms a `CommutingLocalAlgebraNet`.
7. Quadratic Majorana commutator `[H₀, γ_a] = -i (A₀ γ)_a` and `fermPartialTrace` positivity.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-! ### Private order and Jordan--Wigner helpers -/

private lemma siteLt_irrefl (x : Site) : ¬ siteLt x x := by
  simp [siteLt]

private lemma siteLt_asymm {x y : Site} (h : siteLt x y) : ¬ siteLt y x := by
  rcases h with h | ⟨h1, h2⟩
  · rintro (h' | ⟨h1', _⟩) <;> omega
  · rintro (h' | ⟨_, h2'⟩) <;> omega

private lemma siteLt_trans {x y z : Site} (h1 : siteLt x y) (h2 : siteLt y z) : siteLt x z := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨by omega, by omega⟩

private lemma siteLt_trichotomy (x y : Site) : siteLt x y ∨ x = y ∨ siteLt y x := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  rcases lt_trichotomy x1 y1 with h1 | rfl | h1
  · left; left; exact h1
  · rcases lt_trichotomy x2 y2 with h2 | rfl | h2
    · left; right; exact ⟨rfl, h2⟩
    · right; left; rfl
    · right; right; right; exact ⟨rfl, h2⟩
  · right; right; left; exact h1

private lemma fermPairLt_irrefl {Λ : Finset Site} {k₀ : ℕ} (p : FermPairIdx Λ k₀) :
    ¬ fermPairLt p p := by
  rintro (h | ⟨_, h⟩)
  · exact siteLt_irrefl _ h
  · exact lt_irrefl _ h

private lemma fermPairLt_asymm {Λ : Finset Site} {k₀ : ℕ} {p q : FermPairIdx Λ k₀}
    (h : fermPairLt p q) : ¬ fermPairLt q p := by
  rcases h with h | ⟨h1, h2⟩
  · rintro (h' | ⟨h1', _⟩)
    · exact siteLt_asymm h h'
    · rw [h1'] at h; exact siteLt_irrefl _ h
  · rintro (h' | ⟨_, h2'⟩)
    · rw [h1] at h'; exact siteLt_irrefl _ h'
    · exact lt_asymm h2 h2'

private lemma fermPairLt_trans {Λ : Finset Site} {k₀ : ℕ} {p q r : FermPairIdx Λ k₀}
    (h1 : fermPairLt p q) (h2 : fermPairLt q r) : fermPairLt p r := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
  · left; exact siteLt_trans h1 h2
  · left; rw [← h2a]; exact h1
  · left; rw [h1a]; exact h2
  · right; exact ⟨h1a.trans h2a, lt_trans h1b h2b⟩

private lemma fermPairLt_trichotomy {Λ : Finset Site} {k₀ : ℕ} (p q : FermPairIdx Λ k₀) :
    fermPairLt p q ∨ p = q ∨ fermPairLt q p := by
  rcases siteLt_trichotomy p.1.1 q.1.1 with h | h | h
  · left; left; exact h
  · have hpq1 : p.1 = q.1 := Subtype.ext h
    rcases lt_trichotomy p.2 q.2 with h2 | h2 | h2
    · left; right; exact ⟨hpq1, h2⟩
    · right; left; exact Prod.ext hpq1 h2
    · right; right; right; exact ⟨hpq1.symm, h2⟩
  · right; right; left; exact h

private lemma majoranaLe_refl {Λ : Finset Site} {k₀ : ℕ} (a : MajoranaIdx Λ k₀) :
    majoranaLe a a :=
  Or.inl rfl

private lemma majoranaLe_trans {Λ : Finset Site} {k₀ : ℕ} {a b c : MajoranaIdx Λ k₀}
    (h1 : majoranaLe a b) (h2 : majoranaLe b c) : majoranaLe a c := by
  rcases h1 with rfl | h1 | ⟨h1a, h1b⟩
  · exact h2
  · rcases h2 with rfl | h2 | ⟨h2a, _⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inl (fermPairLt_trans h1 h2))
    · exact Or.inr (Or.inl (by rwa [← h2a]))
  · rcases h2 with rfl | h2 | ⟨h2a, h2b⟩
    · exact Or.inr (Or.inr ⟨h1a, h1b⟩)
    · exact Or.inr (Or.inl (by rwa [h1a]))
    · exact Or.inr (Or.inr ⟨h1a.trans h2a, lt_trans h1b h2b⟩)

private lemma majoranaLe_antisymm {Λ : Finset Site} {k₀ : ℕ} {a b : MajoranaIdx Λ k₀}
    (h1 : majoranaLe a b) (h2 : majoranaLe b a) : a = b := by
  rcases h1 with rfl | h1 | ⟨h1a, h1b⟩
  · rfl
  · rcases h2 with rfl | h2 | ⟨h2a, _⟩
    · rfl
    · exact absurd h2 (fermPairLt_asymm h1)
    · rw [h2a] at h1; exact absurd h1 (fermPairLt_irrefl _)
  · rcases h2 with rfl | h2 | ⟨_, h2b⟩
    · rfl
    · rw [h1a] at h2; exact absurd h2 (fermPairLt_irrefl _)
    · exact absurd h2b (lt_asymm h1b)

private lemma majoranaLe_total {Λ : Finset Site} {k₀ : ℕ} (a b : MajoranaIdx Λ k₀) :
    majoranaLe a b ∨ majoranaLe b a := by
  rcases fermPairLt_trichotomy a.1 b.1 with h | h | h
  · left; exact Or.inr (Or.inl h)
  · rcases lt_trichotomy a.2 b.2 with h2 | h2 | h2
    · left; exact Or.inr (Or.inr ⟨h, h2⟩)
    · left; exact Or.inl (Prod.ext h h2)
    · right; exact Or.inr (Or.inr ⟨h.symm, h2⟩)
  · right; exact Or.inr (Or.inl h)

private lemma eq_of_perm_of_pairwise_majoranaLe {Λ : Finset Site} {k₀ : ℕ}
    {l₁ l₂ : List (MajoranaIdx Λ k₀)} (hp : l₁.Perm l₂)
    (h₁ : l₁.Pairwise majoranaLe) (h₂ : l₂.Pairwise majoranaLe) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact List.Perm.nil_eq hp
  | cons a t₁ ih =>
    cases l₂ with
    | nil =>
      have h := List.Perm.nil_eq hp.symm
      cases h
    | cons b t₂ =>
      have hab : majoranaLe a b := by
        have hb : b ∈ a :: t₁ := hp.mem_iff.mpr (List.mem_cons_self)
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact majoranaLe_refl _
        · exact (List.pairwise_cons.mp h₁).1 b hb'
      have hba : majoranaLe b a := by
        have ha : a ∈ b :: t₂ := hp.mem_iff.mp (List.mem_cons_self)
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact majoranaLe_refl _
        · exact (List.pairwise_cons.mp h₂).1 a ha'
      have heq : a = b := majoranaLe_antisymm hab hba
      subst heq
      congr 1
      exact ih hp.cons_inv (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2

private lemma majoranaOrderedList_perm {Λ : Finset Site} {k₀ : ℕ}
    (I : Finset (MajoranaIdx Λ k₀)) :
    (majoranaOrderedList I).Perm I.toList :=
  List.mergeSort_perm _ _

private lemma majoranaOrderedList_nodup {Λ : Finset Site} {k₀ : ℕ}
    (I : Finset (MajoranaIdx Λ k₀)) :
    (majoranaOrderedList I).Nodup :=
  (majoranaOrderedList_perm I).nodup_iff.mpr I.nodup_toList

private lemma majoranaOrderedList_length {Λ : Finset Site} {k₀ : ℕ}
    (I : Finset (MajoranaIdx Λ k₀)) :
    (majoranaOrderedList I).length = I.card := by
  rw [(majoranaOrderedList_perm I).length_eq, Finset.length_toList]

private lemma mem_majoranaOrderedList {Λ : Finset Site} {k₀ : ℕ}
    {I : Finset (MajoranaIdx Λ k₀)} {a : MajoranaIdx Λ k₀} :
    a ∈ majoranaOrderedList I ↔ a ∈ I := by
  rw [(majoranaOrderedList_perm I).mem_iff, Finset.mem_toList]

private lemma majoranaOrderedList_pairwise {Λ : Finset Site} {k₀ : ℕ}
    (I : Finset (MajoranaIdx Λ k₀)) :
    (majoranaOrderedList I).Pairwise majoranaLe := by
  have h := List.pairwise_mergeSort
    (le := fun a b : MajoranaIdx Λ k₀ => decide (majoranaLe a b))
    (fun a b c h1 h2 => decide_eq_true (majoranaLe_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact majoranaLe_total a b)
    I.toList
  exact h.imp fun h' => of_decide_eq_true h'

private lemma jwSign_sq {Λ : Finset Site} {k₀ : ℕ} (p : FermPairIdx Λ k₀)
    (σ : FockBasis Λ k₀) : jwSign p σ * jwSign p σ = 1 := by
  unfold jwSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro q _
  by_cases h : σ q <;> simp [h]

private lemma star_jwSign {Λ : Finset Site} {k₀ : ℕ} (p : FermPairIdx Λ k₀)
    (σ : FockBasis Λ k₀) : star (jwSign p σ) = jwSign p σ := by
  unfold jwSign
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro q _
  by_cases h : σ q <;> simp [h]

private lemma jwSign_update_self {Λ : Finset Site} {k₀ : ℕ} (p : FermPairIdx Λ k₀)
    (σ : FockBasis Λ k₀) (b : Bool) :
    jwSign p (Function.update σ p b) = jwSign p σ := by
  unfold jwSign
  apply Finset.prod_congr rfl
  intro q hq
  have hlt : fermPairLt q p := (Finset.mem_filter.mp hq).2
  have hne : q ≠ p := fun h => fermPairLt_irrefl p (h ▸ hlt)
  simp [Function.update_of_ne hne]

private lemma jwSign_update_not {Λ : Finset Site} {k₀ : ℕ} {p q : FermPairIdx Λ k₀}
    (_hpq : q ≠ p) (σ : FockBasis Λ k₀) :
    jwSign p (Function.update σ q (!σ q)) =
      if fermPairLt q p then -(jwSign p σ) else jwSign p σ := by
  unfold jwSign
  set S := Finset.univ.filter (fun r : FermPairIdx Λ k₀ => fermPairLt r p)
  by_cases hlt : fermPairLt q p
  · simp only [hlt, ↓reduceIte]
    have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hlt⟩
    rw [← Finset.mul_prod_erase S _ hqS, ← Finset.mul_prod_erase S _ hqS]
    have hrest :
        ∏ r ∈ S.erase q, (if Function.update σ q (!σ q) r then (-1 : ℂ) else 1) =
        ∏ r ∈ S.erase q, (if σ r then (-1 : ℂ) else 1) := by
      apply Finset.prod_congr rfl
      intro r hr
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    rw [hrest, Function.update_self]
    cases σ q <;> simp
  · simp only [hlt, ↓reduceIte]
    apply Finset.prod_congr rfl
    intro r hr
    have hrlt : fermPairLt r p := (Finset.mem_filter.mp hr).2
    have hrq : r ≠ q := fun h => hlt (h ▸ hrlt)
    rw [Function.update_of_ne hrq]

private lemma update_not_invol {Λ : Finset Site} {k₀ : ℕ} (p : FermPairIdx Λ k₀)
    (σ : FockBasis Λ k₀) :
    Function.update (Function.update σ p (!σ p)) p (!(!σ p)) = σ := by
  ext q
  by_cases h : q = p
  · subst h; simp
  · simp [Function.update_of_ne h]

private lemma eq_update_not_iff {Λ : Finset Site} {k₀ : ℕ} (p : FermPairIdx Λ k₀)
    (σ τ : FockBasis Λ k₀) :
    τ = Function.update σ p (!σ p) ↔ σ = Function.update τ p (!τ p) := by
  constructor <;> intro h <;> subst h
  · rw [Function.update_self, update_not_invol]
  · rw [Function.update_self, update_not_invol]

private def majoranaCoeff {Λ : Finset Site} {k₀ : ℕ} (a : MajoranaIdx Λ k₀)
    (σ : FockBasis Λ k₀) : ℂ :=
  if a.2 = 0 then jwSign a.1 σ
  else jwSign a.1 σ * (if σ a.1 then Complex.I else -Complex.I)

private lemma majorana_eq_ite {Λ : Finset Site} {k₀ : ℕ} (a : MajoranaIdx Λ k₀)
    (σ τ : FockBasis Λ k₀) :
    majorana a σ τ =
      if τ = Function.update σ a.1 (!σ a.1) then majoranaCoeff a σ else 0 :=
  rfl

private lemma majorana_mul_apply {Λ : Finset Site} {k₀ : ℕ} (a b : MajoranaIdx Λ k₀)
    (σ τ : FockBasis Λ k₀) :
    (majorana a * majorana b) σ τ =
      let ρ := Function.update σ a.1 (!σ a.1)
      if τ = Function.update ρ b.1 (!ρ b.1) then
        majoranaCoeff a σ * majoranaCoeff b ρ
      else 0 := by
  simp only [Matrix.mul_apply, majorana_eq_ite]
  rw [Finset.sum_eq_single (Function.update σ a.1 (!σ a.1))]
  · simp only [↓reduceIte, mul_ite, mul_zero]
  · intro ρ _ hne
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 1. Fundamental Majorana CAR and Hermiticity -/

/-- Every concrete Jordan--Wigner Majorana matrix `γ_a` is Hermitian. -/
theorem majorana_isHermitian {Λ : Finset Site} {k₀ : ℕ} (a : MajoranaIdx Λ k₀) :
    (majorana a).IsHermitian := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, majorana_eq_ite]
  split_ifs with h1 h2 h3
  · subst h2
    unfold majoranaCoeff
    rw [jwSign_update_self, Function.update_self]
    by_cases ha2 : a.2 = 0
    · simp [ha2, star_jwSign]
    · simp only [ha2, ↓reduceIte, star_mul', star_jwSign]
      cases σ a.1 <;> simp [mul_comm]
  · exact absurd ((eq_update_not_iff a.1 σ τ).mpr h1) h2
  · exact absurd ((eq_update_not_iff a.1 σ τ).mp h3) h1
  · exact star_zero _

/-- Every Majorana matrix squares to the identity (`γ_a² = I`). -/
theorem majorana_sq {Λ : Finset Site} {k₀ : ℕ} (a : MajoranaIdx Λ k₀) :
    majorana a * majorana a = 1 := by
  ext σ τ
  rw [majorana_mul_apply]
  simp only [Function.update_self, update_not_invol, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h
    simp only [↓reduceIte]
    unfold majoranaCoeff
    rw [jwSign_update_self, Function.update_self]
    by_cases h2 : a.2 = 0
    · simp [h2, jwSign_sq]
    · simp only [h2, ↓reduceIte]
      have hI : (if σ a.1 then Complex.I else -Complex.I) *
          (if !σ a.1 then Complex.I else -Complex.I) = 1 := by
        cases σ a.1 <;> simp
      calc jwSign a.1 σ * (if σ a.1 then Complex.I else -Complex.I) *
            (jwSign a.1 σ * (if !σ a.1 then Complex.I else -Complex.I))
          = (jwSign a.1 σ * jwSign a.1 σ) *
            ((if σ a.1 then Complex.I else -Complex.I) *
             (if !σ a.1 then Complex.I else -Complex.I)) := by ring
        _ = 1 * 1 := by rw [jwSign_sq, hI]
        _ = 1 := one_mul 1
  · simp [h, Ne.symm h]

/-- Exact canonical anticommutation relations `{γ_a, γ_b} = 2 δ_{ab} I`. -/
theorem majorana_anticomm {Λ : Finset Site} {k₀ : ℕ} (a b : MajoranaIdx Λ k₀) :
    majorana a * majorana b + majorana b * majorana a =
      if a = b then (2 : ℂ) • (1 : ClOp Λ k₀) else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, majorana_sq, two_smul]
  · simp only [hab, ↓reduceIte]
    ext σ τ
    simp only [Matrix.add_apply, Matrix.zero_apply, majorana_mul_apply]
    by_cases hp : a.1 = b.1
    · have h2ne : a.2 ≠ b.2 := fun h => hab (Prod.ext hp h)
      have hupd1 : Function.update (Function.update σ a.1 (!σ a.1)) b.1
          (!(Function.update σ a.1 (!σ a.1) b.1)) = σ := by
        rw [← hp, Function.update_self, update_not_invol]
      have hupd2 : Function.update (Function.update σ b.1 (!σ b.1)) a.1
          (!(Function.update σ b.1 (!σ b.1) a.1)) = σ := by
        rw [hp, Function.update_self, update_not_invol]
      rw [hupd1, hupd2]
      by_cases hστ : τ = σ
      · simp only [hστ, ↓reduceIte]
        unfold majoranaCoeff
        rw [← hp, jwSign_update_self, Function.update_self]
        have ha2 : a.2 = 0 ∨ a.2 = 1 := match a.2 with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
        have hb2 : b.2 = 0 ∨ b.2 = 1 := match b.2 with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2
        · exfalso; exact h2ne (ha2.trans hb2.symm)
        · simp only [ha2, hb2, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
          cases σ a.1 <;> simp <;> ring
        · simp only [ha2, hb2, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
          cases σ a.1 <;> simp <;> ring
        · exfalso; exact h2ne (ha2.trans hb2.symm)
      · simp [hστ]
    · have hba : b.1 ≠ a.1 := Ne.symm hp
      have hupd1 : Function.update (Function.update σ a.1 (!σ a.1)) b.1
          (!(Function.update σ a.1 (!σ a.1) b.1)) =
          Function.update (Function.update σ a.1 (!σ a.1)) b.1 (!σ b.1) := by
        rw [Function.update_of_ne hba]
      have hupd2 : Function.update (Function.update σ b.1 (!σ b.1)) a.1
          (!(Function.update σ b.1 (!σ b.1) a.1)) =
          Function.update (Function.update σ a.1 (!σ a.1)) b.1 (!σ b.1) := by
        rw [Function.update_of_ne hp, Function.update_comm hp]
      rw [hupd1, hupd2]
      by_cases hτ : τ = Function.update (Function.update σ a.1 (!σ a.1)) b.1 (!σ b.1)
      · simp only [hτ, ↓reduceIte]
        unfold majoranaCoeff
        rw [Function.update_of_ne hba, Function.update_of_ne hp,
          jwSign_update_not hp, jwSign_update_not hba]
        rcases fermPairLt_trichotomy a.1 b.1 with hlt | heq | hgt
        · have hngt : ¬ fermPairLt b.1 a.1 := fermPairLt_asymm hlt
          simp only [hlt, hngt, ↓reduceIte]
          by_cases ha2 : a.2 = 0 <;> by_cases hb2 : b.2 = 0 <;>
            cases σ a.1 <;> cases σ b.1 <;> simp [ha2, hb2] <;> ring
        · exact absurd heq hp
        · have hnlt : ¬ fermPairLt a.1 b.1 := fermPairLt_asymm hgt
          simp only [hnlt, hgt, ↓reduceIte]
          by_cases ha2 : a.2 = 0 <;> by_cases hb2 : b.2 = 0 <;>
            cases σ a.1 <;> cases σ b.1 <;> simp [ha2, hb2] <;> ring
      · simp [hτ]

/-- Every Majorana matrix is unitary (`γ_a† γ_a = I`) and has `opNorm (majorana a) = 1`. -/
theorem majorana_isUnitary {Λ : Finset Site} {k₀ : ℕ} (a : MajoranaIdx Λ k₀) :
    IsUnitaryMat (majorana a) := by
  unfold IsUnitaryMat
  rw [(majorana_isHermitian a).eq, majorana_sq]

/-! ### 2. Total fermion parity operator -/

private def parityVal {Λ : Finset Site} {k₀ : ℕ} (σ : FockBasis Λ k₀) : ℂ :=
  ∏ p : FermPairIdx Λ k₀, if σ p then (-1 : ℂ) else 1

private lemma parityVal_sq {Λ : Finset Site} {k₀ : ℕ} (σ : FockBasis Λ k₀) :
    parityVal σ * parityVal σ = 1 := by
  unfold parityVal
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro p _
  cases σ p <;> simp

private lemma star_parityVal {Λ : Finset Site} {k₀ : ℕ} (σ : FockBasis Λ k₀) :
    star (parityVal σ) = parityVal σ := by
  unfold parityVal
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro p _
  cases σ p <;> simp

private lemma parityVal_update_not {Λ : Finset Site} {k₀ : ℕ} (p : FermPairIdx Λ k₀)
    (σ : FockBasis Λ k₀) :
    parityVal (Function.update σ p (!σ p)) = -parityVal σ := by
  unfold parityVal
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
  have hrest :
      ∏ q ∈ Finset.univ.erase p, (if Function.update σ p (!σ p) q then (-1 : ℂ) else 1) =
      ∏ q ∈ Finset.univ.erase p, (if σ q then (-1 : ℂ) else 1) := by
    apply Finset.prod_congr rfl
    intro q hq
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [hrest, Function.update_self]
  cases σ p <;> simp

private lemma parityOp_isHermitian_full {Λ : Finset Site} {k₀ : ℕ} :
    (parityOp (Λ := Λ) (k₀ := k₀)).IsHermitian := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, parityOp]
  by_cases h : σ = τ
  · subst h
    simp only [↓reduceIte]
    exact star_parityVal σ
  · simp [h, Ne.symm h]

private lemma parityOp_sq_full {Λ : Finset Site} {k₀ : ℕ} :
    parityOp (Λ := Λ) (k₀ := k₀) * parityOp = 1 := by
  ext σ τ
  simp only [Matrix.mul_apply, parityOp, Matrix.one_apply]
  rw [Finset.sum_eq_single σ]
  · by_cases h : σ = τ
    · subst h
      simp only [↓reduceIte]
      exact parityVal_sq σ
    · simp [h]
  · intro ρ _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Total fermion parity operator is Hermitian, squares to `1`, and anticommutes with every `γ_a`. -/
theorem parityOp_props {Λ : Finset Site} {k₀ : ℕ} (a : MajoranaIdx Λ k₀) :
    (parityOp (Λ := Λ) (k₀ := k₀)).IsHermitian ∧
    parityOp (Λ := Λ) (k₀ := k₀) * parityOp = 1 ∧
    parityOp * majorana a = -(majorana a * parityOp) := by
  refine ⟨parityOp_isHermitian_full, parityOp_sq_full, ?_⟩
  ext σ τ
  simp only [Matrix.mul_apply, Matrix.neg_apply, parityOp]
  rw [Finset.sum_eq_single σ, Finset.sum_eq_single τ]
  · simp only [↓reduceIte, majorana_eq_ite]
    by_cases h : τ = Function.update σ a.1 (!σ a.1)
    · simp only [h, ↓reduceIte]
      change parityVal σ * majoranaCoeff a σ =
        -(majoranaCoeff a σ * parityVal (Function.update σ a.1 (!σ a.1)))
      rw [parityVal_update_not]; ring
    · simp [h]
  · intro ρ _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro ρ _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 3. Majorana list products, monomials, unitarity, parity, and trace orthogonality -/

private def majoranaListProd {Λ : Finset Site} {k₀ : ℕ}
    (L : List (MajoranaIdx Λ k₀)) : ClOp Λ k₀ :=
  L.foldr (fun a acc => majorana a * acc) 1

private lemma majoranaMonomial_eq_listProd {Λ : Finset Site} {k₀ : ℕ}
    (I : Finset (MajoranaIdx Λ k₀)) :
    majoranaMonomial I = majoranaListProd (majoranaOrderedList I) :=
  rfl

private lemma majoranaListProd_isUnitary {Λ : Finset Site} {k₀ : ℕ}
    (L : List (MajoranaIdx Λ k₀)) :
    IsUnitaryMat (majoranaListProd L) := by
  induction L with
  | nil => simp [IsUnitaryMat, majoranaListProd]
  | cons a t ih =>
    unfold IsUnitaryMat at ih ⊢
    change (majorana a * majoranaListProd t)ᴴ * (majorana a * majoranaListProd t) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (majorana a)ᴴ,
      (majorana_isHermitian a).eq, majorana_sq, Matrix.one_mul, ih]

/-- Every Majorana monomial `γ_I` is unitary (`γ_I† γ_I = I`). -/
theorem majoranaMonomial_isUnitary {Λ : Finset Site} {k₀ : ℕ}
    (I : Finset (MajoranaIdx Λ k₀)) :
    IsUnitaryMat (majoranaMonomial I) :=
  majoranaListProd_isUnitary (majoranaOrderedList I)

private lemma parityOp_conj_listProd {Λ : Finset Site} {k₀ : ℕ}
    (L : List (MajoranaIdx Λ k₀)) :
    parityOp * majoranaListProd L * parityOp =
      ((-1 : ℂ) ^ L.length) • majoranaListProd L := by
  induction L with
  | nil =>
    simp only [majoranaListProd, List.foldr_nil, List.length_nil, pow_zero, one_smul,
      Matrix.mul_one]
    exact parityOp_sq_full
  | cons a t ih =>
    change parityOp * (majorana a * majoranaListProd t) * parityOp =
      ((-1 : ℂ) ^ (t.length + 1)) • (majorana a * majoranaListProd t)
    have hcomm := (parityOp_props a).2.2
    calc parityOp * (majorana a * majoranaListProd t) * parityOp
        = (parityOp * majorana a) * majoranaListProd t * parityOp := by
            simp only [Matrix.mul_assoc]
      _ = (-(majorana a * parityOp)) * majoranaListProd t * parityOp := by rw [hcomm]
      _ = -(majorana a * (parityOp * majoranaListProd t * parityOp)) := by
            simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(majorana a * (((-1 : ℂ) ^ t.length) • majoranaListProd t)) := by rw [ih]
      _ = ((-1 : ℂ) ^ (t.length + 1)) • (majorana a * majoranaListProd t) := by
            rw [Matrix.mul_smul, pow_succ, mul_neg_one, neg_smul]

/-- Parity conjugation on a Majorana monomial: `P γ_I P = (-1)^{|I|} γ_I`. -/
theorem parityOp_conj_monomial {Λ : Finset Site} {k₀ : ℕ}
    (I : Finset (MajoranaIdx Λ k₀)) :
    parityOp * majoranaMonomial I * parityOp =
      ((-1 : ℂ) ^ I.card) • majoranaMonomial I := by
  rw [majoranaMonomial_eq_listProd, parityOp_conj_listProd, majoranaOrderedList_length]

private lemma majorana_mul_ne {Λ : Finset Site} {k₀ : ℕ} {a b : MajoranaIdx Λ k₀} (h : a ≠ b) :
    majorana a * majorana b = -(majorana b * majorana a) := by
  have hanti := majorana_anticomm a b
  simp only [h, ↓reduceIte] at hanti
  exact eq_neg_of_add_eq_zero_left hanti

private lemma majorana_mul_listProd_not_mem {Λ : Finset Site} {k₀ : ℕ}
    {a : MajoranaIdx Λ k₀} {L : List (MajoranaIdx Λ k₀)} (ha : a ∉ L) :
    majorana a * majoranaListProd L =
      ((-1 : ℂ) ^ L.length) • (majoranaListProd L * majorana a) := by
  induction L with
  | nil => simp [majoranaListProd]
  | cons b t ih =>
    have hab : a ≠ b := fun h => ha (h ▸ List.mem_cons_self)
    have hat : a ∉ t := fun h => ha (List.mem_cons_of_mem b h)
    change majorana a * (majorana b * majoranaListProd t) =
      ((-1 : ℂ) ^ (t.length + 1)) • ((majorana b * majoranaListProd t) * majorana a)
    calc majorana a * (majorana b * majoranaListProd t)
        = (majorana a * majorana b) * majoranaListProd t := by simp only [Matrix.mul_assoc]
      _ = (-(majorana b * majorana a)) * majoranaListProd t := by rw [majorana_mul_ne hab]
      _ = -(majorana b * (majorana a * majoranaListProd t)) := by
            simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(majorana b * (((-1 : ℂ) ^ t.length) • (majoranaListProd t * majorana a))) := by
            rw [ih hat]
      _ = ((-1 : ℂ) ^ (t.length + 1)) • ((majorana b * majoranaListProd t) * majorana a) := by
            rw [Matrix.mul_smul, Matrix.mul_assoc, pow_succ, mul_neg_one, neg_smul]

private lemma majorana_mul_listProd_mem {Λ : Finset Site} {k₀ : ℕ}
    {a : MajoranaIdx Λ k₀} {L : List (MajoranaIdx Λ k₀)} (hnd : L.Nodup) (ha : a ∈ L) :
    majorana a * majoranaListProd L =
      ((-1 : ℂ) ^ (L.length - 1)) • (majoranaListProd L * majorana a) := by
  induction L with
  | nil => simp at ha
  | cons b t ih =>
    rcases List.nodup_cons.mp hnd with ⟨hbt, hndt⟩
    rcases List.mem_cons.mp ha with rfl | hat
    · change majorana a * (majorana a * majoranaListProd t) =
        ((-1 : ℂ) ^ t.length) • ((majorana a * majoranaListProd t) * majorana a)
      have hcomm := majorana_mul_listProd_not_mem hbt
      have hsq : ((-1 : ℂ) ^ t.length) * ((-1 : ℂ) ^ t.length) = 1 := by
        rw [← mul_pow]; norm_num
      calc majorana a * (majorana a * majoranaListProd t)
          = (majorana a * majorana a) * majoranaListProd t := by simp only [Matrix.mul_assoc]
        _ = majoranaListProd t := by rw [majorana_sq, Matrix.one_mul]
        _ = (((-1 : ℂ) ^ t.length) * ((-1 : ℂ) ^ t.length)) • majoranaListProd t := by
              rw [hsq, one_smul]
        _ = ((-1 : ℂ) ^ t.length) • (((-1 : ℂ) ^ t.length) • majoranaListProd t) := by
              rw [mul_smul]
        _ = ((-1 : ℂ) ^ t.length) • ((majorana a * majoranaListProd t) * majorana a) := by
              congr 1
              calc ((-1 : ℂ) ^ t.length) • majoranaListProd t
                  = ((-1 : ℂ) ^ t.length) • ((majoranaListProd t * majorana a) * majorana a) := by
                      rw [Matrix.mul_assoc, majorana_sq, Matrix.mul_one]
                _ = (((-1 : ℂ) ^ t.length) • (majoranaListProd t * majorana a)) * majorana a := by
                      rw [Matrix.smul_mul]
                _ = (majorana a * majoranaListProd t) * majorana a := by rw [← hcomm]
    · have hab : a ≠ b := fun h => hbt (h ▸ hat)
      have htlen : 1 ≤ t.length := List.length_pos_of_mem hat
      change majorana a * (majorana b * majoranaListProd t) =
        ((-1 : ℂ) ^ t.length) • ((majorana b * majoranaListProd t) * majorana a)
      calc majorana a * (majorana b * majoranaListProd t)
          = (majorana a * majorana b) * majoranaListProd t := by simp only [Matrix.mul_assoc]
        _ = (-(majorana b * majorana a)) * majoranaListProd t := by rw [majorana_mul_ne hab]
        _ = -(majorana b * (majorana a * majoranaListProd t)) := by
              simp only [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(majorana b * (((-1 : ℂ) ^ (t.length - 1)) • (majoranaListProd t * majorana a))) := by
              rw [ih hndt hat]
        _ = ((-1 : ℂ) ^ t.length) • ((majorana b * majoranaListProd t) * majorana a) := by
              rw [Matrix.mul_smul, Matrix.mul_assoc, ← neg_smul]
              congr 1
              have hpow : t.length = (t.length - 1) + 1 := (Nat.sub_add_cancel htlen).symm
              conv_rhs => rw [hpow, pow_succ]
              ring

private lemma majorana_conj_monomial_not_mem {Λ : Finset Site} {k₀ : ℕ}
    {I : Finset (MajoranaIdx Λ k₀)} {a : MajoranaIdx Λ k₀} (ha : a ∉ I) :
    majorana a * majoranaMonomial I * majorana a =
      ((-1 : ℂ) ^ I.card) • majoranaMonomial I := by
  have haL : a ∉ majoranaOrderedList I := fun h => ha (mem_majoranaOrderedList.mp h)
  rw [majoranaMonomial_eq_listProd, majorana_mul_listProd_not_mem haL,
    majoranaOrderedList_length, Matrix.smul_mul, Matrix.mul_assoc, majorana_sq, Matrix.mul_one]

private lemma majorana_conj_monomial_mem {Λ : Finset Site} {k₀ : ℕ}
    {I : Finset (MajoranaIdx Λ k₀)} {a : MajoranaIdx Λ k₀} (ha : a ∈ I) :
    majorana a * majoranaMonomial I * majorana a =
      ((-1 : ℂ) ^ (I.card - 1)) • majoranaMonomial I := by
  have haL : a ∈ majoranaOrderedList I := mem_majoranaOrderedList.mpr ha
  rw [majoranaMonomial_eq_listProd,
    majorana_mul_listProd_mem (majoranaOrderedList_nodup I) haL,
    majoranaOrderedList_length, Matrix.smul_mul, Matrix.mul_assoc, majorana_sq, Matrix.mul_one]

private lemma trace_conj_invol {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U A : Matrix ι ι ℂ} (hU : U * U = 1) :
    (U * A * U).trace = A.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

private lemma trace_eq_zero_of_conj_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U A : Matrix ι ι ℂ} (hU : U * U = 1) (hneg : U * A * U = -A) :
    A.trace = 0 := by
  have h1 : A.trace = (-A).trace := by
    rw [← hneg, trace_conj_invol hU]
  rw [Matrix.trace_neg] at h1
  have h2 : A.trace + A.trace = 0 := by linear_combination h1
  exact (mul_eq_zero.mp (by linear_combination h2 : (2 : ℂ) * A.trace = 0)).resolve_left (by norm_num)

private lemma card_fockBasis (Λ : Finset Site) (k₀ : ℕ) :
    Fintype.card (FockBasis Λ k₀) = 2 ^ (k₀ * Λ.card) := by
  simp only [FockBasis, FermPairIdx, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_fin, mul_comm]

/-- Trace orthogonality of Majorana monomials: `Tr(γ_I† γ_J) = 2^{k₀ |Λ|} δ_{I, J}`. -/
theorem majoranaMonomial_trace_ortho {Λ : Finset Site} {k₀ : ℕ}
    (I J : Finset (MajoranaIdx Λ k₀)) :
    ((majoranaMonomial I)ᴴ * majoranaMonomial J).trace =
      if I = J then (2 : ℂ) ^ (k₀ * Λ.card) else 0 := by
  by_cases hIJ : I = J
  · subst hIJ
    simp only [↓reduceIte]
    rw [majoranaMonomial_isUnitary I, Matrix.trace_one, card_fockBasis]
    push_cast; rfl
  · simp only [hIJ, ↓reduceIte]
    by_cases hpar : ((-1 : ℂ) ^ I.card) = ((-1 : ℂ) ^ J.card)
    · have hex : ∃ a : MajoranaIdx Λ k₀, (a ∈ I ∧ a ∉ J) ∨ (a ∉ I ∧ a ∈ J) := by
        by_contra h
        apply hIJ
        ext a
        constructor
        · intro ha; by_contra haJ; exact h ⟨a, Or.inl ⟨ha, haJ⟩⟩
        · intro ha; by_contra haI; exact h ⟨a, Or.inr ⟨haI, ha⟩⟩
      rcases hex with ⟨a, ⟨haI, haJ⟩ | ⟨haI, haJ⟩⟩
      · apply trace_eq_zero_of_conj_neg (majorana_sq a)
        have h1 : majorana a * ((majoranaMonomial I)ᴴ * majoranaMonomial J) * majorana a =
            (majorana a * majoranaMonomial I * majorana a)ᴴ *
              (majorana a * majoranaMonomial J * majorana a) := by
          simp only [Matrix.conjTranspose_mul, (majorana_isHermitian a).eq, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (majorana a) (majorana a), majorana_sq, Matrix.one_mul]
        rw [h1, majorana_conj_monomial_mem haI, majorana_conj_monomial_not_mem haJ,
          Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hstar : star ((-1 : ℂ) ^ (I.card - 1)) = (-1 : ℂ) ^ (I.card - 1) := by simp
        rw [hstar]
        have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨a, haI⟩
        have hneg1 : ((-1 : ℂ) ^ (I.card - 1)) * ((-1 : ℂ) ^ J.card) = -1 := by
          have hI : (-1 : ℂ) ^ I.card = -((-1 : ℂ) ^ (I.card - 1)) := by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
            ring
          have hsq : ((-1 : ℂ) ^ J.card) * ((-1 : ℂ) ^ J.card) = 1 := by
            rw [← mul_pow]; norm_num
          calc ((-1 : ℂ) ^ (I.card - 1)) * ((-1 : ℂ) ^ J.card)
              = -(((-1 : ℂ) ^ I.card) * ((-1 : ℂ) ^ J.card)) := by rw [hI]; ring
            _ = -(((-1 : ℂ) ^ J.card) * ((-1 : ℂ) ^ J.card)) := by rw [hpar]
            _ = -1 := by rw [hsq]
        rw [hneg1, neg_one_smul]
      · apply trace_eq_zero_of_conj_neg (majorana_sq a)
        have h1 : majorana a * ((majoranaMonomial I)ᴴ * majoranaMonomial J) * majorana a =
            (majorana a * majoranaMonomial I * majorana a)ᴴ *
              (majorana a * majoranaMonomial J * majorana a) := by
          simp only [Matrix.conjTranspose_mul, (majorana_isHermitian a).eq, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (majorana a) (majorana a), majorana_sq, Matrix.one_mul]
        rw [h1, majorana_conj_monomial_not_mem haI, majorana_conj_monomial_mem haJ,
          Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hstar : star ((-1 : ℂ) ^ I.card) = (-1 : ℂ) ^ I.card := by simp
        rw [hstar]
        have hpos : 1 ≤ J.card := Finset.card_pos.mpr ⟨a, haJ⟩
        have hneg1 : ((-1 : ℂ) ^ I.card) * ((-1 : ℂ) ^ (J.card - 1)) = -1 := by
          have hJ : (-1 : ℂ) ^ J.card = -((-1 : ℂ) ^ (J.card - 1)) := by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
            ring
          have hsq : ((-1 : ℂ) ^ I.card) * ((-1 : ℂ) ^ I.card) = 1 := by
            rw [← mul_pow]; norm_num
          calc ((-1 : ℂ) ^ I.card) * ((-1 : ℂ) ^ (J.card - 1))
              = -(((-1 : ℂ) ^ I.card) * ((-1 : ℂ) ^ J.card)) := by rw [hJ]; ring
            _ = -(((-1 : ℂ) ^ I.card) * ((-1 : ℂ) ^ I.card)) := by rw [← hpar]
            _ = -1 := by rw [hsq]
        rw [hneg1, neg_one_smul]
    · apply trace_eq_zero_of_conj_neg parityOp_sq_full
      have h1 : parityOp * ((majoranaMonomial I)ᴴ * majoranaMonomial J) * parityOp =
          (parityOp * majoranaMonomial I * parityOp)ᴴ *
            (parityOp * majoranaMonomial J * parityOp) := by
        simp only [Matrix.conjTranspose_mul, parityOp_isHermitian_full.eq, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc parityOp parityOp, parityOp_sq_full, Matrix.one_mul]
      rw [h1, parityOp_conj_monomial I, parityOp_conj_monomial J,
        Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hstar : star ((-1 : ℂ) ^ I.card) = (-1 : ℂ) ^ I.card := by simp
      rw [hstar]
      have hneg1 : ((-1 : ℂ) ^ I.card) * ((-1 : ℂ) ^ J.card) = -1 := by
        rcases neg_one_pow_eq_or ℂ I.card with hI | hI <;>
        rcases neg_one_pow_eq_or ℂ J.card with hJ | hJ
        · exact absurd (hI.trans hJ.symm) hpar
        · rw [hI, hJ]; norm_num
        · rw [hI, hJ]; norm_num
        · exact absurd (hI.trans hJ.symm) hpar
      rw [hneg1, neg_one_smul]

/-! ### 4. Fourier expansion in the Majorana monomial basis -/

private lemma majoranaMonomial_linearIndependent {Λ : Finset Site} {k₀ : ℕ} :
    LinearIndependent ℂ (majoranaMonomial (Λ := Λ) (k₀ := k₀)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg J
  have htr : ((majoranaMonomial J)ᴴ * ∑ I, g I • majoranaMonomial I).trace = 0 := by
    rw [hg, Matrix.mul_zero, Matrix.trace_zero]
  rw [Matrix.mul_sum, Matrix.trace_sum] at htr
  have hsum : ∑ I : Finset (MajoranaIdx Λ k₀),
      ((majoranaMonomial J)ᴴ * (g I • majoranaMonomial I)).trace =
      g J * (2 : ℂ) ^ (k₀ * Λ.card) := by
    rw [Finset.sum_eq_single J]
    · simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, majoranaMonomial_trace_ortho,
        ↓reduceIte]
    · intro I _ hne
      simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, majoranaMonomial_trace_ortho,
        Ne.symm hne, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum] at htr
  exact (mul_eq_zero.mp htr).resolve_right (pow_ne_zero _ (by norm_num))

/-- Every operator in `Cl(Λ)` equals its Majorana monomial Fourier expansion. -/
theorem clOp_monomial_expansion {Λ : Finset Site} {k₀ : ℕ} (X : ClOp Λ k₀) :
    X = ((2 : ℂ) ^ (k₀ * Λ.card))⁻¹ •
      ∑ I ∈ (Finset.univ : Finset (MajoranaIdx Λ k₀)).powerset,
        ((majoranaMonomial I)ᴴ * X).trace • majoranaMonomial I := by
  have hcard : Fintype.card (Finset (MajoranaIdx Λ k₀)) = Module.finrank ℂ (ClOp Λ k₀) := by
    rw [Fintype.card_finset, Module.finrank_matrix, Module.finrank_self, mul_one, card_fockBasis]
    have hidx : Fintype.card (MajoranaIdx Λ k₀) = k₀ * Λ.card + k₀ * Λ.card := by
      simp only [MajoranaIdx, FermPairIdx, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      ring
    rw [hidx, pow_add]
  let b := basisOfLinearIndependentOfCardEqFinrank
    (majoranaMonomial_linearIndependent (Λ := Λ) (k₀ := k₀)) hcard
  have hX : X = ∑ I : Finset (MajoranaIdx Λ k₀), b.repr X I • majoranaMonomial I := by
    simpa [b, coe_basisOfLinearIndependentOfCardEqFinrank] using (b.sum_repr X).symm
  have hcoeff : ∀ J : Finset (MajoranaIdx Λ k₀),
      ((majoranaMonomial J)ᴴ * X).trace = b.repr X J * (2 : ℂ) ^ (k₀ * Λ.card) := by
    intro J
    conv_lhs => rw [hX]
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single J]
    · simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, majoranaMonomial_trace_ortho,
        ↓reduceIte]
    · intro I _ hne
      simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, majoranaMonomial_trace_ortho,
        Ne.symm hne, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpow : (Finset.univ : Finset (MajoranaIdx Λ k₀)).powerset = Finset.univ := by
    ext I; simp
  rw [hpow]
  conv_lhs => rw [hX]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro I _
  rw [hcoeff I, smul_smul]
  congr 1
  have hne : (2 : ℂ) ^ (k₀ * Λ.card) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hne]

/-! ### 5. Fourier characterizations of parity-evenness and fermionic support -/

private lemma isParityEven_iff_conj {Λ : Finset Site} {k₀ : ℕ} (X : ClOp Λ k₀) :
    IsParityEven X ↔ parityOp * X * parityOp = X := by
  constructor
  · intro h
    rw [h, Matrix.mul_assoc, parityOp_sq_full, Matrix.mul_one]
  · intro h
    calc parityOp * X = parityOp * (parityOp * X * parityOp) := by rw [h]
      _ = (parityOp * parityOp) * X * parityOp := by simp only [Matrix.mul_assoc]
      _ = X * parityOp := by rw [parityOp_sq_full, Matrix.one_mul]

private lemma isParityEven_trace_eq_zero_of_odd {Λ : Finset Site} {k₀ : ℕ}
    {X : ClOp Λ k₀} (hEX : IsParityEven X) {I : Finset (MajoranaIdx Λ k₀)}
    (hodd : Odd I.card) :
    ((majoranaMonomial I)ᴴ * X).trace = 0 := by
  apply trace_eq_zero_of_conj_neg parityOp_sq_full
  have h1 : parityOp * ((majoranaMonomial I)ᴴ * X) * parityOp =
      (parityOp * majoranaMonomial I * parityOp)ᴴ * (parityOp * X * parityOp) := by
    simp only [Matrix.conjTranspose_mul, parityOp_isHermitian_full.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc parityOp parityOp, parityOp_sq_full, Matrix.one_mul]
  rw [h1, parityOp_conj_monomial I, (isParityEven_iff_conj X).mp hEX,
    Matrix.conjTranspose_smul, hodd.neg_one_pow, star_neg, star_one, neg_one_smul, Matrix.neg_mul]

private lemma isParityEven_of_trace_odd_zero {Λ : Finset Site} {k₀ : ℕ}
    {X : ClOp Λ k₀}
    (h : ∀ I : Finset (MajoranaIdx Λ k₀), Odd I.card → ((majoranaMonomial I)ᴴ * X).trace = 0) :
    IsParityEven X := by
  rw [isParityEven_iff_conj]
  conv_lhs => rw [clOp_monomial_expansion X]
  conv_rhs => rw [clOp_monomial_expansion X]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro I _
  by_cases hev : Even I.card
  · rw [parityOp_conj_monomial I, hev.neg_one_pow, one_smul]
  · have hodd : Odd I.card := Nat.not_even_iff_odd.mp hev
    simp [h I hodd]

private lemma isFermSupportedOn_trace_eq_zero {Λ : Finset Site} {k₀ : ℕ}
    {S : Finset Site} {X : ClOp Λ k₀} (hSX : IsFermSupportedOn S X)
    {I : Finset (MajoranaIdx Λ k₀)} (hI : ¬ I ⊆ modesOf Λ k₀ S) :
    ((majoranaMonomial I)ᴴ * X).trace = 0 := by
  unfold IsFermSupportedOn at hSX
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hSX
  · intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨J, hJ, rfl⟩
    have hIJ : I ≠ J := fun heq => hI (heq ▸ Finset.mem_powerset.mp hJ)
    simp only [majoranaMonomial_trace_ortho, hIJ, ↓reduceIte]
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
  · intro c x _ hx
    rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

/-! ### 6. Lemma C.2, Part (1): Disjoint parity-even operators commute -/

private lemma majoranaMonomial_comm_of_disjoint_even {Λ : Finset Site} {k₀ : ℕ}
    {I J : Finset (MajoranaIdx Λ k₀)} (hDisj : Disjoint I J) (hEven : Even I.card) :
    majoranaMonomial I * majoranaMonomial J = majoranaMonomial J * majoranaMonomial I := by
  have hmem : ∀ a ∈ majoranaOrderedList J, a ∉ I := by
    intro a ha
    have haJ : a ∈ J := mem_majoranaOrderedList.mp ha
    exact Finset.disjoint_right.mp hDisj haJ
  rw [majoranaMonomial_eq_listProd J]
  generalize majoranaOrderedList J = L at hmem ⊢
  induction L with
  | nil => simp [majoranaListProd]
  | cons a t ih =>
    have haI : a ∉ I := hmem a List.mem_cons_self
    have htI : ∀ b ∈ t, b ∉ I := fun b hb => hmem b (List.mem_cons_of_mem a hb)
    have hcomm_a : majorana a * majoranaMonomial I = majoranaMonomial I * majorana a := by
      have h1 := majorana_mul_listProd_not_mem (L := majoranaOrderedList I)
        (fun h => haI (mem_majoranaOrderedList.mp h))
      rw [majoranaOrderedList_length, hEven.neg_one_pow, one_smul] at h1
      exact h1
    change majoranaMonomial I * (majorana a * majoranaListProd t) =
      (majorana a * majoranaListProd t) * majoranaMonomial I
    calc majoranaMonomial I * (majorana a * majoranaListProd t)
        = (majoranaMonomial I * majorana a) * majoranaListProd t := by simp only [Matrix.mul_assoc]
      _ = (majorana a * majoranaMonomial I) * majoranaListProd t := by rw [← hcomm_a]
      _ = majorana a * (majoranaMonomial I * majoranaListProd t) := by simp only [Matrix.mul_assoc]
      _ = majorana a * (majoranaListProd t * majoranaMonomial I) := by rw [ih htI]
      _ = (majorana a * majoranaListProd t) * majoranaMonomial I := by simp only [Matrix.mul_assoc]

/-- **Lemma C.2, Part (1)**: Parity-even operators supported on disjoint subsets commute. -/
theorem lemma_C_2_part1_disjoint_even_comm {Λ : Finset Site} {k₀ : ℕ}
    (A B : Finset Site) (X Y : ClOp Λ k₀)
    (hDisj : Disjoint A B)
    (hAX : IsFermSupportedOn A X) (hEX : IsParityEven X)
    (hBY : IsFermSupportedOn B Y) (hEY : IsParityEven Y) :
    X * Y = Y * X := by
  have _ := hEY
  rw [clOp_monomial_expansion X, clOp_monomial_expansion Y]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sum_mul, Matrix.mul_sum,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro I _
  apply Finset.sum_congr rfl; intro J _
  by_cases hI : I ⊆ modesOf Λ k₀ A
  · by_cases hIe : Even I.card
    · by_cases hJ : J ⊆ modesOf Λ k₀ B
      · have hIJ : Disjoint I J := by
          rw [Finset.disjoint_left]
          intro a haI haJ
          have haA : (a.1.1 : Site) ∈ A := (Finset.mem_filter.mp (hI haI)).2
          have haB : (a.1.1 : Site) ∈ B := (Finset.mem_filter.mp (hJ haJ)).2
          exact Finset.disjoint_left.mp hDisj haA haB
        rw [majoranaMonomial_comm_of_disjoint_even hIJ hIe]
        congr 1; ring
      · rw [isFermSupportedOn_trace_eq_zero hBY hJ]; simp
    · rw [isParityEven_trace_eq_zero_of_odd hEX (Nat.not_even_iff_odd.mp hIe)]; simp
  · rw [isFermSupportedOn_trace_eq_zero hAX hI]; simp

/-! ### 7. Lemma C.2, Part (2): CAR conditional expectation `carCondExp` -/

private lemma majoranaListProd_perm {Λ : Finset Site} {k₀ : ℕ}
    {L₁ L₂ : List (MajoranaIdx Λ k₀)} (hp : L₁.Perm L₂) (hnd : L₁.Nodup) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ majoranaListProd L₁ = ε • majoranaListProd L₂ := by
  induction hp with
  | nil => exact ⟨1, Or.inl rfl, by simp⟩
  | cons a hp ih =>
    rcases ih (List.nodup_cons.mp hnd).2 with ⟨ε, hε, heq⟩
    refine ⟨ε, hε, ?_⟩
    change majorana a * majoranaListProd _ = ε • (majorana a * majoranaListProd _)
    rw [heq, Matrix.mul_smul]
  | swap b a l =>
    have hab : a ≠ b := by
      have h1 := (List.nodup_cons.mp hnd).1
      intro h; exact h1 (h ▸ List.mem_cons_self)
    refine ⟨-1, Or.inr rfl, ?_⟩
    change majorana a * (majorana b * majoranaListProd l) =
      (-1 : ℂ) • (majorana b * (majorana a * majoranaListProd l))
    rw [← Matrix.mul_assoc, majorana_mul_ne hab, Matrix.neg_mul, neg_one_smul, Matrix.mul_assoc]
  | trans hp₁ hp₂ ih₁ ih₂ =>
    rcases ih₁ hnd with ⟨ε₁, hε₁, heq₁⟩
    rcases ih₂ (hp₁.nodup_iff.mp hnd) with ⟨ε₂, hε₂, heq₂⟩
    refine ⟨ε₁ * ε₂, ?_, ?_⟩
    · rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> simp
    · rw [heq₁, heq₂, smul_smul]

private lemma majoranaMonomial_symmDiff_singleton {Λ : Finset Site} {k₀ : ℕ}
    (J : Finset (MajoranaIdx Λ k₀)) (a : MajoranaIdx Λ k₀) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      majoranaMonomial (symmDiff J {a}) = ε • (majorana a * majoranaMonomial J) := by
  by_cases ha : a ∈ J
  · have hsd : symmDiff J {a} = J.erase a := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hx : x = a <;> simp [hx, ha]
    rw [hsd]
    have hperm : (majoranaOrderedList J).Perm (a :: majoranaOrderedList (J.erase a)) := by
      refine (majoranaOrderedList_perm J).trans ?_
      refine List.Perm.trans ?_ (List.Perm.cons a (majoranaOrderedList_perm (J.erase a)).symm)
      rw [List.perm_ext_iff_of_nodup J.nodup_toList
        (List.nodup_cons.mpr ⟨by simp, (J.erase a).nodup_toList⟩)]
      intro x
      simp only [Finset.mem_toList, List.mem_cons, Finset.mem_erase]
      by_cases hx : x = a <;> simp [hx, ha]
    rcases majoranaListProd_perm hperm (majoranaOrderedList_nodup J) with ⟨ε, hε, heq⟩
    refine ⟨ε, hε, ?_⟩
    have hεsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    change majoranaListProd (majoranaOrderedList (J.erase a)) =
      ε • (majorana a * majoranaListProd (majoranaOrderedList J))
    rw [heq]
    change majoranaListProd (majoranaOrderedList (J.erase a)) =
      ε • (majorana a * (ε • (majorana a * majoranaListProd (majoranaOrderedList (J.erase a)))))
    rw [Matrix.mul_smul, smul_smul, hεsq, one_smul, ← Matrix.mul_assoc, majorana_sq, Matrix.one_mul]
  · have hsd : symmDiff J {a} = insert a J := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hx : x = a <;> simp [hx, ha]
    rw [hsd]
    have hperm : (majoranaOrderedList (insert a J)).Perm (a :: majoranaOrderedList J) := by
      refine (majoranaOrderedList_perm (insert a J)).trans ?_
      refine List.Perm.trans ?_ (List.Perm.cons a (majoranaOrderedList_perm J).symm)
      rw [List.perm_ext_iff_of_nodup (insert a J).nodup_toList
        (List.nodup_cons.mpr ⟨by simp [ha], J.nodup_toList⟩)]
      intro x
      simp only [Finset.mem_toList, List.mem_cons, Finset.mem_insert]
    exact majoranaListProd_perm hperm (majoranaOrderedList_nodup (insert a J))

private lemma liftMode_injective {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) :
    Function.Injective (liftMode (k₀ := k₀) hS) := by
  intro a b h
  rcases a with ⟨⟨⟨x, hx⟩, i⟩, s⟩
  rcases b with ⟨⟨⟨y, hy⟩, j⟩, t⟩
  simp only [liftMode, Prod.mk.injEq, Subtype.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
  rfl

private lemma image_liftMode_eq_modesOf {Λ T : Finset Site} {k₀ : ℕ} (hT : T ⊆ Λ) :
    (Finset.univ : Finset (MajoranaIdx T k₀)).image (liftMode hT) = modesOf Λ k₀ T := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and, modesOf, Finset.mem_filter]
  constructor
  · rintro ⟨b, rfl⟩; exact b.1.1.2
  · intro ha
    refine ⟨((⟨a.1.1.1, ha⟩, a.1.2), a.2), ?_⟩
    cases a; rfl

private lemma card_modesOf_subset {Λ T : Finset Site} {k₀ : ℕ} (hT : T ⊆ Λ) :
    (modesOf Λ k₀ T).card = 2 * k₀ * T.card := by
  rw [← image_liftMode_eq_modesOf hT, Finset.card_image_of_injective _ (liftMode_injective hT),
    Finset.card_univ]
  simp only [MajoranaIdx, FermPairIdx, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  ring

private lemma card_powerset_modesOf_sdiff (Λ S : Finset Site) (k₀ : ℕ) :
    ((modesOf Λ k₀ (Λ \ S)).powerset).card = 2 ^ (2 * k₀ * (Λ \ S).card) := by
  rw [Finset.card_powerset, card_modesOf_subset Finset.sdiff_subset]

private lemma carCondExp_monomial_even {Λ : Finset Site} {k₀ : ℕ}
    (S : Finset Site) {I : Finset (MajoranaIdx Λ k₀)} (hEven : Even I.card) :
    carCondExp S (majoranaMonomial I) =
      if I ⊆ modesOf Λ k₀ S then majoranaMonomial I else 0 := by
  unfold carCondExp
  by_cases hI : I ⊆ modesOf Λ k₀ S
  · simp only [hI, ↓reduceIte]
    have hsum : ∑ J ∈ (modesOf Λ k₀ (Λ \ S)).powerset,
        (majoranaMonomial J)ᴴ * majoranaMonomial I * majoranaMonomial J =
        ((modesOf Λ k₀ (Λ \ S)).powerset.card : ℂ) • majoranaMonomial I := by
      calc ∑ J ∈ (modesOf Λ k₀ (Λ \ S)).powerset,
            (majoranaMonomial J)ᴴ * majoranaMonomial I * majoranaMonomial J
          = ∑ _J ∈ (modesOf Λ k₀ (Λ \ S)).powerset, majoranaMonomial I := by
            apply Finset.sum_congr rfl
            intro J hJ
            have hJsub : J ⊆ modesOf Λ k₀ (Λ \ S) := Finset.mem_powerset.mp hJ
            have hDisj : Disjoint I J := by
              rw [Finset.disjoint_left]
              intro a haI haJ
              have haS : (a.1.1 : Site) ∈ S := (Finset.mem_filter.mp (hI haI)).2
              have haNS : (a.1.1 : Site) ∈ Λ \ S := (Finset.mem_filter.mp (hJsub haJ)).2
              exact (Finset.mem_sdiff.mp haNS).2 haS
            rw [Matrix.mul_assoc, majoranaMonomial_comm_of_disjoint_even hDisj hEven,
              ← Matrix.mul_assoc, majoranaMonomial_isUnitary J, Matrix.one_mul]
        _ = ((modesOf Λ k₀ (Λ \ S)).powerset.card : ℂ) • majoranaMonomial I := by
            rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hsum, card_powerset_modesOf_sdiff, smul_smul]
    have hne : (2 : ℂ) ^ (2 * k₀ * (Λ \ S).card) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast
    rw [inv_mul_cancel₀ hne, one_smul]
  · simp only [hI, ↓reduceIte]
    have hex : ∃ a ∈ I, a ∉ modesOf Λ k₀ S := Finset.not_subset.mp hI
    rcases hex with ⟨a, haI, haNS⟩
    have haDiff : a ∈ modesOf Λ k₀ (Λ \ S) := by
      simp only [modesOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at haNS ⊢
      exact ⟨a.1.1.2, haNS⟩
    set P := (modesOf Λ k₀ (Λ \ S)).powerset
    set f : Finset (MajoranaIdx Λ k₀) → ClOp Λ k₀ :=
      fun J => (majoranaMonomial J)ᴴ * majoranaMonomial I * majoranaMonomial J
    have hmap : ∀ J ∈ P, symmDiff J {a} ∈ P := by
      intro J hJ
      rw [Finset.mem_powerset] at hJ ⊢
      intro x hx
      rw [Finset.mem_symmDiff, Finset.mem_singleton] at hx
      rcases hx with ⟨hxJ, _⟩ | ⟨rfl, _⟩
      · exact hJ hxJ
      · exact haDiff
    have hflip : ∀ J : Finset (MajoranaIdx Λ k₀), f (symmDiff J {a}) = -f J := by
      intro J
      rcases majoranaMonomial_symmDiff_singleton J a with ⟨ε, hε, hJ'⟩
      have hε2 : ε * star ε = 1 := by rcases hε with rfl | rfl <;> simp
      have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨a, haI⟩
      have hodd : Odd (I.card - 1) := by
        rcases hEven with ⟨m, hm⟩
        refine ⟨m - 1, ?_⟩
        omega
      have hconj_a : majorana a * majoranaMonomial I * majorana a = -majoranaMonomial I := by
        rw [majorana_conj_monomial_mem haI, hodd.neg_one_pow, neg_one_smul]
      simp only [f, hJ', Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        (majorana_isHermitian a).eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [hε2, one_smul]
      calc (majoranaMonomial J)ᴴ * majorana a * majoranaMonomial I * (majorana a * majoranaMonomial J)
          = (majoranaMonomial J)ᴴ * (majorana a * majoranaMonomial I * majorana a) * majoranaMonomial J := by
              simp only [Matrix.mul_assoc]
        _ = (majoranaMonomial J)ᴴ * (-majoranaMonomial I) * majoranaMonomial J := by rw [hconj_a]
        _ = -((majoranaMonomial J)ᴴ * majoranaMonomial I * majoranaMonomial J) := by
              simp only [Matrix.mul_neg, Matrix.neg_mul]
    have hsum_neg : ∑ J ∈ P, f J = -(∑ J ∈ P, f J) := by
      have hbij : ∑ J ∈ P, f J = ∑ J ∈ P, f (symmDiff J {a}) := by
        refine Finset.sum_nbij (fun J => symmDiff J {a}) hmap ?_ ?_ ?_
        · intro J₁ _ J₂ _ h
          have h' := congrArg (fun K => symmDiff K {a}) h
          simpa using h'
        · intro J hJ
          exact ⟨symmDiff J {a}, hmap J hJ, by simp⟩
        · intro J _; simp
      conv_lhs => rw [hbij]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun J _ => hflip J
    have hsum0 : ∑ J ∈ P, f J = 0 := by
      have h2 : (2 : ℂ) • (∑ J ∈ P, f J) = 0 := by
        rw [two_smul]
        nth_rw 2 [hsum_neg]
        exact add_neg_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hsum0, smul_zero]

private lemma carCondExp_add {Λ : Finset Site} {k₀ : ℕ}
    (S : Finset Site) (X Y : ClOp Λ k₀) :
    carCondExp S (X + Y) = carCondExp S X + carCondExp S Y := by
  simp only [carCondExp, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]

private lemma carCondExp_smul {Λ : Finset Site} {k₀ : ℕ}
    (S : Finset Site) (c : ℂ) (X : ClOp Λ k₀) :
    carCondExp S (c • X) = c • carCondExp S X := by
  unfold carCondExp
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
  rw [smul_comm]

private lemma carCondExp_zero {Λ : Finset Site} {k₀ : ℕ} (S : Finset Site) :
    carCondExp S (0 : ClOp Λ k₀) = 0 := by
  unfold carCondExp
  simp only [Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero, smul_zero]

private lemma carCondExp_sum {Λ : Finset Site} {k₀ : ℕ} {ι : Type*}
    (S : Finset Site) (s : Finset ι) (f : ι → ClOp Λ k₀) :
    carCondExp S (∑ i ∈ s, f i) = ∑ i ∈ s, carCondExp S (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, carCondExp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, carCondExp_add, ih, Finset.sum_insert ha]

private lemma opNorm_le_one_of_isUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitaryMat U) :
    opNorm U ≤ 1 := by
  let L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    (Matrix.toEuclideanLin U).toContinuousLinearMap
  have hnormU : ‖L‖ = opNorm U := by
    change ‖(Matrix.toEuclideanLin U).toContinuousLinearMap‖ = ‖U‖
    rw [Matrix.l2_opNorm_def]; rfl
  rw [← hnormU]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  let v : ι → ℂ := (WithLp.equiv 2 (ι → ℂ)) x
  have hsq_eq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hL : ‖L x‖ ^ 2 = ∑ i : ι, ‖(U *ᵥ v) i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    have hx : ‖x‖ ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    have hcomplex : ((∑ i : ι, ‖(U *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) = ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = ∑ i : ι, ((‖(U *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def]
        apply Finset.sum_congr rfl; intro i _
        rw [Complex.conj_mul']; push_cast; rfl
      have h2 : star v ⬝ᵥ v = ∑ i : ι, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def]
        apply Finset.sum_congr rfl; intro i _
        rw [Complex.conj_mul']; push_cast; rfl
      have h3 : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
        have h' : star v ⬝ᵥ ((Uᴴ * U) *ᵥ v) = star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
            star_star]
        rw [← h', hU, Matrix.one_mulVec]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2, h3]
    rw [hL, hx]
    exact Complex.ofReal_injective hcomplex
  have hle : ‖L x‖ ^ 2 ≤ ‖x‖ ^ 2 := le_of_eq hsq_eq
  nlinarith [norm_nonneg (L x), norm_nonneg x]

private lemma opNorm_unitary_conj_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitaryMat U) (X : Matrix ι ι ℂ) :
    opNorm (Uᴴ * X * U) ≤ opNorm X := by
  have h1 : opNorm U ≤ 1 := opNorm_le_one_of_isUnitary hU
  have h2 : opNorm Uᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact h1
  have hX0 : 0 ≤ opNorm X := opNorm_nonneg X
  have hU0 : 0 ≤ opNorm U := opNorm_nonneg U
  have hstep1 : opNorm (Uᴴ * X) ≤ opNorm X := by
    calc opNorm (Uᴴ * X) ≤ opNorm Uᴴ * opNorm X := opNorm_mul_le _ _
      _ ≤ 1 * opNorm X := mul_le_mul_of_nonneg_right h2 hX0
      _ = opNorm X := one_mul _
  calc opNorm (Uᴴ * X * U)
      ≤ opNorm (Uᴴ * X) * opNorm U := opNorm_mul_le _ _
    _ ≤ opNorm X * 1 := mul_le_mul hstep1 h1 hU0 hX0
    _ = opNorm X := mul_one _

private lemma carCondExp_one {Λ : Finset Site} {k₀ : ℕ} (S : Finset Site) :
    carCondExp S (1 : ClOp Λ k₀) = 1 := by
  unfold carCondExp
  have hsum : ∑ I ∈ (modesOf Λ k₀ (Λ \ S)).powerset,
      (majoranaMonomial I)ᴴ * (1 : ClOp Λ k₀) * majoranaMonomial I =
      ((2 : ℂ) ^ (2 * k₀ * (Λ \ S).card)) • (1 : ClOp Λ k₀) := by
    calc ∑ I ∈ (modesOf Λ k₀ (Λ \ S)).powerset,
          (majoranaMonomial I)ᴴ * (1 : ClOp Λ k₀) * majoranaMonomial I
        = ∑ _I ∈ (modesOf Λ k₀ (Λ \ S)).powerset, (1 : ClOp Λ k₀) := by
          apply Finset.sum_congr rfl; intro I _
          rw [Matrix.mul_one, majoranaMonomial_isUnitary I]
      _ = ((modesOf Λ k₀ (Λ \ S)).powerset.card : ℂ) • (1 : ClOp Λ k₀) := by
          rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
      _ = ((2 : ℂ) ^ (2 * k₀ * (Λ \ S).card)) • (1 : ClOp Λ k₀) := by
          rw [card_powerset_modesOf_sdiff]; push_cast; rfl
  have hne : (2 : ℂ) ^ (2 * k₀ * (Λ \ S).card) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hsum, smul_smul, inv_mul_cancel₀ hne, one_smul]

private lemma carCondExp_isParityEven {Λ : Finset Site} {k₀ : ℕ}
    (S : Finset Site) {X : ClOp Λ k₀} (hEX : IsParityEven X) :
    IsParityEven (carCondExp S X) := by
  rw [isParityEven_iff_conj]
  unfold carCondExp
  rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun I _ => ?_)
  have h1 : parityOp * ((majoranaMonomial I)ᴴ * X * majoranaMonomial I) * parityOp =
      (parityOp * majoranaMonomial I * parityOp)ᴴ * (parityOp * X * parityOp) *
        (parityOp * majoranaMonomial I * parityOp) := by
    simp only [Matrix.conjTranspose_mul, parityOp_isHermitian_full.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc parityOp parityOp, parityOp_sq_full, Matrix.one_mul,
      ← Matrix.mul_assoc parityOp parityOp, parityOp_sq_full, Matrix.one_mul]
  rw [h1, parityOp_conj_monomial I, (isParityEven_iff_conj X).mp hEX,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have hstar : star ((-1 : ℂ) ^ I.card) = (-1 : ℂ) ^ I.card := by simp
  have hsq : ((-1 : ℂ) ^ I.card) * ((-1 : ℂ) ^ I.card) = 1 := by
    rw [← mul_pow]; norm_num
  rw [hstar, hsq, one_smul]

private lemma carCondExp_isFermSupportedOn {Λ : Finset Site} {k₀ : ℕ}
    (S : Finset Site) {X : ClOp Λ k₀} (hEX : IsParityEven X) :
    IsFermSupportedOn S (carCondExp S X) := by
  have hexp : carCondExp S X =
      ((2 : ℂ) ^ (k₀ * Λ.card))⁻¹ •
        ∑ I ∈ (Finset.univ : Finset (MajoranaIdx Λ k₀)).powerset,
          ((majoranaMonomial I)ᴴ * X).trace • carCondExp S (majoranaMonomial I) := by
    conv_lhs => rw [clOp_monomial_expansion X]
    rw [carCondExp_smul, carCondExp_sum]
    congr 1
    apply Finset.sum_congr rfl; intro I _
    rw [carCondExp_smul]
  rw [hexp]
  unfold IsFermSupportedOn
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro I _
  by_cases hEven : Even I.card
  · rw [carCondExp_monomial_even S hEven]
    by_cases hI : I ⊆ modesOf Λ k₀ S
    · simp only [hI, ↓reduceIte]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨I, Finset.mem_powerset.mpr hI, rfl⟩)
    · simp only [hI, ↓reduceIte, smul_zero]
      exact Submodule.zero_mem _
  · rw [isParityEven_trace_eq_zero_of_odd hEX (Nat.not_even_iff_odd.mp hEven), zero_smul]
    exact Submodule.zero_mem _

private lemma carCondExp_isHermitian {Λ : Finset Site} {k₀ : ℕ}
    (S : Finset Site) {X : ClOp Λ k₀} (hH : X.IsHermitian) :
    (carCondExp S X).IsHermitian := by
  unfold carCondExp Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hstarN : star (((2 : ℂ) ^ (2 * k₀ * (Λ \ S).card))⁻¹) =
      ((2 : ℂ) ^ (2 * k₀ * (Λ \ S).card))⁻¹ := by
    simp
  rw [hstarN]
  congr 1
  apply Finset.sum_congr rfl
  intro I _
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq,
    Matrix.mul_assoc]

private lemma carCondExp_opNorm_le {Λ : Finset Site} {k₀ : ℕ}
    (S : Finset Site) (X : ClOp Λ k₀) :
    opNorm (carCondExp S X) ≤ opNorm X := by
  set P := (modesOf Λ k₀ (Λ \ S)).powerset
  set N : ℕ := 2 ^ (2 * k₀ * (Λ \ S).card)
  have hPcard : P.card = N := card_powerset_modesOf_sdiff Λ S k₀
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdef : carCondExp S X = ((N : ℂ)⁻¹) • ∑ I ∈ P,
      (majoranaMonomial I)ᴴ * X * majoranaMonomial I := by
    unfold carCondExp; simp [N, P]
  rw [hdef]
  change ‖((N : ℂ)⁻¹) • ∑ I ∈ P, (majoranaMonomial I)ᴴ * X * majoranaMonomial I‖ ≤ opNorm X
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ I ∈ P, (majoranaMonomial I)ᴴ * X * majoranaMonomial I‖
      ≤ (N : ℝ)⁻¹ * ∑ I ∈ P, opNorm ((majoranaMonomial I)ᴴ * X * majoranaMonomial I) := by
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ _I ∈ P, opNorm X := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun I _ =>
          opNorm_unitary_conj_le (majoranaMonomial_isUnitary I) X
    _ = (N : ℝ)⁻¹ * ((N : ℝ) * opNorm X) := by
        rw [Finset.sum_const, nsmul_eq_mul, hPcard]
    _ = opNorm X := by field_simp [ne_of_gt hNpos]

private lemma carCondExp_comp {Λ : Finset Site} {k₀ : ℕ}
    (S₁ S₂ : Finset Site) {X : ClOp Λ k₀} (hEX : IsParityEven X) :
    carCondExp S₁ (carCondExp S₂ X) = carCondExp (S₁ ∩ S₂) X := by
  conv_lhs => rw [clOp_monomial_expansion X]
  conv_rhs => rw [clOp_monomial_expansion X]
  simp only [carCondExp_smul, carCondExp_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro I _
  by_cases hEven : Even I.card
  · rw [carCondExp_monomial_even S₂ hEven, carCondExp_monomial_even (S₁ ∩ S₂) hEven]
    by_cases h2 : I ⊆ modesOf Λ k₀ S₂
    · simp only [h2, ↓reduceIte]
      rw [carCondExp_monomial_even S₁ hEven]
      have hiff : I ⊆ modesOf Λ k₀ (S₁ ∩ S₂) ↔ I ⊆ modesOf Λ k₀ S₁ := by
        constructor
        · intro h a ha
          have hm := (Finset.mem_filter.mp (h ha)).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_inter.mp hm).1⟩
        · intro h a ha
          have hm1 := (Finset.mem_filter.mp (h ha)).2
          have hm2 := (Finset.mem_filter.mp (h2 ha)).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, Finset.mem_inter.mpr ⟨hm1, hm2⟩⟩
      by_cases h1 : I ⊆ modesOf Λ k₀ S₁
      · simp only [h1, hiff.mpr h1, ↓reduceIte]
      · simp only [h1, mt hiff.mp h1, ↓reduceIte]
    · have hnot : ¬ I ⊆ modesOf Λ k₀ (S₁ ∩ S₂) := by
        intro h; apply h2; intro a ha
        have hm := (Finset.mem_filter.mp (h ha)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_inter.mp hm).2⟩
      simp only [h2, hnot, ↓reduceIte, smul_zero, carCondExp_zero]
  · have h0 := isParityEven_trace_eq_zero_of_odd hEX (Nat.not_even_iff_odd.mp hEven)
    simp only [h0, zero_smul]

private lemma carCondExp_comm_bound {Λ : Finset Site} {k₀ : ℕ}
    (S : Finset Site) (X : ClOp Λ k₀) :
    ∃ I ∈ (modesOf Λ k₀ (Λ \ S)).powerset,
      opNorm (X - carCondExp S X) ≤
        opNorm (X * majoranaMonomial I - majoranaMonomial I * X) := by
  set P := (modesOf Λ k₀ (Λ \ S)).powerset
  set N : ℕ := 2 ^ (2 * k₀ * (Λ \ S).card)
  have hPcard : P.card = N := card_powerset_modesOf_sdiff Λ S k₀
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hNpos
  have hPne : P.Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  obtain ⟨I₀, hI₀P, hmax⟩ := Finset.exists_max_image P
    (fun I => opNorm (X * majoranaMonomial I - majoranaMonomial I * X)) hPne
  refine ⟨I₀, hI₀P, ?_⟩
  have hdiff : X - carCondExp S X =
      ((N : ℂ)⁻¹) • ∑ I ∈ P,
        (majoranaMonomial I)ᴴ * (majoranaMonomial I * X - X * majoranaMonomial I) := by
    have hXeq : X = ((N : ℂ)⁻¹) • ∑ _I ∈ P, X := by
      rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, hPcard, smul_smul, inv_mul_cancel₀ hNne,
        one_smul]
    have hce : carCondExp S X = ((N : ℂ)⁻¹) • ∑ I ∈ P,
        (majoranaMonomial I)ᴴ * X * majoranaMonomial I := by
      unfold carCondExp; simp [N, P]
    conv_lhs => rw [hce]; arg 1; rw [hXeq]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro I _
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, majoranaMonomial_isUnitary I, Matrix.one_mul,
      Matrix.mul_assoc]
  rw [hdiff]
  change ‖((N : ℂ)⁻¹) • ∑ I ∈ P,
      (majoranaMonomial I)ᴴ * (majoranaMonomial I * X - X * majoranaMonomial I)‖ ≤
    opNorm (X * majoranaMonomial I₀ - majoranaMonomial I₀ * X)
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  have hterm : ∀ I ∈ P,
      opNorm ((majoranaMonomial I)ᴴ * (majoranaMonomial I * X - X * majoranaMonomial I)) ≤
      opNorm (X * majoranaMonomial I₀ - majoranaMonomial I₀ * X) := by
    intro I hI
    have hU : opNorm (majoranaMonomial I)ᴴ ≤ 1 := by
      rw [opNorm_conjTranspose]
      exact opNorm_le_one_of_isUnitary (majoranaMonomial_isUnitary I)
    have hneg : opNorm (majoranaMonomial I * X - X * majoranaMonomial I) =
        opNorm (X * majoranaMonomial I - majoranaMonomial I * X) := by
      have h : majoranaMonomial I * X - X * majoranaMonomial I =
          -(X * majoranaMonomial I - majoranaMonomial I * X) := by abel
      change ‖_‖ = ‖_‖
      rw [h, norm_neg]
    calc opNorm ((majoranaMonomial I)ᴴ * (majoranaMonomial I * X - X * majoranaMonomial I))
        ≤ opNorm (majoranaMonomial I)ᴴ *
            opNorm (majoranaMonomial I * X - X * majoranaMonomial I) := opNorm_mul_le _ _
      _ ≤ 1 * opNorm (majoranaMonomial I * X - X * majoranaMonomial I) :=
          mul_le_mul_of_nonneg_right hU (opNorm_nonneg _)
      _ = opNorm (X * majoranaMonomial I - majoranaMonomial I * X) := by
          rw [one_mul, hneg]
      _ ≤ opNorm (X * majoranaMonomial I₀ - majoranaMonomial I₀ * X) := hmax I hI
  calc (N : ℝ)⁻¹ * ‖∑ I ∈ P,
          (majoranaMonomial I)ᴴ * (majoranaMonomial I * X - X * majoranaMonomial I)‖
      ≤ (N : ℝ)⁻¹ * ∑ I ∈ P,
          opNorm ((majoranaMonomial I)ᴴ * (majoranaMonomial I * X - X * majoranaMonomial I)) :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ _I ∈ P,
          opNorm (X * majoranaMonomial I₀ - majoranaMonomial I₀ * X) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I hI => hterm I hI) (by positivity)
    _ = (N : ℝ)⁻¹ * ((N : ℝ) * opNorm (X * majoranaMonomial I₀ - majoranaMonomial I₀ * X)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hPcard]
    _ = opNorm (X * majoranaMonomial I₀ - majoranaMonomial I₀ * X) := by
        field_simp [ne_of_gt hNpos]

/-- **Lemma C.2, Part (2)**: Complete properties of the CAR conditional expectation `carCondExp S`. -/
theorem lemma_C_2_part2_carCondExp {Λ : Finset Site} {k₀ : ℕ}
    (S S₁ S₂ : Finset Site) (X : ClOp Λ k₀) (hEX : IsParityEven X) :
    carCondExp S (1 : ClOp Λ k₀) = 1 ∧
    IsParityEven (carCondExp S X) ∧
    IsFermSupportedOn S (carCondExp S X) ∧
    (X.IsHermitian → (carCondExp S X).IsHermitian) ∧
    opNorm (carCondExp S X) ≤ opNorm X ∧
    carCondExp S₁ (carCondExp S₂ X) = carCondExp (S₁ ∩ S₂) X ∧
    ∃ I ∈ (modesOf Λ k₀ (Λ \ S)).powerset,
      opNorm (X - carCondExp S X) ≤
        opNorm (X * majoranaMonomial I - majoranaMonomial I * X) :=
  ⟨carCondExp_one S,
   carCondExp_isParityEven S hEX,
   carCondExp_isFermSupportedOn S hEX,
   carCondExp_isHermitian S,
   carCondExp_opNorm_le S X,
   carCondExp_comp S₁ S₂ hEX,
   carCondExp_comm_bound S X⟩

/-! ### 8. Lemma C.3: Parity-even `CommutingLocalAlgebraNet` -/

/-- **Lemma C.3**: `Cl⁺(Λ)` equipped with `carCondExp` forms a `CommutingLocalAlgebraNet`. -/
theorem lemma_C_3_parity_even_net_proof (Λ : Finset Site) (k₀ : ℕ) (hk₀ : 1 ≤ k₀) :
    ∃ net : CommutingLocalAlgebraNet Λ,
      net.Basis = FockBasis Λ k₀ ∧
      ∀ (S : Finset Site) (X : ClOp Λ k₀),
        IsFermSupportedOn S X ∧ IsParityEven X →
        ∃ h : net.Basis = FockBasis Λ k₀, net.inAlg S (h ▸ X) := by
  have _ := hk₀
  refine ⟨{
    Basis := FockBasis Λ k₀
    inAlg := fun S X => IsFermSupportedOn S X ∧ IsParityEven X
    condExp := carCondExp
    hDisjComm := fun S₁ S₂ hDisj X Y hX hY =>
      lemma_C_2_part1_disjoint_even_comm S₁ S₂ X Y hDisj hX.1 hX.2 hY.1 hY.2
    hCondExp_proj := fun S X hX =>
      let h := lemma_C_2_part2_carCondExp S S S X hX.2
      ⟨h.2.2.1, h.2.1⟩
    hCondExp_comp := fun S₁ S₂ X hX =>
      (lemma_C_2_part2_carCondExp S₁ S₁ S₂ X hX.2).2.2.2.2.2.1
    hCondExp_contr := fun S X hX =>
      (lemma_C_2_part2_carCondExp S S S X hX.2).2.2.2.2.1
  }, rfl, fun S X h => ⟨rfl, h⟩⟩

/-! ### 9. Quadratic Majorana commutator `[H₀, γ_a] = -i (A₀ γ)_a` -/

/-- Quadratic Majorana commutator `[H₀, γ_a] = -i ∑_b (A₀)_{ab} γ_b`. -/
theorem quadHam_comm_majorana {Λ : Finset Site} {k₀ r : ℕ} {J lam : ℝ}
    (sys : QuadraticMajoranaHam Λ k₀ r J lam) (a : MajoranaIdx Λ k₀) :
    sys.H0 * majorana a - majorana a * sys.H0 =
      (-Complex.I) • ∑ b : MajoranaIdx Λ k₀, (sys.A₀ a b : ℂ) • majorana b := by
  unfold QuadraticMajoranaHam.H0
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.sum_mul, Matrix.mul_sum,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ b c : MajoranaIdx Λ k₀,
      (majorana b * majorana c) * majorana a - majorana a * (majorana b * majorana c) =
      (if c = a then (2 : ℂ) • majorana b else 0) -
        (if b = a then (2 : ℂ) • majorana c else 0) := by
    intro b c
    have hca := majorana_anticomm c a
    have hba := majorana_anticomm b a
    have hident : (majorana b * majorana c) * majorana a - majorana a * (majorana b * majorana c) =
        majorana b * (majorana c * majorana a + majorana a * majorana c) -
        (majorana b * majorana a + majorana a * majorana b) * majorana c := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      abel
    rw [hident, hca, hba]
    congr 1
    · by_cases h : c = a <;> simp [h]
    · by_cases h : b = a <;> simp [h]
  have hsum :
      ∑ b : MajoranaIdx Λ k₀,
        ((∑ c : MajoranaIdx Λ k₀, (sys.A₀ b c : ℂ) • (majorana b * majorana c)) * majorana a -
          majorana a * ∑ c : MajoranaIdx Λ k₀, (sys.A₀ b c : ℂ) • (majorana b * majorana c)) =
      (-4 : ℂ) • ∑ b : MajoranaIdx Λ k₀, (sys.A₀ a b : ℂ) • majorana b := by
    have h1 : ∀ b : MajoranaIdx Λ k₀,
        (∑ c : MajoranaIdx Λ k₀, (sys.A₀ b c : ℂ) • (majorana b * majorana c)) * majorana a -
          majorana a * ∑ c : MajoranaIdx Λ k₀, (sys.A₀ b c : ℂ) • (majorana b * majorana c) =
        (∑ c : MajoranaIdx Λ k₀,
          (sys.A₀ b c : ℂ) • (if c = a then (2 : ℂ) • majorana b else 0)) -
        (∑ c : MajoranaIdx Λ k₀,
          (sys.A₀ b c : ℂ) • (if b = a then (2 : ℂ) • majorana c else 0)) := by
      intro b
      rw [Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro c _
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, hterm b c, smul_sub]
    simp_rw [h1]
    rw [Finset.sum_sub_distrib]
    have hfirst :
        ∑ b : MajoranaIdx Λ k₀, ∑ c : MajoranaIdx Λ k₀,
          (sys.A₀ b c : ℂ) • (if c = a then (2 : ℂ) • majorana b else 0) =
        (-2 : ℂ) • ∑ b : MajoranaIdx Λ k₀, (sys.A₀ a b : ℂ) • majorana b := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, smul_smul]
        have hskew : sys.A₀ b a = -sys.A₀ a b := by
          have h := congrFun (congrFun sys.hSkew a) b
          simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
        rw [hskew]; push_cast; congr 1; ring
      · intro c _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsecond :
        ∑ b : MajoranaIdx Λ k₀, ∑ c : MajoranaIdx Λ k₀,
          (sys.A₀ b c : ℂ) • (if b = a then (2 : ℂ) • majorana c else 0) =
        (2 : ℂ) • ∑ b : MajoranaIdx Λ k₀, (sys.A₀ a b : ℂ) • majorana b := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro c _
        simp only [↓reduceIte, smul_smul]
        congr 1; ring
      · intro b _ hne
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfirst, hsecond, ← sub_smul]
    congr 1; norm_num
  rw [hsum, smul_smul]
  congr 1; ring

/-! ### 10. Mode-grouped fermionic partial trace positivity and parity-evenness -/

private def liftPair {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (p : FermPairIdx S k₀) : FermPairIdx Λ k₀ :=
  (⟨p.1.1, hS p.1.2⟩, p.2)

private def liftOutPair {Λ S : Finset Site} {k₀ : ℕ}
    (r : FermPairIdx (Λ \ S) k₀) : FermPairIdx Λ k₀ :=
  (⟨r.1.1, (Finset.mem_sdiff.mp r.1.2).1⟩, r.2)

private def mergeFock {Λ S : Finset Site} {k₀ : ℕ}
    (σ : FockBasis S k₀) (η : FockBasis (Λ \ S) k₀) : FockBasis Λ k₀ :=
  fun p =>
    if hx : (p.1 : Site) ∈ S then
      σ (⟨p.1.1, hx⟩, p.2)
    else
      η (⟨p.1.1, Finset.mem_sdiff.mpr ⟨p.1.2, hx⟩⟩, p.2)

private def splitFock {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) :
    FockBasis Λ k₀ ≃ FockBasis S k₀ × FockBasis (Λ \ S) k₀ where
  toFun ξ := (fun p => ξ (liftPair hS p), fun r => ξ (liftOutPair r))
  invFun p := mergeFock p.1 p.2
  left_inv ξ := by
    ext ⟨⟨x, hx⟩, i⟩
    simp only [mergeFock, liftPair, liftOutPair]
    by_cases h : x ∈ S <;> simp [h]
  right_inv := by
    rintro ⟨σ, η⟩
    apply Prod.ext
    · ext ⟨⟨x, hx⟩, i⟩
      simp [mergeFock, liftPair, hx]
    · ext ⟨⟨x, hx⟩, i⟩
      have hnot : x ∉ S := (Finset.mem_sdiff.mp hx).2
      simp [mergeFock, liftOutPair, hnot]

private lemma splitFock_symm_apply {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (σ : FockBasis S k₀) (η : FockBasis (Λ \ S) k₀) :
    (splitFock hS).symm (σ, η) = mergeFock σ η :=
  rfl

private lemma splitFock_mergeFock {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (σ : FockBasis S k₀) (η : FockBasis (Λ \ S) k₀) :
    splitFock hS (mergeFock σ η) = (σ, η) :=
  (splitFock hS).apply_symm_apply (σ, η)

private lemma mergeFock_liftPair {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (σ : FockBasis S k₀) (η : FockBasis (Λ \ S) k₀) (p : FermPairIdx S k₀) :
    mergeFock σ η (liftPair hS p) = σ p := by
  simp [mergeFock, liftPair, p.1.2]

private lemma mergeFock_liftOutPair {Λ S : Finset Site} {k₀ : ℕ}
    (σ : FockBasis S k₀) (η : FockBasis (Λ \ S) k₀) (r : FermPairIdx (Λ \ S) k₀) :
    mergeFock σ η (liftOutPair r) = η r := by
  have hnot : (r.1 : Site) ∉ S := (Finset.mem_sdiff.mp r.1.2).2
  simp [mergeFock, liftOutPair, hnot]

private lemma mergeFock_update_liftPair {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (σ : FockBasis S k₀) (η : FockBasis (Λ \ S) k₀) (p : FermPairIdx S k₀) (b : Bool) :
    Function.update (mergeFock σ η) (liftPair hS p) b =
      mergeFock (Function.update σ p b) η := by
  rcases p with ⟨⟨px, hpx⟩, pi⟩
  ext ⟨⟨x, hx⟩, i⟩
  by_cases hxS : x ∈ S
  · by_cases hpi : ((⟨x, hxS⟩, i) : FermPairIdx S k₀) = (⟨px, hpx⟩, pi)
    · have hxpx : x = px := congrArg (fun q : FermPairIdx S k₀ => q.1.1) hpi
      have hipi : i = pi := congrArg Prod.snd hpi
      subst hxpx; subst hipi
      have heq : ((⟨x, hx⟩, i) : FermPairIdx Λ k₀) = liftPair hS (⟨x, hpx⟩, i) := rfl
      rw [heq, Function.update_self, mergeFock_liftPair, Function.update_self]
    · have hne : ((⟨x, hx⟩, i) : FermPairIdx Λ k₀) ≠ liftPair hS (⟨px, hpx⟩, pi) := by
        intro h; apply hpi
        simp only [liftPair, Prod.mk.injEq, Subtype.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; rfl
      rw [Function.update_of_ne hne]
      simp [mergeFock, hxS, Function.update_of_ne hpi]
  · have hne : ((⟨x, hx⟩, i) : FermPairIdx Λ k₀) ≠ liftPair hS (⟨px, hpx⟩, pi) := by
      intro h
      have : x = px := congrArg (fun q : FermPairIdx Λ k₀ => (q.1 : Site)) h
      exact hxS (this ▸ hpx)
    rw [Function.update_of_ne hne]
    simp [mergeFock, hxS]

private lemma jwSign_liftPair_mergeFock {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (p : FermPairIdx S k₀) (σ : FockBasis S k₀) (η : FockBasis (Λ \ S) k₀) :
    jwSign (liftPair hS p) (mergeFock σ η) =
      jwSign p σ *
        ∏ r ∈ Finset.univ.filter (fun r : FermPairIdx (Λ \ S) k₀ => siteLt r.1.1 p.1.1),
          if η r then (-1 : ℂ) else 1 := by
  rcases p with ⟨⟨px, hpx⟩, pi⟩
  unfold jwSign
  set A := Finset.univ.filter (fun q : FermPairIdx Λ k₀ => fermPairLt q (liftPair hS (⟨px, hpx⟩, pi)))
  rw [← Finset.prod_filter_mul_prod_filter_not A (fun q => (q.1 : Site) ∈ S)]
  congr 1
  · symm
    refine Finset.prod_nbij (fun q => liftPair hS q) ?_ ?_ ?_ ?_
    · rintro ⟨⟨qx, hqx⟩, qi⟩ hq
      have hlt : fermPairLt ((⟨qx, hqx⟩, qi) : FermPairIdx S k₀) (⟨px, hpx⟩, pi) :=
        (Finset.mem_filter.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hqx⟩
      simp only [fermPairLt, liftPair, Subtype.mk.injEq] at hlt ⊢
      exact hlt
    · intro q₁ _ q₂ _ h
      rcases q₁ with ⟨⟨x₁, hx₁⟩, i₁⟩; rcases q₂ with ⟨⟨x₂, hx₂⟩, i₂⟩
      simp only [liftPair, Prod.mk.injEq, Subtype.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    · rintro ⟨⟨qx, hqx⟩, qi⟩ hq
      rcases Finset.mem_filter.mp hq with ⟨hqA, hqS⟩
      have hlt : fermPairLt ((⟨qx, hqx⟩, qi) : FermPairIdx Λ k₀) (liftPair hS (⟨px, hpx⟩, pi)) :=
        (Finset.mem_filter.mp hqA).2
      refine ⟨(⟨qx, hqS⟩, qi), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simp only [fermPairLt, liftPair, Subtype.mk.injEq] at hlt ⊢
      exact hlt
    · intro q _; rw [mergeFock_liftPair hS]
  · symm
    refine Finset.prod_nbij (fun r => liftOutPair r) ?_ ?_ ?_ ?_
    · intro r hr
      have hlt : siteLt r.1.1 px := (Finset.mem_filter.mp hr).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hlt⟩, ?_⟩
      exact (Finset.mem_sdiff.mp r.1.2).2
    · intro r₁ _ r₂ _ h
      rcases r₁ with ⟨⟨x₁, hx₁⟩, i₁⟩; rcases r₂ with ⟨⟨x₂, hx₂⟩, i₂⟩
      simp only [liftOutPair, Prod.mk.injEq, Subtype.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    · rintro ⟨⟨qx, hqx⟩, qi⟩ hq
      rcases Finset.mem_filter.mp hq with ⟨hqA, hqNS⟩
      have hlt : fermPairLt ((⟨qx, hqx⟩, qi) : FermPairIdx Λ k₀) (liftPair hS (⟨px, hpx⟩, pi)) :=
        (Finset.mem_filter.mp hqA).2
      have hsite : siteLt qx px := by
        simp only [fermPairLt, liftPair, Subtype.mk.injEq] at hlt
        rcases hlt with h | ⟨rfl, _⟩
        · exact h
        · exact absurd hpx hqNS
      refine ⟨(⟨qx, Finset.mem_sdiff.mpr ⟨hqx, hqNS⟩⟩, qi),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsite⟩, rfl⟩
    · intro r _; rw [mergeFock_liftOutPair]

private def swapSignVal {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (ξ : FockBasis Λ k₀) : ℂ :=
  ∏ p : FermPairIdx S k₀,
    ∏ r ∈ Finset.univ.filter (fun r : FermPairIdx (Λ \ S) k₀ => siteLt r.1.1 p.1.1),
      if (ξ (liftPair hS p) && ξ (liftOutPair r)) then (-1 : ℂ) else 1

private lemma swapSignVal_sq {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (ξ : FockBasis Λ k₀) :
    swapSignVal hS ξ * swapSignVal hS ξ = 1 := by
  unfold swapSignVal
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one; intro p _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one; intro r _
  cases ξ (liftPair hS p) <;> cases ξ (liftOutPair r) <;> simp

private lemma star_swapSignVal {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (ξ : FockBasis Λ k₀) :
    star (swapSignVal hS ξ) = swapSignVal hS ξ := by
  unfold swapSignVal
  rw [star_prod]
  apply Finset.prod_congr rfl; intro p _
  rw [star_prod]
  apply Finset.prod_congr rfl; intro r _
  cases ξ (liftPair hS p) <;> cases ξ (liftOutPair r) <;> simp

private lemma swapSignVal_mul_update {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (p₀ : FermPairIdx S k₀) (σ : FockBasis S k₀) (η : FockBasis (Λ \ S) k₀) :
    swapSignVal hS (mergeFock σ η) *
      swapSignVal hS (mergeFock (Function.update σ p₀ (!σ p₀)) η) =
    ∏ r ∈ Finset.univ.filter (fun r : FermPairIdx (Λ \ S) k₀ => siteLt r.1.1 p₀.1.1),
      if η r then (-1 : ℂ) else 1 := by
  unfold swapSignVal
  rw [← Finset.prod_mul_distrib, Finset.prod_eq_single p₀]
  · rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro r _
    rw [mergeFock_liftPair hS, mergeFock_liftPair hS, mergeFock_liftOutPair,
      mergeFock_liftOutPair, Function.update_self]
    cases σ p₀ <;> cases η r <;> simp
  · intro p _ hne
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro r _
    rw [mergeFock_liftPair hS, mergeFock_liftPair hS, mergeFock_liftOutPair,
      mergeFock_liftOutPair, Function.update_of_ne hne]
    cases σ p <;> cases η r <;> simp
  · intro h; exact absurd (Finset.mem_univ _) h

private def swapSignMat {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) : ClOp Λ k₀ :=
  Matrix.diagonal (swapSignVal hS)

private lemma swapSignMat_isHermitian {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) :
    (swapSignMat (k₀ := k₀) hS).IsHermitian := by
  ext ξ₁ ξ₂
  simp only [Matrix.conjTranspose_apply, swapSignMat, Matrix.diagonal_apply]
  by_cases h : ξ₁ = ξ₂
  · subst h; simp [star_swapSignVal]
  · simp [h, Ne.symm h]

private lemma swapSignMat_sq {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) :
    swapSignMat (k₀ := k₀) hS * swapSignMat hS = 1 := by
  ext ξ₁ ξ₂
  simp only [swapSignMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply,
    swapSignVal_sq]

private def tensorOne {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) (A : ClOp S k₀) : ClOp Λ k₀ :=
  fun ξ₁ ξ₂ =>
    if (splitFock hS ξ₁).2 = (splitFock hS ξ₂).2 then
      A (splitFock hS ξ₁).1 (splitFock hS ξ₂).1
    else 0

private lemma tensorOne_mergeFock {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (A : ClOp S k₀) (σ₁ σ₂ : FockBasis S k₀) (η₁ η₂ : FockBasis (Λ \ S) k₀) :
    tensorOne hS A (mergeFock σ₁ η₁) (mergeFock σ₂ η₂) =
      if η₁ = η₂ then A σ₁ σ₂ else 0 := by
  unfold tensorOne
  rw [splitFock_mergeFock hS σ₁ η₁, splitFock_mergeFock hS σ₂ η₂]

private lemma tensorOne_one {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) :
    tensorOne hS (1 : ClOp S k₀) = 1 := by
  ext ξ₁ ξ₂
  simp only [tensorOne, Matrix.one_apply]
  by_cases h : ξ₁ = ξ₂
  · subst h; simp
  · by_cases h2 : (splitFock hS ξ₁).2 = (splitFock hS ξ₂).2
    · have h1 : (splitFock hS ξ₁).1 ≠ (splitFock hS ξ₂).1 := by
        intro hc
        apply h
        exact (splitFock hS).injective (Prod.ext hc h2)
      simp [h, h2, h1]
    · simp [h, h2]

private lemma tensorOne_mul {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) (A B : ClOp S k₀) :
    tensorOne hS (A * B) = tensorOne hS A * tensorOne hS B := by
  ext ξ₁ ξ₂
  simp only [tensorOne, Matrix.mul_apply]
  rw [← (splitFock hS).symm.sum_comp, Fintype.sum_prod_type]
  have hsymm : ∀ (σ : FockBasis S k₀) (η : FockBasis (Λ \ S) k₀),
      splitFock hS ((splitFock hS).symm (σ, η)) = (σ, η) :=
    fun σ η => (splitFock hS).apply_symm_apply (σ, η)
  simp_rw [hsymm]
  by_cases hη : (splitFock hS ξ₁).2 = (splitFock hS ξ₂).2
  · simp only [hη, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.sum_eq_single (splitFock hS ξ₂).2]
    · simp
    · intro η _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hη, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero; intro σ _
    apply Finset.sum_eq_zero; intro η _
    by_cases h1 : (splitFock hS ξ₁).2 = η
    · have h2 : η ≠ (splitFock hS ξ₂).2 := fun hc => hη (h1.trans hc)
      simp [h1, h2]
    · simp [h1]

private lemma tensorOne_conjTranspose {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ) (A : ClOp S k₀) :
    (tensorOne hS A)ᴴ = tensorOne hS Aᴴ := by
  ext ξ₁ ξ₂
  simp only [Matrix.conjTranspose_apply, tensorOne]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h3.symm h1
  · exact star_zero _

private lemma swapSignMat_conj_majorana {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (a : MajoranaIdx S k₀) :
    swapSignMat hS * majorana (liftMode hS a) * swapSignMat hS =
      tensorOne hS (majorana a) := by
  ext ξ₁ ξ₂
  obtain ⟨⟨σ₁, η₁⟩, rfl⟩ := (splitFock hS).symm.surjective ξ₁
  obtain ⟨⟨σ₂, η₂⟩, rfl⟩ := (splitFock hS).symm.surjective ξ₂
  rw [splitFock_symm_apply, splitFock_symm_apply]
  simp only [swapSignMat, Matrix.diagonal_mul, Matrix.mul_diagonal, tensorOne_mergeFock]
  simp only [majorana_eq_ite]
  have hupd_eq : Function.update (mergeFock σ₁ η₁) (liftMode hS a).1
      (!(mergeFock σ₁ η₁ (liftMode hS a).1)) =
      mergeFock (Function.update σ₁ a.1 (!σ₁ a.1)) η₁ := by
    change Function.update (mergeFock σ₁ η₁) (liftPair hS a.1)
        (!(mergeFock σ₁ η₁ (liftPair hS a.1))) = _
    rw [mergeFock_liftPair hS, mergeFock_update_liftPair hS]
  rw [hupd_eq]
  have hmerge_inj : mergeFock σ₂ η₂ = mergeFock (Function.update σ₁ a.1 (!σ₁ a.1)) η₁ ↔
      σ₂ = Function.update σ₁ a.1 (!σ₁ a.1) ∧ η₁ = η₂ := by
    constructor
    · intro h
      have h' := congrArg (splitFock hS) h
      rw [splitFock_mergeFock hS σ₂ η₂,
        splitFock_mergeFock hS (Function.update σ₁ a.1 (!σ₁ a.1)) η₁] at h'
      rcases Prod.mk.inj h' with ⟨hσ, hη⟩
      exact ⟨hσ, hη.symm⟩
    · rintro ⟨rfl, rfl⟩; rfl
  by_cases hcond : σ₂ = Function.update σ₁ a.1 (!σ₁ a.1) ∧ η₁ = η₂
  · rcases hcond with ⟨rfl, rfl⟩
    simp only [↓reduceIte]
    unfold majoranaCoeff
    change swapSignVal hS (mergeFock σ₁ η₁) *
        (if a.2 = 0 then jwSign (liftPair hS a.1) (mergeFock σ₁ η₁)
         else jwSign (liftPair hS a.1) (mergeFock σ₁ η₁) *
           (if mergeFock σ₁ η₁ (liftPair hS a.1) then Complex.I else -Complex.I)) *
        swapSignVal hS (mergeFock (Function.update σ₁ a.1 (!σ₁ a.1)) η₁) = _
    rw [mergeFock_liftPair hS, jwSign_liftPair_mergeFock hS]
    set sgn := ∏ r ∈ Finset.univ.filter (fun r : FermPairIdx (Λ \ S) k₀ => siteLt r.1.1 a.1.1.1),
      if η₁ r then (-1 : ℂ) else 1
    have hsgn_sq : sgn * sgn = 1 := by
      unfold sgn
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one; intro r _
      cases η₁ r <;> simp
    have hswap := swapSignVal_mul_update hS a.1 σ₁ η₁
    by_cases ha2 : a.2 = 0
    · simp only [ha2, ↓reduceIte]
      calc swapSignVal hS (mergeFock σ₁ η₁) * (jwSign a.1 σ₁ * sgn) *
            swapSignVal hS (mergeFock (Function.update σ₁ a.1 (!σ₁ a.1)) η₁)
          = (swapSignVal hS (mergeFock σ₁ η₁) *
              swapSignVal hS (mergeFock (Function.update σ₁ a.1 (!σ₁ a.1)) η₁)) *
            sgn * jwSign a.1 σ₁ := by ring
        _ = (sgn * sgn) * jwSign a.1 σ₁ := by rw [hswap]
        _ = jwSign a.1 σ₁ := by rw [hsgn_sq, one_mul]
    · simp only [ha2, ↓reduceIte]
      calc swapSignVal hS (mergeFock σ₁ η₁) *
            (jwSign a.1 σ₁ * sgn * (if σ₁ a.1 then Complex.I else -Complex.I)) *
            swapSignVal hS (mergeFock (Function.update σ₁ a.1 (!σ₁ a.1)) η₁)
          = (swapSignVal hS (mergeFock σ₁ η₁) *
              swapSignVal hS (mergeFock (Function.update σ₁ a.1 (!σ₁ a.1)) η₁)) *
            sgn * (jwSign a.1 σ₁ * (if σ₁ a.1 then Complex.I else -Complex.I)) := by ring
        _ = (sgn * sgn) * (jwSign a.1 σ₁ * (if σ₁ a.1 then Complex.I else -Complex.I)) := by
            rw [hswap]
        _ = jwSign a.1 σ₁ * (if σ₁ a.1 then Complex.I else -Complex.I) := by
            rw [hsgn_sq, one_mul]
  · have hne : mergeFock σ₂ η₂ ≠ mergeFock (Function.update σ₁ a.1 (!σ₁ a.1)) η₁ :=
      mt hmerge_inj.mp hcond
    simp only [hne, ↓reduceIte, mul_zero, zero_mul]
    by_cases hη : η₁ = η₂
    · have hσ : σ₂ ≠ Function.update σ₁ a.1 (!σ₁ a.1) := fun hc => hcond ⟨hc, hη⟩
      simp [hη, hσ]
    · simp [hη]

private lemma liftMode_majoranaLe_iff {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (a b : MajoranaIdx S k₀) :
    majoranaLe (liftMode hS a) (liftMode hS b) ↔ majoranaLe a b := by
  rcases a with ⟨⟨⟨ax, hax⟩, ai⟩, as⟩
  rcases b with ⟨⟨⟨bx, hbx⟩, bi⟩, bs⟩
  simp only [majoranaLe, fermPairLt, liftMode, Prod.mk.injEq, Subtype.mk.injEq]

private lemma majoranaOrderedList_liftModes {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (I : Finset (MajoranaIdx S k₀)) :
    majoranaOrderedList (liftModes hS I) = (majoranaOrderedList I).map (liftMode hS) := by
  apply eq_of_perm_of_pairwise_majoranaLe
  · refine (majoranaOrderedList_perm (liftModes hS I)).trans ?_
    refine List.Perm.trans ?_ ((majoranaOrderedList_perm I).symm.map (liftMode hS))
    rw [List.perm_ext_iff_of_nodup (liftModes hS I).nodup_toList
      (I.nodup_toList.map (liftMode_injective hS))]
    intro x
    simp [liftModes]
  · exact majoranaOrderedList_pairwise (liftModes hS I)
  · exact (majoranaOrderedList_pairwise I).map (liftMode hS)
      (fun _ _ h => (liftMode_majoranaLe_iff hS _ _).mpr h)

private lemma swapSignMat_conj_monomial {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (I : Finset (MajoranaIdx S k₀)) :
    swapSignMat hS * majoranaMonomial (liftModes hS I) * swapSignMat hS =
      tensorOne hS (majoranaMonomial I) := by
  rw [majoranaMonomial_eq_listProd, majoranaOrderedList_liftModes hS, majoranaMonomial_eq_listProd]
  generalize majoranaOrderedList I = L
  induction L with
  | nil =>
    simp [majoranaListProd, swapSignMat_sq, tensorOne_one]
  | cons a t ih =>
    change swapSignMat hS * (majorana (liftMode hS a) * majoranaListProd (t.map (liftMode hS))) *
        swapSignMat hS = tensorOne hS (majorana a * majoranaListProd t)
    calc swapSignMat hS * (majorana (liftMode hS a) * majoranaListProd (t.map (liftMode hS))) *
            swapSignMat hS
        = (swapSignMat hS * majorana (liftMode hS a) * swapSignMat hS) *
            (swapSignMat hS * majoranaListProd (t.map (liftMode hS)) * swapSignMat hS) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (swapSignMat hS) (swapSignMat hS), swapSignMat_sq, Matrix.one_mul]
      _ = tensorOne hS (majorana a) * tensorOne hS (majoranaListProd t) := by
          rw [swapSignMat_conj_majorana hS a, ih]
      _ = tensorOne hS (majorana a * majoranaListProd t) := (tensorOne_mul hS _ _).symm

private def matPartialTrace {Λ S : Finset Site} {k₀ : ℕ}
    (Y : ClOp Λ k₀) : ClOp S k₀ :=
  fun σ₁ σ₂ => ∑ η : FockBasis (Λ \ S) k₀, Y (mergeFock σ₁ η) (mergeFock σ₂ η)

private lemma trace_tensorOne_mul {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (A : ClOp S k₀) (Y : ClOp Λ k₀) :
    (A * matPartialTrace Y).trace = (tensorOne hS A * Y).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matPartialTrace]
  rw [← (splitFock hS).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro σ₁ _
  have hinner : ∀ η : FockBasis (Λ \ S) k₀,
      ∑ ξ : FockBasis Λ k₀,
        tensorOne hS A ((splitFock hS).symm (σ₁, η)) ξ * Y ξ ((splitFock hS).symm (σ₁, η)) =
      ∑ σ₂ : FockBasis S k₀, A σ₁ σ₂ * Y (mergeFock σ₂ η) (mergeFock σ₁ η) := by
    intro η
    rw [← (splitFock hS).symm.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro σ₂ _
    rw [Finset.sum_eq_single η]
    · rw [splitFock_symm_apply, splitFock_symm_apply, tensorOne_mergeFock]
      simp
    · intro η' _ hne
      rw [splitFock_symm_apply, splitFock_symm_apply, tensorOne_mergeFock]
      simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma fermPartialTrace_eq_matPartialTrace {Λ S : Finset Site} {k₀ : ℕ}
    (hS : S ⊆ Λ) (X : ClOp Λ k₀) :
    fermPartialTrace hS X = matPartialTrace (swapSignMat hS * X * swapSignMat hS) := by
  conv_rhs => rw [clOp_monomial_expansion (matPartialTrace (swapSignMat hS * X * swapSignMat hS))]
  unfold fermPartialTrace
  congr 1
  apply Finset.sum_congr rfl
  intro I _
  congr 1
  rw [trace_tensorOne_mul hS]
  have h1 : tensorOne hS (majoranaMonomial I)ᴴ =
      swapSignMat hS * (majoranaMonomial (liftModes hS I))ᴴ * swapSignMat hS := by
    rw [← tensorOne_conjTranspose, ← swapSignMat_conj_monomial hS I]
    simp only [Matrix.conjTranspose_mul, (swapSignMat_isHermitian hS).eq, Matrix.mul_assoc]
  rw [h1]
  have h2 : (swapSignMat hS * (majoranaMonomial (liftModes hS I))ᴴ * swapSignMat hS) *
      (swapSignMat hS * X * swapSignMat hS) =
      swapSignMat hS * ((majoranaMonomial (liftModes hS I))ᴴ * X) * swapSignMat hS := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (swapSignMat hS) (swapSignMat hS), swapSignMat_sq, Matrix.one_mul]
  rw [h2, trace_conj_invol (swapSignMat_sq hS)]

private def extFockVec {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (v : FockBasis S k₀ → ℂ) (η : FockBasis (Λ \ S) k₀) : FockBasis Λ k₀ → ℂ :=
  fun ξ => if (splitFock hS ξ).2 = η then v (splitFock hS ξ).1 else 0

private lemma matPartialTrace_quadForm {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (Y : ClOp Λ k₀) (v : FockBasis S k₀ → ℂ) :
    star v ⬝ᵥ (matPartialTrace Y *ᵥ v) =
      ∑ η : FockBasis (Λ \ S) k₀,
        star (extFockVec hS v η) ⬝ᵥ (Y *ᵥ extFockVec hS v η) := by
  have hterm : ∀ η : FockBasis (Λ \ S) k₀,
      star (extFockVec hS v η) ⬝ᵥ (Y *ᵥ extFockVec hS v η) =
      ∑ σ₁ : FockBasis S k₀, ∑ σ₂ : FockBasis S k₀,
        star (v σ₁) * Y (mergeFock σ₁ η) (mergeFock σ₂ η) * v σ₂ := by
    intro η
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [← (splitFock hS).symm.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro σ₁ _
    rw [Finset.sum_eq_single η]
    · simp only [extFockVec, Equiv.apply_symm_apply, ↓reduceIte]
      rw [← (splitFock hS).symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro σ₂ _
      rw [Finset.sum_eq_single η]
      · simp only [splitFock_symm_apply, splitFock_mergeFock, ↓reduceIte]; ring
      · intro η' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro η' _ hne; simp [extFockVec, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  simp only [dotProduct, Matrix.mulVec, matPartialTrace, Pi.star_apply, Finset.sum_mul,
    Finset.mul_sum]
  calc ∑ σ₁ : FockBasis S k₀, ∑ σ₂ : FockBasis S k₀, ∑ η : FockBasis (Λ \ S) k₀,
        star (v σ₁) * (Y (mergeFock σ₁ η) (mergeFock σ₂ η) * v σ₂)
      = ∑ σ₁ : FockBasis S k₀, ∑ η : FockBasis (Λ \ S) k₀, ∑ σ₂ : FockBasis S k₀,
          star (v σ₁) * (Y (mergeFock σ₁ η) (mergeFock σ₂ η) * v σ₂) := by
        apply Finset.sum_congr rfl; intro σ₁ _; exact Finset.sum_comm
    _ = ∑ η : FockBasis (Λ \ S) k₀, ∑ σ₁ : FockBasis S k₀, ∑ σ₂ : FockBasis S k₀,
          star (v σ₁) * (Y (mergeFock σ₁ η) (mergeFock σ₂ η) * v σ₂) :=
        Finset.sum_comm
    _ = ∑ η : FockBasis (Λ \ S) k₀, ∑ σ₁ : FockBasis S k₀, ∑ σ₂ : FockBasis S k₀,
          star (v σ₁) * Y (mergeFock σ₁ η) (mergeFock σ₂ η) * v σ₂ := by
        apply Finset.sum_congr rfl; intro η _
        apply Finset.sum_congr rfl; intro σ₁ _
        apply Finset.sum_congr rfl; intro σ₂ _; ring

private lemma matPartialTrace_isHermitian {Λ S : Finset Site} {k₀ : ℕ}
    {Y : ClOp Λ k₀} (hY : Y.IsHermitian) :
    (matPartialTrace (S := S) Y).IsHermitian := by
  ext σ₁ σ₂
  simp only [Matrix.conjTranspose_apply, matPartialTrace, star_sum]
  apply Finset.sum_congr rfl; intro η _
  exact congrFun (congrFun hY.eq (mergeFock σ₁ η)) (mergeFock σ₂ η)

/-- Mode-grouped fermionic partial trace preserves positive semidefiniteness and parity-evenness. -/
theorem fermPartialTrace_posSemidef_and_even {Λ S : Finset Site} {k₀ : ℕ}
    (hS : S ⊆ Λ) (X : ClOp Λ k₀) :
    (X.PosSemidef → (fermPartialTrace hS X).PosSemidef) ∧
    (X.PosDef → (fermPartialTrace hS X).PosDef) ∧
    (IsParityEven X → IsParityEven (fermPartialTrace hS X)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hX
    rw [fermPartialTrace_eq_matPartialTrace hS X]
    have hY : (swapSignMat hS * X * swapSignMat hS).PosSemidef := by
      have h' := hX.conjTranspose_mul_mul_same (swapSignMat hS)
      rwa [(swapSignMat_isHermitian hS).eq] at h'
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨matPartialTrace_isHermitian hY.isHermitian, fun v => ?_⟩
    rw [matPartialTrace_quadForm hS]
    exact Finset.sum_nonneg fun η _ =>
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hY).2 (extFockVec hS v η)
  · intro hX
    rw [fermPartialTrace_eq_matPartialTrace hS X]
    have hY : (swapSignMat hS * X * swapSignMat hS).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      have hY_herm : (swapSignMat hS * X * swapSignMat hS).IsHermitian := by
        simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, (swapSignMat_isHermitian hS).eq,
          hX.isHermitian.eq, Matrix.mul_assoc]
      refine ⟨hY_herm, fun w hw => ?_⟩
      have hDw : swapSignMat hS *ᵥ w ≠ 0 := by
        intro h0
        apply hw
        calc w = (swapSignMat hS * swapSignMat hS) *ᵥ w := by rw [swapSignMat_sq, Matrix.one_mulVec]
          _ = swapSignMat hS *ᵥ (swapSignMat hS *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      have hquad : star w ⬝ᵥ ((swapSignMat hS * X * swapSignMat hS) *ᵥ w) =
          star (swapSignMat hS *ᵥ w) ⬝ᵥ (X *ᵥ (swapSignMat hS *ᵥ w)) := by
        have h1 : (swapSignMat hS * X * swapSignMat hS) *ᵥ w =
            (swapSignMat hS)ᴴ *ᵥ (X *ᵥ (swapSignMat hS *ᵥ w)) := by
          rw [(swapSignMat_isHermitian hS).eq]
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
      rw [hquad]
      exact (Matrix.posDef_iff_dotProduct_mulVec.mp hX).2 hDw
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨matPartialTrace_isHermitian hY.isHermitian, fun v hv => ?_⟩
    rw [matPartialTrace_quadForm hS]
    have hterm_pos : ∀ η : FockBasis (Λ \ S) k₀,
        0 < star (extFockVec hS v η) ⬝ᵥ ((swapSignMat hS * X * swapSignMat hS) *ᵥ extFockVec hS v η) := by
      intro η
      have hne : extFockVec hS v η ≠ 0 := by
        obtain ⟨σ, hσ⟩ : ∃ σ, v σ ≠ 0 := Function.ne_iff.mp hv
        intro h0
        have hval := congrFun h0 (mergeFock σ η)
        have hsp : splitFock hS (mergeFock σ η) = (σ, η) := splitFock_mergeFock hS σ η
        simp only [extFockVec, hsp, ↓reduceIte, Pi.zero_apply] at hval
        exact hσ hval
      exact (Matrix.posDef_iff_dotProduct_mulVec.mp hY).2 hne
    have hne_univ : (Finset.univ : Finset (FockBasis (Λ \ S) k₀)).Nonempty :=
      ⟨fun _ => false, Finset.mem_univ _⟩
    rw [Complex.pos_iff]
    refine ⟨?_, ?_⟩
    · rw [Complex.re_sum]
      exact Finset.sum_pos (fun η _ => (Complex.pos_iff.mp (hterm_pos η)).1) hne_univ
    · rw [Complex.im_sum]
      exact (Finset.sum_eq_zero fun η _ => (Complex.pos_iff.mp (hterm_pos η)).2.symm).symm
  · intro hEX
    apply isParityEven_of_trace_odd_zero
    intro I hodd
    unfold fermPartialTrace
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum,
      Finset.sum_eq_single I]
    · simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, majoranaMonomial_trace_ortho,
        ↓reduceIte]
      have hodd' : Odd (liftModes hS I).card := by
        rwa [liftModes, Finset.card_image_of_injective _ (liftMode_injective hS)]
      simp [isParityEven_trace_eq_zero_of_odd hEX hodd']
    · intro J _ hne
      simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, majoranaMonomial_trace_ortho,
        Ne.symm hne, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

end PerturbedThermalTriviality
