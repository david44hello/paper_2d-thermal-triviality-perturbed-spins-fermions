-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.MatrixBasics
public import PerturbedThermalTriviality.Proofs.MajoranaCAR
public import PerturbedThermalTriviality.Proofs.B2_CombesThomas
public import PerturbedThermalTriviality.Proofs.B2_Dilation
public import PerturbedThermalTriviality.Proofs.B2_Peeling
public import PerturbedThermalTriviality.Proofs.B2_Decay
public import PerturbedThermalTriviality.Proofs.B2_Lemma63
public import PerturbedThermalTriviality.Proofs.B2_PfaffianBKAR
public import PerturbedThermalTriviality.Proofs.B2_DysonStinespring
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Section 6.4 (Part 3): Proof of Lemmas 6.4 and 6.5 (`lemma_6_4_and_6_5_polymer_bkar_proof`)

Constructs the restricted partition operator `Z lam U` and single-tree polymer activity
`Kact lam P` on `B2Label T K k₀ = T ⊕ MajoranaIdx K k₀`, and proves all 13 properties
required by `lemma_6_4_and_6_5_polymer_bkar`:
1. Boundary values `Z 0 U = 1`, `Z lam ∅ = 1`, and continuity on `[0, lam₀]`.
2. Hermiticity `(Z lam U).IsHermitian` (Lemma 6.4) via time reversal `s ↦ -s` and `InsRec.rev`.
3. Parity-evenness, mode-locality (`IsFermSupportedOn`), commutation outside `U`, and real
   scalar reduction when `U` has no `K`-modes.
4. Exact BKAR single-tree/rest recursion `hZ_rec` (`(6.4)`) and disjoint commutation `hK_comm`.
5. Insertion-level spanning-tree activity bound `(6.5)` (`hK_bound`) and majorant bound `≤ 1/2`
   (`hK_majorant`) via `iterEdgeDeriv_pfaffianSingle_eq`, `lemma_6_2_gaussian_stinespring_dilation`,
   `single_insertion_exp_decay`, `card_labeled_trees_le`, and `pow_div_factorial_le_exp`.
6. Exact full-volume identification at `lam = lam_max`, `U = univ`.
-/

@[expose] public section

set_option synthInstance.maxSize 1024

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder ContDiff

attribute [local instance] Classical.propDecidable

namespace PerturbedThermalTriviality

lemma continuous_finset_prod' {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [CommMonoid β] [ContinuousMul β]
    (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact continuous_const
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

lemma integrable_finset_sum' {α E ι : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MeasureTheory.integrable_zero _ _ _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum' {α E ι : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, MeasureTheory.integral_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-! ### 1. Overlap Graph, Core Definitions (`Z`, `Kact`), and Parity/Locality Helpers -/

/-- Overlap graph on `m` insertions: two distinct insertions `a ≠ b` are adjacent iff
their label sets `L(x_a, α_a)` and `L(x_b, α_b)` intersect. -/
def ovGraph {T K : Finset Site} {k₀ r m : ℕ}
    (recs : Fin m → Σ x : T, InsRec T K k₀ r x) : SimpleGraph (Fin m) where
  Adj a b := a ≠ b ∧ ¬ Disjoint ((recs a).2.labels (recs a).1) ((recs b).2.labels (recs b).1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Total label set `⋃_j L(x_j, α_j)` of `m` insertions. -/
def recsLabelUnion {T K : Finset Site} {k₀ r m : ℕ}
    (recs : Fin m → Σ x : T, InsRec T K k₀ r x) : Finset (B2Label T K k₀) :=
  Finset.univ.biUnion fun j => (recs j).2.labels (recs j).1

/-- Time-ordered `m`-insertion Dyson-Wick integrand on `Cl(K)`. -/
noncomputable def b2DysonIntegrand
    {T K : Finset Site} {k₀ r : ℕ} {J_ham lam : ℝ}
    (sys : QuadraticMajoranaHam T k₀ r J_ham lam)
    (B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ)
    (C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
    (m : ℕ) (recs : Fin m → Σ x : T, InsRec T K k₀ r x) (s : Fin m → ℝ) : ClOp K k₀ :=
  let σ := timeSortPerm s
  let recs' := fun j => recs (σ j)
  (interSign recs' *
    (∏ j : Fin m, (recs' j).2.coeff sys B (recs' j).1 (s (σ j))) *
    pfaffianList C (((List.finRange m).flatMap fun j => (recs' j).2.auxModes).map fun a => Pi.single a (1 : ℂ))) •
  ((List.finRange m).foldr (fun j acc => (recs' j).2.physOp * acc) 1)

/-- Single-tree BKAR `m`-insertion integrand on `Cl(K)` (summing over spanning trees `τ`
on the overlap components of `recs`). -/
noncomputable def b2TreeIntegrand
    {T K : Finset Site} {k₀ r : ℕ} {J_ham lam : ℝ}
    (sys : QuadraticMajoranaHam T k₀ r J_ham lam)
    (B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ)
    (C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
    (m : ℕ) (recs : Fin m → Σ x : T, InsRec T K k₀ r x) (s : Fin m → ℝ) : ClOp K k₀ :=
  let σ := timeSortPerm s
  let recs' := fun j => recs (σ j)
  let G := ovGraph recs
  let q := Fintype.card G.ConnectedComponent
  let eComp : G.ConnectedComponent ≃ Fin q := Fintype.equivFin G.ConnectedComponent
  let L_tag : List (Fin q × MajoranaIdx T k₀) :=
    (List.finRange m).flatMap fun j =>
      (recs' j).2.auxModes.map fun a => (eComp (G.connectedComponentMk (σ j)), a)
  let treePfaff : ℂ :=
    ∑ τ ∈ (Finset.univ.filter fun H : SimpleGraph (Fin q) => H.IsTree),
      ∫ w in Set.univ.pi (fun _ : Sym2 (Fin q) => Set.Icc (0 : ℝ) 1),
        iterEdgeDeriv τ.edgeFinset.toList (pfaffianSingle C L_tag) (bkarGramMatrix τ w)
  (interSign recs' *
    (∏ j : Fin m, (recs' j).2.coeff sys B (recs' j).1 (s (σ j))) *
    treePfaff) •
  ((List.finRange m).foldr (fun j acc => (recs' j).2.physOp * acc) 1)

/-- `m`-th order restricted partition operator coefficient `Z_term U m`. -/
noncomputable def b2ZTerm
    {T K : Finset Site} {k₀ r : ℕ} {β J_ham lam : ℝ}
    (sys : QuadraticMajoranaHam T k₀ r J_ham lam)
    (B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ)
    (C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
    (U : Finset (B2Label T K k₀)) (m : ℕ) : ClOp K k₀ :=
  (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) •
    ∫ s in symDysonCube β m,
      ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
          ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ U),
        b2DysonIntegrand sys B C m recs s

/-- `m`-th order single-tree polymer activity coefficient `Kact_term P m`. -/
noncomputable def b2KactTerm
    {T K : Finset Site} {k₀ r : ℕ} {β J_ham lam : ℝ}
    (sys : QuadraticMajoranaHam T k₀ r J_ham lam)
    (B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ)
    (C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
    (P : Finset (B2Label T K k₀)) (m : ℕ) : ClOp K k₀ :=
  if m = 0 then 0
  else
    (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) •
      ∫ s in symDysonCube β m,
        ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
            recsLabelUnion recs = P),
          b2TreeIntegrand sys B C m recs s

/-! ### 2. Algebraic Helpers: Parity, Mode-Locality, Commutation, and Reversal -/

lemma majoranaMonomial_comm_of_notMem {Λ : Finset Site} {k₀ : ℕ}
    (J : Finset (MajoranaIdx Λ k₀)) (u : MajoranaIdx Λ k₀) (hu : u ∉ J) :
    majoranaMonomial J * majorana u = ((-1 : ℂ) ^ J.card) • (majorana u * majoranaMonomial J) := by
  have hlist : ∀ (L : List (MajoranaIdx Λ k₀)), u ∉ L →
      L.foldr (fun a acc => majorana a * acc) 1 * majorana u =
        ((-1 : ℂ) ^ L.length) • (majorana u * L.foldr (fun a acc => majorana a * acc) 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a t ih =>
      intro hnot
      have hne : a ≠ u := fun h => hnot (h ▸ List.mem_cons_self)
      have hnot' : u ∉ t := fun h => hnot (List.mem_cons_of_mem _ h)
      simp only [List.foldr_cons, List.length_cons, Matrix.mul_assoc, ih hnot', Matrix.mul_smul, pow_succ']
      have hanti : majorana a * majorana u = -(majorana u * majorana a) :=
        eq_neg_of_add_eq_zero_left (by simpa [hne] using majorana_anticomm a u)
      rw [← Matrix.mul_assoc (majorana a) (majorana u), hanti, Matrix.neg_mul, smul_neg,
        ← neg_one_smul ℂ, smul_smul, Matrix.mul_assoc]
  unfold majoranaMonomial
  rw [hlist (majoranaOrderedList J) (fun h => hu (mol_mem.mp h)), mol_length J]

lemma majoranaMonomial_comm_of_disjoint {Λ : Finset Site} {k₀ : ℕ}
    (J₁ J₂ : Finset (MajoranaIdx Λ k₀)) (hdisj : Disjoint J₁ J₂) :
    majoranaMonomial J₁ * majoranaMonomial J₂ =
      ((-1 : ℂ) ^ (J₁.card * J₂.card)) • (majoranaMonomial J₂ * majoranaMonomial J₁) := by
  have hlist : ∀ (L : List (MajoranaIdx Λ k₀)), (∀ u ∈ L, u ∉ J₁) →
      majoranaMonomial J₁ * L.foldr (fun u acc => majorana u * acc) 1 =
        ((-1 : ℂ) ^ (J₁.card * L.length)) • (L.foldr (fun u acc => majorana u * acc) 1 * majoranaMonomial J₁) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons u t ih =>
      intro hnot
      have hu : u ∉ J₁ := hnot u List.mem_cons_self
      have ht : ∀ v ∈ t, v ∉ J₁ := fun v hv => hnot v (List.mem_cons_of_mem _ hv)
      simp only [List.foldr_cons, List.length_cons]
      rw [← Matrix.mul_assoc, majoranaMonomial_comm_of_notMem J₁ u hu, Matrix.smul_mul, Matrix.mul_assoc,
        ih ht, Matrix.mul_smul, smul_smul, ← pow_add, Matrix.mul_assoc]
      congr 2; ring
  unfold majoranaMonomial
  have hnot : ∀ u ∈ majoranaOrderedList J₂, u ∉ J₁ := fun u hu =>
    Finset.disjoint_right.mp hdisj (mol_mem.mp hu)
  rw [show (majoranaOrderedList J₁).foldr (fun a acc => majorana a * acc) 1 = majoranaMonomial J₁ from rfl,
    hlist (majoranaOrderedList J₂) hnot, mol_length J₂]

/-- Scalar BKAR forest formula for `pfaffianSingle C L` derived from `AbdesselamRivasseau1995BKAR`. -/
lemma bkar_pfaffianSingle_scalar
    (hBKAR : AbdesselamRivasseau1995BKAR)
    {q : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : Matrix κ κ ℂ) (L : List (Fin q × κ)) :
    pfaffianSingle C L (fun _ _ => 1) =
      ∑ ℱ ∈ (Finset.univ.filter fun G : SimpleGraph (Fin q) => G.IsAcyclic),
        ∫ w in Set.univ.pi (fun _ : Sym2 (Fin q) => Set.Icc (0 : ℝ) 1),
          iterEdgeDeriv ℱ.edgeFinset.toList (pfaffianSingle C L) (bkarGramMatrix ℱ w) := by
  let F : (Fin q → Fin q → ℝ) → Matrix Unit Unit ℂ := fun t => Matrix.of fun _ _ => pfaffianSingle C L t
  let emb : ℂ →L[ℝ] Matrix Unit Unit ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun z => Matrix.of fun _ _ => z
      map_add' := fun _ _ => by ext _ _; rfl
      map_smul' := fun r z => by ext _ _; simp [Complex.real_smul] }
  let proj : Matrix Unit Unit ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M => M () ()
      map_add' := fun _ _ => rfl
      map_smul' := fun r M => by simp [Complex.real_smul] }
  have hF_cd : ContDiff ℝ ∞ F := emb.contDiff.comp (pfaffianSingle_contDiff C L.length L rfl)
  have hform := (hBKAR q Unit F).2 hF_cd
  have hproj_F : proj (F (fun _ _ => 1)) = pfaffianSingle C L (fun _ _ => 1) := rfl
  have hiter_comm : ∀ (es : List (Sym2 (Fin q))) (t : Fin q → Fin q → ℝ),
      iterEdgeDeriv es F t = emb (iterEdgeDeriv es (pfaffianSingle C L) t) := by
    intro es
    induction es with
    | nil => intro t; rfl
    | cons e es' ih =>
      intro t
      have hfn : iterEdgeDeriv es' F = emb ∘ iterEdgeDeriv es' (pfaffianSingle C L) := by
        ext s _ _; exact congrFun (congrFun (ih s) ()) ()
      change fderiv ℝ (iterEdgeDeriv es' F) t (symEdgeDir e) =
        emb (fderiv ℝ (iterEdgeDeriv es' (pfaffianSingle C L)) t (symEdgeDir e))
      rw [hfn]
      have hd := (iterEdgeDeriv_contDiff es' (pfaffianSingle_contDiff C L.length L rfl)).differentiable (by simp) |>.differentiableAt (x := t)
      rw [(emb.hasFDerivAt.comp t hd.hasFDerivAt).fderiv]; rfl
  have h := congrArg proj hform
  rw [hproj_F, map_sum] at h
  rw [h]
  apply Finset.sum_congr rfl; intro ℱ _
  have hfn : (fun w => iterEdgeDeriv ℱ.edgeFinset.toList F (bkarGramMatrix ℱ w)) =
      fun w => emb (iterEdgeDeriv ℱ.edgeFinset.toList (pfaffianSingle C L) (bkarGramMatrix ℱ w)) := by
    funext w; exact hiter_comm _ _
  rw [hfn]
  -- Pull `proj` inside the integral via `proj.integral_comp_comm`!
  by_cases hint : MeasureTheory.IntegrableOn
      (fun w : Sym2 (Fin q) → ℝ => iterEdgeDeriv ℱ.edgeFinset.toList (pfaffianSingle C L) (bkarGramMatrix ℱ w))
      (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) MeasureTheory.volume
  · have hint_emb : MeasureTheory.IntegrableOn
        (fun w : Sym2 (Fin q) → ℝ => emb (iterEdgeDeriv ℱ.edgeFinset.toList (pfaffianSingle C L) (bkarGramMatrix ℱ w)))
        (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) MeasureTheory.volume := emb.integrable_comp hint
    rw [← proj.integral_comp_comm hint_emb]
    rfl
  · have hnot_emb : ¬ MeasureTheory.IntegrableOn
        (fun w : Sym2 (Fin q) → ℝ => emb (iterEdgeDeriv ℱ.edgeFinset.toList (pfaffianSingle C L) (bkarGramMatrix ℱ w)))
        (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) MeasureTheory.volume := fun h =>
      hint (proj.integrable_comp h)
    rw [MeasureTheory.integral_undef hint, MeasureTheory.integral_undef hnot_emb, map_zero]

/-- `pfaffEdgeDerivComb C es L t = 0` whenever `L.length` is odd! -/
lemma pfaffEdgeDerivComb_odd_zero {q : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : Matrix κ κ ℂ) :
    ∀ (es : List (Sym2 (Fin q))) (L : List (Fin q × κ)) (t : Fin q → Fin q → ℝ),
      Odd L.length → pfaffEdgeDerivComb C es L t = 0 := by
  intro es
  induction es with
  | nil =>
    intro L t hOdd
    unfold pfaffEdgeDerivComb pfaffianSingle
    exact pfaffianList_odd_zero _ _ _ (by simp) hOdd
  | cons e es ih =>
    intro L t hOdd
    unfold pfaffEdgeDerivComb
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    split_ifs with h
    · have hlen_er : ((L.eraseIdx j.1).eraseIdx i.1).length = L.length - 2 := by
        rw [List.length_eraseIdx_of_lt (by rw [List.length_eraseIdx_of_lt j.2]; omega),
          List.length_eraseIdx_of_lt j.2]; omega
      have hOdd' : Odd ((L.eraseIdx j.1).eraseIdx i.1).length := by
        rw [hlen_er]; rcases hOdd with ⟨k, hk⟩
        have hge2 : 2 ≤ L.length := by omega
        exact ⟨k - 1, by omega⟩
      rw [ih _ t hOdd', mul_zero]
    · rfl

/-- General integrability on `symDysonCube β m` for any function matching a continuous function
on each strict open simplex `symDysonSimplex β σ` (e.g. functions depending on `timeSortPerm s`). -/
lemma integrableOn_symDysonCube_of_perm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ℝ} {m : ℕ} (f : (Fin m → ℝ) → E)
    (hf : ∀ σ : Equiv.Perm (Fin m), ∃ g : (Fin m → ℝ) → E, Continuous g ∧ Set.EqOn f g (symDysonSimplex β σ)) :
    MeasureTheory.IntegrableOn f (symDysonCube β m) MeasureTheory.volume := by
  have hpart_ae : (symDysonCube β m : Set (Fin m → ℝ)) =ᵐ[MeasureTheory.volume]
      ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), symDysonSimplex β σ := by
    have hsub1 : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), symDysonSimplex β σ) ⊆ symDysonCube β m := by
      intro s hs; rcases Set.mem_iUnion₂.mp hs with ⟨σ, _, hσ⟩; exact hσ.1
    have hdiff_sub : symDysonCube β m \ (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), symDysonSimplex β σ) ⊆
        {s : Fin m → ℝ | ¬ Function.Injective s} := by
      intro s ⟨hs_cube, hs_not⟩ hs_inj
      rcases exists_strictAnti_perm_of_injective hs_inj with ⟨σ, hσ⟩
      exact hs_not (Set.mem_biUnion (Finset.mem_univ σ) ⟨hs_cube, hσ⟩)
    exact MeasureTheory.ae_eq_set.mpr ⟨MeasureTheory.measure_mono_null hdiff_sub (volume_dyson_diag_zero m),
      MeasureTheory.measure_mono_null (Set.diff_eq_empty.mpr hsub1 ▸ Set.Subset.rfl) MeasureTheory.measure_empty⟩
  rw [MeasureTheory.integrableOn_congr_set_ae hpart_ae, MeasureTheory.integrableOn_finset_iUnion]
  intro σ _
  rcases hf σ with ⟨g, hg_cont, hfg⟩
  have hmeas_σ : MeasurableSet (symDysonSimplex β σ) := by
    have h1 : MeasurableSet (symDysonCube β m) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have h2 : MeasurableSet {s : Fin m → ℝ | ∀ a b : Fin m, a < b → s (σ b) < s (σ a)} := by
      have : {s : Fin m → ℝ | ∀ a b : Fin m, a < b → s (σ b) < s (σ a)} =
          ⋂ p ∈ (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2),
            {s : Fin m → ℝ | s (σ p.2) < s (σ p.1)} := by
        ext s; simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h p hp => h p.1 p.2 hp, fun h i j hij => h (i, j) hij⟩
      rw [this]
      exact MeasurableSet.biInter (Finset.countable_toSet _) fun p _ =>
        isOpen_lt (continuous_apply (σ p.2)) (continuous_apply (σ p.1)) |>.measurableSet
    exact h1.inter h2
  have hint_g : MeasureTheory.IntegrableOn g (symDysonSimplex β σ) MeasureTheory.volume :=
    (hg_cont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set fun _ hs => hs.1
  exact hint_g.congr_fun hfg.symm hmeas_σ

lemma b2DysonIntegrand_integrableOn
    {T K : Finset Site} {k₀ r : ℕ} {β J_ham lam : ℝ}
    (sys : QuadraticMajoranaHam T k₀ r J_ham lam)
    (B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ)
    (C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
    (m : ℕ) (recs : Fin m → Σ x : T, InsRec T K k₀ r x) :
    MeasureTheory.IntegrableOn (fun s => b2DysonIntegrand sys B C m recs s)
      (symDysonCube β m) MeasureTheory.volume := by
  refine integrableOn_symDysonCube_of_perm _ fun σ => ?_
  let recs' := fun j => recs (σ j)
  let g : (Fin m → ℝ) → ClOp K k₀ := fun s =>
    (interSign recs' *
      (∏ j : Fin m, (recs' j).2.coeff sys B (recs' j).1 (s (σ j))) *
      pfaffianList C (((List.finRange m).flatMap fun j => (recs' j).2.auxModes).map fun a => Pi.single a (1 : ℂ))) •
    ((List.finRange m).foldr (fun j acc => (recs' j).2.physOp * acc) 1)
  refine ⟨g, ?_, fun s hs => ?_⟩
  · have hprod_c : Continuous (fun s : Fin m → ℝ => ∏ j : Fin m, (recs' j).2.coeff sys B (recs' j).1 (s (σ j))) :=
      continuous_finset_prod' _ _ fun j _ => ((recs' j).2.coeff_continuous sys B (recs' j).1).comp (continuous_apply (σ j))
    exact ((continuous_const.mul hprod_c).mul continuous_const).smul continuous_const
  · unfold b2DysonIntegrand; dsimp only [g, recs']; rw [timeSortPerm_eq_of_strictAnti hs.2]

lemma b2TreeIntegrand_integrableOn
    {T K : Finset Site} {k₀ r : ℕ} {β J_ham lam : ℝ}
    (sys : QuadraticMajoranaHam T k₀ r J_ham lam)
    (B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ)
    (C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
    (m : ℕ) (recs : Fin m → Σ x : T, InsRec T K k₀ r x) :
    MeasureTheory.IntegrableOn (fun s => b2TreeIntegrand sys B C m recs s)
      (symDysonCube β m) MeasureTheory.volume := by
  refine integrableOn_symDysonCube_of_perm _ fun σ => ?_
  let recs' := fun j => recs (σ j)
  let G := ovGraph recs
  let q := Fintype.card G.ConnectedComponent
  let eComp : G.ConnectedComponent ≃ Fin q := Fintype.equivFin G.ConnectedComponent
  let L_tag : List (Fin q × MajoranaIdx T k₀) :=
    (List.finRange m).flatMap fun j =>
      (recs' j).2.auxModes.map fun a => (eComp (G.connectedComponentMk (σ j)), a)
  let treePfaff : ℂ :=
    ∑ τ ∈ (Finset.univ.filter fun H : SimpleGraph (Fin q) => H.IsTree),
      ∫ w in Set.univ.pi (fun _ : Sym2 (Fin q) => Set.Icc (0 : ℝ) 1),
        iterEdgeDeriv τ.edgeFinset.toList (pfaffianSingle C L_tag) (bkarGramMatrix τ w)
  let g : (Fin m → ℝ) → ClOp K k₀ := fun s =>
    (interSign recs' * (∏ j : Fin m, (recs' j).2.coeff sys B (recs' j).1 (s (σ j))) * treePfaff) •
    ((List.finRange m).foldr (fun j acc => (recs' j).2.physOp * acc) 1)
  refine ⟨g, ?_, fun s hs => ?_⟩
  · have hprod_c : Continuous (fun s : Fin m → ℝ => ∏ j : Fin m, (recs' j).2.coeff sys B (recs' j).1 (s (σ j))) :=
      continuous_finset_prod' _ _ fun j _ => ((recs' j).2.coeff_continuous sys B (recs' j).1).comp (continuous_apply (σ j))
    exact ((continuous_const.mul hprod_c).mul continuous_const).smul continuous_const
  · unfold b2TreeIntegrand; dsimp only [g, recs', G, q, eComp, L_tag, treePfaff]
    rw [timeSortPerm_eq_of_strictAnti hs.2]

/-! ### 3. Spanning-Tree Activity Bound `(6.5)` (`b2KactTerm_spanning_tree_bound`) -/

/-- Sublist monotonicity of the unordered-edge norm sum on `List (Fin q × κ)`. -/
private lemma norm_edge_sum_eraseIdx_le {q : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : Matrix κ κ ℂ) (e : Sym2 (Fin q)) (L : List (Fin q × κ)) (k : ℕ) (hk : k < L.length) :
    (∑ i : Fin (L.eraseIdx k).length, ∑ j : Fin (L.eraseIdx k).length,
      if i.1 < j.1 ∧ s(((L.eraseIdx k)[i]).1, ((L.eraseIdx k)[j]).1) = e ∧
          ((L.eraseIdx k)[i]).1 ≠ ((L.eraseIdx k)[j]).1 then
        ‖C ((L.eraseIdx k)[i]).2 ((L.eraseIdx k)[j]).2‖ else 0) ≤
    ∑ i : Fin L.length, ∑ j : Fin L.length,
      if i.1 < j.1 ∧ s((L[i]).1, (L[j]).1) = e ∧ (L[i]).1 ≠ (L[j]).1 then
        ‖C (L[i]).2 (L[j]).2‖ else 0 := by
  have hlen : (L.eraseIdx k).length = L.length - 1 := List.length_eraseIdx_of_lt hk
  let lift : Fin (L.eraseIdx k).length → Fin L.length := fun i =>
    if i.1 < k then ⟨i.1, by have := i.2; omega⟩ else ⟨i.1 + 1, by have := i.2; omega⟩
  have hlift_mono : ∀ i j : Fin (L.eraseIdx k).length, i.1 < j.1 ↔ (lift i).1 < (lift j).1 := fun i j => by
    have := i.2; have := j.2; dsimp only [lift]; split_ifs <;> dsimp only <;> omega
  have hlift_inj : Function.Injective lift := fun a b h => by
    have := a.2; have := b.2
    have hv := congrArg Fin.val h
    dsimp only [lift] at hv; split_ifs at hv <;> dsimp only at hv <;> exact Fin.ext (by omega)
  have hlift_get : ∀ i : Fin (L.eraseIdx k).length, (L.eraseIdx k)[i] = L[lift i] := fun i => by
    dsimp only [lift]; split_ifs with hi
    · change (L.eraseIdx k)[i.1]'i.2 = L[i.1]'(by have := i.2; omega)
      rw [List.getElem_eraseIdx, dif_pos hi]
    · change (L.eraseIdx k)[i.1]'i.2 = L[i.1 + 1]'(by have := i.2; omega)
      rw [List.getElem_eraseIdx, dif_neg hi]
  let emb : (Fin (L.eraseIdx k).length × Fin (L.eraseIdx k).length) ↪ (Fin L.length × Fin L.length) :=
    ⟨fun p => (lift p.1, lift p.2), fun a b h => by
      rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (hlift_inj h1) (hlift_inj h2)⟩
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  have hterm : ∀ p : Fin (L.eraseIdx k).length × Fin (L.eraseIdx k).length,
      (if p.1.1 < p.2.1 ∧ s(((L.eraseIdx k)[p.1]).1, ((L.eraseIdx k)[p.2]).1) = e ∧
          ((L.eraseIdx k)[p.1]).1 ≠ ((L.eraseIdx k)[p.2]).1 then
        ‖C ((L.eraseIdx k)[p.1]).2 ((L.eraseIdx k)[p.2]).2‖ else 0) =
      (if (emb p).1.1 < (emb p).2.1 ∧ s((L[(emb p).1]).1, (L[(emb p).2]).1) = e ∧
          (L[(emb p).1]).1 ≠ (L[(emb p).2]).1 then
        ‖C (L[(emb p).1]).2 (L[(emb p).2]).2‖ else 0) := fun p => by
    have h1 := hlift_get p.1
    have h2 := hlift_get p.2
    change (if p.1.1 < p.2.1 ∧ s(((L.eraseIdx k)[p.1]).1, ((L.eraseIdx k)[p.2]).1) = e ∧
          ((L.eraseIdx k)[p.1]).1 ≠ ((L.eraseIdx k)[p.2]).1 then
        ‖C ((L.eraseIdx k)[p.1]).2 ((L.eraseIdx k)[p.2]).2‖ else 0) =
      (if (lift p.1).1 < (lift p.2).1 ∧ s((L[lift p.1]).1, (L[lift p.2]).1) = e ∧
          (L[lift p.1]).1 ≠ (L[lift p.2]).1 then
        ‖C (L[lift p.1]).2 (L[lift p.2]).2‖ else 0)
    refine if_congr ?_ ?_ rfl
    · rw [hlift_mono p.1 p.2, h1, h2]
    · rw [h1, h2]
  simp_rw [hterm]
  rw [← Finset.sum_image (f := fun p : Fin L.length × Fin L.length =>
      if p.1.1 < p.2.1 ∧ s((L[p.1]).1, (L[p.2]).1) = e ∧ (L[p.1]).1 ≠ (L[p.2]).1 then
        ‖C (L[p.1]).2 (L[p.2]).2‖ else 0) (fun _ _ _ _ h => emb.injective h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity

/-- Master combinatorial bound on `‖pfaffEdgeDerivComb C es L t‖` when `‖pfaffianSingle C L' t‖ ≤ 1`. -/
lemma norm_pfaffEdgeDerivComb_le {q : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : Matrix κ κ ℂ) (t : Fin q → Fin q → ℝ)
    (ht_pf : ∀ L' : List (Fin q × κ), ‖pfaffianSingle C L' t‖ ≤ 1) :
    ∀ (es : List (Sym2 (Fin q))), es.Nodup → ∀ (L : List (Fin q × κ)),
      ‖pfaffEdgeDerivComb C es L t‖ ≤
        ∏ e ∈ es.toFinset, (∑ i : Fin L.length, ∑ j : Fin L.length,
          if i.1 < j.1 ∧ s((L[i]).1, (L[j]).1) = e ∧ (L[i]).1 ≠ (L[j]).1 then
            ‖C (L[i]).2 (L[j]).2‖ else 0) := by
  intro es
  induction es with
  | nil =>
    intro _ L; simp only [pfaffEdgeDerivComb, List.toFinset_nil, Finset.prod_empty]; exact ht_pf L
  | cons e es ih =>
    intro hnd L
    rcases List.nodup_cons.mp hnd with ⟨he, hndes⟩
    have he_not : e ∉ es.toFinset := fun h => he (List.mem_toFinset.mp h)
    rw [List.toFinset_cons, Finset.prod_insert he_not, pfaffEdgeDerivComb]
    refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _) ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h
    · rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine mul_le_mul_of_nonneg_left (le_trans (ih hndes _) ?_) (norm_nonneg _)
      apply finset_prod_le_prod_real
      · intro _ _; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      · intro e' _
        have hi' : i.1 < (L.eraseIdx j.1).length := by rw [List.length_eraseIdx_of_lt j.2]; omega
        exact le_trans (norm_edge_sum_eraseIdx_le C e' (L.eraseIdx j.1) i.1 hi')
          (norm_edge_sum_eraseIdx_le C e' L j.1 j.2)
    · simp

/-- Existence of a spanning tree on a finite connected simple graph. -/
private lemma exists_spanning_tree_of_connected {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (hG : G.Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree := by
  -- Pick a connected spanning subgraph `T ≤ G` minimizing `T.edgeFinset.card`!
  let S : Finset (SimpleGraph V) := Finset.univ.filter fun H : SimpleGraph V => H ≤ G ∧ H.Connected
  have hGmem : G ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl G, hG⟩
  obtain ⟨T, hTmem, hTmin⟩ := Finset.exists_min_image S (fun H => H.edgeFinset.card) ⟨G, hGmem⟩
  rcases (Finset.mem_filter.mp hTmem).2 with ⟨hTG, hTconn⟩
  refine ⟨T, hTG, ⟨hTconn, ?_⟩⟩
  -- Any cycle in `T` contains an edge `e` whose deletion leaves `T` connected with strictly fewer edges!
  intro v p hp
  -- Take the first edge `e = s(v, w)` of the cycle `p`!
  cases p with
  | nil => exact hp.ne_nil rfl
  | @cons _ w _ hadj p' =>
    let e : Sym2 V := s(v, w)
    let T' : SimpleGraph V := T.deleteEdges {e}
    have hT'_le : T' ≤ T := SimpleGraph.deleteEdges_le {e}
    have hT'_conn : T'.Connected := by
      refine SimpleGraph.Connected.mk fun a b => ?_
      -- Replace any traversal of `e = s(v, w)` in a `T`-walk from `a` to `b` by the rest of the cycle `p'`!
      have hp'_no_e : e ∉ p'.edges := by
        have hnd : (SimpleGraph.Walk.cons hadj p').edges.Nodup := hp.edges_nodup
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hp'_in_T' : ∀ e' ∈ p'.edges, e' ∈ T'.edgeSet := fun e' he' => by
        rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_diff, Set.mem_singleton_iff]
        exact ⟨p'.edges_subset_edgeSet he', fun heq => hp'_no_e (heq ▸ he')⟩
      have hvw_reach : T'.Reachable v w := by
        have hp'_tr := p'.transfer T' hp'_in_T'
        exact ⟨hp'_tr.reverse⟩
      obtain ⟨q⟩ := hTconn a b
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy q' ihq =>
        have hxy_reach : T'.Reachable x y := by
          by_cases hxe : s(x, y) = e
          · rcases Sym2.eq_iff.mp hxe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hvw_reach
            · exact hvw_reach.symm
          · exact SimpleGraph.Adj.reachable (by simp [T', hxy, hxe])
        exact hxy_reach.trans ihq
    have hT'_mem : T' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hT'_le hTG, hT'_conn⟩
    have hcard_lt : T'.edgeFinset.card < T.edgeFinset.card := by
      refine Finset.card_lt_card ⟨fun x hx => ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset] at hx ⊢; exact SimpleGraph.edgeSet_mono hT'_le hx
      · intro hsub
        have heT : e ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
        have heT' := hsub heT
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, Set.mem_diff, Set.mem_singleton_iff] at heT'
        exact heT'.2 rfl
    have hmin := hTmin T' hT'_mem
    exact absurd hmin (not_le_of_gt (by convert hcard_lt))

/-- Auxiliary contraction norm between two insertions `a, b`. -/
noncomputable def insAuxWeight {T K : Finset Site} {k₀ r : ℕ}
    (C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
    (r₁ r₂ : Σ x : T, InsRec T K k₀ r x) : ℝ :=
  ∑ j₁ : Fin r₁.2.q, ∑ j₂ : Fin r₂.2.q, ‖C (r₁.2.2.2 j₁) (r₂.2.2.2 j₂)‖

/-- Combined overlap + auxiliary edge weight `W(r₁, r₂)` (symmetric when `C` is Hermitian). -/
noncomputable def insEdgeWeight {T K : Finset Site} {k₀ r : ℕ}
    (C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
    (r₁ r₂ : Σ x : T, InsRec T K k₀ r x) : ℝ :=
  (if ¬ Disjoint (r₁.2.labels r₁.1) (r₂.2.labels r₂.1) then (1 : ℝ) else 0) + insAuxWeight C r₁ r₂

/-- Tilted overlap + auxiliary edge weight with factor `exp(κ₂ * l1Dist b₁ b₂)` on auxiliary edges. -/
noncomputable def insEdgeWeightTilted {T K : Finset Site} {k₀ r : ℕ}
    (C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ) (κ₂ : ℝ)
    (r₁ r₂ : Σ x : T, InsRec T K k₀ r x) : ℝ :=
  (if ¬ Disjoint (r₁.2.labels r₁.1) (r₂.2.labels r₂.1) then (1 : ℝ) else 0) +
    ∑ j₁ : Fin r₁.2.q, ∑ j₂ : Fin r₂.2.q,
      ‖C (r₁.2.2.2 j₁) (r₂.2.2.2 j₂)‖ * Real.exp (κ₂ * (l1Dist (r₁.2.2.2 j₁).1.1.1 (r₂.2.2.2 j₂).1.1.1 : ℝ))

lemma insEdgeWeightTilted_symm {T K : Finset Site} {k₀ r : ℕ}
    {C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ} (hCh : C.IsHermitian) (κ₂ : ℝ)
    (r₁ r₂ : Σ x : T, InsRec T K k₀ r x) :
    insEdgeWeightTilted C κ₂ r₁ r₂ = insEdgeWeightTilted C κ₂ r₂ r₁ := by
  unfold insEdgeWeightTilted
  congr 1
  · simp [disjoint_comm]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j₂ _
    apply Finset.sum_congr rfl; intro j₁ _
    have hnorm : ‖C (r₁.2.2.2 j₁) (r₂.2.2.2 j₂)‖ = ‖C (r₂.2.2.2 j₂) (r₁.2.2.2 j₁)‖ := by
      have h := congrFun (congrFun hCh.eq (r₁.2.2.2 j₁)) (r₂.2.2.2 j₂)
      rw [← h]; exact norm_star _
    rw [hnorm, l1Dist_symm]

/-- Total radial spread `R(x, α) = ∑_{u ∈ J} d(x, u) + ∑_j d(x, b_j)` of a single insertion. -/
def insRadius {T K : Finset Site} {k₀ r : ℕ} (rec : Σ x : T, InsRec T K k₀ r x) : ℝ :=
  (∑ u ∈ rec.2.2.1.1, (l1Dist rec.1.1 u.1.1.1 : ℝ)) +
  (∑ j : Fin rec.2.q, (l1Dist rec.1.1 (rec.2.2.2 j).1.1.1 : ℝ))

set_option maxHeartbeats 1200000 in
/-- Lifting BKAR trees on overlap components `Fin q` to spanning trees on `Fin m`:
`‖treePfaff‖ * exp(κ₂ * b2Diam P) ≤ (∏_a exp(2 κ₂ R(a))) * ∑_{𝒯 tree on Fin m} ∏_{e ∈ 𝒯} insEdgeWeightTilted C κ₂ e`. -/
lemma treePfaff_tilted_le_spanning_trees
    {T K : Finset Site} {k₀ r m : ℕ} (hm : 1 ≤ m)
    {C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ} (hCh : C.IsHermitian)
    (hBKAR : AbdesselamRivasseau1995BKAR)
    (hPf_le1 : ∀ (q : ℕ) (t : Matrix (Fin q) (Fin q) ℝ),
      (t.map Complex.ofReal).PosSemidef → (∀ b : Fin q, t b b = 1) →
      ∀ (L : List (Fin q × MajoranaIdx T k₀)), ‖pfaffianSingle C L (fun a b => t a b)‖ ≤ 1)
    {κ₂ : ℝ} (hκ₂ : 0 ≤ κ₂)
    (recs : Fin m → Σ x : T, InsRec T K k₀ r x) (σ : Equiv.Perm (Fin m)) :
    let G := ovGraph recs
    let q := Fintype.card G.ConnectedComponent
    let eComp : G.ConnectedComponent ≃ Fin q := Fintype.equivFin G.ConnectedComponent
    let L_tag : List (Fin q × MajoranaIdx T k₀) :=
      (List.finRange m).flatMap fun j =>
        (recs (σ j)).2.auxModes.map fun a => (eComp (G.connectedComponentMk (σ j)), a)
    let treePfaff : ℂ :=
      ∑ τ ∈ (Finset.univ.filter fun H : SimpleGraph (Fin q) => H.IsTree),
        ∫ w in Set.univ.pi (fun _ : Sym2 (Fin q) => Set.Icc (0 : ℝ) 1),
          iterEdgeDeriv τ.edgeFinset.toList (pfaffianSingle C L_tag) (bkarGramMatrix τ w)
    ‖treePfaff‖ * Real.exp (κ₂ * (b2Diam (recsLabelUnion recs) : ℝ)) ≤
      (∏ a : Fin m, Real.exp (2 * κ₂ * insRadius (recs a))) *
        ∑ 𝒯 ∈ (Finset.univ.filter fun H : SimpleGraph (Fin m) => H.IsTree),
          ∏ e ∈ 𝒯.edgeFinset,
            Sym2.lift ⟨fun a b => insEdgeWeightTilted C κ₂ (recs a) (recs b),
              fun a b => insEdgeWeightTilted_symm hCh κ₂ (recs a) (recs b)⟩ e := by
  intro G q eComp L_tag treePfaff
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hinsEdge_symm : ∀ a b : Fin m, insEdgeWeight C (recs a) (recs b) = insEdgeWeight C (recs b) (recs a) := by
    intro a b; unfold insEdgeWeight insAuxWeight; congr 1
    · simp [disjoint_comm]
    · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j₂ _; apply Finset.sum_congr rfl; intro j₁ _
      have h := congrFun (congrFun hCh.eq ((recs a).2.2.2 j₁)) ((recs b).2.2.2 j₂)
      rw [← h]; exact norm_star _
  have hinsComp_symm : ∀ c₁ c₂ : Fin q,
      (∑ a ∈ Finset.univ.filter (fun a : Fin m => eComp (G.connectedComponentMk a) = c₁),
        ∑ b ∈ Finset.univ.filter (fun b : Fin m => eComp (G.connectedComponentMk b) = c₂),
          insAuxWeight C (recs a) (recs b)) =
      (∑ a ∈ Finset.univ.filter (fun a : Fin m => eComp (G.connectedComponentMk a) = c₂),
        ∑ b ∈ Finset.univ.filter (fun b : Fin m => eComp (G.connectedComponentMk b) = c₁),
          insAuxWeight C (recs a) (recs b)) := by
    intro c₁ c₂
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro a _
    unfold insAuxWeight; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j₂ _; apply Finset.sum_congr rfl; intro j₁ _
    have h := congrFun (congrFun hCh.eq ((recs a).2.2.2 j₁)) ((recs b).2.2.2 j₂)
    rw [← h]; exact norm_star _
  -- Step 1: Bound `‖treePfaff‖ ≤ ∑ τ tree on Fin q, ∏ e ∈ τ.edgeFinset, ∑ a ∈ comp(c₁), ∑ b ∈ comp(c₂), insAuxWeight C (recs a) (recs b)`
  have htreePf_bd : ‖treePfaff‖ ≤
      ∑ τ ∈ (Finset.univ.filter fun H : SimpleGraph (Fin q) => H.IsTree),
        ∏ e ∈ τ.edgeFinset,
          Sym2.lift ⟨fun c₁ c₂ =>
            ∑ a ∈ Finset.univ.filter (fun a : Fin m => eComp (G.connectedComponentMk a) = c₁),
            ∑ b ∈ Finset.univ.filter (fun b : Fin m => eComp (G.connectedComponentMk b) = c₂),
              insAuxWeight C (recs a) (recs b),
            fun c₁ c₂ => by
              dsimp only
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
              apply Finset.sum_congr rfl; intro a _
              unfold insAuxWeight; rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro j₂ _; apply Finset.sum_congr rfl; intro j₁ _
              have h := congrFun (congrFun hCh.eq ((recs a).2.2.2 j₁)) ((recs b).2.2.2 j₂)
              rw [← h]; exact norm_star _⟩ e := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun τ hτ => ?_)
    have hτ_tree : τ.IsTree := (Finset.mem_filter.mp hτ).2
    let cube := Set.univ.pi (fun _ : Sym2 (Fin q) => Set.Icc (0 : ℝ) 1)
    have hcube_vol_enn : MeasureTheory.volume cube = 1 := by
      simp only [cube, MeasureTheory.volume_pi_pi, Real.volume_Icc]
      rw [show (1 : ℝ) - 0 = 1 by norm_num, ENNReal.ofReal_one, Finset.prod_const_one]
    have hcube_vol : MeasureTheory.volume.real cube = 1 := by
      simp [MeasureTheory.Measure.real, hcube_vol_enn]
    have hpt_bd : ∀ w ∈ cube,
        ‖iterEdgeDeriv τ.edgeFinset.toList (pfaffianSingle C L_tag) (bkarGramMatrix τ w)‖ ≤
        ∏ e ∈ τ.edgeFinset,
          Sym2.lift ⟨fun c₁ c₂ =>
            ∑ a ∈ Finset.univ.filter (fun a : Fin m => eComp (G.connectedComponentMk a) = c₁),
            ∑ b ∈ Finset.univ.filter (fun b : Fin m => eComp (G.connectedComponentMk b) = c₂),
              insAuxWeight C (recs a) (recs b),
            fun c₁ c₂ => by
              dsimp only
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
              apply Finset.sum_congr rfl; intro a _
              unfold insAuxWeight; rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro j₂ _; apply Finset.sum_congr rfl; intro j₁ _
              have h := congrFun (congrFun hCh.eq ((recs a).2.2.2 j₁)) ((recs b).2.2.2 j₂)
              rw [← h]; exact norm_star _⟩ e := by
      intro w hw
      rw [iterEdgeDeriv_pfaffianSingle_eq]
      have hpsd : (Matrix.of (fun a b : Fin q => (bkarGramMatrix τ w a b : ℂ))).PosSemidef :=
        (hBKAR q Unit (fun _ => 0)).1 τ w hτ_tree.isAcyclic (fun e => hw e (Set.mem_univ e))
      have hdiag : ∀ b : Fin q, bkarGramMatrix τ w b b = 1 := fun b => by simp [bkarGramMatrix]
      have hpf1 : ∀ L' : List (Fin q × MajoranaIdx T k₀), ‖pfaffianSingle C L' (bkarGramMatrix τ w)‖ ≤ 1 :=
        fun L' => hPf_le1 q (Matrix.of (bkarGramMatrix τ w)) (by simpa [Matrix.map] using hpsd) hdiag L'
      have hcomb := norm_pfaffEdgeDerivComb_le C (bkarGramMatrix τ w) hpf1 τ.edgeFinset.toList τ.edgeFinset.nodup_toList L_tag
      rw [Finset.toList_toFinset] at hcomb
      refine le_trans hcomb (finset_prod_le_prod_real _ _ _
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) fun e he => ?_)
      -- Bound the double sum over `i < j` in `L_tag` by the sum over `(a, j₁)` in `c₁` and `(b, j₂)` in `c₂`!
      rcases e with ⟨c₁, c₂⟩
      have hcne : c₁ ≠ c₂ := τ.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
      simp only [Sym2.lift_mk]
      -- Each index `i : Fin L_tag.length` maps injectively to a triple `(a : Fin m, r : Fin (recs a).2.q)`!
      let flatPairs : List (Σ a : Fin m, Fin (recs a).2.q) :=
        (List.finRange m).flatMap fun j => (List.finRange (recs (σ j)).2.q).map fun r => ⟨σ j, r⟩
      have hLtag_eq : L_tag = flatPairs.map fun p => (eComp (G.connectedComponentMk p.1), (recs p.1).2.2.2 p.2) := by
        simp only [L_tag, flatPairs, List.map_flatMap, InsRec.auxModes]
        congr 1; funext j
        unfold InsRec.q
        rw [List.map_map, List.map_map]; rfl
      have hfp_nd : flatPairs.Nodup := by
        refine List.nodup_flatMap.mpr ⟨fun j _ => (List.nodup_finRange _).map (fun r₁ r₂ h => by
            simpa using (Sigma.mk.inj_iff.mp h).2), ?_⟩
        refine (List.nodup_finRange m).pairwise_of_forall_ne (fun j₁ _ j₂ _ hne => ?_)
        intro x hx1 hx2
        rcases List.mem_map.mp hx1 with ⟨r₁, _, rfl⟩
        rcases List.mem_map.mp hx2 with ⟨r₂, _, heq⟩
        exact hne (σ.injective (Sigma.mk.inj_iff.mp heq).1.symm)
      have hlen_fp : L_tag.length = flatPairs.length := by rw [hLtag_eq, List.length_map]
      -- Map each valid pair `(i, j)` with `i < j` and `s(c_i, c_j) = s(c₁, c₂)` injectively into
      -- `(a ∈ comp c₁, b ∈ comp c₂, r₁, r₂)`!
      let validIJ := (Finset.univ : Finset (Fin L_tag.length × Fin L_tag.length)).filter fun ij =>
        ij.1.1 < ij.2.1 ∧ s((L_tag[ij.1]).1, (L_tag[ij.2]).1) = s(c₁, c₂) ∧ (L_tag[ij.1]).1 ≠ (L_tag[ij.2]).1
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      let toQuad : Fin L_tag.length × Fin L_tag.length →
          Σ p : Fin m × Fin m, Fin (recs p.1).2.q × Fin (recs p.2).2.q := fun ij =>
        let p1 := flatPairs[ij.1.1]'(by omega)
        let p2 := flatPairs[ij.2.1]'(by omega)
        if eComp (G.connectedComponentMk p1.1) = c₁ then ⟨(p1.1, p2.1), (p1.2, p2.2)⟩
        else ⟨(p2.1, p1.1), (p2.2, p1.2)⟩
      let Target : Finset (Σ p : Fin m × Fin m, Fin (recs p.1).2.q × Fin (recs p.2).2.q) :=
        Finset.univ.filter fun qd =>
          eComp (G.connectedComponentMk qd.1.1) = c₁ ∧ eComp (G.connectedComponentMk qd.1.2) = c₂
      have hTarget_sum :
          (∑ qd ∈ Target, ‖C ((recs qd.1.1).2.2.2 qd.2.1) ((recs qd.1.2).2.2.2 qd.2.2)‖) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin m => eComp (G.connectedComponentMk a) = c₁),
          ∑ b ∈ Finset.univ.filter (fun b : Fin m => eComp (G.connectedComponentMk b) = c₂),
            insAuxWeight C (recs a) (recs b) := by
        unfold insAuxWeight
        rw [← Finset.sum_product']
        have hT_eq : Target =
            (((Finset.univ.filter fun a : Fin m => eComp (G.connectedComponentMk a) = c₁) ×ˢ
              (Finset.univ.filter fun b : Fin m => eComp (G.connectedComponentMk b) = c₂)).sigma
              fun p => Finset.univ) := by
          ext ⟨⟨a, b⟩, ⟨r₁, r₂⟩⟩; simp [Target]
        rw [hT_eq, Finset.sum_sigma]
        apply Finset.sum_congr rfl; intro ⟨a, b⟩ _
        exact Fintype.sum_prod_type _
      rw [← hTarget_sum]
      have hmem_T : ∀ ij ∈ validIJ, toQuad ij ∈ Target := by
        intro ij hij
        have hcond := (Finset.mem_filter.mp hij).2
        have hg1 : (L_tag[ij.1]).1 = eComp (G.connectedComponentMk (flatPairs[ij.1.1]'(by omega)).1) := by
          simp [hLtag_eq]
        have hg2 : (L_tag[ij.2]).1 = eComp (G.connectedComponentMk (flatPairs[ij.2.1]'(by omega)).1) := by
          simp [hLtag_eq]
        rw [hg1, hg2] at hcond
        rcases Sym2.eq_iff.mp hcond.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [Target, toQuad, h1, h2]
        · simp [Target, toQuad, h1, h2, hcne.symm]
      have hinj_T : Set.InjOn toQuad (validIJ : Set _) := by
        intro ij₁ hij₁ ij₂ hij₂ heq
        have hcond₁ := (Finset.mem_filter.mp hij₁).2
        have hcond₂ := (Finset.mem_filter.mp hij₂).2
        have hget_fp : ∀ x : Fin L_tag.length, (L_tag[x]).1 = eComp (G.connectedComponentMk (flatPairs[x.1]'(by omega)).1) := by
          intro x; simp [hLtag_eq]
        have h1_lt : ij₁.1.1 < ij₁.2.1 := hcond₁.1
        have h2_lt : ij₂.1.1 < ij₂.2.1 := hcond₂.1
        have hfp_inj : ∀ x y : Fin L_tag.length,
            flatPairs[x.1]'(by omega) = flatPairs[y.1]'(by omega) → x = y := fun x y h =>
          Fin.ext ((List.Nodup.getElem_inj_iff hfp_nd).mp h)
        have hpair_eq : ∀ {x y u v : Σ a : Fin m, Fin (recs a).2.q},
            (⟨(x.1, y.1), (x.2, y.2)⟩ : Σ p : Fin m × Fin m, Fin (recs p.1).2.q × Fin (recs p.2).2.q) =
            ⟨(u.1, v.1), (u.2, v.2)⟩ → x = u ∧ y = v := by
          rintro ⟨a1, r1⟩ ⟨b1, s1⟩ ⟨a2, r2⟩ ⟨b2, s2⟩ h
          dsimp only at h
          rcases Sigma.mk.inj_iff.mp h with ⟨hp, hr⟩
          rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          rcases Prod.mk.inj (eq_of_heq hr) with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl⟩
        simp only [toQuad] at heq
        split_ifs at heq with c1 c2 c2
        · rcases hpair_eq heq with ⟨h1, h2⟩
          exact Prod.ext (hfp_inj _ _ h1) (hfp_inj _ _ h2)
        · rcases hpair_eq heq with ⟨h1, h2⟩
          have he1 := congrArg Fin.val (hfp_inj _ _ h1)
          have he2 := congrArg Fin.val (hfp_inj _ _ h2)
          omega
        · rcases hpair_eq heq with ⟨h1, h2⟩
          have he1 := congrArg Fin.val (hfp_inj _ _ h1)
          have he2 := congrArg Fin.val (hfp_inj _ _ h2)
          omega
        · rcases hpair_eq heq with ⟨h1, h2⟩
          exact Prod.ext (hfp_inj _ _ h2) (hfp_inj _ _ h1)
      have hval_eq : ∀ ij ∈ validIJ,
          ‖C (L_tag[ij.1]).2 (L_tag[ij.2]).2‖ =
          ‖C ((recs (toQuad ij).1.1).2.2.2 (toQuad ij).2.1) ((recs (toQuad ij).1.2).2.2.2 (toQuad ij).2.2)‖ := by
        intro ij _
        have hL1 : (L_tag[ij.1]).2 = (recs (flatPairs[ij.1.1]'(by omega)).1).2.2.2 (flatPairs[ij.1.1]'(by omega)).2 := by
          simp only [hLtag_eq, Fin.getElem_fin, List.getElem_map]
        have hL2 : (L_tag[ij.2]).2 = (recs (flatPairs[ij.2.1]'(by omega)).1).2.2.2 (flatPairs[ij.2.1]'(by omega)).2 := by
          simp only [hLtag_eq, Fin.getElem_fin, List.getElem_map]
        rw [hL1, hL2]
        by_cases hc1 : eComp (G.connectedComponentMk (flatPairs[ij.1.1]'(by omega)).1) = c₁
        · have hq : toQuad ij = ⟨((flatPairs[ij.1.1]'(by omega)).1, (flatPairs[ij.2.1]'(by omega)).1),
              ((flatPairs[ij.1.1]'(by omega)).2, (flatPairs[ij.2.1]'(by omega)).2)⟩ := by
            simp only [toQuad, hc1, ↓reduceIte]
          rw [hq]
        · have hq : toQuad ij = ⟨((flatPairs[ij.2.1]'(by omega)).1, (flatPairs[ij.1.1]'(by omega)).1),
              ((flatPairs[ij.2.1]'(by omega)).2, (flatPairs[ij.1.1]'(by omega)).2)⟩ := by
            simp only [toQuad, hc1, ↓reduceIte]
          rw [hq]
          have h := congrFun (congrFun hCh.eq ((recs (flatPairs[ij.1.1]'(by omega)).1).2.2.2 (flatPairs[ij.1.1]'(by omega)).2))
            ((recs (flatPairs[ij.2.1]'(by omega)).1).2.2.2 (flatPairs[ij.2.1]'(by omega)).2)
          rw [← h]; exact norm_star _
      rw [Finset.sum_congr rfl hval_eq,
        ← Finset.sum_image (f := fun qd => ‖C ((recs qd.1.1).2.2.2 qd.2.1) ((recs qd.1.2).2.2.2 qd.2.2)‖) hinj_T]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem_T) fun _ _ _ => norm_nonneg _
    -- Integrate the constant upper bound over `cube` (measure 1)!
    refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
    by_cases hint : MeasureTheory.IntegrableOn
        (fun w : Sym2 (Fin q) → ℝ => ‖iterEdgeDeriv τ.edgeFinset.toList (pfaffianSingle C L_tag) (bkarGramMatrix τ w)‖)
        cube MeasureTheory.volume
    · have hmono := MeasureTheory.setIntegral_mono_on hint
        (MeasureTheory.integrableOn_const (by rw [hcube_vol_enn]; exact ENNReal.one_ne_top))
        (MeasurableSet.univ_pi fun _ => measurableSet_Icc) hpt_bd
      simpa only [MeasureTheory.setIntegral_const, smul_eq_mul, hcube_vol, one_mul] using hmono
    · rw [MeasureTheory.integral_undef hint]
      exact Finset.prod_nonneg fun e _ => by
        rcases e with ⟨c₁, c₂⟩; simp only [Sym2.lift_mk, insAuxWeight]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  -- Step 2: For any spanning tree `𝒯` on `Fin m` and any choice of auxiliary slot pairs on `𝒯` edges,
  -- bound `b2Diam (recsLabelUnion recs)` along the unique path in `𝒯`!
  -- Specifically: for EVERY `𝒯` tree on `Fin m`, `exp(κ₂ * b2Diam (recsLabelUnion recs)) * ∏_{e ∈ 𝒯} insEdgeWeight C e`
  -- `≤ (∏ a, exp(2 κ₂ insRadius (recs a))) * ∏_{e ∈ 𝒯} insEdgeWeightTilted C κ₂ e`!
  -- WAIT: check that! Expanding `∏_{e ∈ 𝒯} (overlap_e + ∑_{r₁, r₂} ‖C_{r₁, r₂}‖)` into choices per edge:
  -- for each choice `ch` (picking either "overlap" or `(r₁, r₂)` on each edge `e ∈ 𝒯`),
  -- EVERY pair of labels `z₁ ∈ labels a₁`, `z₂ ∈ labels a₂` satisfies:
  -- `l1Dist z₁ z₂ ≤ ∑_{v : Fin m} 2 * insRadius (recs v) + ∑_{e ∈ 𝒯} chDist(e)`!
  -- Proof: take the unique simple path `p` in `𝒯` from `a₁` to `a₂` (`p.IsPath`, so `p.support.Nodup` and `p.edges.Nodup`):
  -- - `l1Dist (b2LabelSite z₁) (recs a₁).1 ≤ insRadius (recs a₁)`
  -- - `l1Dist (recs a₂).1 (b2LabelSite z₂) ≤ insRadius (recs a₂)`
  -- - Across each edge `s(u, v)` of `p`:
  --   - if overlap (`z ∈ labels u ∩ labels v`): `l1Dist x_u x_v ≤ l1Dist x_u z + l1Dist z x_v ≤ insRadius (recs u) + insRadius (recs v)`
  --   - if BKAR `(r₁, r₂)`: `l1Dist x_u x_v ≤ l1Dist x_u b_{u,r₁} + l1Dist b_{u,r₁} b_{v,r₂} + l1Dist b_{v,r₂} x_v ≤ insRadius (recs u) + chDist(e) + insRadius (recs v)`!
  -- Since `p.support.Nodup`, each internal vertex appears in 2 edges (contributing `2 * insRadius`) and endpoints appear in 1 edge + endpoint term (`2 * insRadius`)!
  -- SO `l1Dist z₁ z₂ ≤ ∑_{v : Fin m} 2 * insRadius (recs v) + ∑_{e ∈ 𝒯} chDist(e)`!!
  have hrad_label : ∀ (rec : Σ x : T, InsRec T K k₀ r x) (z : B2Label T K k₀),
      z ∈ rec.2.labels rec.1 → (l1Dist rec.1.1 (b2LabelSite z) : ℝ) ≤ insRadius rec := by
    intro rec z hz
    unfold insRadius
    have hq0 : 0 ≤ ∑ j : Fin rec.2.q, (l1Dist rec.1.1 (rec.2.2.2 j).1.1.1 : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    rcases Finset.mem_insert.mp hz with rfl | hmem
    · simp only [b2LabelSite, l1Dist_self_eq_zero, Nat.cast_zero]
      exact add_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hq0
    · rcases Finset.mem_image.mp hmem with ⟨u, hu, rfl⟩
      have hle : (l1Dist rec.1.1 u.1.1.1 : ℝ) ≤ ∑ v ∈ rec.2.2.1.1, (l1Dist rec.1.1 v.1.1.1 : ℝ) :=
        Finset.single_le_sum (f := fun v : MajoranaIdx K k₀ => (l1Dist rec.1.1 v.1.1.1 : ℝ)) (fun _ _ => Nat.cast_nonneg _) hu
      exact le_add_of_le_of_nonneg hle hq0
  have hrad_aux : ∀ (rec : Σ x : T, InsRec T K k₀ r x) (j : Fin rec.2.q),
      (l1Dist rec.1.1 (rec.2.2.2 j).1.1.1 : ℝ) ≤ insRadius rec := fun rec j => by
    unfold insRadius
    have hp0 : 0 ≤ ∑ u ∈ rec.2.2.1.1, (l1Dist rec.1.1 u.1.1.1 : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hle : (l1Dist rec.1.1 (rec.2.2.2 j).1.1.1 : ℝ) ≤ ∑ i : Fin rec.2.q, (l1Dist rec.1.1 (rec.2.2.2 i).1.1.1 : ℝ) :=
      Finset.single_le_sum (f := fun i : Fin rec.2.q => (l1Dist rec.1.1 (rec.2.2.2 i).1.1.1 : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ j)
    exact le_add_of_nonneg_of_le hp0 hle
  -- Bound `exp(κ₂ * b2Diam) * ∏_{e ∈ 𝒯} insEdgeWeight C e ≤ (∏ a, exp(2 κ₂ R a)) * ∏_{e ∈ 𝒯} insEdgeWeightTilted C κ₂ e`!
  have htree_tilt : ∀ 𝒯 : SimpleGraph (Fin m), 𝒯.IsTree →
      Real.exp (κ₂ * (b2Diam (recsLabelUnion recs) : ℝ)) *
        (∏ e ∈ 𝒯.edgeFinset, Sym2.lift ⟨fun a b => insEdgeWeight C (recs a) (recs b),
          fun a b => by
            dsimp only; unfold insEdgeWeight insAuxWeight; congr 1
            · simp [disjoint_comm]
            · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j₂ _; apply Finset.sum_congr rfl; intro j₁ _
              have h := congrFun (congrFun hCh.eq ((recs a).2.2.2 j₁)) ((recs b).2.2.2 j₂)
              rw [← h]; exact norm_star _⟩ e) ≤
      (∏ a : Fin m, Real.exp (2 * κ₂ * insRadius (recs a))) *
        (∏ e ∈ 𝒯.edgeFinset, Sym2.lift ⟨fun a b => insEdgeWeightTilted C κ₂ (recs a) (recs b),
          fun a b => insEdgeWeightTilted_symm hCh κ₂ (recs a) (recs b)⟩ e) := by
    intro 𝒯 h𝒯
    -- Represent each edge `e ∈ 𝒯.edgeFinset` with an oriented pair `(a_e, b_e)` via `Quot.out`!
    let eA : 𝒯.edgeFinset → Fin m := fun e => (Quot.out e.1).1
    let eB : 𝒯.edgeFinset → Fin m := fun e => (Quot.out e.1).2
    have he_eq : ∀ e : 𝒯.edgeFinset, s(eA e, eB e) = e.1 := fun e => Quot.out_eq e.1
    -- Choice type on each edge `e`: `Unit` (overlap) ⊕ `(Fin q_{eA e} × Fin q_{eB e})` (BKAR contraction)
    let EdgeCh (e : 𝒯.edgeFinset) : Type := Unit ⊕ (Fin (recs (eA e)).2.q × Fin (recs (eB e)).2.q)
    let chWt (e : 𝒯.edgeFinset) : EdgeCh e → ℝ := fun c => match c with
      | Sum.inl _ => if ¬ Disjoint ((recs (eA e)).2.labels (recs (eA e)).1) ((recs (eB e)).2.labels (recs (eB e)).1) then 1 else 0
      | Sum.inr (j₁, j₂) => ‖C ((recs (eA e)).2.2.2 j₁) ((recs (eB e)).2.2.2 j₂)‖
    let chDist (e : 𝒯.edgeFinset) : EdgeCh e → ℝ := fun c => match c with
      | Sum.inl _ => 0
      | Sum.inr (j₁, j₂) => (l1Dist ((recs (eA e)).2.2.2 j₁).1.1.1 ((recs (eB e)).2.2.2 j₂).1.1.1 : ℝ)
    have hprod_plain :
        (∏ e ∈ 𝒯.edgeFinset, Sym2.lift ⟨fun a b => insEdgeWeight C (recs a) (recs b), hinsEdge_symm⟩ e) =
        ∑ ch : (e : 𝒯.edgeFinset) → EdgeCh e, ∏ e : 𝒯.edgeFinset, chWt e (ch e) := by
      rw [← Fintype.prod_sum chWt, ← Finset.prod_coe_sort 𝒯.edgeFinset]
      apply Finset.prod_congr rfl; intro e _
      rw [← he_eq e]
      simp only [Sym2.lift_mk, insEdgeWeight, insAuxWeight]
      rw [show (∑ c : EdgeCh e, chWt e c) =
          (∑ u : Unit, chWt e (Sum.inl u)) + ∑ p : Fin (recs (eA e)).2.q × Fin (recs (eB e)).2.q, chWt e (Sum.inr p) from
        Fintype.sum_sum_type _]
      simp only [Fintype.sum_unique, Fintype.sum_prod_type, chWt]
    have hprod_tilt :
        (∏ e ∈ 𝒯.edgeFinset, Sym2.lift ⟨fun a b => insEdgeWeightTilted C κ₂ (recs a) (recs b), fun a b => insEdgeWeightTilted_symm hCh κ₂ (recs a) (recs b)⟩ e) =
        ∑ ch : (e : 𝒯.edgeFinset) → EdgeCh e, ∏ e : 𝒯.edgeFinset, (chWt e (ch e) * Real.exp (κ₂ * chDist e (ch e))) := by
      rw [← Fintype.prod_sum (fun (e : 𝒯.edgeFinset) (c : EdgeCh e) => chWt e c * Real.exp (κ₂ * chDist e c)),
        ← Finset.prod_coe_sort 𝒯.edgeFinset]
      apply Finset.prod_congr rfl; intro e _
      rw [← he_eq e]
      simp only [Sym2.lift_mk, insEdgeWeightTilted]
      rw [show (∑ c : EdgeCh e, chWt e c * Real.exp (κ₂ * chDist e c)) =
          (∑ u : Unit, chWt e (Sum.inl u) * Real.exp (κ₂ * chDist e (Sum.inl u))) +
          ∑ p : Fin (recs (eA e)).2.q × Fin (recs (eB e)).2.q, chWt e (Sum.inr p) * Real.exp (κ₂ * chDist e (Sum.inr p)) from
        Fintype.sum_sum_type _]
      simp only [Fintype.sum_unique, Fintype.sum_prod_type, chWt, chDist, mul_zero, Real.exp_zero, mul_one]
    rw [hprod_plain, hprod_tilt, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ch _ => ?_
    by_cases hzero : ∃ e : 𝒯.edgeFinset, chWt e (ch e) = 0
    · rcases hzero with ⟨e₀, he₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ e₀) he₀, mul_zero,
        Finset.prod_eq_zero (Finset.mem_univ e₀) (by rw [he₀, zero_mul]), mul_zero]
    · push Not at hzero
      -- Every edge `e` has `chWt e (ch e) ≠ 0`, so `l1Dist x_{eA e} x_{eB e} ≤ insRadius (recs (eA e)) + insRadius (recs (eB e)) + chDist e (ch e)`!
      have hedge_dist : ∀ e : 𝒯.edgeFinset,
          (l1Dist (recs (eA e)).1.1 (recs (eB e)).1.1 : ℝ) ≤
          insRadius (recs (eA e)) + insRadius (recs (eB e)) + chDist e (ch e) := by
        intro e
        cases hc : ch e with
        | inl u =>
          have hnd : ¬ Disjoint ((recs (eA e)).2.labels (recs (eA e)).1) ((recs (eB e)).2.labels (recs (eB e)).1) := by
            by_contra hd; exact hzero e (by simp [chWt, hc, hd])
          rw [Finset.not_disjoint_iff] at hnd
          rcases hnd with ⟨z, hz1, hz2⟩
          have h1 : (l1Dist (recs (eA e)).1.1 (b2LabelSite z) : ℝ) ≤ insRadius (recs (eA e)) := hrad_label _ z hz1
          have h2 : (l1Dist (recs (eB e)).1.1 (b2LabelSite z) : ℝ) ≤ insRadius (recs (eB e)) := hrad_label _ z hz2
          have htri : (l1Dist (recs (eA e)).1.1 (recs (eB e)).1.1 : ℝ) ≤
              (l1Dist (recs (eA e)).1.1 (b2LabelSite z) : ℝ) + (l1Dist (recs (eB e)).1.1 (b2LabelSite z) : ℝ) := by
            rw [l1Dist_symm (recs (eB e)).1.1]; exact_mod_cast l1Dist_tri _ _ _
          simp only [chDist, add_zero]; linarith
        | inr j12 =>
          rcases j12 with ⟨j₁, j₂⟩
          have h1 := hrad_aux (recs (eA e)) j₁
          have h2 := hrad_aux (recs (eB e)) j₂
          have htri1 : (l1Dist (recs (eA e)).1.1 (recs (eB e)).1.1 : ℝ) ≤
              (l1Dist (recs (eA e)).1.1 ((recs (eA e)).2.2.2 j₁).1.1.1 : ℝ) +
              (l1Dist ((recs (eA e)).2.2.2 j₁).1.1.1 ((recs (eB e)).2.2.2 j₂).1.1.1 : ℝ) +
              (l1Dist (recs (eB e)).1.1 ((recs (eB e)).2.2.2 j₂).1.1.1 : ℝ) := by
            have t1 := l1Dist_tri (recs (eA e)).1.1 ((recs (eA e)).2.2.2 j₁).1.1.1 (recs (eB e)).1.1
            have t2 := l1Dist_tri ((recs (eA e)).2.2.2 j₁).1.1.1 ((recs (eB e)).2.2.2 j₂).1.1.1 (recs (eB e)).1.1
            rw [l1Dist_symm ((recs (eB e)).2.2.2 j₂).1.1.1] at t2
            exact_mod_cast le_trans t1 (by omega)
          simp only [chDist]; linarith
      -- Bound `b2Diam (recsLabelUnion recs)` by `∑ a, 2 * insRadius (recs a) + ∑ e, chDist e (ch e)`!
      have hdiam_le : (b2Diam (recsLabelUnion recs) : ℝ) ≤
          (∑ a : Fin m, 2 * insRadius (recs a)) + ∑ e : 𝒯.edgeFinset, chDist e (ch e) := by
        unfold b2Diam
        have hsup : ∀ z₁ ∈ recsLabelUnion recs, ∀ z₂ ∈ recsLabelUnion recs,
            (l1Dist (b2LabelSite z₁) (b2LabelSite z₂) : ℝ) ≤
              (∑ a : Fin m, 2 * insRadius (recs a)) + ∑ e : 𝒯.edgeFinset, chDist e (ch e) := by
          intro z₁ hz₁ z₂ hz₂
          rcases Finset.mem_biUnion.mp hz₁ with ⟨a₁, _, ha₁⟩
          rcases Finset.mem_biUnion.mp hz₂ with ⟨a₂, _, ha₂⟩
          obtain ⟨p, hp⟩ := (h𝒯.connected a₁ a₂).exists_isPath
          -- Bound `l1Dist x_{a₁} x_{a₂}` by summing over edges of the simple path `p`!
          have hwalk_dist : ∀ {u v : Fin m} (w : 𝒯.Walk u v), w.IsPath →
              (l1Dist (recs u).1.1 (recs v).1.1 : ℝ) + insRadius (recs u) + insRadius (recs v) ≤
                (∑ a ∈ w.support.toFinset, 2 * insRadius (recs a)) +
                ∑ e ∈ (w.edges.toFinset.attach.image fun x => (⟨x.1, SimpleGraph.mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp x.2))⟩ : 𝒯.edgeFinset)),
                  chDist e (ch e) := by
            intro u v w
            induction w with
            | nil =>
              intro _
              simp [l1Dist_self_eq_zero]; ring_nf; exact le_refl _
            | @cons x y z hxy w' ihw =>
              intro hpath
              have hw'_path : w'.IsPath := hpath.of_cons
              have hx_not : x ∉ w'.support := by
                have hnd := hpath.support_nodup; rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
              have he_not : s(x, y) ∉ w'.edges := by
                have hnd := hpath.edges_nodup; rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd; exact hnd.1
              let exy : 𝒯.edgeFinset := ⟨s(x, y), SimpleGraph.mem_edgeFinset.mpr hxy⟩
              have hd_xy : (l1Dist (recs x).1.1 (recs y).1.1 : ℝ) ≤
                  insRadius (recs x) + insRadius (recs y) + chDist exy (ch exy) := by
                have hpair := hedge_dist exy
                rcases Sym2.eq_iff.mp (he_eq exy) with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [h1, h2] at hpair; exact hpair
                · rw [h1, h2, l1Dist_symm] at hpair; linarith
              have htri : (l1Dist (recs x).1.1 (recs z).1.1 : ℝ) ≤
                  (l1Dist (recs x).1.1 (recs y).1.1 : ℝ) + (l1Dist (recs y).1.1 (recs z).1.1 : ℝ) := by
                exact_mod_cast l1Dist_tri _ _ _
              have hsupp_ins : (SimpleGraph.Walk.cons hxy w').support.toFinset = insert x w'.support.toFinset := by
                simp
              have hedge_ins :
                  ((SimpleGraph.Walk.cons hxy w').edges.toFinset.attach.image fun q =>
                    (⟨q.1, SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.Walk.cons hxy w').edges_subset_edgeSet (List.mem_toFinset.mp q.2))⟩ : 𝒯.edgeFinset)) =
                  insert exy (w'.edges.toFinset.attach.image fun q =>
                    (⟨q.1, SimpleGraph.mem_edgeFinset.mpr (w'.edges_subset_edgeSet (List.mem_toFinset.mp q.2))⟩ : 𝒯.edgeFinset)) := by
                ext e; simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_insert, Subtype.exists]
                constructor
                · rintro ⟨e', he', rfl⟩
                  rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons, Finset.mem_insert] at he'
                  rcases he' with rfl | he''
                  · exact Or.inl rfl
                  · exact Or.inr ⟨e', he'', rfl⟩
                · rintro (rfl | ⟨e', he', rfl⟩)
                  · exact ⟨s(x, y), by simp, rfl⟩
                  · exact ⟨e', by simp [he'], rfl⟩
              have hex_not : exy ∉ (w'.edges.toFinset.attach.image fun q =>
                  (⟨q.1, SimpleGraph.mem_edgeFinset.mpr (w'.edges_subset_edgeSet (List.mem_toFinset.mp q.2))⟩ : 𝒯.edgeFinset)) := by
                intro hmem; rcases Finset.mem_image.mp hmem with ⟨⟨e', he'⟩, _, heq⟩
                have : e' = s(x, y) := congrArg Subtype.val heq
                exact he_not (List.mem_toFinset.mp (this ▸ he'))
              rw [hsupp_ins, Finset.sum_insert (fun h => hx_not (List.mem_toFinset.mp h)),
                hedge_ins, Finset.sum_insert hex_not]
              linarith [ihw hw'_path]
          have h1 := hrad_label (recs a₁) z₁ ha₁
          have h2 := hrad_label (recs a₂) z₂ ha₂
          have htri : (l1Dist (b2LabelSite z₁) (b2LabelSite z₂) : ℝ) ≤
              (l1Dist (recs a₁).1.1 (b2LabelSite z₁) : ℝ) + (l1Dist (recs a₁).1.1 (recs a₂).1.1 : ℝ) +
              (l1Dist (recs a₂).1.1 (b2LabelSite z₂) : ℝ) := by
            have t1 := l1Dist_tri (b2LabelSite z₁) (recs a₁).1.1 (b2LabelSite z₂)
            have t2 := l1Dist_tri (recs a₁).1.1 (recs a₂).1.1 (b2LabelSite z₂)
            rw [l1Dist_symm (b2LabelSite z₁) (recs a₁).1.1] at t1
            exact_mod_cast le_trans t1 (by omega)
          have hsum_v : ∑ a ∈ p.support.toFinset, 2 * insRadius (recs a) ≤ ∑ a : Fin m, 2 * insRadius (recs a) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => by
              unfold insRadius; positivity
          have hsum_e :
              (∑ e ∈ (p.edges.toFinset.attach.image fun x => (⟨x.1, SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp x.2))⟩ : 𝒯.edgeFinset)),
                chDist e (ch e)) ≤ ∑ e : 𝒯.edgeFinset, chDist e (ch e) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => by
              cases ch e <;> simp [chDist]
          linarith [hwalk_dist p hp]
        -- Apply `Finset.sup_le` on `(S_sites ×ˢ S_sites)`!
        have hnonneg : (0 : ℝ) ≤ (∑ a : Fin m, 2 * insRadius (recs a)) + ∑ e : 𝒯.edgeFinset, chDist e (ch e) := by
          refine add_nonneg (Finset.sum_nonneg fun a _ => by unfold insRadius; positivity)
            (Finset.sum_nonneg fun e _ => by cases ch e <;> simp [chDist])
        unfold l1Diam
        let S_sites := (recsLabelUnion recs).image b2LabelSite
        change (((S_sites.sup fun x => S_sites.sup fun y => l1Dist x y) : ℕ) : ℝ) ≤ _
        by_cases hemp : S_sites.Nonempty
        · obtain ⟨x₁, hx₁, hmax1⟩ := Finset.exists_mem_eq_sup S_sites hemp (fun x => S_sites.sup fun y => l1Dist x y)
          obtain ⟨x₂, hx₂, hmax2⟩ := Finset.exists_mem_eq_sup S_sites hemp (fun y => l1Dist x₁ y)
          rw [hmax1, hmax2]
          rcases Finset.mem_image.mp hx₁ with ⟨z₁, hz₁, rfl⟩
          rcases Finset.mem_image.mp hx₂ with ⟨z₂, hz₂, rfl⟩
          exact hsup z₁ hz₁ z₂ hz₂
        · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero]
          exact hnonneg
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum]
      calc Real.exp (κ₂ * (b2Diam (recsLabelUnion recs) : ℝ)) * ∏ e : 𝒯.edgeFinset, chWt e (ch e)
          ≤ Real.exp (κ₂ * ((∑ a : Fin m, 2 * insRadius (recs a)) + ∑ e : 𝒯.edgeFinset, chDist e (ch e))) *
              ∏ e : 𝒯.edgeFinset, chWt e (ch e) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdiam_le hκ₂))
              (Finset.prod_nonneg fun e _ => by cases ch e <;> simp only [chWt]; split_ifs <;> positivity; exact norm_nonneg _)
        _ = Real.exp (∑ a : Fin m, 2 * κ₂ * insRadius (recs a)) *
              ((∏ e : 𝒯.edgeFinset, chWt e (ch e)) * Real.exp (∑ e : 𝒯.edgeFinset, κ₂ * chDist e (ch e))) := by
            rw [mul_add, Real.exp_add, Finset.mul_sum, Finset.mul_sum]
            have h1 : ∀ a : Fin m, κ₂ * (2 * insRadius (recs a)) = 2 * κ₂ * insRadius (recs a) := fun a => by ring
            simp_rw [h1]; ring
  -- Step 3: Lift `(τ, choice)` injectively into spanning trees `𝒯` on `Fin m` using canonical component trees `𝒯_c`!
  -- For each component `c : Fin q`, pick ONE spanning tree `compTree c` on `{a : Fin m // eComp (G.connectedComponentMk a) = c}`!
  have hcomp_tree : ∀ c : Fin q,
      ∃ T_c : SimpleGraph {a : Fin m // eComp (G.connectedComponentMk a) = c},
        (∀ x y, T_c.Adj x y → G.Adj x.1 y.1) ∧ T_c.IsTree := by
    intro c
    let Vc := {a : Fin m // eComp (G.connectedComponentMk a) = c}
    haveI : Nonempty Vc := by
      obtain ⟨a, ha⟩ := (eComp.symm c).exists_rep
      refine ⟨⟨a, ?_⟩⟩
      change eComp (Quot.mk G.Reachable a) = c
      rw [ha]; simp
    let Gc : SimpleGraph Vc := G.induce {a : Fin m | eComp (G.connectedComponentMk a) = c}
    have hGc_conn : Gc.Connected := by
      refine SimpleGraph.Connected.mk fun x y => ?_
      have hreach : G.Reachable x.1 y.1 :=
        SimpleGraph.ConnectedComponent.exact (eComp.injective (x.2.trans y.2.symm))
      obtain ⟨w⟩ := hreach
      have hall : ∀ v ∈ w.support, v ∈ {a : Fin m | eComp (G.connectedComponentMk a) = c} := fun v hv => by
        have hvx : G.Reachable x.1 v := ⟨w.takeUntil v hv⟩
        rw [Set.mem_setOf_eq, ← x.2]; exact congrArg eComp (SimpleGraph.ConnectedComponent.sound hvx.symm)
      exact ⟨w.induce {a : Fin m | eComp (G.connectedComponentMk a) = c} hall⟩
    obtain ⟨Tc, hTc_le, hTc_tree⟩ := exists_spanning_tree_of_connected Gc hGc_conn
    exact ⟨Tc, fun x y hxy => hTc_le hxy, hTc_tree⟩
  let compTree (c : Fin q) : SimpleGraph {a : Fin m // eComp (G.connectedComponentMk a) = c} :=
    Classical.choose (hcomp_tree c)
  have hcompTree_spec (c : Fin q) := Classical.choose_spec (hcomp_tree c)
  -- Now prove `∑ τ, ∏ e ∈ τ, (∑ a ∈ c₁, ∑ b ∈ c₂, insAuxWeight C a b) ≤ ∑ 𝒯 tree on Fin m, ∏ e ∈ 𝒯, insEdgeWeight C e`!
  have hlift_sum :
      (∑ τ ∈ (Finset.univ.filter fun H : SimpleGraph (Fin q) => H.IsTree),
        ∏ e ∈ τ.edgeFinset,
          Sym2.lift ⟨fun c₁ c₂ =>
            ∑ a ∈ Finset.univ.filter (fun a : Fin m => eComp (G.connectedComponentMk a) = c₁),
            ∑ b ∈ Finset.univ.filter (fun b : Fin m => eComp (G.connectedComponentMk b) = c₂),
              insAuxWeight C (recs a) (recs b), hinsComp_symm⟩ e) ≤
      ∑ 𝒯 ∈ (Finset.univ.filter fun H : SimpleGraph (Fin m) => H.IsTree),
        ∏ e ∈ 𝒯.edgeFinset, Sym2.lift ⟨fun a b => insEdgeWeight C (recs a) (recs b), hinsEdge_symm⟩ e := by
    -- Expand `∏ e ∈ τ.edgeFinset, ∑ a ∈ c₁, ∑ b ∈ c₂` as a sum over cross-edge lifts `f : τ.edgeFinset → Fin m × Fin m`,
    -- and map `(τ, f)` injectively to the union graph `𝒯(τ, f)` on `Fin m`!
    let Cross (τ : SimpleGraph (Fin q)) : Type :=
      (e : τ.edgeFinset) →
        {a : Fin m // eComp (G.connectedComponentMk a) = (Quot.out e.1).1} ×
        {b : Fin m // eComp (G.connectedComponentMk b) = (Quot.out e.1).2}
    let liftGraph (τ : SimpleGraph (Fin q)) (f : Cross τ) : SimpleGraph (Fin m) :=
      SimpleGraph.fromEdgeSet
        ((⋃ c : Fin q, (compTree c).edgeSet.image (Sym2.map Subtype.val)) ∪
         Set.range fun e : τ.edgeFinset => s((f e).1.1, (f e).2.1))
    -- Prove for each tree `τ` and each `f : Cross τ`:
    -- 1. `liftGraph τ f` is a tree on `Fin m` (connected, and has `m - 1` edges, hence acyclic!)
    -- 2. `(τ, f) ↦ liftGraph τ f` is injective on `Σ τ : {τ // τ.IsTree}, Cross τ`!
    -- 3. `∏ e, insAuxWeight (f e).1 (f e).2 ≤ ∏ e ∈ (liftGraph τ f).edgeFinset, insEdgeWeight e`!
    have hlift_tree : ∀ (τ : SimpleGraph (Fin q)), τ.IsTree → ∀ f : Cross τ, (liftGraph τ f).IsTree := by
      intro τ hτ f
      let 𝒯 := liftGraph τ f
      have hcomp_adj : ∀ (c : Fin q) (x y : {a : Fin m // eComp (G.connectedComponentMk a) = c}),
          (compTree c).Adj x y → 𝒯.Adj x.1 y.1 := fun c x y hxy => by
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨Or.inl (Set.mem_iUnion.mpr ⟨c, ⟨s(x, y), hxy, rfl⟩⟩), fun h => (compTree c).ne_of_adj hxy (Subtype.ext h)⟩
      have hcross_adj : ∀ (e : τ.edgeFinset), 𝒯.Adj (f e).1.1 (f e).2.1 := fun e => by
        have hne_c : (Quot.out e.1).1 ≠ (Quot.out e.1).2 := by
          have he' : τ.Adj (Quot.out e.1).1 (Quot.out e.1).2 := by
            have := SimpleGraph.mem_edgeFinset.mp e.2
            rwa [← Quot.out_eq e.1] at this
          exact τ.ne_of_adj he'
        have hne_v : (f e).1.1 ≠ (f e).2.1 := fun h => hne_c ((f e).1.2.symm.trans ((congrArg (fun a => eComp (G.connectedComponentMk a)) h).trans (f e).2.2))
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Or.inr ⟨e, rfl⟩, hne_v⟩
      have hconn_within : ∀ (a b : Fin m), eComp (G.connectedComponentMk a) = eComp (G.connectedComponentMk b) →
          𝒯.Reachable a b := by
        intro a b hab
        set c := eComp (G.connectedComponentMk a)
        obtain ⟨w⟩ := (hcompTree_spec c).2.connected ⟨a, rfl⟩ ⟨b, hab.symm⟩
        exact ⟨w.map ⟨Subtype.val, fun {x y} h => hcomp_adj c x y h⟩⟩
      have h𝒯_conn : 𝒯.Connected := by
        refine SimpleGraph.Connected.mk fun a b => ?_
        obtain ⟨w⟩ := hτ.connected (eComp (G.connectedComponentMk a)) (eComp (G.connectedComponentMk b))
        -- Lift `w` in `τ` step-by-step using `hconn_within` and `hcross_adj`!
        have hlift_w : ∀ {c₁ c₂ : Fin q} (w : τ.Walk c₁ c₂) (u v : Fin m),
            eComp (G.connectedComponentMk u) = c₁ → eComp (G.connectedComponentMk v) = c₂ → 𝒯.Reachable u v := by
          intro c₁ c₂ w
          induction w with
          | nil => intro u v hu hv; exact hconn_within u v (hu.trans hv.symm)
          | @cons c₁ c₂ c₃ hadj w' ihw =>
            intro u v hu hv
            let e : τ.edgeFinset := ⟨s(c₁, c₂), SimpleGraph.mem_edgeFinset.mpr hadj⟩
            rcases Sym2.eq_iff.mp (Quot.out_eq e.1) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have h1r : 𝒯.Reachable u (f e).1.1 := hconn_within u _ (hu.trans ((f e).1.2.trans h1).symm)
              have h2r : 𝒯.Reachable (f e).1.1 (f e).2.1 := (hcross_adj e).reachable
              have h3r : 𝒯.Reachable (f e).2.1 v := ihw _ v ((f e).2.2.trans h2) hv
              exact (h1r.trans h2r).trans h3r
            · have h1r : 𝒯.Reachable u (f e).2.1 := hconn_within u _ (hu.trans ((f e).2.2.trans h2).symm)
              have h2r : 𝒯.Reachable (f e).2.1 (f e).1.1 := (hcross_adj e).symm.reachable
              have h3r : 𝒯.Reachable (f e).1.1 v := ihw _ v ((f e).1.2.trans h1) hv
              exact (h1r.trans h2r).trans h3r
        exact hlift_w w a b rfl rfl
      -- Count `𝒯.edgeFinset.card ≤ m - 1`: a connected graph on `m` vertices with `≤ m - 1` edges is a tree!
      have hedge_le : 𝒯.edgeFinset.card ≤ m - 1 := by
        let E_in : Finset (Sym2 (Fin m)) := Finset.univ.biUnion fun c : Fin q => (compTree c).edgeFinset.image (Sym2.map Subtype.val)
        let E_cr : Finset (Sym2 (Fin m)) := Finset.univ.image fun e : τ.edgeFinset => s((f e).1.1, (f e).2.1)
        have hsub : 𝒯.edgeFinset ⊆ E_in ∪ E_cr := by
          intro x hx
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet] at hx
          rcases hx.1 with hx1 | hx2
          · rcases Set.mem_iUnion.mp hx1 with ⟨c, e', he', rfl⟩
            exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_image.mpr ⟨e', SimpleGraph.mem_edgeFinset.mpr he', rfl⟩⟩)
          · rcases hx2 with ⟨e, rfl⟩
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)
        have hEin_le : E_in.card ≤ ∑ c : Fin q, (compTree c).edgeFinset.card :=
          le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun c _ => Finset.card_image_le)
        have hEcr_le : E_cr.card ≤ τ.edgeFinset.card := le_trans Finset.card_image_le (by simp)
        have hτ_card : τ.edgeFinset.card + 1 = q := by
          have := hτ.card_edgeFinset; simpa [Fintype.card_fin] using this
        have hTc_card : ∀ c : Fin q, (compTree c).edgeFinset.card + 1 =
            Fintype.card {a : Fin m // eComp (G.connectedComponentMk a) = c} := fun c =>
          (hcompTree_spec c).2.card_edgeFinset
        have hsum_comp : ∑ c : Fin q, Fintype.card {a : Fin m // eComp (G.connectedComponentMk a) = c} = m := by
          rw [← Fintype.card_sigma]
          have h := Fintype.card_congr
            { toFun := fun (x : (c : Fin q) × {a : Fin m // eComp (G.connectedComponentMk a) = c}) => x.2.1
              invFun := fun a => ⟨eComp (G.connectedComponentMk a), ⟨a, rfl⟩⟩
              left_inv := fun ⟨c, ⟨a, ha⟩⟩ => by subst ha; rfl
              right_inv := fun _ => rfl }
          rwa [Fintype.card_fin] at h
        have hsum_Tc : (∑ c : Fin q, (compTree c).edgeFinset.card) + q = m := by
          calc (∑ c : Fin q, (compTree c).edgeFinset.card) + q
              = ∑ c : Fin q, ((compTree c).edgeFinset.card + 1) := by rw [Finset.sum_add_distrib]; simp
            _ = m := by simp_rw [hTc_card]; exact hsum_comp
        have h1 : 𝒯.edgeFinset.card ≤ E_in.card + E_cr.card := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        omega
      -- Use `SimpleGraph.isTree_iff_connected_and_card`!
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨h𝒯_conn, ?_⟩
      -- Any connected graph on `m` vertices has `edgeFinset.card + 1 ≥ m` (since it contains a spanning tree!)
      obtain ⟨T₀, hT₀_le, hT₀_tree⟩ := exists_spanning_tree_of_connected 𝒯 h𝒯_conn
      have hT₀_card : T₀.edgeFinset.card + 1 = m := by simpa [Fintype.card_fin] using hT₀_tree.card_edgeFinset
      have hle_T₀ : T₀.edgeFinset.card ≤ 𝒯.edgeFinset.card :=
        Finset.card_le_card fun x hx => SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hT₀_le (SimpleGraph.mem_edgeFinset.mp hx))
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, ← Set.toFinset_card]
      change 𝒯.edgeFinset.card + 1 = m; omega
    -- Check injectivity of `(τ, f) ↦ liftGraph τ f`!
    let Dom := Σ τ : {H : SimpleGraph (Fin q) // H.IsTree}, Cross τ.1
    let toTree : Dom → SimpleGraph (Fin m) := fun x => liftGraph x.1.1 x.2
    have htoTree_inj : Function.Injective toTree := by
      intro ⟨⟨τ₁, hτ₁⟩, f₁⟩ ⟨⟨τ₂, hτ₂⟩, f₂⟩ heq
      -- Cross-component edges of `liftGraph τ f` are EXACTLY `Set.range (fun e => s((f e).1.1, (f e).2.1))`!
      have hcross_char : ∀ (τ : SimpleGraph (Fin q)) (f : Cross τ) (a b : Fin m),
          (liftGraph τ f).Adj a b ∧ eComp (G.connectedComponentMk a) ≠ eComp (G.connectedComponentMk b) ↔
          ∃ e : τ.edgeFinset, s((f e).1.1, (f e).2.1) = s(a, b) := by
        intro τ f a b
        constructor
        · rintro ⟨hadj, hne⟩
          rw [SimpleGraph.fromEdgeSet_adj] at hadj
          rcases hadj.1 with h1 | ⟨e, he⟩
          · exfalso
            rcases Set.mem_iUnion.mp h1 with ⟨c, e', he', hmap⟩
            rcases e' with ⟨x, y⟩
            simp only [Sym2.map_mk] at hmap
            rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hne (x.2.trans y.2.symm)
            · exact hne (y.2.trans x.2.symm)
          · exact ⟨e, he⟩
        · rintro ⟨e, he⟩
          have hne_c : (Quot.out e.1).1 ≠ (Quot.out e.1).2 := by
            have := SimpleGraph.mem_edgeFinset.mp e.2
            rw [← Quot.out_eq e.1] at this; exact τ.ne_of_adj this
          have hne_ab : eComp (G.connectedComponentMk a) ≠ eComp (G.connectedComponentMk b) := by
            rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [← h1, ← h2, (f e).1.2, (f e).2.2]; exact hne_c
            · rw [← h1, ← h2, (f e).1.2, (f e).2.2]; exact hne_c.symm
          have hne_v : a ≠ b := fun h => hne_ab (congrArg (fun x => eComp (G.connectedComponentMk x)) h)
          exact ⟨by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Or.inr ⟨e, he⟩, hne_v⟩, hne_ab⟩
      have hτ_eq : τ₁ = τ₂ := by
        ext c₁ c₂
        have hiff : ∀ (τ : SimpleGraph (Fin q)) (f : Cross τ),
            τ.Adj c₁ c₂ ↔ ∃ a b : Fin m, (liftGraph τ f).Adj a b ∧
              eComp (G.connectedComponentMk a) = c₁ ∧ eComp (G.connectedComponentMk b) = c₂ ∧ c₁ ≠ c₂ := by
          intro τ f; constructor
          · intro hadj
            let e : τ.edgeFinset := ⟨s(c₁, c₂), SimpleGraph.mem_edgeFinset.mpr hadj⟩
            have hne := τ.ne_of_adj hadj
            have hcr := (hcross_char τ f (f e).1.1 (f e).2.1).mpr ⟨e, rfl⟩
            rcases Sym2.eq_iff.mp (Quot.out_eq e.1) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨(f e).1.1, (f e).2.1, hcr.1, (f e).1.2.trans h1, (f e).2.2.trans h2, hne⟩
            · exact ⟨(f e).2.1, (f e).1.1, hcr.1.symm, (f e).2.2.trans h2, (f e).1.2.trans h1, hne⟩
          · rintro ⟨a, b, hadj, ha, hb, hne⟩
            obtain ⟨e, he⟩ := (hcross_char τ f a b).mp ⟨hadj, by rw [ha, hb]; exact hne⟩
            have hproj : Sym2.map (fun x => eComp (G.connectedComponentMk x)) s((f e).1.1, (f e).2.1) = e.1 := by
              simp only [Sym2.map_mk, (f e).1.2, (f e).2.2]; exact Quot.out_eq e.1
            have hproj' : s(c₁, c₂) = e.1 := by
              rw [← hproj, he]; simp [ha, hb]
            exact SimpleGraph.mem_edgeFinset.mp (hproj'.symm ▸ e.2)
        rw [hiff τ₁ f₁, hiff τ₂ f₂, show liftGraph τ₁ f₁ = liftGraph τ₂ f₂ from heq]
      subst hτ_eq
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext e
      have hcr1 := (hcross_char τ₁ f₁ (f₁ e).1.1 (f₁ e).2.1).mpr ⟨e, rfl⟩
      rw [show liftGraph τ₁ f₁ = liftGraph τ₁ f₂ from heq] at hcr1
      obtain ⟨e', he'⟩ := (hcross_char τ₁ f₂ (f₁ e).1.1 (f₁ e).2.1).mp hcr1
      have he_eq : e = e' := by
        apply Subtype.ext
        have h1 : Sym2.map (fun x => eComp (G.connectedComponentMk x)) s((f₂ e').1.1, (f₂ e').2.1) = e'.1 := by
          simp only [Sym2.map_mk, (f₂ e').1.2, (f₂ e').2.2]; exact Quot.out_eq e'.1
        have h2 : Sym2.map (fun x => eComp (G.connectedComponentMk x)) s((f₁ e).1.1, (f₁ e).2.1) = e.1 := by
          simp only [Sym2.map_mk, (f₁ e).1.2, (f₁ e).2.2]; exact Quot.out_eq e.1
        rw [← h2, ← he', h1]
      subst he_eq
      have hne_c : (Quot.out e.1).1 ≠ (Quot.out e.1).2 := by
        have := SimpleGraph.mem_edgeFinset.mp e.2
        rw [← Quot.out_eq e.1] at this; exact τ₁.ne_of_adj this
      rcases Sym2.eq_iff.mp he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2.symm)
      · exfalso; exact hne_c ((f₂ e).1.2.symm.trans ((congrArg (fun a => eComp (G.connectedComponentMk a)) h1).trans (f₁ e).2.2))
    -- Compare each summand on `Dom` with its image in `Finset.univ.filter IsTree`!
    have hDom_lhs :
        (∑ τ ∈ (Finset.univ.filter fun H : SimpleGraph (Fin q) => H.IsTree),
          ∏ e ∈ τ.edgeFinset,
            Sym2.lift ⟨fun c₁ c₂ =>
              ∑ a ∈ Finset.univ.filter (fun a : Fin m => eComp (G.connectedComponentMk a) = c₁),
              ∑ b ∈ Finset.univ.filter (fun b : Fin m => eComp (G.connectedComponentMk b) = c₂),
                insAuxWeight C (recs a) (recs b), hinsComp_symm⟩ e) =
        ∑ x : Dom, ∏ e : x.1.1.edgeFinset, insAuxWeight C (recs (x.2 e).1.1) (recs (x.2 e).2.1) := by
      rw [Fintype.sum_sigma]
      symm
      refine Finset.sum_bij (fun τ _ => τ.1) (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun τ hτ => ⟨⟨τ, (Finset.mem_filter.mp hτ).2⟩, Finset.mem_univ _, rfl⟩)
        fun τ _ => ?_
      rw [← Fintype.prod_sum (fun (e : τ.1.edgeFinset)
            (p : {a : Fin m // eComp (G.connectedComponentMk a) = (Quot.out e.1).1} ×
                 {b : Fin m // eComp (G.connectedComponentMk b) = (Quot.out e.1).2}) =>
            insAuxWeight C (recs p.1.1) (recs p.2.1)),
        ← Finset.prod_coe_sort τ.1.edgeFinset]
      apply Finset.prod_congr rfl; intro e _
      conv_rhs => rw [← Quot.out_eq e.1]
      simp only [Sym2.lift_mk, Fintype.sum_prod_type]
      refine Finset.sum_bij (fun a _ => a.1) (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
        fun a _ => Finset.sum_bij (fun b _ => b.1) (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
          fun _ _ => rfl
    rw [hDom_lhs]
    have hterm_le : ∀ x : Dom,
        (∏ e : x.1.1.edgeFinset, insAuxWeight C (recs (x.2 e).1.1) (recs (x.2 e).2.1)) ≤
        ∏ e ∈ (toTree x).edgeFinset, Sym2.lift ⟨fun a b => insEdgeWeight C (recs a) (recs b), hinsEdge_symm⟩ e := by
      intro ⟨⟨τ, hτ⟩, f⟩
      let 𝒯 := liftGraph τ f
      let embE : τ.edgeFinset → Sym2 (Fin m) := fun e => s((f e).1.1, (f e).2.1)
      have hembE_sub : Finset.univ.image embE ⊆ 𝒯.edgeFinset := by
        intro s hs; rcases Finset.mem_image.mp hs with ⟨e, _, rfl⟩
        have hne_c : (Quot.out e.1).1 ≠ (Quot.out e.1).2 := by
          have := SimpleGraph.mem_edgeFinset.mp e.2; rw [← Quot.out_eq e.1] at this; exact τ.ne_of_adj this
        have hne_v : (f e).1.1 ≠ (f e).2.1 := fun h => hne_c ((f e).1.2.symm.trans ((congrArg (fun a => eComp (G.connectedComponentMk a)) h).trans (f e).2.2))
        rw [SimpleGraph.mem_edgeFinset]; change 𝒯.Adj (f e).1.1 (f e).2.1
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Or.inr ⟨e, rfl⟩, hne_v⟩
      have hembE_inj : Function.Injective embE := fun e₁ e₂ heq => by
        apply Subtype.ext
        have h1 : Sym2.map (fun a => eComp (G.connectedComponentMk a)) (embE e₁) = e₁.1 := by
          simp only [embE, Sym2.map_mk, (f e₁).1.2, (f e₁).2.2]; exact Quot.out_eq e₁.1
        have h2 : Sym2.map (fun a => eComp (G.connectedComponentMk a)) (embE e₂) = e₂.1 := by
          simp only [embE, Sym2.map_mk, (f e₂).1.2, (f e₂).2.2]; exact Quot.out_eq e₂.1
        rw [← h1, heq, h2]
      have hge1_other : ∀ e ∈ 𝒯.edgeFinset, e ∉ Finset.univ.image embE →
          1 ≤ Sym2.lift ⟨fun a b => insEdgeWeight C (recs a) (recs b), hinsEdge_symm⟩ e := by
        intro e he hnot
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet] at he
        rcases he.1 with h1 | ⟨e', rfl⟩
        · rcases Set.mem_iUnion.mp h1 with ⟨c, e', he', rfl⟩
          rcases e' with ⟨a, b⟩
          simp only [Sym2.map_mk, Sym2.lift_mk, insEdgeWeight]
          have hadjG : G.Adj a.1 b.1 := (hcompTree_spec c).1 a b he'
          rw [if_pos hadjG.2]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        · exact absurd (Finset.mem_image.mpr ⟨e', Finset.mem_univ _, rfl⟩) hnot
      calc (∏ e : τ.edgeFinset, insAuxWeight C (recs (f e).1.1) (recs (f e).2.1))
          ≤ ∏ e : τ.edgeFinset, Sym2.lift ⟨fun a b => insEdgeWeight C (recs a) (recs b), hinsEdge_symm⟩ (embE e) := by
            apply finset_prod_le_prod_real
            · intro _ _; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
            · intro e _
              simp only [embE, Sym2.lift_mk, insEdgeWeight]
              exact le_add_of_nonneg_left (by split_ifs <;> norm_num)
        _ = ∏ e ∈ Finset.univ.image embE, Sym2.lift ⟨fun a b => insEdgeWeight C (recs a) (recs b), hinsEdge_symm⟩ e :=
            (Finset.prod_image (fun _ _ _ _ h => hembE_inj h)).symm
        _ ≤ ∏ e ∈ 𝒯.edgeFinset, Sym2.lift ⟨fun a b => insEdgeWeight C (recs a) (recs b), hinsEdge_symm⟩ e := by
            rw [← Finset.prod_sdiff hembE_sub]
            have h1_le : 1 ≤ ∏ e ∈ 𝒯.edgeFinset \ Finset.univ.image embE,
                Sym2.lift ⟨fun a b => insEdgeWeight C (recs a) (recs b), hinsEdge_symm⟩ e := by
              rw [← Finset.prod_const_one (s := 𝒯.edgeFinset \ Finset.univ.image embE)]
              exact finset_prod_le_prod_real _ _ _ (fun _ _ => zero_le_one)
                fun e he => hge1_other e (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp he).2
            exact le_mul_of_one_le_left
              (Finset.prod_nonneg fun e _ => by rcases e with ⟨a, b⟩; simp only [Sym2.lift_mk, insEdgeWeight]; exact add_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _))
              h1_le
    have hsum_inj : ∀ {α β : Type} [Fintype α] [DecidableEq β]
        (s : Finset β) (f : α → β) (g : β → ℝ),
        (∀ a, f a ∈ s) → Function.Injective f → (∀ b ∈ s, 0 ≤ g b) →
        ∑ a : α, g (f a) ≤ ∑ b ∈ s, g b := fun s f g hmem hinj hg0 => by
      rw [← Finset.sum_image (f := g) (fun _ _ _ _ h => hinj h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun a _ => hmem a) fun b hb _ => hg0 b hb
    let TreesM : Finset (SimpleGraph (Fin m)) := Finset.univ.filter fun H : SimpleGraph (Fin m) => H.IsTree
    let gW : SimpleGraph (Fin m) → ℝ := fun 𝒯 =>
      ∏ e ∈ 𝒯.edgeFinset, Sym2.lift ⟨fun a b => insEdgeWeight C (recs a) (recs b), hinsEdge_symm⟩ e
    calc ∑ x : Dom, ∏ e : x.1.1.edgeFinset, insAuxWeight C (recs (x.2 e).1.1) (recs (x.2 e).2.1)
        ≤ ∑ x : Dom, gW (toTree x) := Finset.sum_le_sum fun x _ => by convert hterm_le x
      _ ≤ ∑ 𝒯 ∈ TreesM, gW 𝒯 :=
          hsum_inj TreesM toTree gW
            (fun x => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlift_tree x.1.1 x.1.2 x.2⟩)
            htoTree_inj
            (fun 𝒯 _ => Finset.prod_nonneg fun e _ => by
              rcases e with ⟨a, b⟩; simp only [Sym2.lift_mk, insEdgeWeight]
              exact add_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _))
  -- Combine Steps 1, 2, 3!
  calc ‖treePfaff‖ * Real.exp (κ₂ * (b2Diam (recsLabelUnion recs) : ℝ))
      ≤ (∑ 𝒯 ∈ (Finset.univ.filter fun H : SimpleGraph (Fin m) => H.IsTree),
          ∏ e ∈ 𝒯.edgeFinset, Sym2.lift ⟨fun a b => insEdgeWeight C (recs a) (recs b), hinsEdge_symm⟩ e) *
        Real.exp (κ₂ * (b2Diam (recsLabelUnion recs) : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_trans htreePf_bd hlift_sum) (le_of_lt (Real.exp_pos _))
    _ = ∑ 𝒯 ∈ (Finset.univ.filter fun H : SimpleGraph (Fin m) => H.IsTree),
          Real.exp (κ₂ * (b2Diam (recsLabelUnion recs) : ℝ)) *
            ∏ e ∈ 𝒯.edgeFinset, Sym2.lift ⟨fun a b => insEdgeWeight C (recs a) (recs b), hinsEdge_symm⟩ e := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro _ _; ring
    _ ≤ ∑ 𝒯 ∈ (Finset.univ.filter fun H : SimpleGraph (Fin m) => H.IsTree),
          (∏ a : Fin m, Real.exp (2 * κ₂ * insRadius (recs a))) *
            ∏ e ∈ 𝒯.edgeFinset, Sym2.lift ⟨fun a b => insEdgeWeightTilted C κ₂ (recs a) (recs b), fun a b => insEdgeWeightTilted_symm hCh κ₂ (recs a) (recs b)⟩ e :=
        Finset.sum_le_sum fun 𝒯 h𝒯 => htree_tilt 𝒯 (Finset.mem_filter.mp h𝒯).2
    _ = _ := by rw [← Finset.mul_sum]

/-- Abstract leaf-to-root tree summation bound: for ANY finite type `V` with `|V| = n ≥ 1`,
any tree `𝒯` on `V`, any root `r₀ : V`, any vertex weights `φ : V → α → ℝ` (`≥ 0`), and any
symmetric edge kernel `W : α → α → ℝ` (`≥ 0`) satisfying `∀ v ≠ r₀, ∀ x, ∑ y, φ v y * W x y ≤ M_step`
and `∑ x, φ r₀ x ≤ M_root`, we have `∑ f : V → α, (∏ v, φ v (f v)) * (∏ e ∈ 𝒯.edgeFinset, W e) ≤ M_root * M_step ^ (n - 1)`! -/
lemma leaf_to_root_tree_sum {α : Type*} [Fintype α]
    (W : α → α → ℝ) (hW_symm : ∀ x y, W x y = W y x) (hW0 : ∀ x y, 0 ≤ W x y)
    {M_root M_step : ℝ} (hMr : 0 ≤ M_root) (hMs : 0 ≤ M_step) :
    ∀ (n : ℕ) (hn : 1 ≤ n) (V : Type) [Fintype V] [DecidableEq V] (_hcard : Fintype.card V = n)
      (𝒯 : SimpleGraph V) (_h𝒯 : 𝒯.IsTree) (r₀ : V)
      (φ : V → α → ℝ) (_hφ0 : ∀ v x, 0 ≤ φ v x)
      (_hroot : ∑ x : α, φ r₀ x ≤ M_root)
      (_hchild : ∀ v : V, v ≠ r₀ → ∀ x : α, ∑ y : α, φ v y * W x y ≤ M_step),
      ∑ f : V → α, (∏ v : V, φ v (f v)) *
        (∏ e ∈ 𝒯.edgeFinset, Sym2.lift ⟨fun u v => W (f u) (f v), fun u v => hW_symm (f u) (f v)⟩ e) ≤
        M_root * M_step ^ (n - 1) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ k ih =>
    intro _ V _ _ hcard 𝒯 h𝒯 r₀ φ hφ0 hroot hchild
    cases k with
    | zero =>
      -- Single vertex `V = {r₀}`, no edges!
      haveI : Unique V := (Fintype.card_eq_one_iff_nonempty_unique.mp hcard).some
      have hedge0 : 𝒯.edgeFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro e he
        rcases e with ⟨u, v⟩
        have := 𝒯.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
        exact this (Subsingleton.elim u v)
      simp only [hedge0, Finset.prod_empty, mul_one, Nat.add_sub_cancel, pow_zero, mul_one]
      have huniq : ∀ v : V, v = r₀ := fun v => Subsingleton.elim v r₀
      have hsum : (∑ f : V → α, ∏ v : V, φ v (f v)) = ∑ x : α, φ r₀ x := by
        refine Finset.sum_bij (fun f _ => f r₀) (fun _ _ => Finset.mem_univ _)
          (fun f₁ _ f₂ _ h => by funext v; rw [huniq v, h])
          (fun x _ => ⟨fun _ => x, Finset.mem_univ _, rfl⟩)
          fun f _ => by
            have hu : (Finset.univ : Finset V) = {r₀} := by
              ext v; exact iff_of_true (Finset.mem_univ v) (Finset.mem_singleton.mpr (huniq v))
            rw [hu, Finset.prod_singleton]
      rw [hsum]; exact hroot
    | succ k' =>
      -- `Fintype.card V = k' + 2 ≥ 2`: `𝒯` has at least two leaves, so there exists a leaf `ℓ ≠ r₀`!
      have h2le : 2 ≤ Fintype.card V := by omega
      -- Find a leaf `ℓ ≠ r₀` (vertex at maximum distance from `r₀`, or via `SimpleGraph.IsTree.exists_vert_degree_one`)!
      have hex_leaf : ∃ ℓ : V, ℓ ≠ r₀ ∧ 𝒯.degree ℓ = 1 := by
        -- Pick `ℓ` maximizing `𝒯.dist r₀ ℓ`! Since `card V ≥ 2`, `max dist ≥ 1`, so `ℓ ≠ r₀` and `ℓ` has degree 1!
        haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨ℓ, _, hℓmax⟩ := Finset.exists_max_image Finset.univ (fun v : V => 𝒯.dist r₀ v) Finset.univ_nonempty
        have hℓ_ne : ℓ ≠ r₀ := by
          intro heq
          have hex_other : ∃ v : V, v ≠ r₀ := by
            by_contra hall; push Not at hall
            have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
            omega
          rcases hex_other with ⟨v, hv⟩
          have hpos : 0 < 𝒯.dist r₀ v := SimpleGraph.Reachable.pos_dist_of_ne (h𝒯.connected r₀ v) hv.symm
          have hle := hℓmax v (Finset.mem_univ v)
          rw [heq, SimpleGraph.dist_self] at hle; omega
        refine ⟨ℓ, hℓ_ne, ?_⟩
        -- Show `𝒯.neighborFinset ℓ` has cardinality 1: take the unique path `p` from `r₀` to `ℓ`;
        -- any neighbor `u` of `ℓ` other than its predecessor `p_prev` on `p` would extend `p` to a simple path of length `dist + 1`!
        obtain ⟨p, hp_len⟩ := (h𝒯.connected r₀ ℓ).exists_walk_length_eq_dist
        have hp_path : p.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist p hp_len
        cases hprev : p.reverse with
        | nil =>
          have hlen0 : p.length = 0 := by have := congrArg SimpleGraph.Walk.length hprev; simpa using this
          exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero hlen0) hℓ_ne.symm
        | @cons _ p_prev _ hℓp q =>
          have hsub_deg : 𝒯.neighborFinset ℓ = {p_prev} := by
            ext u; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · intro hℓu
              by_contra hne
              -- Consider the walk `p.append (Walk.cons hℓu Walk.nil)` from `r₀` to `u`!
              -- Since `𝒯` is a tree, `p` is the UNIQUE path from `r₀` to `ℓ`; if `u ∈ p.support`, then `ℓ - u` creates a cycle in `𝒯`!
              by_cases hu_in : u ∈ p.support
              · -- `u` lies on `p`: then `(p.dropUntil u hu_in)` has length ≥ 2 (since `u ≠ ℓ` and `u ≠ p_prev`)!
                let d := p.dropUntil u hu_in
                have hd_path : d.IsPath := hp_path.dropUntil hu_in
                have hne_uℓ : u ≠ ℓ := (𝒯.ne_of_adj hℓu).symm
                -- If `d.length = 1`, `d` is a single edge `u - ℓ`, so `u` is the predecessor of `ℓ` on `p`, i.e., `u = p_prev`!
                have hnot_len1 : d.length ≠ 1 := by
                  intro hl1
                  -- Then `p.reverse = (p.takeUntil u hu_in ++ d).reverse = d.reverse ++ (p.takeUntil u hu_in).reverse`
                  have hrev_d : d.reverse.length = 1 := by simp [hl1]
                  cases hd_eq : d.reverse with
                  | nil => rw [hd_eq] at hrev_d; simp at hrev_d
                  | @cons _ w _ hℓw d' =>
                    cases d' with
                    | nil =>
                      have hspec := p.take_spec hu_in
                      have hrev_p : p.reverse = SimpleGraph.Walk.cons hℓw (p.takeUntil u hu_in).reverse := by
                        conv_lhs => rw [← hspec]
                        rw [SimpleGraph.Walk.reverse_append, hd_eq]; rfl
                      have hhead : ∀ {a b : V} (w : 𝒯.Walk a b), w.support.head? = some a := fun w => by cases w <;> rfl
                      have hsupp := congrArg (fun x => x.support.tail.head?) hrev_p
                      rw [hprev] at hsupp
                      simp only [SimpleGraph.Walk.support_cons, List.tail_cons, hhead, Option.some.injEq] at hsupp
                      exact hne hsupp.symm
                    | cons _ _ => rw [hd_eq] at hrev_d; simp at hrev_d
                have hnot_len0 : d.length ≠ 0 := fun h0 => hne_uℓ (SimpleGraph.Walk.eq_of_length_eq_zero h0)
                have hge2 : 2 ≤ d.length := by omega
                have he_not_in : s(ℓ, u) ∉ d.edges := by
                  have hlast : ∀ {x y : V} (w : 𝒯.Walk x y), w.IsPath → 2 ≤ w.length → s(y, x) ∉ w.edges := by
                    intro x y w
                    cases w with
                    | nil => intro _ h2; simp at h2
                    | @cons _ z _ hxz w' =>
                      intro hpw h2 hmem
                      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
                      rcases hmem with heq | hin
                      · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                        · subst h2; exact 𝒯.loopless.irrefl _ hxz
                        · cases w' with
                          | nil => simp at h2
                          | @cons _ u' _ _ w'' =>
                            have hnd := hpw.support_nodup
                            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                            exact hnd.2.1 (h1 ▸ w''.end_mem_support)
                      · have hx_in : x ∈ w'.support := by
                          exact SimpleGraph.Walk.fst_mem_support_of_mem_edges _ (by rwa [Sym2.eq_swap])
                        have hnd := hpw.support_nodup
                        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                        exact hnd.1 hx_in
                  exact hlast d hd_path hge2
                have hcyc : (SimpleGraph.Walk.cons hℓu d).IsCycle :=
                  ⟨⟨⟨by rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]; exact ⟨he_not_in, hd_path.edges_nodup⟩⟩,
                    by simp⟩,
                   by rw [SimpleGraph.Walk.support_cons, List.tail_cons]; exact hd_path.support_nodup⟩
                exact h𝒯.isAcyclic _ hcyc
              · -- `u ∉ p.support`: then `p' := p.append (Walk.cons hℓu Walk.nil)` is a path of length `dist r₀ ℓ + 1`!
                -- Since `𝒯` is a tree, the unique path from `r₀` to `u` IS `p'`, so `𝒯.dist r₀ u = p'.length = 𝒯.dist r₀ ℓ + 1`, contradicting maximality of `ℓ`!
                let p' : 𝒯.Walk r₀ u := p.append (SimpleGraph.Walk.cons hℓu SimpleGraph.Walk.nil)
                have hp'_path : p'.IsPath := by
                  rw [SimpleGraph.Walk.isPath_def]
                  have hsupp : p'.support = p.support ++ [u] := by
                    simp [p', SimpleGraph.Walk.support_append]
                  rw [hsupp, List.nodup_append]
                  exact ⟨hp_path.support_nodup, List.nodup_singleton u, fun a ha b hb => by
                    rw [List.mem_singleton.mp hb]; exact fun h => hu_in (h ▸ ha)⟩
                obtain ⟨q_min, hq_len⟩ := (h𝒯.connected r₀ u).exists_walk_length_eq_dist
                have hq_path : q_min.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist q_min hq_len
                have hp'_eq : p' = q_min := h𝒯.existsUnique_path r₀ u |>.unique hp'_path hq_path
                have hdist_u : 𝒯.dist r₀ u = 𝒯.dist r₀ ℓ + 1 := by
                  rw [← hq_len, ← hp'_eq]; simp [p', hp_len]
                have hle := hℓmax u (Finset.mem_univ u)
                omega
            · rintro rfl; exact hℓp
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub_deg, Finset.card_singleton]
      rcases hex_leaf with ⟨ℓ, hℓ_ne, hℓ_deg⟩
      -- Let `p_ℓ` be the unique neighbor of `ℓ` in `𝒯`, and let `V' := {v : V // v ≠ ℓ}` and `𝒯' := 𝒯.induce {v | v ≠ ℓ}`!
      have hcard_nf : (𝒯.neighborFinset ℓ).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hℓ_deg
      obtain ⟨p_ℓ, hp_uniq⟩ := Finset.card_eq_one.mp hcard_nf
      have hℓp : 𝒯.Adj ℓ p_ℓ := by
        rw [← SimpleGraph.mem_neighborFinset, hp_uniq]; exact Finset.mem_singleton_self _
      have hp_ne : p_ℓ ≠ ℓ := (𝒯.ne_of_adj hℓp).symm
      let V' := {v : V // v ≠ ℓ}
      haveI : Nonempty V' := ⟨⟨r₀, hℓ_ne.symm⟩⟩
      let 𝒯' : SimpleGraph V' := 𝒯.induce {v : V | v ≠ ℓ}
      have hcardV' : Fintype.card V' = k' + 1 := by
        have h1 := Fintype.card_subtype_compl (fun v : V => v = ℓ)
        have hcard1 : Fintype.card {x : V // x = ℓ} = 1 := Fintype.card_unique
        rw [hcard1] at h1
        change Fintype.card V' = Fintype.card V - 1 at h1
        omega
      have h𝒯'_tree : 𝒯'.IsTree := by
        refine ⟨SimpleGraph.Connected.mk fun x y => ?_, h𝒯.isAcyclic.induce {v : V | v ≠ ℓ}⟩
        obtain ⟨w, hw⟩ := (h𝒯.connected x.1 y.1).exists_isPath
        have hpred : ∀ {a b : V} (p : 𝒯.Walk a b), a ≠ b → ∃ u, 𝒯.Adj b u ∧ u ∈ p.support.dropLast := by
          intro a b p hab
          cases hrev : p.reverse with
          | nil =>
            have hlen0 : p.length = 0 := by have := congrArg SimpleGraph.Walk.length hrev; simpa using this
            exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero hlen0) hab
          | @cons _ u _ hbu p_tail =>
            refine ⟨u, hbu, ?_⟩
            have hmem_rev : u ∈ p.reverse.support.tail := by
              rw [hrev, SimpleGraph.Walk.support_cons, List.tail_cons]
              exact p_tail.start_mem_support
            rwa [SimpleGraph.Walk.support_reverse, List.tail_reverse, List.mem_reverse] at hmem_rev
        have hsucc : ∀ {a b : V} (p : 𝒯.Walk a b), a ≠ b → ∃ u, 𝒯.Adj a u ∧ u ∈ p.support.tail := by
          intro a b p hab
          cases p with
          | nil => exact absurd rfl hab
          | @cons _ u _ hau p' =>
            exact ⟨u, hau, by rw [SimpleGraph.Walk.support_cons, List.tail_cons]; exact p'.start_mem_support⟩
        have hno_ℓ : ∀ z ∈ w.support, z ∈ {v : V | v ≠ ℓ} := by
          intro z hz hzℓ; subst hzℓ
          let h1 := w.takeUntil z hz
          let h2 := w.dropUntil z hz
          have hnd := hw.support_nodup
          have hspec := w.take_spec hz
          obtain ⟨u₁, hℓu₁, hu1_in⟩ := hpred h1 x.2
          obtain ⟨u₂, hℓu₂, hu2_in⟩ := hsucc h2 y.2.symm
          have hu1 : u₁ = p_ℓ := Finset.mem_singleton.mp (hp_uniq ▸ (SimpleGraph.mem_neighborFinset 𝒯 z u₁).mpr hℓu₁)
          have hu2 : u₂ = p_ℓ := Finset.mem_singleton.mp (hp_uniq ▸ (SimpleGraph.mem_neighborFinset 𝒯 z u₂).mpr hℓu₂)
          have hsupp : w.support = h1.support ++ h2.support.tail := by
            conv_lhs => rw [← hspec]
            exact SimpleGraph.Walk.support_append h1 h2
          rw [hsupp, List.nodup_append] at hnd
          exact hnd.2.2 p_ℓ (hu1 ▸ List.mem_of_mem_dropLast hu1_in) p_ℓ (hu2 ▸ hu2_in) rfl
        exact ⟨w.induce {v : V | v ≠ ℓ} hno_ℓ⟩
      -- Split `f : V → α` into `(f' : V' → α, y : α)` (`y = f ℓ`) and sum over `y` FIRST using `hchild ℓ hℓ_ne`!
      let splitF : (V → α) ≃ (V' → α) × α :=
        { toFun := fun f => (fun v => f v.1, f ℓ)
          invFun := fun p v => if h : v = ℓ then p.2 else p.1 ⟨v, h⟩
          left_inv := fun f => by funext v; dsimp only; split_ifs with h; exact h ▸ rfl; rfl
          right_inv := fun ⟨f', y⟩ => Prod.ext (by funext v; simp [v.2]) (by simp) }
      rw [← Equiv.sum_comp splitF.symm, Fintype.sum_prod_type]
      -- Edge set of `𝒯` is `insert s(p_ℓ, ℓ) (𝒯'.edgeFinset.image (Sym2.map Subtype.val))`!
      have hedge_split : 𝒯.edgeFinset = insert s(p_ℓ, ℓ) (𝒯'.edgeFinset.image (Sym2.map Subtype.val)) := by
        ext e; simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_image]
        rcases e with ⟨u, v⟩
        constructor
        · intro huv
          by_cases hu : u = ℓ
          · subst hu
            have hv : v = p_ℓ := Finset.mem_singleton.mp (hp_uniq ▸ (SimpleGraph.mem_neighborFinset 𝒯 u v).mpr huv)
            subst hv; exact Or.inl (Sym2.eq_swap)
          · by_cases hv : v = ℓ
            · subst hv
              have hu' : u = p_ℓ := Finset.mem_singleton.mp (hp_uniq ▸ (SimpleGraph.mem_neighborFinset 𝒯 v u).mpr huv.symm)
              subst hu'; exact Or.inl rfl
            · exact Or.inr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv, rfl⟩
        · rintro (heq | ⟨e', he', heq⟩)
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hℓp.symm
            · exact hℓp
          · rcases e' with ⟨a, b⟩
            simp only [Sym2.map_mk] at heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he'
            · exact he'.symm
      have hnot_in : s(p_ℓ, ℓ) ∉ 𝒯'.edgeFinset.image (Sym2.map Subtype.val) := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨e', _, heq⟩
        rcases e' with ⟨a, b⟩; simp only [Sym2.map_mk] at heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact b.2 h
        · exact a.2 h
      have hstep_f' : ∀ f' : V' → α,
          (∑ y : α, (∏ v : V, φ v (splitF.symm (f', y) v)) *
            (∏ e ∈ 𝒯.edgeFinset, Sym2.lift ⟨fun u v => W (splitF.symm (f', y) u) (splitF.symm (f', y) v),
              fun u v => hW_symm _ _⟩ e)) ≤
          M_step * ((∏ v : V', φ v.1 (f' v)) *
            (∏ e ∈ 𝒯'.edgeFinset, Sym2.lift ⟨fun u v => W (f' u) (f' v), fun u v => hW_symm _ _⟩ e)) := by
        intro f'
        have hfactor : ∀ y : α,
            (∏ v : V, φ v (splitF.symm (f', y) v)) *
            (∏ e ∈ 𝒯.edgeFinset, Sym2.lift ⟨fun u v => W (splitF.symm (f', y) u) (splitF.symm (f', y) v),
              fun u v => hW_symm _ _⟩ e) =
            (φ ℓ y * W (f' ⟨p_ℓ, hp_ne⟩) y) *
            ((∏ v : V', φ v.1 (f' v)) *
             (∏ e ∈ 𝒯'.edgeFinset, Sym2.lift ⟨fun u v => W (f' u) (f' v), fun u v => hW_symm _ _⟩ e)) := by
          intro y
          have hprodV : (∏ v : V, φ v (splitF.symm (f', y) v)) = φ ℓ y * ∏ v : V', φ v.1 (f' v) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ)]
            congr 1
            · simp [splitF]
            · refine Finset.prod_bij (fun v hv => (⟨v, (Finset.mem_erase.mp hv).1⟩ : V'))
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun v _ => ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩, rfl⟩)
                fun v hv => by simp [splitF, (Finset.mem_erase.mp hv).1]
          have hprodE : (∏ e ∈ 𝒯.edgeFinset, Sym2.lift ⟨fun u v => W (splitF.symm (f', y) u) (splitF.symm (f', y) v),
                fun u v => hW_symm _ _⟩ e) =
              W (f' ⟨p_ℓ, hp_ne⟩) y *
              ∏ e ∈ 𝒯'.edgeFinset, Sym2.lift ⟨fun u v => W (f' u) (f' v), fun u v => hW_symm _ _⟩ e := by
            rw [hedge_split, Finset.prod_insert hnot_in,
              Finset.prod_image (fun e₁ _ e₂ _ h => Sym2.map.injective Subtype.val_injective h)]
            congr 1
            · change W (if h : p_ℓ = ℓ then y else f' ⟨p_ℓ, h⟩) (if h : ℓ = ℓ then y else f' ⟨ℓ, h⟩) = W (f' ⟨p_ℓ, hp_ne⟩) y
              rw [dif_neg hp_ne, dif_pos rfl]
            · apply Finset.prod_congr rfl; intro e _; rcases e with ⟨a, b⟩
              change W (if h : a.1 = ℓ then y else f' ⟨a.1, h⟩) (if h : b.1 = ℓ then y else f' ⟨b.1, h⟩) = W (f' a) (f' b)
              rw [dif_neg a.2, dif_neg b.2]
          rw [hprodV, hprodE]; ring
        simp_rw [hfactor, ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hchild ℓ hℓ_ne (f' ⟨p_ℓ, hp_ne⟩))
          (mul_nonneg (Finset.prod_nonneg fun v _ => hφ0 v.1 _)
            (Finset.prod_nonneg fun e _ => by rcases e with ⟨a, b⟩; exact hW0 _ _))
      calc ∑ f' : V' → α, ∑ y : α, _
          ≤ ∑ f' : V' → α, M_step * ((∏ v : V', φ v.1 (f' v)) *
              (∏ e ∈ 𝒯'.edgeFinset, Sym2.lift ⟨fun u v => W (f' u) (f' v), fun u v => hW_symm _ _⟩ e)) :=
            Finset.sum_le_sum fun f' _ => hstep_f' f'
        _ = M_step * ∑ f' : V' → α, (∏ v : V', φ v.1 (f' v)) *
              (∏ e ∈ 𝒯'.edgeFinset, Sym2.lift ⟨fun u v => W (f' u) (f' v), fun u v => hW_symm _ _⟩ e) := by
            rw [← Finset.mul_sum]
        _ ≤ M_step * (M_root * M_step ^ (k' + 1 - 1)) :=
            mul_le_mul_of_nonneg_left
              (ih (by omega) V' hcardV' 𝒯' h𝒯'_tree ⟨r₀, hℓ_ne.symm⟩ (fun v => φ v.1)
                (fun v x => hφ0 v.1 x) hroot (fun v hv x => hchild v.1 (fun h => hv (Subtype.ext h)) x)) hMs
        _ = M_root * M_step ^ (k' + 1) := by
            have : k' + 1 - 1 = k' := by omega
            rw [this, pow_succ']; ring

/-! ### 4. Complete Spanning-Tree Bound `(6.5)` and Majorant Bound (`≤ 1/2`) -/

/-- `opNorm` of any `majoranaMonomial J` is `≤ 1` (since it is unitary). -/
lemma opNorm_majoranaMonomial_le_one {Λ : Finset Site} {k₀ : ℕ} (J : Finset (MajoranaIdx Λ k₀)) :
    opNorm (majoranaMonomial J) ≤ 1 := by
  have hU := majoranaMonomial_isUnitary J
  change ‖majoranaMonomial J‖ ≤ 1
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  let y := ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (majoranaMonomial J)) v
  have hy_ofLp : y.ofLp = majoranaMonomial J *ᵥ v.ofLp := rfl
  have hsq : ‖y‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hy_ofLp]
    have hdot : ∀ w : FockBasis Λ k₀ → ℂ, (∑ σ, ‖w σ‖ ^ 2 : ℝ) = (star w ⬝ᵥ w).re := fun w => by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def]
      apply Finset.sum_congr rfl; intro σ _; rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hdot, hdot]
    have hquad : star (majoranaMonomial J *ᵥ v.ofLp) ⬝ᵥ (majoranaMonomial J *ᵥ v.ofLp) =
        star v.ofLp ⬝ᵥ v.ofLp := by
      calc star (majoranaMonomial J *ᵥ v.ofLp) ⬝ᵥ (majoranaMonomial J *ᵥ v.ofLp)
          = (star v.ofLp ᵥ* (majoranaMonomial J)ᴴ) ⬝ᵥ (majoranaMonomial J *ᵥ v.ofLp) := by
            rw [Matrix.star_mulVec]
        _ = star v.ofLp ⬝ᵥ (((majoranaMonomial J)ᴴ * majoranaMonomial J) *ᵥ v.ofLp) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = star v.ofLp ⬝ᵥ v.ofLp := by rw [hU, Matrix.one_mulVec]
    rw [hquad]
  nlinarith [norm_nonneg y, norm_nonneg v]

/-- Operator norm of any product of `majoranaMonomial`s is `≤ 1`. -/
lemma opNorm_foldr_physOp_le_one {T K : Finset Site} {k₀ r m : ℕ}
    (recs : Fin m → Σ x : T, InsRec T K k₀ r x) :
    opNorm ((List.finRange m).foldr (fun j acc => (recs j).2.physOp * acc) 1) ≤ 1 := by
  have hgen : ∀ (l : List (Fin m)),
      opNorm (l.foldr (fun j acc => (recs j).2.physOp * acc) 1) ≤ 1 := fun l => by
    induction l with
    | nil => exact opNorm_one_le_d
    | cons j js ih =>
      simp only [List.foldr_cons]
      exact le_trans (norm_mul_le _ _) (le_trans (mul_le_mul (opNorm_majoranaMonomial_le_one _) ih (opNorm_nonneg _) zero_le_one) (by norm_num))
  exact hgen (List.finRange m)

/-- Uniform upper bound on `(recs j).2.labels.card` and `(recs j).2.q`. -/
lemma insRec_card_bounds {T K : Finset Site} {k₀ r : ℕ} (x : T) (α : InsRec T K k₀ r x) :
    α.2.1.1.card ≤ 2 * k₀ * (2 * r + 1) ^ 2 ∧
    α.q ≤ 2 * k₀ * (2 * r + 1) ^ 2 ∧
    (α.labels x).card ≤ 1 + 2 * k₀ * (2 * r + 1) ^ 2 := by
  have hmodes : (modesOf T k₀ (l1Ball T r x.1)).card ≤ 2 * k₀ * (2 * r + 1) ^ 2 := by
    have hball := card_l1Ball_le T r x.1
    let emb : MajoranaIdx T k₀ → Site × Fin k₀ × Fin 2 := fun a => (a.1.1.1, a.1.2, a.2)
    have hinj : Function.Injective emb := fun a b h => by
      rcases a with ⟨⟨⟨ax, hax⟩, ai⟩, as⟩; rcases b with ⟨⟨⟨bx, hbx⟩, bi⟩, bs⟩
      simp only [emb, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
    have hsub : (modesOf T k₀ (l1Ball T r x.1)).image emb ⊆
        (l1Ball T r x.1) ×ˢ ((Finset.univ : Finset (Fin k₀)) ×ˢ (Finset.univ : Finset (Fin 2))) := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ha).2, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    have h1 : (modesOf T k₀ (l1Ball T r x.1)).card ≤ 2 * k₀ * (l1Ball T r x.1).card := by
      calc (modesOf T k₀ (l1Ball T r x.1)).card
          = ((modesOf T k₀ (l1Ball T r x.1)).image emb).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ ((l1Ball T r x.1) ×ˢ ((Finset.univ : Finset (Fin k₀)) ×ˢ (Finset.univ : Finset (Fin 2)))).card := Finset.card_le_card hsub
        _ = 2 * k₀ * (l1Ball T r x.1).card := by simp [Finset.card_product]; ring
    exact le_trans h1 (Nat.mul_le_mul_left _ hball)
  have hI : α.1.1.card ≤ 2 * k₀ * (2 * r + 1) ^ 2 := le_trans (Finset.card_le_card α.1.2.1) hmodes
  have hJ : α.2.1.1.card ≤ 2 * k₀ * (2 * r + 1) ^ 2 := le_trans α.2.1.2 hI
  have hq : α.q ≤ 2 * k₀ * (2 * r + 1) ^ 2 := le_trans (Nat.sub_le _ _) hI
  have hlab : (α.labels x).card ≤ 1 + 2 * k₀ * (2 * r + 1) ^ 2 := by
    unfold InsRec.labels
    calc (insert (Sum.inl x) (α.2.1.1.image Sum.inr)).card
        ≤ (α.2.1.1.image Sum.inr).card + 1 := Finset.card_insert_le _ _
      _ ≤ α.2.1.1.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ 1 + 2 * k₀ * (2 * r + 1) ^ 2 := by omega
  exact ⟨hJ, hq, hlab⟩

set_option maxHeartbeats 800000 in
private lemma b2KactTerm_order_m_bound_core
    (hBKAR : AbdesselamRivasseau1995BKAR)
    {T K : Finset Site} {k₀ r : ℕ} {β J lam_max : ℝ} (hβ : 0 < β)
    (sys : QuadraticMajoranaHam T k₀ r J lam_max)
    (B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ)
    (C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
    (hCh : C.IsHermitian)
    (hPf_le1 : ∀ (q : ℕ) (t : Matrix (Fin q) (Fin q) ℝ),
      (t.map Complex.ofReal).PosSemidef → (∀ b : Fin q, t b b = 1) →
      ∀ (L : List (Fin q × MajoranaIdx T k₀)), ‖pfaffianSingle C L (fun a b => t a b)‖ ≤ 1)
    {α_dec C_dec κ₀ C₀' : ℝ} (hαdec_pos : 0 < α_dec) (hCdec_pos : 0 < C_dec)
    (hκ₀_pos : 0 < κ₀) (hC₀'_pos : 0 < C₀')
    (hC_dec : ∀ a b : MajoranaIdx T k₀, ‖C a b‖ ≤ C_dec * Real.exp (-α_dec * (l1Dist a.1.1.1 b.1.1.1 : ℝ)))
    (hSingle_all : ∀ (x : T) (s : ℝ), s ∈ Set.Icc (-(β / 2)) (β / 2) →
      ∑ α : InsRec T K k₀ r x, ‖α.coeff sys B x s‖ * Real.exp (κ₀ * insRadius ⟨x, α⟩) ≤ C₀' * lam_max)
    (m : ℕ) (hm : 1 ≤ m) (w : B2Label T K k₀) :
    let c₂ : ℝ := min (κ₀ / 4) (α_dec / 2)
    let N_max : ℕ := 2 * k₀ * (2 * r + 1) ^ 2
    let L_lat : ℝ := (2 / (1 - Real.exp (-c₂))) ^ 2
    let C_4 : ℝ := (4 : ℝ) ^ (1 + N_max)
    let M_step : ℝ := C_4 * (((1 + (N_max : ℝ)) * L_lat + (N_max : ℝ) ^ 2 * C_dec * L_lat) * C₀')
    let M_tree : ℝ := Real.exp 1 * β * M_step
    ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P),
      opNorm (b2KactTerm (β := β) sys B C P m) * (4 : ℝ) ^ P.card *
        Real.exp (c₂ * (b2Diam P : ℝ)) ≤ (M_tree * lam_max) ^ m := by
  intro c₂ N_max L_lat C_4 M_step M_tree
  have hc₂_pos : 0 < c₂ := lt_min (by positivity) (by positivity)
  have hLlat_pos : 0 < L_lat := by
    have : 0 < 1 - Real.exp (-c₂) := by have := Real.exp_lt_one_iff.mpr (show -c₂ < 0 by linarith); linarith
    positivity
  have hMstep_pos : 0 < M_step := by positivity
  have hMtree_pos : 0 < M_tree := by positivity
  -- Helper: single-insertion sum hitting any fixed label `z : B2Label T K k₀`, weighted by `exp(2 c₂ R)`:
  have hhit_label : ∀ (s : ℝ), s ∈ Set.Icc (-(β / 2)) (β / 2) → ∀ (z : B2Label T K k₀),
      ∑ rec ∈ (Finset.univ.filter fun rec : Σ x : T, InsRec T K k₀ r x => z ∈ rec.2.labels rec.1),
        ‖rec.2.coeff sys B rec.1 s‖ * Real.exp (2 * c₂ * insRadius rec) ≤ L_lat * C₀' * lam_max := by
    intro s hs z
    have h4c₂ : 3 * c₂ ≤ κ₀ := by have : c₂ ≤ κ₀ / 4 := min_le_left _ _; linarith
    have hrad_z : ∀ rec : Σ x : T, InsRec T K k₀ r x, z ∈ rec.2.labels rec.1 →
        (l1Dist (b2LabelSite z) rec.1.1 : ℝ) ≤ insRadius rec := fun rec hz => by
      rw [l1Dist_symm]; unfold insRadius
      have hq0 : 0 ≤ ∑ j : Fin rec.2.q, (l1Dist rec.1.1 (rec.2.2.2 j).1.1.1 : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      rcases Finset.mem_insert.mp hz with rfl | hmem
      · simp only [b2LabelSite, l1Dist_self_eq_zero, Nat.cast_zero]
        exact add_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hq0
      · rcases Finset.mem_image.mp hmem with ⟨u, hu, rfl⟩
        dsimp only [b2LabelSite]
        exact le_add_of_le_of_nonneg (Finset.single_le_sum (f := fun v : MajoranaIdx K k₀ => (l1Dist rec.1.1 v.1.1.1 : ℝ)) (fun _ _ => Nat.cast_nonneg _) hu) hq0
    calc ∑ rec ∈ (Finset.univ.filter fun rec : Σ x : T, InsRec T K k₀ r x => z ∈ rec.2.labels rec.1),
            ‖rec.2.coeff sys B rec.1 s‖ * Real.exp (2 * c₂ * insRadius rec)
        ≤ ∑ rec ∈ (Finset.univ.filter fun rec : Σ x : T, InsRec T K k₀ r x => z ∈ rec.2.labels rec.1),
            Real.exp (-c₂ * (l1Dist (b2LabelSite z) rec.1.1 : ℝ)) * (‖rec.2.coeff sys B rec.1 s‖ * Real.exp (κ₀ * insRadius rec)) := by
          refine Finset.sum_le_sum fun rec hrec => ?_
          have hz := (Finset.mem_filter.mp hrec).2
          have hdz := hrad_z rec hz
          have hR0 : 0 ≤ insRadius rec := by unfold insRadius; positivity
          have hexp : Real.exp (2 * c₂ * insRadius rec) ≤
              Real.exp (-c₂ * (l1Dist (b2LabelSite z) rec.1.1 : ℝ)) * Real.exp (κ₀ * insRadius rec) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
          calc ‖rec.2.coeff sys B rec.1 s‖ * Real.exp (2 * c₂ * insRadius rec)
              ≤ ‖rec.2.coeff sys B rec.1 s‖ * (Real.exp (-c₂ * (l1Dist (b2LabelSite z) rec.1.1 : ℝ)) * Real.exp (κ₀ * insRadius rec)) :=
                mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
            _ = _ := by ring
      _ ≤ ∑ rec : Σ x : T, InsRec T K k₀ r x,
            Real.exp (-c₂ * (l1Dist (b2LabelSite z) rec.1.1 : ℝ)) * (‖rec.2.coeff sys B rec.1 s‖ * Real.exp (κ₀ * insRadius rec)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
      _ = ∑ x : T, Real.exp (-c₂ * (l1Dist (b2LabelSite z) x.1 : ℝ)) *
            ∑ α : InsRec T K k₀ r x, ‖α.coeff sys B x s‖ * Real.exp (κ₀ * insRadius ⟨x, α⟩) := by
          rw [Fintype.sum_sigma]; apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]
      _ ≤ ∑ x : T, Real.exp (-c₂ * (l1Dist (b2LabelSite z) x.1 : ℝ)) * (C₀' * lam_max) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hSingle_all x s hs) (le_of_lt (Real.exp_pos _))
      _ = (∑ x : T, Real.exp (-c₂ * (l1Dist (b2LabelSite z) x.1 : ℝ))) * (C₀' * lam_max) := by rw [← Finset.sum_mul]
      _ ≤ L_lat * (C₀' * lam_max) := by
          have hlat : ∑ x : T, Real.exp (-c₂ * (l1Dist (b2LabelSite z) x.1 : ℝ)) ≤ L_lat := by
            rw [Finset.sum_coe_sort T (fun x => Real.exp (-c₂ * (l1Dist (b2LabelSite z) x : ℝ)))]
            exact sum_exp_neg_l1Dist_le T (b2LabelSite z) hc₂_pos
          exact mul_le_mul_of_nonneg_right hlat (by have := sys.hlam; positivity)
      _ = L_lat * C₀' * lam_max := by ring
  -- Helper: child step bound for `leaf_to_root_tree_sum`!
  have hchild_step : ∀ (s : ℝ), s ∈ Set.Icc (-(β / 2)) (β / 2) →
      ∀ r_par : Σ x : T, InsRec T K k₀ r x,
      ∑ r_ch : Σ x : T, InsRec T K k₀ r x,
        (C_4 * (‖r_ch.2.coeff sys B r_ch.1 s‖ * Real.exp (2 * c₂ * insRadius r_ch))) *
          insEdgeWeightTilted C c₂ r_par r_ch ≤ M_step * lam_max := by
    intro s hs r_par
    have h4c₂ : 3 * c₂ ≤ κ₀ := by have : c₂ ≤ κ₀ / 4 := min_le_left _ _; linarith
    have h2c₂_α : 2 * c₂ ≤ α_dec := by have : c₂ ≤ α_dec / 2 := min_le_right _ _; linarith
    unfold insEdgeWeightTilted
    simp_rw [mul_add, Finset.sum_add_distrib]
    -- Part A: overlap edge bound
    have hOv :
        (∑ r_ch : Σ x : T, InsRec T K k₀ r x,
          C_4 * (‖r_ch.2.coeff sys B r_ch.1 s‖ * Real.exp (2 * c₂ * insRadius r_ch)) *
            if ¬ Disjoint (r_par.2.labels r_par.1) (r_ch.2.labels r_ch.1) then (1 : ℝ) else 0) ≤
        C_4 * ((1 + (N_max : ℝ)) * L_lat * C₀' * lam_max) := by
      have h1 : ∀ r_ch : Σ x : T, InsRec T K k₀ r x,
          C_4 * (‖r_ch.2.coeff sys B r_ch.1 s‖ * Real.exp (2 * c₂ * insRadius r_ch)) *
            (if ¬ Disjoint (r_par.2.labels r_par.1) (r_ch.2.labels r_ch.1) then (1 : ℝ) else 0) ≤
          ∑ z ∈ r_par.2.labels r_par.1,
            if z ∈ r_ch.2.labels r_ch.1 then C_4 * (‖r_ch.2.coeff sys B r_ch.1 s‖ * Real.exp (2 * c₂ * insRadius r_ch)) else 0 := by
        intro r_ch
        by_cases hnd : Disjoint (r_par.2.labels r_par.1) (r_ch.2.labels r_ch.1)
        · rw [if_neg (not_not.mpr hnd), mul_zero]
          exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        · rw [if_pos hnd, mul_one]
          rcases Finset.not_disjoint_iff.mp hnd with ⟨z₀, hz1, hz2⟩
          calc C_4 * (‖r_ch.2.coeff sys B r_ch.1 s‖ * Real.exp (2 * c₂ * insRadius r_ch))
              = (if z₀ ∈ r_ch.2.labels r_ch.1 then C_4 * (‖r_ch.2.coeff sys B r_ch.1 s‖ * Real.exp (2 * c₂ * insRadius r_ch)) else 0) := by
                rw [if_pos hz2]
            _ ≤ _ := Finset.single_le_sum (f := fun z => if z ∈ r_ch.2.labels r_ch.1 then C_4 * (‖r_ch.2.coeff sys B r_ch.1 s‖ * Real.exp (2 * c₂ * insRadius r_ch)) else 0) (fun _ _ => by split_ifs <;> positivity) hz1
      calc _ ≤ ∑ r_ch : Σ x : T, InsRec T K k₀ r x, ∑ z ∈ r_par.2.labels r_par.1,
              if z ∈ r_ch.2.labels r_ch.1 then C_4 * (‖r_ch.2.coeff sys B r_ch.1 s‖ * Real.exp (2 * c₂ * insRadius r_ch)) else 0 :=
            Finset.sum_le_sum fun r_ch _ => h1 r_ch
        _ = ∑ z ∈ r_par.2.labels r_par.1, C_4 *
              ∑ r_ch ∈ (Finset.univ.filter fun rec : Σ x : T, InsRec T K k₀ r x => z ∈ rec.2.labels rec.1),
                ‖r_ch.2.coeff sys B r_ch.1 s‖ * Real.exp (2 * c₂ * insRadius r_ch) := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro z _
            rw [Finset.mul_sum, Finset.sum_filter]
        _ ≤ ∑ _z ∈ r_par.2.labels r_par.1, C_4 * (L_lat * C₀' * lam_max) :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hhit_label s hs z) (by positivity)
        _ = ((r_par.2.labels r_par.1).card : ℝ) * (C_4 * (L_lat * C₀' * lam_max)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 + (N_max : ℝ)) * (C_4 * (L_lat * C₀' * lam_max)) := by
            have hle : ((r_par.2.labels r_par.1).card : ℝ) ≤ 1 + (N_max : ℝ) := by
              exact_mod_cast (insRec_card_bounds r_par.1 r_par.2).2.2
            exact mul_le_mul_of_nonneg_right hle (by have := sys.hlam; positivity)
        _ = C_4 * ((1 + (N_max : ℝ)) * L_lat * C₀' * lam_max) := by ring
    -- Part B: BKAR auxiliary contraction bound
    have hAux :
        (∑ r_ch : Σ x : T, InsRec T K k₀ r x,
          C_4 * (‖r_ch.2.coeff sys B r_ch.1 s‖ * Real.exp (2 * c₂ * insRadius r_ch)) *
            ∑ j₁ : Fin r_par.2.q, ∑ j₂ : Fin r_ch.2.q,
              ‖C (r_par.2.2.2 j₁) (r_ch.2.2.2 j₂)‖ *
                Real.exp (c₂ * (l1Dist (r_par.2.2.2 j₁).1.1.1 (r_ch.2.2.2 j₂).1.1.1 : ℝ))) ≤
        C_4 * ((N_max : ℝ) ^ 2 * C_dec * L_lat * C₀' * lam_max) := by
      have hterm_j1 : ∀ (j₁ : Fin r_par.2.q) (r_ch : Σ x : T, InsRec T K k₀ r x),
          ‖r_ch.2.coeff sys B r_ch.1 s‖ * Real.exp (2 * c₂ * insRadius r_ch) *
            (∑ j₂ : Fin r_ch.2.q, ‖C (r_par.2.2.2 j₁) (r_ch.2.2.2 j₂)‖ *
              Real.exp (c₂ * (l1Dist (r_par.2.2.2 j₁).1.1.1 (r_ch.2.2.2 j₂).1.1.1 : ℝ))) ≤
          (N_max : ℝ) * C_dec * Real.exp (-c₂ * (l1Dist (r_par.2.2.2 j₁).1.1.1 r_ch.1.1 : ℝ)) *
            (‖r_ch.2.coeff sys B r_ch.1 s‖ * Real.exp (κ₀ * insRadius r_ch)) := by
        intro j₁ r_ch
        set y₀ : Site := (r_par.2.2.2 j₁).1.1.1
        have hinner : ∀ j₂ : Fin r_ch.2.q,
            ‖C (r_par.2.2.2 j₁) (r_ch.2.2.2 j₂)‖ * Real.exp (c₂ * (l1Dist y₀ (r_ch.2.2.2 j₂).1.1.1 : ℝ)) ≤
            C_dec * Real.exp (-c₂ * (l1Dist y₀ r_ch.1.1 : ℝ)) * Real.exp (c₂ * insRadius r_ch) := by
          intro j₂
          have htri : (l1Dist y₀ r_ch.1.1 : ℝ) ≤ (l1Dist y₀ (r_ch.2.2.2 j₂).1.1.1 : ℝ) + insRadius r_ch := by
            have h1 : (l1Dist y₀ r_ch.1.1 : ℝ) ≤ (l1Dist y₀ (r_ch.2.2.2 j₂).1.1.1 : ℝ) + (l1Dist r_ch.1.1 (r_ch.2.2.2 j₂).1.1.1 : ℝ) := by
              rw [l1Dist_symm r_ch.1.1]; exact_mod_cast l1Dist_tri _ _ _
            have h2 : (l1Dist r_ch.1.1 (r_ch.2.2.2 j₂).1.1.1 : ℝ) ≤ insRadius r_ch := by
              unfold insRadius
              exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
                (Finset.single_le_sum (f := fun j : Fin r_ch.2.q => (l1Dist r_ch.1.1 (r_ch.2.2.2 j).1.1.1 : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ j₂))
            linarith
          calc ‖C (r_par.2.2.2 j₁) (r_ch.2.2.2 j₂)‖ * Real.exp (c₂ * (l1Dist y₀ (r_ch.2.2.2 j₂).1.1.1 : ℝ))
              ≤ (C_dec * Real.exp (-α_dec * (l1Dist y₀ (r_ch.2.2.2 j₂).1.1.1 : ℝ))) * Real.exp (c₂ * (l1Dist y₀ (r_ch.2.2.2 j₂).1.1.1 : ℝ)) :=
                mul_le_mul_of_nonneg_right (hC_dec _ _) (le_of_lt (Real.exp_pos _))
            _ = C_dec * Real.exp ((c₂ - α_dec) * (l1Dist y₀ (r_ch.2.2.2 j₂).1.1.1 : ℝ)) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ C_dec * Real.exp (-c₂ * (l1Dist y₀ (r_ch.2.2.2 j₂).1.1.1 : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (l1Dist y₀ (r_ch.2.2.2 j₂).1.1.1)])) (le_of_lt hCdec_pos)
            _ ≤ C_dec * Real.exp (-c₂ * (l1Dist y₀ r_ch.1.1 : ℝ) + c₂ * insRadius r_ch) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (le_of_lt hCdec_pos)
            _ = C_dec * Real.exp (-c₂ * (l1Dist y₀ r_ch.1.1 : ℝ)) * Real.exp (c₂ * insRadius r_ch) := by
                rw [Real.exp_add, mul_assoc]
        have hsum_j2 : (∑ j₂ : Fin r_ch.2.q, ‖C (r_par.2.2.2 j₁) (r_ch.2.2.2 j₂)‖ * Real.exp (c₂ * (l1Dist y₀ (r_ch.2.2.2 j₂).1.1.1 : ℝ))) ≤
            (N_max : ℝ) * (C_dec * Real.exp (-c₂ * (l1Dist y₀ r_ch.1.1 : ℝ)) * Real.exp (c₂ * insRadius r_ch)) := by
          calc _ ≤ ∑ _j₂ : Fin r_ch.2.q, (C_dec * Real.exp (-c₂ * (l1Dist y₀ r_ch.1.1 : ℝ)) * Real.exp (c₂ * insRadius r_ch)) :=
                Finset.sum_le_sum fun j₂ _ => hinner j₂
            _ = (r_ch.2.q : ℝ) * (C_dec * Real.exp (-c₂ * (l1Dist y₀ r_ch.1.1 : ℝ)) * Real.exp (c₂ * insRadius r_ch)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (N_max : ℝ) * _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (insRec_card_bounds r_ch.1 r_ch.2).2.1) (by positivity)
        have hR0 : 0 ≤ insRadius r_ch := by unfold insRadius; positivity
        have hexp_3 : Real.exp (2 * c₂ * insRadius r_ch) * Real.exp (c₂ * insRadius r_ch) ≤ Real.exp (κ₀ * insRadius r_ch) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        calc ‖r_ch.2.coeff sys B r_ch.1 s‖ * Real.exp (2 * c₂ * insRadius r_ch) *
              (∑ j₂ : Fin r_ch.2.q, _)
            ≤ ‖r_ch.2.coeff sys B r_ch.1 s‖ * Real.exp (2 * c₂ * insRadius r_ch) *
              ((N_max : ℝ) * (C_dec * Real.exp (-c₂ * (l1Dist y₀ r_ch.1.1 : ℝ)) * Real.exp (c₂ * insRadius r_ch))) :=
              mul_le_mul_of_nonneg_left hsum_j2 (by positivity)
          _ = (N_max : ℝ) * C_dec * Real.exp (-c₂ * (l1Dist y₀ r_ch.1.1 : ℝ)) *
              (‖r_ch.2.coeff sys B r_ch.1 s‖ * (Real.exp (2 * c₂ * insRadius r_ch) * Real.exp (c₂ * insRadius r_ch))) := by ring
          _ ≤ (N_max : ℝ) * C_dec * Real.exp (-c₂ * (l1Dist y₀ r_ch.1.1 : ℝ)) *
              (‖r_ch.2.coeff sys B r_ch.1 s‖ * Real.exp (κ₀ * insRadius r_ch)) := by gcongr
      calc (∑ r_ch : Σ x : T, InsRec T K k₀ r x,
              C_4 * (‖r_ch.2.coeff sys B r_ch.1 s‖ * Real.exp (2 * c₂ * insRadius r_ch)) *
                ∑ j₁ : Fin r_par.2.q, ∑ j₂ : Fin r_ch.2.q, _)
          = C_4 * ∑ j₁ : Fin r_par.2.q, ∑ r_ch : Σ x : T, InsRec T K k₀ r x,
              ‖r_ch.2.coeff sys B r_ch.1 s‖ * Real.exp (2 * c₂ * insRadius r_ch) *
                ∑ j₂ : Fin r_ch.2.q, _ := by
            rw [Finset.sum_comm, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro r_ch _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j₁ _; ring
        _ ≤ C_4 * ∑ j₁ : Fin r_par.2.q, ∑ r_ch : Σ x : T, InsRec T K k₀ r x,
              (N_max : ℝ) * C_dec * Real.exp (-c₂ * (l1Dist (r_par.2.2.2 j₁).1.1.1 r_ch.1.1 : ℝ)) *
                (‖r_ch.2.coeff sys B r_ch.1 s‖ * Real.exp (κ₀ * insRadius r_ch)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun r_ch _ => hterm_j1 j₁ r_ch) (by positivity)
        _ ≤ C_4 * ∑ _j₁ : Fin r_par.2.q, ((N_max : ℝ) * C_dec * L_lat * C₀' * lam_max) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j₁ _ => ?_) (by positivity)
            rw [Fintype.sum_sigma]
            calc ∑ x : T, ∑ α : InsRec T K k₀ r x,
                    (N_max : ℝ) * C_dec * Real.exp (-c₂ * (l1Dist (r_par.2.2.2 j₁).1.1.1 x.1 : ℝ)) *
                      (‖α.coeff sys B x s‖ * Real.exp (κ₀ * insRadius ⟨x, α⟩))
                = (N_max : ℝ) * C_dec * ∑ x : T, Real.exp (-c₂ * (l1Dist (r_par.2.2.2 j₁).1.1.1 x.1 : ℝ)) *
                    ∑ α : InsRec T K k₀ r x, ‖α.coeff sys B x s‖ * Real.exp (κ₀ * insRadius ⟨x, α⟩) := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
                  rw [← Finset.mul_sum]; ring
              _ ≤ (N_max : ℝ) * C_dec * ∑ x : T, Real.exp (-c₂ * (l1Dist (r_par.2.2.2 j₁).1.1.1 x.1 : ℝ)) * (C₀' * lam_max) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hSingle_all x s hs) (le_of_lt (Real.exp_pos _))) (by positivity)
              _ = (N_max : ℝ) * C_dec * ((∑ x : T, Real.exp (-c₂ * (l1Dist (r_par.2.2.2 j₁).1.1.1 x.1 : ℝ))) * (C₀' * lam_max)) := by
                  rw [← Finset.sum_mul]
              _ ≤ (N_max : ℝ) * C_dec * (L_lat * (C₀' * lam_max)) := by
                  have hlat : ∑ x : T, Real.exp (-c₂ * (l1Dist (r_par.2.2.2 j₁).1.1.1 x.1 : ℝ)) ≤ L_lat := by
                    rw [Finset.sum_coe_sort T (fun x => Real.exp (-c₂ * (l1Dist (r_par.2.2.2 j₁).1.1.1 x : ℝ)))]
                    exact sum_exp_neg_l1Dist_le T (r_par.2.2.2 j₁).1.1.1 hc₂_pos
                  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlat (by have := sys.hlam; positivity)) (by positivity)
              _ = (N_max : ℝ) * C_dec * L_lat * C₀' * lam_max := by ring
        _ = C_4 * ((r_par.2.q : ℝ) * ((N_max : ℝ) * C_dec * L_lat * C₀' * lam_max)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ C_4 * ((N_max : ℝ) * ((N_max : ℝ) * C_dec * L_lat * C₀' * lam_max)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (insRec_card_bounds r_par.1 r_par.2).2.1) (by have := sys.hlam; positivity)) (by positivity)
        _ = C_4 * ((N_max : ℝ) ^ 2 * C_dec * L_lat * C₀' * lam_max) := by ring
    calc _ ≤ C_4 * ((1 + (N_max : ℝ)) * L_lat * C₀' * lam_max) + C_4 * ((N_max : ℝ) ^ 2 * C_dec * L_lat * C₀' * lam_max) :=
          add_le_add hOv hAux
      _ = M_step * lam_max := by simp only [M_step]; ring
  -- Now bound `∑_{P ∋ w} opNorm (b2KactTerm P m) * 4^P.card * exp (c₂ * b2Diam P)`!
  -- Notice `b2KactTerm P m` integrates over `s ∈ symDysonCube β m` (volume `β^m`) and divides by `m!`.
  have hm0 : m ≠ 0 := by omega
  have hcube_vol : MeasureTheory.volume.real (symDysonCube β m) = β ^ m := by
    have hvol : MeasureTheory.volume (symDysonCube β m) = ENNReal.ofReal (β ^ m) := by
      simp only [symDysonCube, MeasureTheory.volume_pi_pi, Real.volume_Icc,
        show β / 2 - -(β / 2) = β by ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.ofReal_pow (le_of_lt hβ)]
    rw [MeasureTheory.Measure.real, hvol, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hβ) m)]
  -- For EVERY fixed `s ∈ symDysonCube β m`, bound `∑_{P ∋ w} ∑_{recs : union = P} ‖b2TreeIntegrand m recs s‖ * 4^P.card * exp (c₂ * b2Diam P)`!
  have hpt_s : ∀ s ∈ symDysonCube β m,
      ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P),
        ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => recsLabelUnion recs = P),
          opNorm (b2TreeIntegrand sys B C m recs s) * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ)) ≤
      (m : ℝ) ^ m * (M_step * lam_max) ^ m := by
    intro s hs
    -- Collapse `∑_{P ∋ w} ∑_{recs : union = P}` into `∑_{recs : w ∈ recsLabelUnion recs}`!
    have hcollapse :
        (∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P),
          ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => recsLabelUnion recs = P),
            opNorm (b2TreeIntegrand sys B C m recs s) * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ))) =
        ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => w ∈ recsLabelUnion recs),
          opNorm (b2TreeIntegrand sys B C m recs s) * (4 : ℝ) ^ (recsLabelUnion recs).card *
            Real.exp (c₂ * (b2Diam (recsLabelUnion recs) : ℝ)) := by
      have hcongr : ∀ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P),
          ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => recsLabelUnion recs = P),
            opNorm (b2TreeIntegrand sys B C m recs s) * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ)) =
          ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => recsLabelUnion recs = P),
            opNorm (b2TreeIntegrand sys B C m recs s) * (4 : ℝ) ^ (recsLabelUnion recs).card *
              Real.exp (c₂ * (b2Diam (recsLabelUnion recs) : ℝ)) := by
        intro P _; apply Finset.sum_congr rfl; intro recs hrecs
        rw [(Finset.mem_filter.mp hrecs).2]
      rw [Finset.sum_congr rfl hcongr]
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => recsLabelUnion recs)
        (t := (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P))
        (fun recs hrecs => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), (Finset.mem_filter.mp hrecs).2⟩)]
      apply Finset.sum_congr rfl; intro P hP
      congr 1; ext recs; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ (Finset.mem_filter.mp hP).2, h⟩⟩
    rw [hcollapse]
    -- Bound each `recs` by `∑ 𝒯 tree on Fin m, (∏ a, C_4 * ‖coeff (s a)‖ * exp (2 c₂ R(a))) * (∏ e ∈ 𝒯, insEdgeWeightTilted C c₂ e)`!
    have hrec_bd : ∀ recs : Fin m → Σ x : T, InsRec T K k₀ r x,
        opNorm (b2TreeIntegrand sys B C m recs s) * (4 : ℝ) ^ (recsLabelUnion recs).card *
          Real.exp (c₂ * (b2Diam (recsLabelUnion recs) : ℝ)) ≤
        ∑ 𝒯 ∈ (Finset.univ.filter fun H : SimpleGraph (Fin m) => H.IsTree),
          (∏ a : Fin m, C_4 * (‖(recs a).2.coeff sys B (recs a).1 (s a)‖ * Real.exp (2 * c₂ * insRadius (recs a)))) *
            ∏ e ∈ 𝒯.edgeFinset,
              Sym2.lift ⟨fun a b => insEdgeWeightTilted C c₂ (recs a) (recs b),
                fun a b => insEdgeWeightTilted_symm hCh c₂ (recs a) (recs b)⟩ e := by
      intro recs
      let σ := timeSortPerm s
      have h4card : (4 : ℝ) ^ (recsLabelUnion recs).card ≤ ∏ _a : Fin m, C_4 := by
        have hcard_le : (recsLabelUnion recs).card ≤ m * (1 + N_max) := by
          calc (recsLabelUnion recs).card
              ≤ ∑ a : Fin m, ((recs a).2.labels (recs a).1).card := Finset.card_biUnion_le
            _ ≤ ∑ _a : Fin m, (1 + N_max) := Finset.sum_le_sum fun a _ => (insRec_card_bounds (recs a).1 (recs a).2).2.2
            _ = m * (1 + N_max) := by simp
        calc (4 : ℝ) ^ (recsLabelUnion recs).card
            ≤ (4 : ℝ) ^ (m * (1 + N_max)) := pow_le_pow_right₀ (by norm_num) hcard_le
          _ = ((4 : ℝ) ^ (1 + N_max)) ^ m := by rw [mul_comm, pow_mul]
          _ = ∏ _a : Fin m, C_4 := by simp [C_4]
      have hinter1 : ‖interSign (fun j => recs (σ j))‖ = 1 := by
        unfold interSign; rw [norm_pow, norm_neg, norm_one, one_pow]
      have hprod_reidx : (∏ j : Fin m, ‖(recs (σ j)).2.coeff sys B (recs (σ j)).1 (s (σ j))‖) =
          ∏ a : Fin m, ‖(recs a).2.coeff sys B (recs a).1 (s a)‖ :=
        Equiv.prod_comp σ (fun a => ‖(recs a).2.coeff sys B (recs a).1 (s a)‖)
      have hop_bd : opNorm (b2TreeIntegrand sys B C m recs s) ≤
          (∏ a : Fin m, ‖(recs a).2.coeff sys B (recs a).1 (s a)‖) *
            ‖∑ τ ∈ (Finset.univ.filter fun H : SimpleGraph (Fin (Fintype.card (ovGraph recs).ConnectedComponent)) => H.IsTree),
              ∫ x in Set.univ.pi (fun _ : Sym2 (Fin (Fintype.card (ovGraph recs).ConnectedComponent)) => Set.Icc (0 : ℝ) 1),
                iterEdgeDeriv τ.edgeFinset.toList
                  (pfaffianSingle C ((List.finRange m).flatMap fun j => (recs (σ j)).2.auxModes.map fun a =>
                    (Fintype.equivFin (ovGraph recs).ConnectedComponent ((ovGraph recs).connectedComponentMk (σ j)), a)))
                  (bkarGramMatrix τ x)‖ := by
        unfold b2TreeIntegrand
        change ‖(_ * _ * _) • _‖ ≤ _
        rw [norm_smul, norm_mul, norm_mul, hinter1, one_mul, norm_prod, hprod_reidx]
        exact mul_le_of_le_one_right (by positivity) (opNorm_foldr_physOp_le_one _)
      have htree_bd := treePfaff_tilted_le_spanning_trees hm hCh hBKAR hPf_le1 (le_of_lt hc₂_pos) recs σ
      calc opNorm (b2TreeIntegrand sys B C m recs s) * (4 : ℝ) ^ (recsLabelUnion recs).card *
            Real.exp (c₂ * (b2Diam (recsLabelUnion recs) : ℝ))
          ≤ ((∏ a : Fin m, ‖(recs a).2.coeff sys B (recs a).1 (s a)‖) * _) * (∏ _a : Fin m, C_4) *
              Real.exp (c₂ * (b2Diam (recsLabelUnion recs) : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hop_bd h4card (by positivity) (by positivity))
              (le_of_lt (Real.exp_pos _))
        _ = (∏ _a : Fin m, C_4) * (∏ a : Fin m, ‖(recs a).2.coeff sys B (recs a).1 (s a)‖) *
              (_ * Real.exp (c₂ * (b2Diam (recsLabelUnion recs) : ℝ))) := by ring
        _ ≤ (∏ _a : Fin m, C_4) * (∏ a : Fin m, ‖(recs a).2.coeff sys B (recs a).1 (s a)‖) *
              ((∏ a : Fin m, Real.exp (2 * c₂ * insRadius (recs a))) *
                ∑ 𝒯 ∈ (Finset.univ.filter fun H : SimpleGraph (Fin m) => H.IsTree), _) :=
            mul_le_mul_of_nonneg_left htree_bd (by positivity)
        _ = (∏ a : Fin m, C_4 * (‖(recs a).2.coeff sys B (recs a).1 (s a)‖ * Real.exp (2 * c₂ * insRadius (recs a)))) *
              ∑ 𝒯 ∈ (Finset.univ.filter fun H : SimpleGraph (Fin m) => H.IsTree), _ := by
            rw [← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            congr 1; apply Finset.prod_congr rfl; intro a _; ring
        _ = _ := Finset.mul_sum _ _ _
    -- Split `w ∈ recsLabelUnion recs` by choosing a root `r₀ : Fin m` with `w ∈ (recs r₀).labels`!
    have hsplit_root : ∀ (f : (Fin m → Σ x : T, InsRec T K k₀ r x) → ℝ), (∀ recs, 0 ≤ f recs) →
        (∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => w ∈ recsLabelUnion recs), f recs) ≤
        ∑ r₀ : Fin m, ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => w ∈ (recs r₀).2.labels (recs r₀).1), f recs := by
      intro f hf0
      have h1 : ∀ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => w ∈ recsLabelUnion recs),
          f recs ≤ ∑ r₀ : Fin m, if w ∈ (recs r₀).2.labels (recs r₀).1 then f recs else 0 := by
        intro recs hrecs
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hrecs).2 with ⟨r₀, _, hr₀⟩
        calc f recs = if w ∈ (recs r₀).2.labels (recs r₀).1 then f recs else 0 := (if_pos hr₀).symm
          _ ≤ _ := Finset.single_le_sum (f := fun r : Fin m => if w ∈ (recs r).2.labels (recs r).1 then f recs else 0)
              (fun _ _ => by split_ifs; exact hf0 recs; exact le_refl 0) (Finset.mem_univ r₀)
      calc _ ≤ ∑ recs ∈ (Finset.univ.filter fun recs => w ∈ recsLabelUnion recs),
              ∑ r₀ : Fin m, if w ∈ (recs r₀).2.labels (recs r₀).1 then f recs else 0 :=
            Finset.sum_le_sum h1
        _ ≤ ∑ recs : Fin m → Σ x : T, InsRec T K k₀ r x,
              ∑ r₀ : Fin m, if w ∈ (recs r₀).2.labels (recs r₀).1 then f recs else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun recs _ _ =>
              Finset.sum_nonneg fun _ _ => by split_ifs; exact hf0 recs; exact le_refl 0
        _ = ∑ r₀ : Fin m, ∑ recs ∈ (Finset.univ.filter fun recs => w ∈ (recs r₀).2.labels (recs r₀).1), f recs := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r₀ _; rw [Finset.sum_filter]
    -- Apply `leaf_to_root_tree_sum` for each `(r₀, 𝒯)`!
    have htree_sum_bd : ∀ (r₀ : Fin m) (𝒯 : SimpleGraph (Fin m)), 𝒯.IsTree →
        (∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => w ∈ (recs r₀).2.labels (recs r₀).1),
          (∏ a : Fin m, C_4 * (‖(recs a).2.coeff sys B (recs a).1 (s a)‖ * Real.exp (2 * c₂ * insRadius (recs a)))) *
            ∏ e ∈ 𝒯.edgeFinset,
              Sym2.lift ⟨fun a b => insEdgeWeightTilted C c₂ (recs a) (recs b),
                fun a b => insEdgeWeightTilted_symm hCh c₂ (recs a) (recs b)⟩ e) ≤
        (M_step * lam_max) ^ m := by
      intro r₀ 𝒯 h𝒯
      let φ : Fin m → (Σ x : T, InsRec T K k₀ r x) → ℝ := fun a rec =>
        (if a = r₀ ∧ w ∉ rec.2.labels rec.1 then 0 else C_4 * (‖rec.2.coeff sys B rec.1 (s a)‖ * Real.exp (2 * c₂ * insRadius rec)))
      have hφ0 : ∀ a rec, 0 ≤ φ a rec := fun a rec => by simp only [φ]; split_ifs <;> positivity
      have hroot_bd : ∑ rec : Σ x : T, InsRec T K k₀ r x, φ r₀ rec ≤ M_step * lam_max := by
        have hfilt : ∑ rec : Σ x : T, InsRec T K k₀ r x, φ r₀ rec =
            C_4 * ∑ rec ∈ (Finset.univ.filter fun rec : Σ x : T, InsRec T K k₀ r x => w ∈ rec.2.labels rec.1),
              ‖rec.2.coeff sys B rec.1 (s r₀)‖ * Real.exp (2 * c₂ * insRadius rec) := by
          rw [Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro rec _; simp only [φ, true_and]; split_ifs with h1 h2 <;> tauto
        rw [hfilt]
        have hs_r₀ : s r₀ ∈ Set.Icc (-(β / 2)) (β / 2) := hs r₀ (Set.mem_univ r₀)
        calc C_4 * ∑ rec ∈ _, _
            ≤ C_4 * (L_lat * C₀' * lam_max) := mul_le_mul_of_nonneg_left (hhit_label (s r₀) hs_r₀ w) (by positivity)
          _ = C_4 * (L_lat * C₀') * lam_max := by ring
          _ ≤ C_4 * (((1 + (N_max : ℝ)) * L_lat + (N_max : ℝ) ^ 2 * C_dec * L_lat) * C₀') * lam_max := by
              have h1 : L_lat * C₀' ≤ ((1 + (N_max : ℝ)) * L_lat + (N_max : ℝ) ^ 2 * C_dec * L_lat) * C₀' := by
                have hnn : 0 ≤ ((N_max : ℝ) * L_lat + (N_max : ℝ) ^ 2 * C_dec * L_lat) * C₀' := by positivity
                linarith
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) sys.hlam
          _ = M_step * lam_max := by simp only [M_step]
      have hch_bd : ∀ a : Fin m, a ≠ r₀ → ∀ x : Σ x : T, InsRec T K k₀ r x,
          ∑ y : Σ x : T, InsRec T K k₀ r x, φ a y * insEdgeWeightTilted C c₂ x y ≤ M_step * lam_max := by
        intro a ha x
        have hs_a : s a ∈ Set.Icc (-(β / 2)) (β / 2) := hs a (Set.mem_univ a)
        have hφa : ∀ y, φ a y = C_4 * (‖y.2.coeff sys B y.1 (s a)‖ * Real.exp (2 * c₂ * insRadius y)) :=
          fun y => by simp [φ, ha]
        simp_rw [hφa]; exact hchild_step (s a) hs_a x
      have hW0 : ∀ x y : Σ x : T, InsRec T K k₀ r x, 0 ≤ insEdgeWeightTilted C c₂ x y := fun x y => by
        unfold insEdgeWeightTilted; exact add_nonneg (by split_ifs <;> norm_num)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      have hfilt_eq :
          (∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => w ∈ (recs r₀).2.labels (recs r₀).1),
            (∏ a : Fin m, C_4 * (‖(recs a).2.coeff sys B (recs a).1 (s a)‖ * Real.exp (2 * c₂ * insRadius (recs a)))) *
              ∏ e ∈ 𝒯.edgeFinset,
                Sym2.lift ⟨fun a b => insEdgeWeightTilted C c₂ (recs a) (recs b),
                  fun a b => insEdgeWeightTilted_symm hCh c₂ (recs a) (recs b)⟩ e) =
          ∑ recs : Fin m → Σ x : T, InsRec T K k₀ r x,
            (∏ a : Fin m, φ a (recs a)) *
              ∏ e ∈ 𝒯.edgeFinset,
                Sym2.lift ⟨fun a b => insEdgeWeightTilted C c₂ (recs a) (recs b),
                  fun a b => insEdgeWeightTilted_symm hCh c₂ (recs a) (recs b)⟩ e := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro recs _
        by_cases hw : w ∈ (recs r₀).2.labels (recs r₀).1
        · rw [if_pos hw]; congr 1; apply Finset.prod_congr rfl; intro a _
          simp only [φ]; split_ifs with h
          · exact absurd hw (h.1 ▸ h.2)
          · rfl
        · rw [if_neg hw]
          have h0 : φ r₀ (recs r₀) = 0 := by simp [φ, hw]
          rw [Finset.prod_eq_zero (Finset.mem_univ r₀) h0, zero_mul]
      rw [hfilt_eq]
      have hleaf := leaf_to_root_tree_sum (insEdgeWeightTilted C c₂) (insEdgeWeightTilted_symm hCh c₂) hW0
        (show 0 ≤ M_step * lam_max by have := sys.hlam; positivity)
        (show 0 ≤ M_step * lam_max by have := sys.hlam; positivity)
        m hm (Fin m) (Fintype.card_fin m) 𝒯 h𝒯 r₀ φ hφ0 hroot_bd hch_bd
      calc _ ≤ (M_step * lam_max) * (M_step * lam_max) ^ (m - 1) := hleaf
        _ = (M_step * lam_max) ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]
    let Trees : Finset (SimpleGraph (Fin m)) := Finset.univ.filter fun H : SimpleGraph (Fin m) => H.IsTree
    let RecsW : Finset (Fin m → Σ x : T, InsRec T K k₀ r x) :=
      Finset.univ.filter fun recs => w ∈ recsLabelUnion recs
    let RecsAt : Fin m → Finset (Fin m → Σ x : T, InsRec T K k₀ r x) := fun r₀ =>
      Finset.univ.filter fun recs => w ∈ (recs r₀).2.labels (recs r₀).1
    let treeWt : SimpleGraph (Fin m) → (Fin m → Σ x : T, InsRec T K k₀ r x) → ℝ := fun 𝒯 recs =>
      (∏ a : Fin m, C_4 * (‖(recs a).2.coeff sys B (recs a).1 (s a)‖ * Real.exp (2 * c₂ * insRadius (recs a)))) *
        ∏ e ∈ 𝒯.edgeFinset,
          Sym2.lift ⟨fun a b => insEdgeWeightTilted C c₂ (recs a) (recs b),
            fun a b => insEdgeWeightTilted_symm hCh c₂ (recs a) (recs b)⟩ e
    have htreeWt_nn : ∀ 𝒯 recs, 0 ≤ treeWt 𝒯 recs := fun 𝒯 recs =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
        (Finset.prod_nonneg fun e _ => by
          rcases e with ⟨a, b⟩; simp only [Sym2.lift_mk]; unfold insEdgeWeightTilted
          exact add_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))
    -- Sum over `r₀ : Fin m` (factor `m`) and `𝒯` (factor `≤ m^(m-2)` by `card_labeled_trees_le`!), noting `m * m^(m-2) ≤ m^m`!
    calc ∑ recs ∈ RecsW,
            opNorm (b2TreeIntegrand sys B C m recs s) * (4 : ℝ) ^ (recsLabelUnion recs).card *
              Real.exp (c₂ * (b2Diam (recsLabelUnion recs) : ℝ))
        ≤ ∑ recs ∈ RecsW, ∑ 𝒯 ∈ Trees, treeWt 𝒯 recs :=
          Finset.sum_le_sum fun recs _ => hrec_bd recs
      _ ≤ ∑ r₀ : Fin m, ∑ recs ∈ RecsAt r₀, ∑ 𝒯 ∈ Trees, treeWt 𝒯 recs :=
          hsplit_root (fun recs => ∑ 𝒯 ∈ Trees, treeWt 𝒯 recs)
            (fun recs => Finset.sum_nonneg fun 𝒯 _ => htreeWt_nn 𝒯 recs)
      _ = ∑ r₀ : Fin m, ∑ 𝒯 ∈ Trees, ∑ recs ∈ RecsAt r₀, treeWt 𝒯 recs := by
          apply Finset.sum_congr rfl; intro r₀ _; exact Finset.sum_comm
      _ ≤ ∑ _r₀ : Fin m, ∑ _𝒯 ∈ Trees, (M_step * lam_max) ^ m :=
          Finset.sum_le_sum fun r₀ _ => Finset.sum_le_sum fun 𝒯 h𝒯 => htree_sum_bd r₀ 𝒯 (Finset.mem_filter.mp h𝒯).2
      _ = (m : ℝ) * ((Trees.card : ℝ) * (M_step * lam_max) ^ m) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) ^ m * (M_step * lam_max) ^ m := by
          have htrees : (Trees.card : ℝ) ≤ (m : ℝ) ^ (m - 2) := card_labeled_trees_le m hm
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have hpowR : (m : ℝ) * (Trees.card : ℝ) ≤ (m : ℝ) ^ m := by
            calc (m : ℝ) * (Trees.card : ℝ)
                ≤ (m : ℝ) * (m : ℝ) ^ (m - 2) := mul_le_mul_of_nonneg_left htrees (Nat.cast_nonneg _)
              _ ≤ (m : ℝ) * (m : ℝ) ^ (m - 1) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 (by omega)) (Nat.cast_nonneg _)
              _ = (m : ℝ) ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hpowR (by have := sys.hlam; positivity)
  -- Integrate `hpt_s` over `symDysonCube β m` and use `pow_div_factorial_le_exp` (`m^m / m! ≤ exp m`)!
  have hint_P_norm : ∀ P : Finset (B2Label T K k₀),
      MeasureTheory.IntegrableOn
        (fun s : Fin m → ℝ =>
          ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => recsLabelUnion recs = P),
            opNorm (b2TreeIntegrand sys B C m recs s))
        (symDysonCube β m) MeasureTheory.volume := fun P =>
    integrable_finset_sum' _ fun recs _ =>
      (b2TreeIntegrand_integrableOn (β := β) sys B C m recs).norm
  have hint_P_op : ∀ P : Finset (B2Label T K k₀),
      MeasureTheory.IntegrableOn
        (fun s : Fin m → ℝ =>
          ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => recsLabelUnion recs = P),
            b2TreeIntegrand sys B C m recs s)
        (symDysonCube β m) MeasureTheory.volume := fun P =>
    integrable_finset_sum' _ fun recs _ =>
      b2TreeIntegrand_integrableOn (β := β) sys B C m recs
  have hP_bd : ∀ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P),
      opNorm (b2KactTerm (β := β) sys B C P m) * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ)) ≤
      ((m.factorial : ℝ))⁻¹ *
        ∫ s in symDysonCube β m,
          ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => recsLabelUnion recs = P),
            opNorm (b2TreeIntegrand sys B C m recs s) * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ)) := by
    intro P _
    unfold b2KactTerm
    rw [if_neg hm0]
    change ‖(((-1 : ℂ) ^ m) / (m.factorial : ℂ)) • _‖ * _ * _ ≤ _
    rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast, one_div]
    have hnorm_int : ‖∫ s in symDysonCube β m,
        ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => recsLabelUnion recs = P),
          b2TreeIntegrand sys B C m recs s‖ ≤
        ∫ s in symDysonCube β m,
          ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => recsLabelUnion recs = P),
            opNorm (b2TreeIntegrand sys B C m recs s) :=
      le_trans (MeasureTheory.norm_integral_le_integral_norm _)
        (MeasureTheory.setIntegral_mono_on (hint_P_op P).norm (hint_P_norm P)
          (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun s _ => norm_sum_le _ _)
    have hconst_pull :
        ((∫ s in symDysonCube β m,
          ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => recsLabelUnion recs = P),
            opNorm (b2TreeIntegrand sys B C m recs s)) * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ))) =
        ∫ s in symDysonCube β m,
          ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => recsLabelUnion recs = P),
            opNorm (b2TreeIntegrand sys B C m recs s) * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ)) := by
      rw [← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_mul_const]
      congr 1; ext s; rw [Finset.sum_mul, Finset.sum_mul]
    calc ((m.factorial : ℝ))⁻¹ * ‖∫ s in symDysonCube β m, _‖ * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ))
        = ((m.factorial : ℝ))⁻¹ * (‖∫ s in symDysonCube β m, _‖ * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ))) := by ring
      _ ≤ ((m.factorial : ℝ))⁻¹ * ((∫ s in symDysonCube β m, _) * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hnorm_int (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ P.card))
              (le_of_lt (Real.exp_pos _)))
            (by positivity)
      _ = _ := by rw [hconst_pull]
  have hint_P_wt : ∀ P : Finset (B2Label T K k₀),
      MeasureTheory.IntegrableOn
        (fun s : Fin m → ℝ =>
          ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => recsLabelUnion recs = P),
            opNorm (b2TreeIntegrand sys B C m recs s) * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ)))
        (symDysonCube β m) MeasureTheory.volume := fun P => by
    have h1 : MeasureTheory.IntegrableOn
        (fun s : Fin m → ℝ =>
          (∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => recsLabelUnion recs = P),
            opNorm (b2TreeIntegrand sys B C m recs s)) * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ)))
        (symDysonCube β m) MeasureTheory.volume :=
      ((hint_P_norm P).mul_const ((4 : ℝ) ^ P.card)).mul_const (Real.exp (c₂ * (b2Diam P : ℝ)))
    simpa only [Finset.sum_mul] using h1
  calc ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P),
          opNorm (b2KactTerm (β := β) sys B C P m) * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ))
      ≤ ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P),
          ((m.factorial : ℝ))⁻¹ *
            ∫ s in symDysonCube β m,
              ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => recsLabelUnion recs = P),
                opNorm (b2TreeIntegrand sys B C m recs s) * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ)) :=
        Finset.sum_le_sum hP_bd
    _ = ((m.factorial : ℝ))⁻¹ *
          ∫ s in symDysonCube β m,
            ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P),
              ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x => recsLabelUnion recs = P),
                opNorm (b2TreeIntegrand sys B C m recs s) * (4 : ℝ) ^ P.card * Real.exp (c₂ * (b2Diam P : ℝ)) := by
        rw [← Finset.mul_sum, integral_finset_sum' _ fun P _ => hint_P_wt P]
    _ ≤ ((m.factorial : ℝ))⁻¹ * (β ^ m * ((m : ℝ) ^ m * (M_step * lam_max) ^ m)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hmono := MeasureTheory.setIntegral_mono_on
          (integrable_finset_sum' _ fun P _ => hint_P_wt P)
          (MeasureTheory.integrableOn_const (by
            have hvol : MeasureTheory.volume (symDysonCube β m) = ENNReal.ofReal (β ^ m) := by
              simp only [symDysonCube, MeasureTheory.volume_pi_pi, Real.volume_Icc,
                show β / 2 - -(β / 2) = β by ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              rw [ENNReal.ofReal_pow (le_of_lt hβ)]
            rw [hvol]; exact ENNReal.ofReal_ne_top))
          (MeasurableSet.univ_pi fun _ => measurableSet_Icc) hpt_s
        simpa only [MeasureTheory.setIntegral_const, smul_eq_mul, hcube_vol] using hmono
    _ = ((m : ℝ) ^ m / (m.factorial : ℝ)) * (β * M_step * lam_max) ^ m := by
        rw [div_eq_inv_mul, mul_pow M_step lam_max, mul_pow (β * M_step) lam_max, mul_pow β M_step]; ring
    _ ≤ Real.exp (m : ℝ) * (β * M_step * lam_max) ^ m :=
        mul_le_mul_of_nonneg_right (pow_div_factorial_le_exp m) (by have := sys.hlam; positivity)
    _ = (M_tree * lam_max) ^ m := by
        rw [show M_tree * lam_max = Real.exp 1 * (β * M_step * lam_max) by simp only [M_tree]; ring,
          mul_pow (Real.exp 1), ← Real.exp_natCast_mul, mul_one]

/-- **Order-`m` Spanning-Tree Activity Bound**:
For fixed `(k₀, r, β, J)`, there exist geometry-free `c₂ > 0` and `M_tree > 0` such that
for EVERY `K ⊆ T`, `sys : QuadraticMajoranaHam T k₀ r J lam_max`, `m ≥ 1`, and `w : B2Label T K k₀`:
`∑_{P ∋ w} opNorm (b2KactTerm sys B C P m) * 4^P.card * exp (c₂ * b2Diam P) ≤ (M_tree * lam_max)^m`! -/
theorem b2KactTerm_order_m_bound
    (hBKAR : AbdesselamRivasseau1995BKAR)
    (k₀ r : ℕ) (β J : ℝ) (hk₀ : 1 ≤ k₀) (hβ : 0 < β) (hJ : 0 ≤ J) :
    ∃ (c₂ M_tree : ℝ), 0 < c₂ ∧ 0 < M_tree ∧
      ∀ (T K : Finset Site) (hKT : K ⊆ T) (lam_max : ℝ)
        (sys : QuadraticMajoranaHam T k₀ r J lam_max) (m : ℕ), 1 ≤ m →
        let A0C := sys.A₀.map Complex.ofReal
        let X_T := (β : ℂ) • (Complex.I • A0C)
        let E_T := matExp (-X_T)
        let W_TT := (2 : ℂ) • (1 + E_T)⁻¹
        let G_TT := W_TT - 1
        let S_TT := (2 : ℂ) • matExp (((-(1 : ℝ) / 2) : ℂ) • X_T) * (1 + E_T)⁻¹
        let G_KK := G_TT.submatrix (liftMode hKT) (liftMode hKT)
        let W_KK := 1 + G_KK
        let S_K := CFC.sqrt (1 - G_KK * G_KK)
        let S_TK : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ :=
          fun a u => S_TT a (liftMode hKT u)
        let B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ := S_TK * S_K⁻¹
        let C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ := W_TT - B * W_KK * Bᵀ
        ∀ w : B2Label T K k₀,
          ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P),
            opNorm (b2KactTerm (β := β) sys B C P m) * (4 : ℝ) ^ P.card *
              Real.exp (c₂ * (b2Diam P : ℝ)) ≤ (M_tree * lam_max) ^ m := by
  obtain ⟨α_dec, C_dec, hαdec_pos, hCdec_pos, hDecay⟩ :=
    lemma_6_3_part1_decay k₀ r β J hk₀ hβ hJ
  obtain ⟨κ₀, C₀', hκ₀_pos, hC₀'_pos, hSingle⟩ :=
    single_insertion_exp_decay k₀ r β J hk₀ hβ hJ
  let c₂ : ℝ := min (κ₀ / 4) (α_dec / 2)
  have hc₂_pos : 0 < c₂ := lt_min (by positivity) (by positivity)
  let N_max : ℕ := 2 * k₀ * (2 * r + 1) ^ 2
  let L_lat : ℝ := (2 / (1 - Real.exp (-c₂))) ^ 2
  have hLlat_pos : 0 < L_lat := by
    have : 0 < 1 - Real.exp (-c₂) := by have := Real.exp_lt_one_iff.mpr (show -c₂ < 0 by linarith); linarith
    positivity
  let C_4 : ℝ := (4 : ℝ) ^ (1 + N_max)
  let M_step : ℝ := C_4 * (((1 + (N_max : ℝ)) * L_lat + (N_max : ℝ) ^ 2 * C_dec * L_lat) * C₀')
  have hMstep_pos : 0 < M_step := by positivity
  let M_tree : ℝ := Real.exp 1 * β * M_step
  have hMtree_pos : 0 < M_tree := by positivity
  refine ⟨c₂, M_tree, hc₂_pos, hMtree_pos, ?_⟩
  intro T K hKT lam_max sys m hm A0C X_T E_T W_TT G_TT S_TT G_KK W_KK S_K S_TK B C w
  have hDil := lemma_6_2_gaussian_stinespring_dilation hKT hβ sys
  exact b2KactTerm_order_m_bound_core hBKAR hβ sys B C hDil.2.2.2.2.2.2.1.isHermitian
    (fun q t hpsd hdiag L => hDil.2.2.2.2.2.2.2.2.2 q t hpsd hdiag L)
    hαdec_pos hCdec_pos hκ₀_pos hC₀'_pos
    (hDecay T K hKT lam_max sys).2.2.2.2.2.2
    (fun x s hs => hSingle T K hKT lam_max sys x s hs) m hm w

/-! ### 5. Structural Properties of `b2ZTerm` and `b2KactTerm` (Hermiticity, Parity, Locality, Commutation, Norm Bounds) -/

lemma b2ZTerm_zero {T K : Finset Site} {k₀ r : ℕ} {β J_ham lam : ℝ}
    (sys : QuadraticMajoranaHam T k₀ r J_ham lam)
    (B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ)
    (C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
    (U : Finset (B2Label T K k₀)) :
    b2ZTerm (β := β) sys B C U 0 = 1 := by
  unfold b2ZTerm b2DysonIntegrand
  have hcube : symDysonCube β 0 = Set.univ := by ext s; simp [symDysonCube]
  have hvol : MeasureTheory.volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
    rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) by ext; simp,
      MeasureTheory.volume_pi_pi]
    simp
  rw [hcube, MeasureTheory.setIntegral_univ]
  simp [interSign, pfaffianList, MeasureTheory.integral_const, MeasureTheory.Measure.real, hvol]

lemma b2ZTerm_empty {T K : Finset Site} {k₀ r : ℕ} {β J_ham lam : ℝ}
    (sys : QuadraticMajoranaHam T k₀ r J_ham lam)
    (B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ)
    (C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
    {m : ℕ} (hm : 1 ≤ m) :
    b2ZTerm (β := β) sys B C ∅ m = 0 := by
  unfold b2ZTerm
  have hemp : (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
      ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ ∅) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro recs hrecs
    have h0 := (Finset.mem_filter.mp hrecs).2 ⟨0, hm⟩
    exact Finset.notMem_empty (Sum.inl (recs ⟨0, hm⟩).1) (h0 (Finset.mem_insert_self _ _))
  rw [hemp]; simp

lemma b2ZTerm_norm_bound
    {T K : Finset Site} {k₀ r : ℕ} {β J_ham lam_max : ℝ} (hβ : 0 < β)
    (sys : QuadraticMajoranaHam T k₀ r J_ham lam_max)
    (B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ)
    (C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
    (hPf1 : ∀ L : List (MajoranaIdx T k₀), ‖pfaffianList C (L.map fun a => Pi.single a (1 : ℂ))‖ ≤ 1)
    {C₀' : ℝ} (hC₀' : 0 ≤ C₀')
    (hSingle : ∀ (x : T) (s : ℝ), s ∈ Set.Icc (-(β / 2)) (β / 2) →
      ∑ α : InsRec T K k₀ r x, ‖α.coeff sys B x s‖ ≤ C₀' * lam_max)
    (U : Finset (B2Label T K k₀)) (m : ℕ) :
    opNorm (b2ZTerm (β := β) sys B C U m) ≤
      (β * (T.card : ℝ) * C₀' * lam_max) ^ m / (m.factorial : ℝ) := by
  unfold b2ZTerm
  change ‖(((-1 : ℂ) ^ m) / (m.factorial : ℂ)) • _‖ ≤ _
  rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast, one_div, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcube_vol : MeasureTheory.volume.real (symDysonCube β m) = β ^ m := by
    have hvol : MeasureTheory.volume (symDysonCube β m) = ENNReal.ofReal (β ^ m) := by
      simp only [symDysonCube, MeasureTheory.volume_pi_pi, Real.volume_Icc,
        show β / 2 - -(β / 2) = β by ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.ofReal_pow (le_of_lt hβ)]
    rw [MeasureTheory.Measure.real, hvol, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hβ) m)]
  have hint_op : MeasureTheory.IntegrableOn
      (fun s : Fin m → ℝ => ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
          ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ U),
        b2DysonIntegrand sys B C m recs s)
      (symDysonCube β m) MeasureTheory.volume :=
    integrable_finset_sum' _ fun recs _ => b2DysonIntegrand_integrableOn (β := β) sys B C m recs
  have hpt : ∀ s ∈ symDysonCube β m,
      ‖∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
          ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ U),
        b2DysonIntegrand sys B C m recs s‖ ≤ ((T.card : ℝ) * C₀' * lam_max) ^ m := by
    intro s hs
    have hrec_le : ∀ recs : Fin m → Σ x : T, InsRec T K k₀ r x,
        ‖b2DysonIntegrand sys B C m recs s‖ ≤ ∏ a : Fin m, ‖(recs a).2.coeff sys B (recs a).1 (s a)‖ := by
      intro recs
      let σ := timeSortPerm s
      unfold b2DysonIntegrand
      rw [norm_smul, norm_mul, norm_mul,
        show ‖interSign (fun j => recs (σ j))‖ = 1 by unfold interSign; simp, one_mul, norm_prod,
        Equiv.prod_comp σ (fun a => ‖(recs a).2.coeff sys B (recs a).1 (s a)‖)]
      calc (∏ a : Fin m, ‖(recs a).2.coeff sys B (recs a).1 (s a)‖) *
            ‖pfaffianList C _‖ * opNorm _
          ≤ (∏ a : Fin m, ‖(recs a).2.coeff sys B (recs a).1 (s a)‖) * 1 * 1 := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (hPf1 _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
              (opNorm_foldr_physOp_le_one _) (norm_nonneg _) (by positivity)
        _ = ∏ a : Fin m, ‖(recs a).2.coeff sys B (recs a).1 (s a)‖ := by ring
    calc ‖∑ recs ∈ _, b2DysonIntegrand sys B C m recs s‖
        ≤ ∑ recs ∈ _, ‖b2DysonIntegrand sys B C m recs s‖ := norm_sum_le _ _
      _ ≤ ∑ recs ∈ _, ∏ a : Fin m, ‖(recs a).2.coeff sys B (recs a).1 (s a)‖ := Finset.sum_le_sum fun recs _ => hrec_le recs
      _ ≤ ∑ recs : Fin m → Σ x : T, InsRec T K k₀ r x, ∏ a : Fin m, ‖(recs a).2.coeff sys B (recs a).1 (s a)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _
      _ = ∏ a : Fin m, ∑ rec : Σ x : T, InsRec T K k₀ r x, ‖rec.2.coeff sys B rec.1 (s a)‖ :=
          (Fintype.prod_sum fun (a : Fin m) (rec : Σ x : T, InsRec T K k₀ r x) => ‖rec.2.coeff sys B rec.1 (s a)‖).symm
      _ ≤ ∏ _a : Fin m, ((T.card : ℝ) * C₀' * lam_max) := by
          apply finset_prod_le_prod_real
          · intro _ _; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
          · intro a _
            rw [Fintype.sum_sigma]
            calc ∑ x : T, ∑ α : InsRec T K k₀ r x, ‖α.coeff sys B x (s a)‖
                ≤ ∑ _x : T, (C₀' * lam_max) := Finset.sum_le_sum fun x _ => hSingle x (s a) (hs a (Set.mem_univ a))
              _ = (T.card : ℝ) * C₀' * lam_max := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = ((T.card : ℝ) * C₀' * lam_max) ^ m := by simp
  have hmono := MeasureTheory.setIntegral_mono_on hint_op.norm
    (MeasureTheory.integrableOn_const (by
      have hvol : MeasureTheory.volume (symDysonCube β m) = ENNReal.ofReal (β ^ m) := by
        simp only [symDysonCube, MeasureTheory.volume_pi_pi, Real.volume_Icc,
          show β / 2 - -(β / 2) = β by ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [ENNReal.ofReal_pow (le_of_lt hβ)]
      rw [hvol]; exact ENNReal.ofReal_ne_top))
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc) hpt
  calc ‖∫ s in symDysonCube β m, _‖
      ≤ ∫ s in symDysonCube β m, ‖_‖ := MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ β ^ m * ((T.card : ℝ) * C₀' * lam_max) ^ m := by
        simpa only [MeasureTheory.setIntegral_const, smul_eq_mul, hcube_vol] using hmono
    _ = (β * (T.card : ℝ) * C₀' * lam_max) ^ m := by rw [← mul_pow]; congr 1; ring

/-- **Lemma 6.4 (Hermiticity)**: `(b2ZTerm sys B C U m).IsHermitian` for every `U` and `m`. -/
lemma b2ZTerm_hermitian
    {T K : Finset Site} {k₀ r : ℕ} {β J_ham lam : ℝ}
    (sys : QuadraticMajoranaHam T k₀ r J_ham lam)
    {B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ}
    {C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ}
    (hB_real : ∀ a u, (B a u).im = 0) (hCh : C.IsHermitian)
    (U : Finset (B2Label T K k₀)) (m : ℕ) :
    (b2ZTerm (β := β) sys B C U m).IsHermitian := by
  change (b2ZTerm (β := β) sys B C U m)ᴴ = b2ZTerm (β := β) sys B C U m
  unfold b2ZTerm
  rw [Matrix.conjTranspose_smul]
  have hsc : star (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) = ((-1 : ℂ) ^ m) / (m.factorial : ℂ) := by
    simp [star_div₀]
  rw [hsc]; congr 1
  -- Pull `conjTranspose` (an `ℝ`-continuous linear map!) inside the cube integral!
  let adjCLM : ClOp K k₀ →L[ℝ] ClOp K k₀ := LinearMap.toContinuousLinearMap
    { toFun := fun M => Mᴴ
      map_add' := fun X Y => Matrix.conjTranspose_add X Y
      map_smul' := fun r X => by
        ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul] }
  have hint : MeasureTheory.IntegrableOn
      (fun s : Fin m → ℝ => ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
          ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ U),
        b2DysonIntegrand sys B C m recs s)
      (symDysonCube β m) MeasureTheory.volume :=
    integrable_finset_sum' _ fun recs _ => b2DysonIntegrand_integrableOn (β := β) sys B C m recs
  change adjCLM (∫ s in symDysonCube β m, _) = _
  rw [← adjCLM.integral_comp_comm hint]
  -- Apply the volume-preserving reflection `s ↦ -s` on `symDysonCube β m`!
  let negMap : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) := MeasurableEquiv.neg (Fin m → ℝ)
  have hmp_neg : MeasureTheory.MeasurePreserving negMap MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.Measure.measurePreserving_neg (MeasureTheory.volume : MeasureTheory.Measure (Fin m → ℝ))
  have hneg_cube : negMap ⁻¹' symDysonCube β m = symDysonCube β m := by
    ext s
    simp only [Set.mem_preimage, symDysonCube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc,
      negMap, MeasurableEquiv.neg_apply, Pi.neg_apply]
    constructor <;> (intro h i; constructor <;> linarith [(h i).1, (h i).2])
  have hneg_int :
      (∫ s in symDysonCube β m,
        ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
          ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ U), b2DysonIntegrand sys B C m recs s) =
      ∫ s in symDysonCube β m,
        ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
          ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ U), b2DysonIntegrand sys B C m recs (negMap s) := by
    have h := hmp_neg.setIntegral_preimage_emb negMap.measurableEmbedding
      (fun s : Fin m → ℝ =>
        ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
          ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ U), b2DysonIntegrand sys B C m recs s)
      (symDysonCube β m)
    rw [hneg_cube] at h
    exact h.symm
  rw [hneg_int]
  -- Now compare integrands a.e. on `symDysonCube β m` (i.e., for injective `s`)!
  have hmeas_cube : MeasurableSet (symDysonCube β m) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  refine MeasureTheory.setIntegral_congr_ae hmeas_cube ?_
  have hae_inj : ∀ᵐ (s : Fin m → ℝ) ∂MeasureTheory.volume, Function.Injective s := by
    rw [MeasureTheory.ae_iff]; exact volume_dyson_diag_zero m
  filter_upwards [hae_inj] with s hs_inj _
  change (∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
      ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ U), b2DysonIntegrand sys B C m recs s)ᴴ =
    ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
      ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ U), b2DysonIntegrand sys B C m recs (negMap s)
  rw [Matrix.conjTranspose_sum]
  let revRecs : (Fin m → Σ x : T, InsRec T K k₀ r x) → (Fin m → Σ x : T, InsRec T K k₀ r x) :=
    fun recs j => ⟨(recs j).1, (recs j).2.rev⟩
  refine Finset.sum_bij (fun recs _ => revRecs recs) ?_ ?_ ?_ ?_
  · intro recs hrecs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, revRecs, InsRec.rev_labels] at hrecs ⊢
    exact hrecs
  · intro r₁ _ r₂ _ h; funext j
    have hj := congrFun h j
    simp only [revRecs] at hj
    rcases h1 : r₁ j with ⟨x₁, α₁⟩
    rcases h2 : r₂ j with ⟨x₂, α₂⟩
    rw [h1, h2] at hj; dsimp only at hj
    rcases Sigma.mk.inj_iff.mp hj with ⟨hx, hα⟩
    subst hx
    have hα' := congrArg InsRec.rev (eq_of_heq hα)
    rw [InsRec.rev_rev, InsRec.rev_rev] at hα'
    subst hα'; rfl
  · intro recs hrecs
    refine ⟨revRecs recs, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, revRecs, InsRec.rev_labels] at hrecs ⊢; exact hrecs
    · funext j; simp [revRecs]
  · intro recs _
    -- Compare `(b2DysonIntegrand recs s)ᴴ` with `b2DysonIntegrand (revRecs recs) (-s)`!
    let σ := timeSortPerm s
    have hσ_neg : timeSortPerm (negMap s) = σ * finRevPerm m := timeSortPerm_neg hs_inj
    have hneg_apply : ∀ j : Fin m, negMap s j = -s j := fun _ => rfl
    unfold b2DysonIntegrand
    rw [Matrix.conjTranspose_smul, hσ_neg]
    simp only [star_mul', map_prod, Equiv.Perm.coe_mul, Function.comp_apply, finRevPerm, Equiv.coe_fn_mk, hneg_apply]
    -- 1) `star (interSign (recs ∘ σ)) = interSign ((revRecs recs) ∘ σ ∘ rev)`
    have hIS_star : star (interSign (fun j => recs (σ j))) =
        interSign (fun j => revRecs recs (σ j.rev)) := by
      have hreal : star (interSign (fun j => recs (σ j))) = interSign (fun j => recs (σ j)) := by
        unfold interSign; simp
      rw [hreal, ← interSign_rev (fun j => recs (σ j))]
    -- 2) `star (pfaffianList C L) = pfaffianList C L.reverse`, and `L.reverse = flatMap auxModes_rev`!
    have haux_rev :
        (((List.finRange m).flatMap fun j => (recs (σ j)).2.auxModes).map fun a => (Pi.single a (1 : ℂ) : MajoranaIdx T k₀ → ℂ)).reverse =
        ((List.finRange m).flatMap fun j => (revRecs recs (σ j.rev)).2.auxModes).map fun a => Pi.single a (1 : ℂ) := by
      rw [← List.map_reverse]
      congr 1
      have hrev_flat : ∀ (l : List (Fin m)),
          (l.flatMap fun j => (recs (σ j)).2.auxModes).reverse =
          l.reverse.flatMap fun j => (recs (σ j)).2.auxModes.reverse := fun l => by
        induction l with
        | nil => simp
        | cons a tl iht =>
          simp only [List.flatMap_cons, List.reverse_append, iht, List.reverse_cons,
            List.flatMap_append, List.flatMap_nil, List.append_nil]
      rw [hrev_flat]
      have hrev_fr : (List.finRange m).reverse = (List.finRange m).map Fin.rev := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        have hi : i < m := by simpa using hi1
        rw [List.getElem_reverse, List.getElem_map]
        apply Fin.ext; simp [Fin.rev]; omega
      rw [hrev_fr, List.flatMap_map]
      congr 1; funext j; exact (InsRec.rev_auxModes (recs (σ j.rev)).2).symm
    have hpf_star :
        star (pfaffianList C (((List.finRange m).flatMap fun j => (recs (σ j)).2.auxModes).map fun a => Pi.single a (1 : ℂ))) =
        pfaffianList C (((List.finRange m).flatMap fun j => (revRecs recs (σ j.rev)).2.auxModes).map fun a => Pi.single a (1 : ℂ)) := by
      rw [← haux_rev]
      exact pfaffianList_reverse_eq_star hCh _ _ rfl (fun c hc i => by
        rcases List.mem_map.mp hc with ⟨a, _, rfl⟩
        by_cases h : i = a
        · subst h; simp [Pi.single_apply]
        · simp [Pi.single_apply, h])
    -- 3) `(∏_{j=0}^{m-1} (coeff j • physOp j))ᴴ = (-1)^{∑ q_j} • ∏_{j=0}^{m-1} (coeff_rev j • physOp_rev j)`!
    have hfold_adj :
        (∏ j : Fin m, star ((recs (σ j)).2.coeff sys B (recs (σ j)).1 (s (σ j)))) •
          ((List.finRange m).foldr (fun j acc => (recs (σ j)).2.physOp * acc) 1)ᴴ =
        ((-1 : ℂ) ^ (∑ j : Fin m, (recs (σ j)).2.q)) •
          ((∏ j : Fin m, (revRecs recs (σ j.rev)).2.coeff sys B (revRecs recs (σ j.rev)).1 (-s (σ j.rev))) •
            ((List.finRange m).foldr (fun j acc => (revRecs recs (σ j.rev)).2.physOp * acc) 1)) := by
      have hfold_pull : ∀ (f : Fin m → ℂ) (M : Fin m → ClOp K k₀) (l : List (Fin m)),
          (l.map f).prod • l.foldr (fun j acc => M j * acc) 1 =
          l.foldr (fun j acc => (f j • M j) * acc) 1 := fun f M l => by
        induction l with
        | nil => simp
        | cons j js ihj =>
          rw [List.map_cons, List.prod_cons, List.foldr_cons, List.foldr_cons, ← ihj,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hprod_fin : ∀ (f : Fin m → ℂ), (∏ j : Fin m, f j) = ((List.finRange m).map f).prod := fun f => by
        have h1 : ∀ (l : List (Fin m)), l.Nodup → (l.map f).prod = ∏ j ∈ l.toFinset, f j := fun l => by
          induction l with
          | nil => intro _; simp
          | cons a tl iht =>
            intro hnd; rcases List.nodup_cons.mp hnd with ⟨hat, hndt⟩
            rw [List.map_cons, List.prod_cons, List.toFinset_cons,
              Finset.prod_insert (show a ∉ tl.toFinset from fun h => hat (List.mem_toFinset.mp h)), iht hndt]
        rw [h1 _ (List.nodup_finRange m)]; congr 1; ext j; simp
      have hfold_conj : ∀ (M : Fin m → ClOp K k₀) (l : List (Fin m)),
          (l.foldr (fun j acc => M j * acc) 1)ᴴ = l.reverse.foldr (fun j acc => (M j)ᴴ * acc) 1 := fun M l => by
        induction l with
        | nil => simp
        | cons j js ihj =>
          simp only [List.foldr_cons, Matrix.conjTranspose_mul, ihj, List.reverse_cons, List.foldr_append,
            List.foldr_nil, Matrix.mul_one]
          have hpull : ∀ (u : List (Fin m)) (X : ClOp K k₀),
              u.foldr (fun a acc => (M a)ᴴ * acc) X = u.foldr (fun a acc => (M a)ᴴ * acc) 1 * X := fun u X => by
            induction u with | nil => simp | cons a tl iht => simp only [List.foldr_cons, iht, Matrix.mul_assoc]
          exact (hpull _ _).symm
      have hrev_fr : (List.finRange m).reverse = (List.finRange m).map Fin.rev := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        have hi : i < m := by simpa using hi1
        rw [List.getElem_reverse, List.getElem_map]
        apply Fin.ext; simp [Fin.rev]; omega
      have hprod_rev : ((List.finRange m).map fun j => star ((recs (σ j)).2.coeff sys B (recs (σ j)).1 (s (σ j)))).prod =
          ((List.finRange m).reverse.map fun j => star ((recs (σ j)).2.coeff sys B (recs (σ j)).1 (s (σ j)))).prod := by
        rw [List.map_reverse, List.prod_reverse]
      have hstep_each : ∀ j : Fin m,
          star ((recs (σ j.rev)).2.coeff sys B (recs (σ j.rev)).1 (s (σ j.rev))) • ((recs (σ j.rev)).2.physOp)ᴴ =
          ((-1 : ℂ) ^ (recs (σ j.rev)).2.q) •
            ((revRecs recs (σ j.rev)).2.coeff sys B (revRecs recs (σ j.rev)).1 (-s (σ j.rev)) • (revRecs recs (σ j.rev)).2.physOp) :=
        fun j => insRec_rev_coeff_physOp sys hB_real (recs (σ j.rev)).1 (s (σ j.rev)) (recs (σ j.rev)).2
      rw [hprod_fin, hprod_rev, hfold_conj,
        hfold_pull (fun j => star ((recs (σ j)).2.coeff sys B (recs (σ j)).1 (s (σ j))))
          (fun j => ((recs (σ j)).2.physOp)ᴴ) (List.finRange m).reverse,
        hrev_fr, List.foldr_map]
      simp_rw [hstep_each]
      rw [← hfold_pull (fun j => (-1 : ℂ) ^ (recs (σ j.rev)).2.q)
            (fun j => (revRecs recs (σ j.rev)).2.coeff sys B (revRecs recs (σ j.rev)).1 (-s (σ j.rev)) • (revRecs recs (σ j.rev)).2.physOp)
            (List.finRange m),
        ← hfold_pull (fun j => (revRecs recs (σ j.rev)).2.coeff sys B (revRecs recs (σ j.rev)).1 (-s (σ j.rev)))
            (fun j => (revRecs recs (σ j.rev)).2.physOp) (List.finRange m),
        ← hprod_fin, ← hprod_fin]
      congr 1
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Equiv.prod_comp (finRevPerm m) (fun j => (-1 : ℂ) ^ (recs (σ j)).2.q)
    -- 4) If `∑ q_j` is odd, `pfaffianList C = 0`; if even, `(-1)^{∑ q_j} = +1`!
    have hlen_aux : (((List.finRange m).flatMap fun j => (revRecs recs (σ j.rev)).2.auxModes).map fun a =>
        (Pi.single a (1 : ℂ) : MajoranaIdx T k₀ → ℂ)).length = ∑ j : Fin m, (recs (σ j)).2.q := by
      rw [List.length_map, List.length_flatMap]
      have h1 : ∀ (l : List (Fin m)), l.Nodup →
          (l.map fun j => (revRecs recs (σ j.rev)).2.auxModes.length).sum = ∑ j ∈ l.toFinset, (recs (σ j.rev)).2.q := fun l => by
        induction l with
        | nil => intro _; simp
        | cons a tl iht =>
          intro hnd; rcases List.nodup_cons.mp hnd with ⟨hat, hndt⟩
          rw [List.map_cons, List.sum_cons, List.toFinset_cons,
            Finset.sum_insert (show a ∉ tl.toFinset from fun h => hat (List.mem_toFinset.mp h)), iht hndt]
          congr 1
          dsimp only [revRecs]
          rw [← InsRec.rev_q (recs (σ a.rev)).2]
          unfold InsRec.auxModes InsRec.q
          rw [List.length_map, List.length_finRange]
      rw [h1 _ (List.nodup_finRange m)]
      have huniv : (List.finRange m).toFinset = Finset.univ := by ext j; simp
      rw [huniv]
      exact Equiv.sum_comp (finRevPerm m) (fun j => (recs (σ j)).2.q)
    by_cases hEv : Even (∑ j : Fin m, (recs (σ j)).2.q)
    · have hsign1 : (-1 : ℂ) ^ (∑ j : Fin m, (recs (σ j)).2.q) = 1 := hEv.neg_one_pow
      rw [hIS_star, hpf_star,
        show star (∏ j : Fin m, (recs (σ j)).2.coeff sys B (recs (σ j)).1 (s (σ j))) =
          ∏ j : Fin m, star ((recs (σ j)).2.coeff sys B (recs (σ j)).1 (s (σ j))) from
          map_prod (starRingEnd ℂ) _ _]
      calc (interSign _ * (∏ j : Fin m, star _) * pfaffianList C _) • (_ : ClOp K k₀)ᴴ
          = (interSign _ * pfaffianList C _) • ((∏ j : Fin m, star _) • (_ : ClOp K k₀)ᴴ) := by
            rw [smul_smul]; congr 1; ring
        _ = (interSign _ * pfaffianList C _) • (((-1 : ℂ) ^ (∑ j : Fin m, (recs (σ j)).2.q)) •
              ((∏ j : Fin m, (revRecs recs (σ j.rev)).2.coeff sys B (revRecs recs (σ j.rev)).1 (-s (σ j.rev))) • _)) := by
            rw [hfold_adj]
        _ = (interSign (fun j => revRecs recs (σ j.rev)) *
              (∏ j : Fin m, (revRecs recs (σ j.rev)).2.coeff sys B (revRecs recs (σ j.rev)).1 (-s (σ j.rev))) *
              pfaffianList C (((List.finRange m).flatMap fun j => (revRecs recs (σ j.rev)).2.auxModes).map fun a => Pi.single a (1 : ℂ))) •
            ((List.finRange m).foldr (fun j acc => (revRecs recs (σ j.rev)).2.physOp * acc) 1) := by
            rw [hsign1, one_smul, smul_smul]; congr 1; ring
    · have hOdd : Odd (∑ j : Fin m, (recs (σ j)).2.q) := Nat.not_even_iff_odd.mp hEv
      rw [hpf_star, pfaffianList_odd_zero C _ _ hlen_aux hOdd]
      simp

/-- Parity-evenness, mode-locality (`IsFermSupportedOn`), commutation outside `U`,
and scalar reduction when `U` has no `K`-modes, for every `b2ZTerm sys B C U m`. -/
lemma b2ZTerm_parity_and_locality
    {T K : Finset Site} {k₀ r : ℕ} {β J_ham lam : ℝ}
    (sys : QuadraticMajoranaHam T k₀ r J_ham lam)
    (B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ)
    (C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
    (U : Finset (B2Label T K k₀)) (m : ℕ) :
    IsParityEven (b2ZTerm (β := β) sys B C U m) ∧
    (∀ W : Finset Site, (∀ u : MajoranaIdx K k₀, Sum.inr u ∈ U → (u.1.1 : Site) ∈ W) →
      IsFermSupportedOn W (b2ZTerm (β := β) sys B C U m)) ∧
    (∀ u : MajoranaIdx K k₀, Sum.inr u ∉ U →
      b2ZTerm (β := β) sys B C U m * majorana u = majorana u * b2ZTerm (β := β) sys B C U m) ∧
    ((∀ u : MajoranaIdx K k₀, Sum.inr u ∉ U) → ∃ c : ℂ, b2ZTerm (β := β) sys B C U m = c • 1) := by
  -- Helper: any surviving `b2DysonIntegrand recs s` (with `labels ⊆ U`) has even total physical length `∑ p_j`!
  have hrec_props : ∀ (recs : Fin m → Σ x : T, InsRec T K k₀ r x) (s : Fin m → ℝ),
      (∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ U) →
      IsParityEven (b2DysonIntegrand sys B C m recs s) ∧
      (∀ W : Finset Site, (∀ u : MajoranaIdx K k₀, Sum.inr u ∈ U → (u.1.1 : Site) ∈ W) →
        IsFermSupportedOn W (b2DysonIntegrand sys B C m recs s)) ∧
      (∀ u : MajoranaIdx K k₀, Sum.inr u ∉ U →
        b2DysonIntegrand sys B C m recs s * majorana u = majorana u * b2DysonIntegrand sys B C m recs s) ∧
      ((∀ u : MajoranaIdx K k₀, Sum.inr u ∉ U) →
        ∃ c : ℂ, b2DysonIntegrand sys B C m recs s = c • 1) := by
    intro recs s hU
    let σ := timeSortPerm s
    let recs' := fun j => recs (σ j)
    have hlen_aux : (((List.finRange m).flatMap fun j => (recs' j).2.auxModes).map fun a =>
        (Pi.single a (1 : ℂ) : MajoranaIdx T k₀ → ℂ)).length = ∑ j : Fin m, (recs' j).2.q := by
      rw [List.length_map, List.length_flatMap]
      have h1 : ∀ (l : List (Fin m)), l.Nodup →
          (l.map fun j => (recs' j).2.auxModes.length).sum = ∑ j ∈ l.toFinset, (recs' j).2.q := fun l => by
        induction l with
        | nil => intro _; simp
        | cons a tl iht =>
          intro hnd; rcases List.nodup_cons.mp hnd with ⟨hat, hndt⟩
          rw [List.map_cons, List.sum_cons, List.toFinset_cons,
            Finset.sum_insert (show a ∉ tl.toFinset from fun h => hat (List.mem_toFinset.mp h)), iht hndt]
          congr 1
          unfold InsRec.auxModes InsRec.q
          rw [List.length_map, List.length_finRange]
      rw [h1 _ (List.nodup_finRange m)]; congr 1; ext j; simp
    by_cases hEv : Even (∑ j : Fin m, (recs' j).2.q)
    · have hEv_p : Even (∑ j : Fin m, (recs' j).2.p) := by
        have hsum_ev : Even (∑ j : Fin m, ((recs' j).2.p + (recs' j).2.q)) := by
          have h1 : ∀ (S : Finset (Fin m)), Even (∑ j ∈ S, ((recs' j).2.p + (recs' j).2.q)) := fun S => by
            induction S using Finset.induction_on with
            | empty => exact Even.zero
            | insert a tl ha iht => rw [Finset.sum_insert ha]; exact (recs' a).2.p_add_q_even.add iht
          exact h1 Finset.univ
        rw [Finset.sum_add_distrib] at hsum_ev
        rcases hsum_ev with ⟨c, hc⟩; rcases hEv with ⟨d, hd⟩; exact ⟨c - d, by omega⟩
      have hpar_fold : ∀ (l : List (Fin m)),
          parityOp * l.foldr (fun j acc => (recs' j).2.physOp * acc) 1 =
          ((-1 : ℂ) ^ (l.map fun j => (recs' j).2.p).sum) •
            (l.foldr (fun j acc => (recs' j).2.physOp * acc) 1 * parityOp) := fun l => by
        induction l with
        | nil => simp
        | cons j js ihj =>
          simp only [List.foldr_cons, List.map_cons, List.sum_cons, pow_add]
          have h1 : parityOp * (recs' j).2.physOp = ((-1 : ℂ) ^ (recs' j).2.p) • ((recs' j).2.physOp * parityOp) := by
            have hconj := parityOp_conj_monomial (recs' j).2.2.1.1
            have hsq : (parityOp (Λ := K) (k₀ := k₀)) * parityOp = 1 := by
              ext σ τ
              simp only [Matrix.mul_apply, parityOp, Matrix.one_apply, mul_ite, mul_zero, ite_mul, zero_mul]
              rw [Finset.sum_ite_eq' Finset.univ τ]
              simp only [Finset.mem_univ, ↓reduceIte]
              split_ifs with h
              · subst h; rw [← Finset.prod_mul_distrib]
                exact Finset.prod_eq_one fun p _ => by split_ifs <;> norm_num
              · rfl
            unfold InsRec.physOp
            calc parityOp * majoranaMonomial (recs' j).2.2.1.1
                = (parityOp * majoranaMonomial (recs' j).2.2.1.1 * parityOp) * parityOp := by rw [Matrix.mul_assoc, hsq, Matrix.mul_one]
              _ = ((-1 : ℂ) ^ (recs' j).2.p) • (majoranaMonomial (recs' j).2.2.1.1 * parityOp) := by
                rw [hconj, Matrix.smul_mul]; rfl
          rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.mul_assoc, ihj, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      have hsum_fr : ((List.finRange m).map fun j => (recs' j).2.p).sum = ∑ j : Fin m, (recs' j).2.p := by
        have h1 : ∀ (l : List (Fin m)), l.Nodup → (l.map fun j => (recs' j).2.p).sum = ∑ j ∈ l.toFinset, (recs' j).2.p := fun l => by
          induction l with
          | nil => intro _; simp
          | cons a tl iht =>
            intro hnd; rcases List.nodup_cons.mp hnd with ⟨hat, hndt⟩
            simp only [List.map_cons, List.sum_cons, List.toFinset_cons, iht hndt,
              Finset.sum_insert (show a ∉ tl.toFinset from fun h => hat (List.mem_toFinset.mp h))]
        rw [h1 _ (List.nodup_finRange m)]; congr 1; ext j; simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold IsParityEven b2DysonIntegrand
        rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
        rw [hpar_fold, hsum_fr, hEv_p.neg_one_pow, one_smul]
      · intro W hW
        unfold b2DysonIntegrand
        refine Submodule.smul_mem _ _ ?_
        have hgen : ∀ (l : List (Fin m)), IsFermSupportedOn W (l.foldr (fun j acc => (recs' j).2.physOp * acc) 1) := fun l => by
          induction l with
          | nil =>
            have h1 : (1 : ClOp K k₀) = majoranaMonomial (∅ : Finset (MajoranaIdx K k₀)) := by simp [majoranaMonomial, majoranaOrderedList]
            rw [List.foldr_nil, h1]
            exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr (Finset.empty_subset _))))
          | cons j js ihj =>
            refine isFermSupportedOn_mul ?_ ihj
            refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr ?_)))
            intro u hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW u (hU (σ j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)))⟩
        exact hgen (List.finRange m)
      · intro u hu
        unfold b2DysonIntegrand
        rw [Matrix.smul_mul, Matrix.mul_smul]; congr 1
        have hcomm_fold : ∀ (l : List (Fin m)),
            l.foldr (fun j acc => (recs' j).2.physOp * acc) 1 * majorana u =
            ((-1 : ℂ) ^ (l.map fun j => (recs' j).2.p).sum) •
              (majorana u * l.foldr (fun j acc => (recs' j).2.physOp * acc) 1) := fun l => by
          induction l with
          | nil => simp
          | cons j js ihj =>
            simp only [List.foldr_cons, List.map_cons, List.sum_cons, pow_add, Matrix.mul_assoc]
            have hunot : u ∉ (recs' j).2.2.1.1 := fun hmem =>
              hu (hU (σ j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem)))
            have hcm : (recs' j).2.physOp * majorana u = ((-1 : ℂ) ^ (recs' j).2.p) • (majorana u * (recs' j).2.physOp) :=
              majoranaMonomial_comm_of_notMem (recs' j).2.2.1.1 u hunot
            rw [ihj, Matrix.mul_smul, ← Matrix.mul_assoc, hcm,
              Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm]
        rw [hcomm_fold, hsum_fr, hEv_p.neg_one_pow, one_smul]
      · intro hnoU
        have hall_empty : ∀ j : Fin m, (recs' j).2.physOp = 1 := fun j => by
          have hemp : (recs' j).2.2.1.1 = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
            exact hnoU u (hU (σ j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)))
          simp [InsRec.physOp, hemp, majoranaMonomial, majoranaOrderedList]
        have hfold1 : (List.finRange m).foldr (fun j acc => (recs' j).2.physOp * acc) 1 = 1 := by
          have h1 : ∀ (l : List (Fin m)), l.foldr (fun j acc => (recs' j).2.physOp * acc) 1 = 1 := fun l => by
            induction l with | nil => rfl | cons j js ihj => simp [hall_empty j, ihj]
          exact h1 (List.finRange m)
        exact ⟨_, by unfold b2DysonIntegrand; dsimp only; rw [hfold1]⟩
    · have hOdd : Odd (∑ j : Fin m, (recs' j).2.q) := Nat.not_even_iff_odd.mp hEv
      have h0 : b2DysonIntegrand sys B C m recs s = 0 := by
        unfold b2DysonIntegrand; dsimp only
        rw [pfaffianList_odd_zero C _ _ hlen_aux hOdd]; simp
      rw [h0]
      refine ⟨by simp [IsParityEven], fun W _ => Submodule.zero_mem _, fun _ _ => by simp, fun _ => ⟨0, by simp⟩⟩
  -- Lift all four properties from the integrand to the finite sum and Bochner integral!
  have hint : MeasureTheory.IntegrableOn
      (fun s : Fin m → ℝ => ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
          ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ U),
        b2DysonIntegrand sys B C m recs s)
      (symDysonCube β m) MeasureTheory.volume :=
    integrable_finset_sum' _ fun recs _ => b2DysonIntegrand_integrableOn (β := β) sys B C m recs
  -- Linear functional trick: `IsParityEven`, `IsFermSupportedOn W`, commutation with `majorana u`, and scalar-multiple
  -- are all closed linear subspaces of `ClOp K k₀` (characterized by vanishing of continuous linear maps)!
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Parity-even: `commP M := parityOp * M - M * parityOp = 0`
    let commP : ClOp K k₀ →L[ℝ] ClOp K k₀ := LinearMap.toContinuousLinearMap
      { toFun := fun M => parityOp * M - M * parityOp
        map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]; abel
        map_smul' := fun r X => by simp [Complex.real_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub] }
    have h0 : commP (∫ s in symDysonCube β m,
        ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
          ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ U), b2DysonIntegrand sys B C m recs s) = 0 := by
      rw [← commP.integral_comp_comm hint]
      have hfn0 : ∀ s, commP (∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
          ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ U), b2DysonIntegrand sys B C m recs s) = 0 := fun s => by
        rw [map_sum]; exact Finset.sum_eq_zero fun recs hrecs =>
          sub_eq_zero.mpr (hrec_props recs s (Finset.mem_filter.mp hrecs).2).1
      simp [hfn0]
    unfold IsParityEven b2ZTerm
    rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
    exact sub_eq_zero.mp h0
  · -- Mode-locality: `IsFermSupportedOn W X` iff `((majoranaMonomial I)ᴴ * X).trace = 0` for all `I ⊄ modesOf K k₀ W`!
    intro W hW
    have hchar : ∀ X : ClOp K k₀,
        (∀ I : Finset (MajoranaIdx K k₀), ¬ I ⊆ modesOf K k₀ W → ((majoranaMonomial I)ᴴ * X).trace = 0) →
        IsFermSupportedOn W X := fun X hX => by
      rw [clOp_monomial_expansion X]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun I _ => ?_)
      by_cases hI : I ⊆ modesOf K k₀ W
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr hI))))
      · rw [hX I hI, zero_smul]; exact Submodule.zero_mem _
    have htr0_of_supp : ∀ (X : ClOp K k₀) (I : Finset (MajoranaIdx K k₀)),
        IsFermSupportedOn W X → ¬ I ⊆ modesOf K k₀ W → ((majoranaMonomial I)ᴴ * X).trace = 0 := by
      intro X I hX hnot
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
      · intro M hM
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hM) with ⟨J, hJ, rfl⟩
        rw [majoranaMonomial_trace_ortho, if_neg (fun h : I = J => hnot (h.symm ▸ Finset.mem_powerset.mp hJ))]
      · simp
      · intro A B _ _ hA hB; rw [Matrix.mul_add, Matrix.trace_add, hA, hB, add_zero]
      · intro c A _ hA; rw [Matrix.mul_smul, Matrix.trace_smul, hA, smul_zero]
    unfold b2ZTerm
    refine Submodule.smul_mem _ _ (hchar _ fun I hI => ?_)
    let trI : ClOp K k₀ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun M => ((majoranaMonomial I)ᴴ * M).trace
        map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun r X => by simp [Complex.real_smul, Matrix.mul_smul, Matrix.trace_smul] }
    change trI (∫ s in symDysonCube β m, _) = 0
    rw [← trI.integral_comp_comm hint]
    have hfn0 : ∀ s, trI (∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
        ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ U), b2DysonIntegrand sys B C m recs s) = 0 := fun s => by
      rw [map_sum]; exact Finset.sum_eq_zero fun recs hrecs =>
        htr0_of_supp _ I ((hrec_props recs s (Finset.mem_filter.mp hrecs).2).2.1 W hW) hI
    simp [hfn0]
  · -- Commutation with `majorana u` (`Sum.inr u ∉ U`)
    intro u hu
    let commU : ClOp K k₀ →L[ℝ] ClOp K k₀ := LinearMap.toContinuousLinearMap
      { toFun := fun M => M * majorana u - majorana u * M
        map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]; abel
        map_smul' := fun r X => by simp [Complex.real_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub] }
    have h0 : commU (∫ s in symDysonCube β m,
        ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
          ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ U), b2DysonIntegrand sys B C m recs s) = 0 := by
      rw [← commU.integral_comp_comm hint]
      have hfn0 : ∀ s, commU (∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
          ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ U), b2DysonIntegrand sys B C m recs s) = 0 := fun s => by
        rw [map_sum]; exact Finset.sum_eq_zero fun recs hrecs =>
          sub_eq_zero.mpr ((hrec_props recs s (Finset.mem_filter.mp hrecs).2).2.2.1 u hu)
      simp [hfn0]
    unfold b2ZTerm
    rw [Matrix.smul_mul, Matrix.mul_smul]; congr 1
    exact sub_eq_zero.mp h0
  · -- Scalar reduction when no `Sum.inr u ∈ U`
    intro hnoU
    have hcomm_all : ∀ u : MajoranaIdx K k₀,
        b2ZTerm (β := β) sys B C U m * majorana u = majorana u * b2ZTerm (β := β) sys B C U m := fun u => by
      -- Already proved above! Reuse `commU` directly:
      let commU : ClOp K k₀ →L[ℝ] ClOp K k₀ := LinearMap.toContinuousLinearMap
        { toFun := fun M => M * majorana u - majorana u * M
          map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]; abel
          map_smul' := fun r X => by simp [Complex.real_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub] }
      have h0 : commU (∫ s in symDysonCube β m,
          ∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
            ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ U), b2DysonIntegrand sys B C m recs s) = 0 := by
        rw [← commU.integral_comp_comm hint]
        have hfn0 : ∀ s, commU (∑ recs ∈ (Finset.univ.filter fun recs : Fin m → Σ x : T, InsRec T K k₀ r x =>
            ∀ j : Fin m, (recs j).2.labels (recs j).1 ⊆ U), b2DysonIntegrand sys B C m recs s) = 0 := fun s => by
          rw [map_sum]; exact Finset.sum_eq_zero fun recs hrecs =>
            sub_eq_zero.mpr ((hrec_props recs s (Finset.mem_filter.mp hrecs).2).2.2.1 u (hnoU u))
        simp [hfn0]
      unfold b2ZTerm; rw [Matrix.smul_mul, Matrix.mul_smul]; congr 1; exact sub_eq_zero.mp h0
    exact ⟨_, clOp_center_eq_smul_one hcomm_all⟩

/-- Disjoint commutation: `Disjoint P V → b2KactTerm P m₁ * b2ZTerm V m₂ = b2ZTerm V m₂ * b2KactTerm P m₁`. -/
lemma b2KactTerm_comm_b2ZTerm
    {T K : Finset Site} {k₀ r : ℕ} {β J_ham lam : ℝ}
    (sys : QuadraticMajoranaHam T k₀ r J_ham lam)
    (B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ)
    (C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
    {P V : Finset (B2Label T K k₀)} (hdisj : Disjoint P V) (m₁ m₂ : ℕ) :
    b2KactTerm (β := β) sys B C P m₁ * b2ZTerm (β := β) sys B C V m₂ =
      b2ZTerm (β := β) sys B C V m₂ * b2KactTerm (β := β) sys B C P m₁ := by
  by_cases hm₁ : m₁ = 0
  · simp [b2KactTerm, hm₁]
  · -- Every generator `majorana u` appearing in `b2KactTerm P m₁` has `Sum.inr u ∈ P`, hence `Sum.inr u ∉ V`,
    -- so `b2ZTerm V m₂` commutes with EVERY `majorana u` with `Sum.inr u ∈ P` (by `b2ZTerm_parity_and_locality`)!
    have hZ_comm_u : ∀ u : MajoranaIdx K k₀, Sum.inr u ∈ P →
        b2ZTerm (β := β) sys B C V m₂ * majorana u = majorana u * b2ZTerm (β := β) sys B C V m₂ := fun u hu =>
      (b2ZTerm_parity_and_locality (β := β) sys B C V m₂).2.2.1 u (Finset.disjoint_left.mp hdisj hu)
    have hZ_comm_J : ∀ J : Finset (MajoranaIdx K k₀), (∀ u ∈ J, Sum.inr u ∈ P) →
        majoranaMonomial J * b2ZTerm (β := β) sys B C V m₂ =
          b2ZTerm (β := β) sys B C V m₂ * majoranaMonomial J := by
      intro J hJ
      have hlist : ∀ (l : List (MajoranaIdx K k₀)), (∀ u ∈ l, Sum.inr u ∈ P) →
          l.foldr (fun u acc => majorana u * acc) 1 * b2ZTerm (β := β) sys B C V m₂ =
          b2ZTerm (β := β) sys B C V m₂ * l.foldr (fun u acc => majorana u * acc) 1 := fun l => by
        induction l with
        | nil => intro _; simp
        | cons u tl iht =>
          intro hl
          simp only [List.foldr_cons, Matrix.mul_assoc]
          rw [iht (fun v hv => hl v (List.mem_cons_of_mem _ hv)), ← Matrix.mul_assoc,
            ← hZ_comm_u u (hl u List.mem_cons_self), Matrix.mul_assoc]
      exact hlist (majoranaOrderedList J) fun u hu => hJ u (mol_mem.mp hu)
    let commZ : ClOp K k₀ →L[ℝ] ClOp K k₀ := LinearMap.toContinuousLinearMap
      { toFun := fun M => M * b2ZTerm (β := β) sys B C V m₂ - b2ZTerm (β := β) sys B C V m₂ * M
        map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]; abel
        map_smul' := fun r X => by simp [Complex.real_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub] }
    have hint : MeasureTheory.IntegrableOn
        (fun s : Fin m₁ → ℝ => ∑ recs ∈ (Finset.univ.filter fun recs : Fin m₁ → Σ x : T, InsRec T K k₀ r x =>
            recsLabelUnion recs = P), b2TreeIntegrand sys B C m₁ recs s)
        (symDysonCube β m₁) MeasureTheory.volume :=
      integrable_finset_sum' _ fun recs _ => b2TreeIntegrand_integrableOn (β := β) sys B C m₁ recs
    have h0 : commZ (∫ s in symDysonCube β m₁,
        ∑ recs ∈ (Finset.univ.filter fun recs : Fin m₁ → Σ x : T, InsRec T K k₀ r x =>
          recsLabelUnion recs = P), b2TreeIntegrand sys B C m₁ recs s) = 0 := by
      rw [← commZ.integral_comp_comm hint]
      have hfn0 : ∀ s, commZ (∑ recs ∈ (Finset.univ.filter fun recs : Fin m₁ → Σ x : T, InsRec T K k₀ r x =>
          recsLabelUnion recs = P), b2TreeIntegrand sys B C m₁ recs s) = 0 := fun s => by
        rw [map_sum]
        refine Finset.sum_eq_zero fun recs hrecs => ?_
        have hP := (Finset.mem_filter.mp hrecs).2
        change b2TreeIntegrand sys B C m₁ recs s * b2ZTerm (β := β) sys B C V m₂ -
          b2ZTerm (β := β) sys B C V m₂ * b2TreeIntegrand sys B C m₁ recs s = 0
        rw [sub_eq_zero]
        unfold b2TreeIntegrand
        rw [Matrix.smul_mul, Matrix.mul_smul]; congr 1
        have hfold_comm : ∀ (l : List (Fin m₁)),
            l.foldr (fun j acc => (recs (timeSortPerm s j)).2.physOp * acc) 1 * b2ZTerm (β := β) sys B C V m₂ =
            b2ZTerm (β := β) sys B C V m₂ * l.foldr (fun j acc => (recs (timeSortPerm s j)).2.physOp * acc) 1 := fun l => by
          induction l with
          | nil => simp
          | cons j js ihj =>
            simp only [List.foldr_cons, Matrix.mul_assoc, ihj]
            have hcm : (recs (timeSortPerm s j)).2.physOp * b2ZTerm (β := β) sys B C V m₂ =
                b2ZTerm (β := β) sys B C V m₂ * (recs (timeSortPerm s j)).2.physOp :=
              hZ_comm_J (recs (timeSortPerm s j)).2.2.1.1 (fun u hu => hP ▸ Finset.mem_biUnion.mpr
                ⟨timeSortPerm s j, Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)⟩)
            rw [← Matrix.mul_assoc, hcm, Matrix.mul_assoc]
        exact hfold_comm (List.finRange m₁)
      simp [hfn0]
    unfold b2KactTerm; rw [if_neg hm₁, Matrix.smul_mul, Matrix.mul_smul]; congr 1
    exact sub_eq_zero.mp h0


end PerturbedThermalTriviality
