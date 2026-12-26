-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.B2_PolymerTreeBound
public import PerturbedThermalTriviality.Proofs.B2_PolymerSplit
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

set_option synthInstance.maxSize 4096

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder ContDiff

attribute [local instance] Classical.propDecidable

namespace PerturbedThermalTriviality

set_option maxHeartbeats 1600000 in
/-- **Exact BKAR Single-Tree / Rest-of-Forest Recursion** `(6.4)` at order `m`:
`b2ZTerm U m = b2ZTerm (U.erase w) m + ∑_{P ⊆ U, w ∈ P} ∑_{k = 0}^m b2KactTerm P k * b2ZTerm (U \ P) (m - k)`. -/
theorem b2ZTerm_bkar_recursion
    (hBKAR : AbdesselamRivasseau1995BKAR)
    {T K : Finset Site} {k₀ r : ℕ} {β J_ham lam : ℝ}
    (sys : QuadraticMajoranaHam T k₀ r J_ham lam)
    (B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ)
    (C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
    (U : Finset (B2Label T K k₀)) (w : B2Label T K k₀) (hw : w ∈ U) (m : ℕ) :
    b2ZTerm (β := β) sys B C U m =
      b2ZTerm (β := β) sys B C (U.erase w) m +
      ∑ P ∈ U.powerset.filter (fun P => w ∈ P),
        ∑ k ∈ Finset.range (m + 1),
          b2KactTerm (β := β) sys B C P k * b2ZTerm (β := β) sys B C (U \ P) (m - k) := by
  cases m with
  | zero =>
    rw [b2ZTerm_zero, b2ZTerm_zero]
    have h0 : ∀ P ∈ U.powerset.filter (fun P => w ∈ P),
        ∑ k ∈ Finset.range 1, b2KactTerm (β := β) sys B C P k * b2ZTerm (β := β) sys B C (U \ P) (0 - k) = 0 := by
      intro P _; simp [b2KactTerm]
    rw [Finset.sum_eq_zero h0, add_zero]
  | succ m' =>
    set m := m' + 1
    let Ins := Σ x : T, InsRec T K k₀ r x
    -- Split `recs` (with `labels ⊆ U`) into `w ∉ recsLabelUnion recs` and `w ∈ recsLabelUnion recs`!
    let R_U := (Finset.univ : Finset (Fin m → Ins)).filter fun recs => ∀ j, (recs j).2.labels (recs j).1 ⊆ U
    let R_no := (Finset.univ : Finset (Fin m → Ins)).filter fun recs => ∀ j, (recs j).2.labels (recs j).1 ⊆ U.erase w
    let R_yes := R_U.filter fun recs => w ∈ recsLabelUnion recs
    have hR_part : R_U = R_no ∪ R_yes := by
      ext recs; simp only [R_U, R_no, R_yes, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hU
        by_cases hwin : w ∈ recsLabelUnion recs
        · exact Or.inr ⟨hU, hwin⟩
        · refine Or.inl fun j z hz => Finset.mem_erase.mpr ⟨fun hzw => hwin (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hzw ▸ hz⟩), hU j hz⟩
      · rintro (hno | ⟨hU, _⟩)
        · exact fun j z hz => Finset.erase_subset w U (hno j hz)
        · exact hU
    have hR_disj : Disjoint R_no R_yes := by
      rw [Finset.disjoint_left]; intro recs hno hyes
      rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hyes).2 with ⟨j, _, hjw⟩
      exact (Finset.mem_erase.mp ((Finset.mem_filter.mp hno).2 j hjw)).1 rfl
    have hsplit_Z : b2ZTerm (β := β) sys B C U m =
        b2ZTerm (β := β) sys B C (U.erase w) m +
        (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) •
          ∫ s in symDysonCube β m, ∑ recs ∈ R_yes, b2DysonIntegrand sys B C m recs s := by
      have hsum_eq : ∀ s : Fin m → ℝ,
          (∑ recs ∈ R_U, b2DysonIntegrand sys B C m recs s) =
          (∑ recs ∈ R_no, b2DysonIntegrand sys B C m recs s) +
          (∑ recs ∈ R_yes, b2DysonIntegrand sys B C m recs s) := fun s => by
        rw [hR_part, Finset.sum_union hR_disj]
      unfold b2ZTerm
      have hInt :
          (∫ s in symDysonCube β m, ∑ recs ∈ R_U, b2DysonIntegrand sys B C m recs s) =
          (∫ s in symDysonCube β m, ∑ recs ∈ R_no, b2DysonIntegrand sys B C m recs s) +
          (∫ s in symDysonCube β m, ∑ recs ∈ R_yes, b2DysonIntegrand sys B C m recs s) := by
        simp_rw [hsum_eq]
        exact MeasureTheory.integral_add
          (integrable_finset_sum' _ fun recs _ => b2DysonIntegrand_integrableOn (β := β) sys B C m recs)
          (integrable_finset_sum' _ fun recs _ => b2DysonIntegrand_integrableOn (β := β) sys B C m recs)
      change (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) • (∫ s in symDysonCube β m, ∑ recs ∈ R_U, b2DysonIntegrand sys B C m recs s) =
        (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) • (∫ s in symDysonCube β m, ∑ recs ∈ R_no, b2DysonIntegrand sys B C m recs s) +
        (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) • (∫ s in symDysonCube β m, ∑ recs ∈ R_yes, b2DysonIntegrand sys B C m recs s)
      rw [hInt, smul_add]
    rw [hsplit_Z]; congr 1
    -- Now prove the key pointwise-a.e. identity on `symDysonCube β m` (for injective `s`):
    -- `∑ recs ∈ R_yes, b2DysonIntegrand m recs s =`
    -- `  ∑ P ∈ U.powerset.filter (w ∈ ·), ∑ k ∈ Icc 1 m, ∑ S ∈ univ.powersetCard k,`
    -- `    (∑ recs₁ : union = P, b2TreeIntegrand k recs₁ (s ∘ eS)) * (∑ recs₂ : labels ⊆ U \ P, b2DysonIntegrand (m-k) recs₂ (s ∘ eSc))`!
    have hpt_factor : ∀ s : Fin m → ℝ, Function.Injective s →
        (∑ recs ∈ R_yes, b2DysonIntegrand sys B C m recs s) =
        ∑ P ∈ U.powerset.filter (fun P => w ∈ P),
          ∑ k ∈ Finset.Icc 1 m,
            ∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard k).attach,
              let hSc : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
              let eS : Fin k ≃o S.1 := S.1.orderIsoOfFin hSc
              let eSc : Fin (m - k) ≃o (S.1ᶜ : Finset (Fin m)) := S.1ᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hSc])
              (∑ recs₁ ∈ (Finset.univ.filter fun recs₁ : Fin k → Ins => recsLabelUnion recs₁ = P),
                b2TreeIntegrand sys B C k recs₁ (fun j => s (eS j).1)) *
              (∑ recs₂ ∈ (Finset.univ.filter fun recs₂ : Fin (m - k) → Ins => ∀ j, (recs₂ j).2.labels (recs₂ j).1 ⊆ U \ P),
                b2DysonIntegrand sys B C (m - k) recs₂ (fun j => s (eSc j).1)) := by
      intro s hs_inj
      let σ := timeSortPerm s
      -- Expand LHS over `(recs ∈ R_yes, ℱ acyclic on Fin q(recs))` using `bkar_pfaffianSingle_scalar hBKAR`!
      have hLHS_exp : ∀ recs ∈ R_yes,
          b2DysonIntegrand sys B C m recs s =
          let G := ovGraph recs
          let q := Fintype.card G.ConnectedComponent
          let eComp : G.ConnectedComponent ≃ Fin q := Fintype.equivFin G.ConnectedComponent
          let L_tag : List (Fin q × MajoranaIdx T k₀) :=
            (List.finRange m).flatMap fun j => (recs (σ j)).2.auxModes.map fun a => (eComp (G.connectedComponentMk (σ j)), a)
          ∑ ℱ ∈ (Finset.univ.filter fun H : SimpleGraph (Fin q) => H.IsAcyclic),
            (interSign (fun j => recs (σ j)) *
              (∏ j : Fin m, (recs (σ j)).2.coeff sys B (recs (σ j)).1 (s (σ j))) *
              ∫ x in Set.univ.pi (fun _ : Sym2 (Fin q) => Set.Icc (0 : ℝ) 1),
                iterEdgeDeriv ℱ.edgeFinset.toList (pfaffianSingle C L_tag) (bkarGramMatrix ℱ x)) •
            ((List.finRange m).foldr (fun j acc => (recs (σ j)).2.physOp * acc) 1) := by
        intro recs _
        let G := ovGraph recs
        let q := Fintype.card G.ConnectedComponent
        let eComp : G.ConnectedComponent ≃ Fin q := Fintype.equivFin G.ConnectedComponent
        let L_tag : List (Fin q × MajoranaIdx T k₀) :=
          (List.finRange m).flatMap fun j => (recs (σ j)).2.auxModes.map fun a => (eComp (G.connectedComponentMk (σ j)), a)
        have hpf1 : pfaffianList C (((List.finRange m).flatMap fun j => (recs (σ j)).2.auxModes).map fun a => Pi.single a (1 : ℂ)) =
            pfaffianSingle C L_tag (fun _ _ => 1) := by
          unfold pfaffianSingle
          have hL_snd : L_tag.map Prod.snd = (List.finRange m).flatMap fun j => (recs (σ j)).2.auxModes := by
            simp [L_tag, List.map_flatMap, List.map_map, Function.comp_def]
          have hlen1 : (((List.finRange m).flatMap fun j => (recs (σ j)).2.auxModes).map fun a => (Pi.single a (1 : ℂ) : MajoranaIdx T k₀ → ℂ)).length = L_tag.length := by
            rw [List.length_map, ← hL_snd, List.length_map]
          have hlen2 : (L_tag.map fun p => (Pi.single p (1 : ℂ) : Fin q × MajoranaIdx T k₀ → ℂ)).length = L_tag.length :=
            List.length_map _
          refine pfaffianList_congr_gram C (fun p₁ p₂ : Fin q × MajoranaIdx T k₀ => ((1 : ℝ) : ℂ) * C p₁.2 p₂.2)
            L_tag.length _ _ hlen1 hlen2 fun i j hi hj => ?_
          have hsnd : ∀ k (hk : k < L_tag.length),
              ((List.finRange m).flatMap fun j => (recs (σ j)).2.auxModes)[k]'(by rw [← hL_snd, List.length_map]; exact hk) = (L_tag[k]'hk).2 := by
            intro k hk
            have hk1 : k < (L_tag.map Prod.snd).length := by rw [List.length_map]; exact hk
            have hk2 : k < ((List.finRange m).flatMap fun j => (recs (σ j)).2.auxModes).length := by rw [← hL_snd]; exact hk1
            have := congrArg (fun l => l[k]?) hL_snd
            rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2, List.getElem_map] at this
            exact (Option.some.inj this).symm
          simp only [List.getElem_map, hsnd i hi, hsnd j hj, dotProduct, Matrix.mulVec, Pi.single_apply,
            ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.ofReal_one]
        unfold b2DysonIntegrand; dsimp only
        rw [hpf1, bkar_pfaffianSingle_scalar hBKAR C L_tag, Finset.mul_sum, Finset.sum_smul]
      -- Expand RHS similarly over `(P, k, S, recs₁, recs₂, τ₁ tree on Fin q₁, ℱ₂ acyclic on Fin q₂)`!
      -- Define the exact bijection between:
      --   `LHS_Dom := Σ recs : {r // r ∈ R_yes}, {ℱ : SimpleGraph (Fin (Fintype.card (ovGraph recs.1).ConnectedComponent)) // ℱ.IsAcyclic}`
      -- and
      --   `RHS_Dom := Σ P : {P ∈ U.powerset.filter (w ∈ ·)}, Σ k : {k ∈ Finset.Icc 1 m}, Σ S : {S ∈ Finset.univ.powersetCard k.1},`
      --               `Σ recs₁ : {r₁ : Fin k.1 → Ins // recsLabelUnion r₁ = P.1},`
      --               `Σ recs₂ : {r₂ : Fin (m - k.1) → Ins // ∀ j, (r₂ j).2.labels (r₂ j).1 ⊆ U \ P.1},`
      --               `{τ₁ // τ₁.IsTree} × {ℱ₂ // ℱ₂.IsAcyclic}`!
      -- Step 1: For any `recs ∈ R_yes`, there is a UNIQUE overlap component `c_w(recs)` containing all `j` with `w ∈ labels j`!
      have hex_cw : ∀ recs ∈ R_yes,
          ∃ c_w : Fin (Fintype.card (ovGraph recs).ConnectedComponent),
            ∀ j : Fin m, w ∈ (recs j).2.labels (recs j).1 →
              Fintype.equivFin (ovGraph recs).ConnectedComponent ((ovGraph recs).connectedComponentMk j) = c_w := by
        intro recs hrecs
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hrecs).2 with ⟨j₀, _, hj₀⟩
        refine ⟨Fintype.equivFin (ovGraph recs).ConnectedComponent ((ovGraph recs).connectedComponentMk j₀), fun j hj => ?_⟩
        congr 1; apply SimpleGraph.ConnectedComponent.sound
        by_cases hjj : j = j₀
        · subst hjj; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable ⟨hjj, Finset.not_disjoint_iff.mpr ⟨w, hj, hj₀⟩⟩
      -- Step 2: For any `S ⊆ Fin m` (`|S| = k ∈ [1, m]`), `recs₁` (`union = P`), `recs₂` (`labels ⊆ U \ P`),
      -- `τ₁` (tree on `Fin q₁`), `ℱ₂` (acyclic on `Fin q₂`), merge them into `(recs, ℱ)` and prove the
      -- EXACT summand equality using `iterEdgeDeriv_comp_linear_fixed`, `block_split_dyson_pfaffian`,
      -- `iterEdgeDeriv_prod_disjoint`, and `bkar_cube_integral_factor`!
      have hmerge_eq := b2_merge_components_factor sys B C U w m s hs_inj
      -- Step 3: Now establish the exact bijection between `(recs ∈ R_yes, ℱ acyclic)` and `(P, k, S, recs₁, recs₂, τ₁, ℱ₂)`!
      -- Expand LHS via `hLHS_exp` and RHS via `bkar_pfaffianSingle_scalar hBKAR` on `recs₂`!
      rw [Finset.sum_congr rfl hLHS_exp]
      -- Simplify RHS: expand `b2TreeIntegrand` and `b2DysonIntegrand` (via `bkar_pfaffianSingle_scalar` on `recs₂`)!
      let LHS_Dom := Σ recs : {r : Fin m → Ins // r ∈ R_yes},
        {ℱ : SimpleGraph (Fin (Fintype.card (ovGraph recs.1).ConnectedComponent)) // ℱ.IsAcyclic}
      let RHS_Dom := Σ P : {P : Finset (B2Label T K k₀) // P ∈ U.powerset.filter (fun P => w ∈ P)},
        Σ k : {k : ℕ // k ∈ Finset.Icc 1 m},
        Σ S : {S : Finset (Fin m) // S ∈ (Finset.univ : Finset (Fin m)).powersetCard k.1},
        Σ recs₁ : {r₁ : Fin k.1 → Ins // recsLabelUnion r₁ = P.1},
        Σ recs₂ : {r₂ : Fin (m - k.1) → Ins // ∀ j, (r₂ j).2.labels (r₂ j).1 ⊆ U \ P.1},
          {τ₁ : SimpleGraph (Fin (Fintype.card (ovGraph recs₁.1).ConnectedComponent)) // τ₁.IsTree} ×
          {ℱ₂ : SimpleGraph (Fin (Fintype.card (ovGraph recs₂.1).ConnectedComponent)) // ℱ₂.IsAcyclic}
      -- Map `RHS_Dom → LHS_Dom` using `hmerge_eq`!
      let mergeMap : RHS_Dom → LHS_Dom := fun ⟨⟨P, hP⟩, ⟨k, hk⟩, ⟨S, hS⟩, ⟨recs₁, hrec1⟩, ⟨recs₂, hrec2⟩, ⟨⟨τ₁, hτ₁⟩, ⟨ℱ₂, hℱ₂⟩⟩⟩ =>
        have hPU : P ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
        have hwP : w ∈ P := (Finset.mem_filter.mp hP).2
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
        have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
        let eS : Fin k ≃o S := S.orderIsoOfFin hSc
        let eSc : Fin (m - k) ≃o (Sᶜ : Finset (Fin m)) := Sᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hSc])
        let recs : Fin m → Ins := fun a =>
          if h : a ∈ S then recs₁ (eS.symm ⟨a, h⟩) else recs₂ (eSc.symm ⟨a, Finset.mem_compl.mpr h⟩)
        have hrecs_yes : recs ∈ R_yes := by
          have hrec1_eq : recsLabelUnion recs₁ = P := hrec1
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩, ?_⟩
          · by_cases ha : a ∈ S
            · have hrecs_a : recs a = recs₁ (eS.symm ⟨a, ha⟩) := dif_pos ha
              rw [hrecs_a]
              have haP : (recs₁ (eS.symm ⟨a, ha⟩)).2.labels (recs₁ (eS.symm ⟨a, ha⟩)).1 ⊆ P := by
                rw [← hrec1_eq]
                exact Finset.subset_biUnion_of_mem (fun j => (recs₁ j).2.labels (recs₁ j).1) (Finset.mem_univ _)
              exact Finset.Subset.trans haP hPU
            · have hrecs_a : recs a = recs₂ (eSc.symm ⟨a, Finset.mem_compl.mpr ha⟩) := dif_neg ha
              rw [hrecs_a]
              exact Finset.Subset.trans (hrec2 _) Finset.sdiff_subset
          · rw [← hrec1_eq] at hwP; rcases Finset.mem_biUnion.mp hwP with ⟨j₀, _, hj₀⟩
            have hrecs_j0 : recs (eS j₀).1 = recs₁ j₀ := by dsimp only [recs]; rw [dif_pos (eS j₀).2]; simp
            exact Finset.mem_biUnion.mpr ⟨(eS j₀).1, Finset.mem_univ _, by rw [hrecs_j0]; exact hj₀⟩
        let eSplit := Classical.choose (hmerge_eq P hPU hwP k hk1 hkm S hSc eS eSc recs₁ hrec1 recs₂ hrec2)
        have hspec := Classical.choose_spec (hmerge_eq P hPU hwP k hk1 hkm S hSc eS eSc recs₁ hrec1 recs₂ hrec2)
        let ℱ : SimpleGraph (Fin (Fintype.card (ovGraph recs).ConnectedComponent)) := SimpleGraph.fromEdgeSet
          (τ₁.edgeSet.image (Sym2.map fun a => eSplit (Sum.inl a)) ∪
           ℱ₂.edgeSet.image (Sym2.map fun b => eSplit (Sum.inr b)))
        ⟨⟨recs, hrecs_yes⟩, ⟨ℱ, (hspec.2.2 τ₁ hτ₁ ℱ₂ hℱ₂).1⟩⟩
      -- Prove `mergeMap` is a BIJECTION (`Function.Bijective mergeMap`)!
      have hmerge_bij : Function.Bijective mergeMap := by
        constructor
        · -- Injective: `recs` and `ℱ` uniquely determine `C_w(ℱ)`, hence `S`, hence `k, P, recs₁, recs₂`, hence `eSplit`, hence `τ₁, ℱ₂`!
          intro x₁ x₂ heq
          rcases x₁ with ⟨⟨P₁, hP₁⟩, ⟨k₁, hk₁⟩, ⟨S₁, hS₁⟩, ⟨recs₁, hrec1⟩, ⟨recs₂, hrec2⟩, ⟨⟨τ₁, hτ₁⟩, ⟨ℱ₂, hℱ₂⟩⟩⟩
          rcases x₂ with ⟨⟨P₂, hP₂⟩, ⟨k₂, hk₂⟩, ⟨S₂, hS₂⟩, ⟨recs₁', hrec1'⟩, ⟨recs₂', hrec2'⟩, ⟨⟨τ₁', hτ₁'⟩, ⟨ℱ₂', hℱ₂'⟩⟩⟩
          have hrecs_eq : (mergeMap ⟨⟨P₁, hP₁⟩, ⟨k₁, hk₁⟩, ⟨S₁, hS₁⟩, ⟨recs₁, hrec1⟩, ⟨recs₂, hrec2⟩, ⟨⟨τ₁, hτ₁⟩, ⟨ℱ₂, hℱ₂⟩⟩⟩).1.1 =
              (mergeMap ⟨⟨P₂, hP₂⟩, ⟨k₂, hk₂⟩, ⟨S₂, hS₂⟩, ⟨recs₁', hrec1'⟩, ⟨recs₂', hrec2'⟩, ⟨⟨τ₁', hτ₁'⟩, ⟨ℱ₂', hℱ₂'⟩⟩⟩).1.1 :=
            congrArg (fun z => z.1.1) heq
          -- Recover `S₁ = S₂` from the reachability characterization in `hspec.2.2.2.1`!
          have hS_eq : S₁ = S₂ := by
            -- Both `S₁` and `S₂` equal `{a : Fin m | ∀ c_w, ... → ℱ.Reachable c_w (compOf a)}`!
            ext a
            have hchar : ∀ (P : Finset (B2Label T K k₀)) (hP : P ∈ U.powerset.filter (fun P => w ∈ P))
                (k : ℕ) (hk : k ∈ Finset.Icc 1 m) (S : Finset (Fin m)) (hS : S ∈ (Finset.univ : Finset (Fin m)).powersetCard k)
                (r₁ : Fin k → Ins) (hr1 : recsLabelUnion r₁ = P) (r₂ : Fin (m - k) → Ins) (hr2 : ∀ j, (r₂ j).2.labels (r₂ j).1 ⊆ U \ P)
                (τ : SimpleGraph _) (hτ : τ.IsTree) (F : SimpleGraph _) (hF : F.IsAcyclic),
                let res := mergeMap ⟨⟨P, hP⟩, ⟨k, hk⟩, ⟨S, hS⟩, ⟨r₁, hr1⟩, ⟨r₂, hr2⟩, ⟨⟨τ, hτ⟩, ⟨F, hF⟩⟩⟩
                a ∈ S ↔ ∀ c_w, (∀ j : Fin m, w ∈ (res.1.1 j).2.labels (res.1.1 j).1 →
                  Fintype.equivFin (ovGraph res.1.1).ConnectedComponent ((ovGraph res.1.1).connectedComponentMk j) = c_w) →
                  res.2.1.Reachable c_w (Fintype.equivFin (ovGraph res.1.1).ConnectedComponent ((ovGraph res.1.1).connectedComponentMk a)) := by
              intro P hP k hk S hS r₁ hr1 r₂ hr2 τ hτ F hF res
              let eSplit := Classical.choose (hmerge_eq P (Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1)
                (Finset.mem_filter.mp hP).2 k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
                S (Finset.mem_powersetCard.mp hS).2 (S.orderIsoOfFin (Finset.mem_powersetCard.mp hS).2)
                (Sᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2])) r₁ hr1 r₂ hr2)
              have hspec := Classical.choose_spec (hmerge_eq P (Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1)
                (Finset.mem_filter.mp hP).2 k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
                S (Finset.mem_powersetCard.mp hS).2 (S.orderIsoOfFin (Finset.mem_powersetCard.mp hS).2)
                (Sᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2])) r₁ hr1 r₂ hr2)
              rw [← (hspec.2.2 τ hτ F hF).2.1]
              let eS := S.orderIsoOfFin (Finset.mem_powersetCard.mp hS).2
              let eSc := Sᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2])
              constructor
              · intro ha
                refine ⟨Fintype.equivFin (ovGraph r₁).ConnectedComponent ((ovGraph r₁).connectedComponentMk (eS.symm ⟨a, ha⟩)), ?_⟩
                have heq_a : (eS (eS.symm ⟨a, ha⟩)).1 = a := congrArg Subtype.val (eS.apply_symm_apply ⟨a, ha⟩)
                conv_lhs => rw [← heq_a]
                exact hspec.1 (eS.symm ⟨a, ha⟩)
              · rintro ⟨c₁, hc₁⟩
                by_contra hnot
                have heq_a : (eSc (eSc.symm ⟨a, Finset.mem_compl.mpr hnot⟩)).1 = a :=
                  congrArg Subtype.val (eSc.apply_symm_apply ⟨a, Finset.mem_compl.mpr hnot⟩)
                rw [← heq_a, hspec.2.1] at hc₁
                exact Sum.inr_ne_inl (eSplit.injective hc₁)
            have hc1 := hchar P₁ hP₁ k₁ hk₁ S₁ hS₁ recs₁ hrec1 recs₂ hrec2 τ₁ hτ₁ ℱ₂ hℱ₂
            have hc2 := hchar P₂ hP₂ k₂ hk₂ S₂ hS₂ recs₁' hrec1' recs₂' hrec2' τ₁' hτ₁' ℱ₂' hℱ₂'
            dsimp only at hc1 hc2
            rw [hc1, hc2, heq]
          have hk_eq : k₁ = k₂ := by
            have h1 : S₁.card = k₁ := (Finset.mem_powersetCard.mp hS₁).2
            have h2 : S₂.card = k₂ := (Finset.mem_powersetCard.mp hS₂).2
            rw [← h1, ← h2, hS_eq]
          subst hk_eq; subst hS_eq
          have hr1_eq : recs₁ = recs₁' := by
            funext j
            let eS₁ := S₁.orderIsoOfFin (Finset.mem_powersetCard.mp hS₁).2
            have hj := congrFun hrecs_eq (eS₁ j).1
            dsimp only [mergeMap] at hj
            rw [dif_pos (eS₁ j).2, dif_pos (eS₁ j).2] at hj
            have hsymm : (S₁.orderIsoOfFin (Finset.mem_powersetCard.mp hS₁).2).symm ⟨(eS₁ j).1, (eS₁ j).2⟩ = j :=
              eS₁.symm_apply_apply j
            rwa [hsymm] at hj
          have hr2_eq : recs₂ = recs₂' := by
            funext j
            let eSc₁ := S₁ᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hS₁).2])
            have hj := congrFun hrecs_eq (eSc₁ j).1
            dsimp only [mergeMap] at hj
            rw [dif_neg (Finset.mem_compl.mp (eSc₁ j).2), dif_neg (Finset.mem_compl.mp (eSc₁ j).2)] at hj
            have hsymm : (S₁ᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hS₁).2])).symm ⟨(eSc₁ j).1, (eSc₁ j).2⟩ = j :=
              eSc₁.symm_apply_apply j
            rwa [hsymm] at hj
          have hP_eq : P₁ = P₂ := by
            have h1 : recsLabelUnion recs₁ = P₁ := hrec1
            have h2 : recsLabelUnion recs₁' = P₂ := hrec1'
            rw [← h1, ← h2, hr1_eq]
          subst hP_eq; subst hr1_eq; subst hr2_eq
          -- Now `τ₁ = τ₁'` and `ℱ₂ = ℱ₂'` follow immediately because `eSplit` is identical on both sides!
          have hℱ_eq : (mergeMap ⟨⟨P₁, hP₁⟩, ⟨k₁, hk₁⟩, ⟨S₁, hS₁⟩, ⟨recs₁, hrec1⟩, ⟨recs₂, hrec2⟩, ⟨⟨τ₁, hτ₁⟩, ⟨ℱ₂, hℱ₂⟩⟩⟩).2.1 =
              (mergeMap ⟨⟨P₁, hP₂⟩, ⟨k₁, hk₂⟩, ⟨S₁, hS₂⟩, ⟨recs₁, hrec1'⟩, ⟨recs₂, hrec2'⟩, ⟨⟨τ₁', hτ₁'⟩, ⟨ℱ₂', hℱ₂'⟩⟩⟩).2.1 := by
            have hsnd := (Sigma.ext_iff.mp heq).2
            exact congrArg Subtype.val (eq_of_heq hsnd)
          let eSplit := Classical.choose (hmerge_eq P₁ (Finset.mem_powerset.mp (Finset.mem_filter.mp hP₁).1)
            (Finset.mem_filter.mp hP₁).2 k₁ (Finset.mem_Icc.mp hk₁).1 (Finset.mem_Icc.mp hk₁).2
            S₁ (Finset.mem_powersetCard.mp hS₁).2 (S₁.orderIsoOfFin (Finset.mem_powersetCard.mp hS₁).2)
            (S₁ᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hS₁).2])) recs₁ hrec1 recs₂ hrec2)
          have hτ_eq : τ₁ = τ₁' := by
            ext a b
            have h := congrFun (congrFun (congrArg SimpleGraph.Adj hℱ_eq) (eSplit (Sum.inl a))) (eSplit (Sum.inl b))
            have h1 : ∀ (τ : SimpleGraph _) (F : SimpleGraph _),
                (SimpleGraph.fromEdgeSet (τ.edgeSet.image (Sym2.map fun x => eSplit (Sum.inl x)) ∪
                  F.edgeSet.image (Sym2.map fun y => eSplit (Sum.inr y)))).Adj (eSplit (Sum.inl a)) (eSplit (Sum.inl b)) ↔ τ.Adj a b := by
              intro τ F; rw [SimpleGraph.fromEdgeSet_adj]; constructor
              · rintro ⟨(⟨⟨u, v⟩, huv, hmap⟩ | ⟨⟨u, v⟩, _, hmap⟩), _⟩
                · simp only [Sym2.map_mk] at hmap
                  rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rw [← Sum.inl_injective (eSplit.injective h1), ← Sum.inl_injective (eSplit.injective h2)]; exact huv
                  · rw [← Sum.inl_injective (eSplit.injective h1), ← Sum.inl_injective (eSplit.injective h2)]; exact huv.symm
                · simp only [Sym2.map_mk] at hmap
                  rcases Sym2.eq_iff.mp hmap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd (eSplit.injective h1) Sum.inr_ne_inl
              · intro hadj
                exact ⟨Or.inl ⟨s(a, b), hadj, rfl⟩, fun h => τ.ne_of_adj hadj (Sum.inl_injective (eSplit.injective h))⟩
            change (SimpleGraph.fromEdgeSet _).Adj _ _ = (SimpleGraph.fromEdgeSet _).Adj _ _ at h
            rw [← h1 τ₁ ℱ₂, ← h1 τ₁' ℱ₂', h]
          have hF2_eq : ℱ₂ = ℱ₂' := by
            ext a b
            have h := congrFun (congrFun (congrArg SimpleGraph.Adj hℱ_eq) (eSplit (Sum.inr a))) (eSplit (Sum.inr b))
            have h2 : ∀ (τ : SimpleGraph _) (F : SimpleGraph _),
                (SimpleGraph.fromEdgeSet (τ.edgeSet.image (Sym2.map fun x => eSplit (Sum.inl x)) ∪
                  F.edgeSet.image (Sym2.map fun y => eSplit (Sum.inr y)))).Adj (eSplit (Sum.inr a)) (eSplit (Sum.inr b)) ↔ F.Adj a b := by
              intro τ F; rw [SimpleGraph.fromEdgeSet_adj]; constructor
              · rintro ⟨(⟨⟨u, v⟩, _, hmap⟩ | ⟨⟨u, v⟩, huv, hmap⟩), _⟩
                · simp only [Sym2.map_mk] at hmap
                  rcases Sym2.eq_iff.mp hmap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd (eSplit.injective h1) Sum.inl_ne_inr
                · simp only [Sym2.map_mk] at hmap
                  rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rw [← Sum.inr_injective (eSplit.injective h1), ← Sum.inr_injective (eSplit.injective h2)]; exact huv
                  · rw [← Sum.inr_injective (eSplit.injective h1), ← Sum.inr_injective (eSplit.injective h2)]; exact huv.symm
              · intro hadj
                exact ⟨Or.inr ⟨s(a, b), hadj, rfl⟩, fun h => F.ne_of_adj hadj (Sum.inr_injective (eSplit.injective h))⟩
            change (SimpleGraph.fromEdgeSet _).Adj _ _ = (SimpleGraph.fromEdgeSet _).Adj _ _ at h
            rw [← h2 τ₁ ℱ₂, ← h2 τ₁' ℱ₂', h]
          subst hτ_eq; subst hF2_eq; rfl
        · -- Surjective: given `(recs ∈ R_yes, ℱ acyclic)`, extract `c_w`, `C_w = {c | ℱ.Reachable c_w c}`, `S`, `P`, `recs₁`, `recs₂`, `τ₁`, `ℱ₂`!
          rintro ⟨⟨recs, hrecs⟩, ⟨ℱ, hℱ⟩⟩
          obtain ⟨c_w, hc_w⟩ := hex_cw recs hrecs
          let G := ovGraph recs
          let eComp := Fintype.equivFin G.ConnectedComponent
          let C_w : Finset (Fin (Fintype.card G.ConnectedComponent)) :=
            Finset.univ.filter fun c => ℱ.Reachable c_w c
          let S : Finset (Fin m) := Finset.univ.filter fun a => eComp (G.connectedComponentMk a) ∈ C_w
          let k : ℕ := S.card
          have hk1 : 1 ≤ k := by
            rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hrecs).2 with ⟨j₀, _, hj₀⟩
            exact Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_w j₀ hj₀ ▸ SimpleGraph.Reachable.refl (G := ℱ) c_w⟩⟩⟩
          have hkm : k ≤ m := by simpa [k] using Finset.card_le_univ S
          let eS : Fin k ≃o S := S.orderIsoOfFin rfl
          let eSc : Fin (m - k) ≃o (Sᶜ : Finset (Fin m)) := Sᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin])
          let recs₁ : Fin k → Ins := fun j => recs (eS j).1
          let recs₂ : Fin (m - k) → Ins := fun j => recs (eSc j).1
          let P : Finset (B2Label T K k₀) := recsLabelUnion recs₁
          have hPU : P ⊆ U := Finset.biUnion_subset.mpr fun j _ => (Finset.mem_filter.mp (Finset.mem_filter.mp hrecs).1).2 (eS j).1
          have hwP : w ∈ P := by
            rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hrecs).2 with ⟨j₀, _, hj₀⟩
            have hjS : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_w j₀ hj₀ ▸ SimpleGraph.Reachable.refl (G := ℱ) c_w⟩⟩
            have heq_j0 : (eS (eS.symm ⟨j₀, hjS⟩)).1 = j₀ := congrArg Subtype.val (eS.apply_symm_apply ⟨j₀, hjS⟩)
            exact Finset.mem_biUnion.mpr ⟨eS.symm ⟨j₀, hjS⟩, Finset.mem_univ _, by dsimp only [recs₁]; rw [heq_j0]; exact hj₀⟩
          have hrec2 : ∀ j : Fin (m - k), (recs₂ j).2.labels (recs₂ j).1 ⊆ U \ P := by
            intro j z hz
            rw [Finset.mem_sdiff]
            refine ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hrecs).1).2 (eSc j).1 hz, fun hzP => ?_⟩
            rcases Finset.mem_biUnion.mp hzP with ⟨i, _, hzi⟩
            -- Then `(eSc j).1` and `(eS i).1` share label `z`, so they are in the same overlap component, contradicting `eSc j ∉ S`!
            have hne : (eSc j).1 ≠ (eS i).1 := fun h => Finset.mem_compl.mp (eSc j).2 (h ▸ (eS i).2)
            have hsame : eComp (G.connectedComponentMk (eSc j).1) = eComp (G.connectedComponentMk (eS i).1) := by
              congr 1; exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ⟨hne, Finset.not_disjoint_iff.mpr ⟨z, hz, hzi⟩⟩)
            have hi_in : eComp (G.connectedComponentMk (eS i).1) ∈ C_w := (Finset.mem_filter.mp (eS i).2).2
            exact Finset.mem_compl.mp (eSc j).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame ▸ hi_in⟩)
          let recs_rec : Fin m → Ins := fun a =>
            if h : a ∈ S then recs₁ (eS.symm ⟨a, h⟩) else recs₂ (eSc.symm ⟨a, Finset.mem_compl.mpr h⟩)
          have hrecs_rec : recs_rec = recs := by
            funext a; dsimp only [recs_rec]; by_cases ha : a ∈ S <;> simp [ha, recs₁, recs₂]
          -- Pull `ℱ` back along `eSplit` to obtain `τ₁` (tree on `Fin q₁`) and `ℱ₂` (acyclic on `Fin q₂`)!
          let eSplit := Classical.choose (hmerge_eq P hPU hwP k hk1 hkm S rfl eS eSc recs₁ rfl recs₂ hrec2)
          have hspec := Classical.choose_spec (hmerge_eq P hPU hwP k hk1 hkm S rfl eS eSc recs₁ rfl recs₂ hrec2)
          let ℱ_eq : SimpleGraph (Fin (Fintype.card (ovGraph recs_rec).ConnectedComponent)) :=
            hrecs_rec ▸ ℱ
          have hacyc_cast : ∀ (r₁ r₂ : Fin m → Ins) (hr : r₁ = r₂)
              (H : SimpleGraph (Fin (Fintype.card (ovGraph r₂).ConnectedComponent))),
              H.IsAcyclic → (hr ▸ H : SimpleGraph (Fin (Fintype.card (ovGraph r₁).ConnectedComponent))).IsAcyclic := by
            rintro _ _ rfl _ h; exact h
          have hℱ_eq_acyc : ℱ_eq.IsAcyclic := hacyc_cast recs_rec recs hrecs_rec ℱ hℱ
          let τ₁ : SimpleGraph (Fin (Fintype.card (ovGraph recs₁).ConnectedComponent)) :=
            ℱ_eq.comap fun a => eSplit (Sum.inl a)
          let ℱ₂ : SimpleGraph (Fin (Fintype.card (ovGraph recs₂).ConnectedComponent)) :=
            ℱ_eq.comap fun b => eSplit (Sum.inr b)
          -- Show `eSplit (Sum.inl _)` maps onto `C_w` and `eSplit (Sum.inr _)` maps onto `C_wᶜ`!
          have hCw_cast : ∀ (r₁ r₂ : Fin m → Ins) (hr : r₁ = r₂)
              (H : SimpleGraph (Fin (Fintype.card (ovGraph r₂).ConnectedComponent)))
              (cw : Fin (Fintype.card (ovGraph r₂).ConnectedComponent))
              (c : Fin (Fintype.card (ovGraph r₁).ConnectedComponent)),
              (hr ▸ H : SimpleGraph (Fin (Fintype.card (ovGraph r₁).ConnectedComponent))).Reachable (hr ▸ cw) c ↔
              ∃ u : Fin m, Fintype.equivFin (ovGraph r₁).ConnectedComponent ((ovGraph r₁).connectedComponentMk u) = c ∧
                H.Reachable cw (Fintype.equivFin (ovGraph r₂).ConnectedComponent ((ovGraph r₂).connectedComponentMk u)) := by
            rintro _ _ rfl H cw c
            have hrep : ∃ u : Fin m, Fintype.equivFin (ovGraph _).ConnectedComponent ((ovGraph _).connectedComponentMk u) = c := by
              obtain ⟨u, hu⟩ := ((Fintype.equivFin (ovGraph _).ConnectedComponent).symm c).exists_rep
              refine ⟨u, ?_⟩
              change Fintype.equivFin (ovGraph _).ConnectedComponent (Quot.mk (ovGraph _).Reachable u) = c
              rw [hu]; simp
            constructor
            · intro h; rcases hrep with ⟨u, rfl⟩; exact ⟨u, rfl, h⟩
            · rintro ⟨u, rfl, h⟩; exact h
          have hCw_iff : ∀ c, ℱ_eq.Reachable (hrecs_rec ▸ c_w) c ↔ ∃ a, c = eSplit (Sum.inl a) := by
            intro c
            rw [hCw_cast recs_rec recs hrecs_rec ℱ c_w c]
            constructor
            · rintro ⟨u, rfl, hr⟩
              have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
              refine ⟨Fintype.equivFin (ovGraph recs₁).ConnectedComponent ((ovGraph recs₁).connectedComponentMk (eS.symm ⟨u, huS⟩)), ?_⟩
              have heq_u : (eS (eS.symm ⟨u, huS⟩)).1 = u := congrArg Subtype.val (eS.apply_symm_apply ⟨u, huS⟩)
              conv_lhs => rw [← heq_u]
              exact hspec.1 (eS.symm ⟨u, huS⟩)
            · rintro ⟨a, ha⟩
              have hrep : ∃ u : Fin m, Fintype.equivFin (ovGraph recs_rec).ConnectedComponent ((ovGraph recs_rec).connectedComponentMk u) = c := by
                obtain ⟨u, hu⟩ := ((Fintype.equivFin (ovGraph recs_rec).ConnectedComponent).symm c).exists_rep
                refine ⟨u, ?_⟩
                change Fintype.equivFin (ovGraph recs_rec).ConnectedComponent (Quot.mk (ovGraph recs_rec).Reachable u) = c
                rw [hu]; simp
              rcases hrep with ⟨u, rfl⟩
              refine ⟨u, rfl, ?_⟩
              by_contra hnot
              have huSc : u ∉ S := fun huS => hnot (Finset.mem_filter.mp (Finset.mem_filter.mp huS).2).2
              have heq_u : (eSc (eSc.symm ⟨u, Finset.mem_compl.mpr huSc⟩)).1 = u :=
                congrArg Subtype.val (eSc.apply_symm_apply ⟨u, Finset.mem_compl.mpr huSc⟩)
              rw [← heq_u, hspec.2.1] at ha
              exact Sum.inr_ne_inl (eSplit.injective ha)
          have hτ₁_tree : τ₁.IsTree := by
            have : Nonempty (Fin (Fintype.card (ovGraph recs₁).ConnectedComponent)) := by
              have hpos : 0 < Fintype.card (ovGraph recs₁).ConnectedComponent :=
                Fintype.card_pos_iff.mpr ⟨(ovGraph recs₁).connectedComponentMk ⟨0, hk1⟩⟩
              exact ⟨⟨0, hpos⟩⟩
            refine ⟨SimpleGraph.Connected.mk fun a₁ a₂ => ?_, fun _ p hp => ?_⟩
            · have hr1 : ℱ_eq.Reachable (hrecs_rec ▸ c_w) (eSplit (Sum.inl a₁)) := (hCw_iff _).mpr ⟨a₁, rfl⟩
              have hr2 : ℱ_eq.Reachable (hrecs_rec ▸ c_w) (eSplit (Sum.inl a₂)) := (hCw_iff _).mpr ⟨a₂, rfl⟩
              obtain ⟨walk⟩ := hr1.symm.trans hr2
              -- Every vertex on `walk` is reachable from `c_w`, hence of the form `eSplit (Sum.inl _)`!
              have hlift : ∀ {x y} (w' : ℱ_eq.Walk x y) (u v : Fin (Fintype.card (ovGraph recs₁).ConnectedComponent)),
                  x = eSplit (Sum.inl u) → y = eSplit (Sum.inl v) → τ₁.Reachable u v := by
                intro x y w'; induction w' with
                | nil =>
                  intro u v h1 h2
                  have huv : u = v := (eSplit.injective.comp Sum.inl_injective) (h1.symm.trans h2)
                  subst huv; exact SimpleGraph.Reachable.refl _
                | @cons x y z hxy w'' ihw =>
                  intro u v h1 h2; subst h1
                  have hy_reach : ℱ_eq.Reachable (hrecs_rec ▸ c_w) y := ((hCw_iff _).mpr ⟨u, rfl⟩).trans hxy.reachable
                  rcases (hCw_iff y).mp hy_reach with ⟨u', rfl⟩
                  exact (SimpleGraph.Adj.reachable (G := τ₁) hxy).trans (ihw u' v rfl h2)
              exact hlift walk a₁ a₂ rfl rfl
            · exact hℱ_eq_acyc _ (hp.map (f := (⟨fun u => eSplit (Sum.inl u), fun h => h⟩ : τ₁ →g ℱ_eq))
                (eSplit.injective.comp Sum.inl_injective))
          have hℱ₂_acyc : ℱ₂.IsAcyclic := fun _ p hp =>
            hℱ_eq_acyc _ (hp.map (f := (⟨fun u => eSplit (Sum.inr u), fun h => h⟩ : ℱ₂ →g ℱ_eq))
              (eSplit.injective.comp Sum.inr_injective))
          refine ⟨⟨⟨P, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hPU, hwP⟩⟩,
            ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkm⟩⟩, ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩,
            ⟨recs₁, rfl⟩, ⟨recs₂, hrec2⟩, ⟨⟨τ₁, hτ₁_tree⟩, ⟨ℱ₂, hℱ₂_acyc⟩⟩⟩, ?_⟩
          -- Show `mergeMap ... = ⟨⟨recs, hrecs⟩, ⟨ℱ, hℱ⟩⟩`!
          refine Sigma.ext (Subtype.ext hrecs_rec) ?_
          -- Prove the edge sets of the reconstructed graph and `ℱ_eq` coincide (since `ℱ_eq` has NO edges between `C_w` and `C_wᶜ`)!
          have hgraph_eq : SimpleGraph.fromEdgeSet
              (τ₁.edgeSet.image (Sym2.map fun a => eSplit (Sum.inl a)) ∪
               ℱ₂.edgeSet.image (Sym2.map fun b => eSplit (Sum.inr b))) = ℱ_eq := by
            ext x y
            rw [SimpleGraph.fromEdgeSet_adj]
            cases hx : eSplit.symm x with
            | inl a₁ =>
              have hxe : x = eSplit (Sum.inl a₁) := (Equiv.symm_apply_eq eSplit).mp hx; subst hxe
              cases hy : eSplit.symm y with
              | inl a₂ =>
                have hye : y = eSplit (Sum.inl a₂) := (Equiv.symm_apply_eq eSplit).mp hy; subst hye
                constructor
                · rintro ⟨(⟨⟨u, v⟩, huv, hmap⟩ | ⟨⟨u, v⟩, _, hmap⟩), _⟩
                  · simp only [Sym2.map_mk] at hmap
                    rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · rw [← Sum.inl_injective (eSplit.injective h1), ← Sum.inl_injective (eSplit.injective h2)]; exact huv
                    · rw [← Sum.inl_injective (eSplit.injective h1), ← Sum.inl_injective (eSplit.injective h2)]; exact huv.symm
                  · simp only [Sym2.map_mk] at hmap
                    rcases Sym2.eq_iff.mp hmap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd (eSplit.injective h1) Sum.inr_ne_inl
                · intro hadj
                  exact ⟨Or.inl ⟨s(a₁, a₂), hadj, rfl⟩, ℱ_eq.ne_of_adj hadj⟩
              | inr b₂ =>
                have hye : y = eSplit (Sum.inr b₂) := (Equiv.symm_apply_eq eSplit).mp hy; subst hye
                constructor
                · rintro ⟨(⟨⟨u, v⟩, _, hmap⟩ | ⟨⟨u, v⟩, _, hmap⟩), _⟩
                  · simp only [Sym2.map_mk] at hmap
                    rcases Sym2.eq_iff.mp hmap with ⟨_, h2⟩ | ⟨h1, _⟩
                    · exact absurd (eSplit.injective h2) Sum.inl_ne_inr
                    · exact absurd (eSplit.injective h1) Sum.inl_ne_inr
                  · simp only [Sym2.map_mk] at hmap
                    rcases Sym2.eq_iff.mp hmap with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact absurd (eSplit.injective h1) Sum.inr_ne_inl
                    · exact absurd (eSplit.injective h2) Sum.inr_ne_inl
                · intro hadj
                  have hr := ((hCw_iff _).mpr ⟨a₁, rfl⟩).trans hadj.reachable
                  rcases (hCw_iff _).mp hr with ⟨a₂, ha₂⟩
                  exact absurd (eSplit.injective ha₂) Sum.inr_ne_inl
            | inr b₁ =>
              have hxe : x = eSplit (Sum.inr b₁) := (Equiv.symm_apply_eq eSplit).mp hx; subst hxe
              cases hy : eSplit.symm y with
              | inl a₂ =>
                have hye : y = eSplit (Sum.inl a₂) := (Equiv.symm_apply_eq eSplit).mp hy; subst hye
                constructor
                · rintro ⟨(⟨⟨u, v⟩, _, hmap⟩ | ⟨⟨u, v⟩, _, hmap⟩), _⟩
                  · simp only [Sym2.map_mk] at hmap
                    rcases Sym2.eq_iff.mp hmap with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact absurd (eSplit.injective h1) Sum.inl_ne_inr
                    · exact absurd (eSplit.injective h2) Sum.inl_ne_inr
                  · simp only [Sym2.map_mk] at hmap
                    rcases Sym2.eq_iff.mp hmap with ⟨_, h2⟩ | ⟨h1, _⟩
                    · exact absurd (eSplit.injective h2) Sum.inr_ne_inl
                    · exact absurd (eSplit.injective h1) Sum.inr_ne_inl
                · intro hadj
                  have hr := ((hCw_iff _).mpr ⟨a₂, rfl⟩).trans hadj.symm.reachable
                  rcases (hCw_iff _).mp hr with ⟨a₁, ha₁⟩
                  exact absurd (eSplit.injective ha₁) Sum.inr_ne_inl
              | inr b₂ =>
                have hye : y = eSplit (Sum.inr b₂) := (Equiv.symm_apply_eq eSplit).mp hy; subst hye
                constructor
                · rintro ⟨(⟨⟨u, v⟩, _, hmap⟩ | ⟨⟨u, v⟩, huv, hmap⟩), _⟩
                  · simp only [Sym2.map_mk] at hmap
                    rcases Sym2.eq_iff.mp hmap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd (eSplit.injective h1) Sum.inl_ne_inr
                  · simp only [Sym2.map_mk] at hmap
                    rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · rw [← Sum.inr_injective (eSplit.injective h1), ← Sum.inr_injective (eSplit.injective h2)]; exact huv
                    · rw [← Sum.inr_injective (eSplit.injective h1), ← Sum.inr_injective (eSplit.injective h2)]; exact huv.symm
                · intro hadj
                  exact ⟨Or.inr ⟨s(b₁, b₂), hadj, rfl⟩, ℱ_eq.ne_of_adj hadj⟩
          have hheq_cast : ∀ (r₁ r₂ : Fin m → Ins) (hr : r₁ = r₂)
              (H₁ : {H : SimpleGraph (Fin (Fintype.card (ovGraph r₁).ConnectedComponent)) // H.IsAcyclic})
              (H₂ : {H : SimpleGraph (Fin (Fintype.card (ovGraph r₂).ConnectedComponent)) // H.IsAcyclic}),
              H₁.1 = (hr ▸ H₂.1) → HEq H₁ H₂ := by
            rintro _ _ rfl ⟨H₁, _⟩ ⟨H₂, _⟩ h; subst h; rfl
          exact hheq_cast recs_rec recs hrecs_rec _ _ hgraph_eq
      -- Now match the LHS sum over `LHS_Dom` with the RHS sum over `RHS_Dom` via `Equiv.ofBijective mergeMap hmerge_bij`!
      let termLHS : LHS_Dom → ClOp K k₀ := fun x =>
        let recs := x.1.1; let ℱ := x.2.1
        let G := ovGraph recs
        let q := Fintype.card G.ConnectedComponent
        let eComp := Fintype.equivFin G.ConnectedComponent
        let L_tag := (List.finRange m).flatMap fun j => (recs (σ j)).2.auxModes.map fun a => (eComp (G.connectedComponentMk (σ j)), a)
        (interSign (fun j => recs (σ j)) *
          (∏ j : Fin m, (recs (σ j)).2.coeff sys B (recs (σ j)).1 (s (σ j))) *
          ∫ z in Set.univ.pi (fun _ : Sym2 (Fin q) => Set.Icc (0 : ℝ) 1),
            iterEdgeDeriv ℱ.edgeFinset.toList (pfaffianSingle C L_tag) (bkarGramMatrix ℱ z)) •
        ((List.finRange m).foldr (fun j acc => (recs (σ j)).2.physOp * acc) 1)
      have hLHS_dom :
          (∑ recs ∈ R_yes,
            let G := ovGraph recs
            let q := Fintype.card G.ConnectedComponent
            let eComp : G.ConnectedComponent ≃ Fin q := Fintype.equivFin G.ConnectedComponent
            let L_tag : List (Fin q × MajoranaIdx T k₀) :=
              (List.finRange m).flatMap fun j => (recs (σ j)).2.auxModes.map fun a => (eComp (G.connectedComponentMk (σ j)), a)
            ∑ ℱ ∈ (Finset.univ.filter fun H : SimpleGraph (Fin q) => H.IsAcyclic),
              (interSign (fun j => recs (σ j)) *
                (∏ j : Fin m, (recs (σ j)).2.coeff sys B (recs (σ j)).1 (s (σ j))) *
                ∫ x in Set.univ.pi (fun _ : Sym2 (Fin q) => Set.Icc (0 : ℝ) 1),
                  iterEdgeDeriv ℱ.edgeFinset.toList (pfaffianSingle C L_tag) (bkarGramMatrix ℱ x)) •
              ((List.finRange m).foldr (fun j acc => (recs (σ j)).2.physOp * acc) 1)) =
          ∑ x : LHS_Dom, termLHS x := by
        rw [Fintype.sum_sigma, ← Finset.sum_attach R_yes]
        apply Finset.sum_congr rfl; intro ⟨recs, hrecs⟩ _
        symm
        refine Finset.sum_bij (fun ℱ _ => ℱ.1) (fun ℱ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℱ.2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun ℱ hℱ => ⟨⟨ℱ, (Finset.mem_filter.mp hℱ).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hLHS_dom, ← Equiv.sum_comp (Equiv.ofBijective mergeMap hmerge_bij)]
      -- Unpack `∑ y : RHS_Dom` using `(hspec.2.2 τ₁ hτ₁ ℱ₂ hℱ₂).2.2` and re-sum `ℱ₂` back to `b2DysonIntegrand` via `bkar_pfaffianSingle_scalar`!
      rw [Fintype.sum_sigma, ← Finset.sum_attach (U.powerset.filter fun P => w ∈ P)]
      apply Finset.sum_congr rfl; intro ⟨P, hP⟩ _
      rw [Fintype.sum_sigma, ← Finset.sum_attach (Finset.Icc 1 m)]
      apply Finset.sum_congr rfl; intro ⟨k, hk⟩ _
      rw [Fintype.sum_sigma]
      change (∑ x : {S : Finset (Fin m) // S ∈ (Finset.univ : Finset (Fin m)).powersetCard k}, _) =
        ∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard k).attach, _
      rw [Finset.univ_eq_attach]
      apply Finset.sum_congr rfl; intro ⟨S, hS⟩ _
      rw [Fintype.sum_sigma, Finset.sum_mul]
      have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
      let eS : Fin k ≃o S := S.orderIsoOfFin hSc
      let eSc : Fin (m - k) ≃o (Sᶜ : Finset (Fin m)) := Sᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hSc])
      refine Finset.sum_bij (fun r₁ _ => r₁.1) (fun r₁ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r₁.2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun r₁ hr₁ => ⟨⟨r₁, (Finset.mem_filter.mp hr₁).2⟩, Finset.mem_univ _, rfl⟩)
        fun ⟨recs₁, hrec1⟩ _ => ?_
      rw [Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_bij (fun r₂ _ => r₂.1) (fun r₂ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r₂.2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun r₂ hr₂ => ⟨⟨r₂, (Finset.mem_filter.mp hr₂).2⟩, Finset.mem_univ _, rfl⟩)
        fun ⟨recs₂, hrec2⟩ _ => ?_
      rw [Fintype.sum_prod_type]
      have hspec := Classical.choose_spec (hmerge_eq P (Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1)
        (Finset.mem_filter.mp hP).2 k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
        S hSc eS eSc recs₁ hrec1 recs₂ hrec2)
      have hRHS1 : b2TreeIntegrand sys B C k recs₁ (fun j => s (eS j).1) =
          ∑ x : {H : SimpleGraph (Fin (Fintype.card (ovGraph recs₁).ConnectedComponent)) // H.IsTree},
            let G₁ := ovGraph recs₁; let q₁ := Fintype.card G₁.ConnectedComponent; let eComp1 := Fintype.equivFin G₁.ConnectedComponent
            let σ₁ := timeSortPerm (fun i : Fin k => s (eS i).1)
            let L₁ := (List.finRange k).flatMap fun j => (recs₁ (σ₁ j)).2.auxModes.map fun a => (eComp1 (G₁.connectedComponentMk (σ₁ j)), a)
            (interSign (fun j => recs₁ (σ₁ j)) *
              (∏ j : Fin k, (recs₁ (σ₁ j)).2.coeff sys B (recs₁ (σ₁ j)).1 (s (eS (σ₁ j)).1)) *
              ∫ x₁ in Set.univ.pi (fun _ : Sym2 (Fin q₁) => Set.Icc (0 : ℝ) 1),
                iterEdgeDeriv x.1.edgeFinset.toList (pfaffianSingle C L₁) (bkarGramMatrix x.1 x₁)) •
            ((List.finRange k).foldr (fun j acc => (recs₁ (σ₁ j)).2.physOp * acc) 1) := by
        unfold b2TreeIntegrand; dsimp only
        rw [Finset.mul_sum, Finset.sum_smul]
        symm
        refine Finset.sum_bij (fun τ₁ _ => τ₁.1) (fun τ₁ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ₁.2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun τ₁ hτ₁ => ⟨⟨τ₁, (Finset.mem_filter.mp hτ₁).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      have hRHS2 : b2DysonIntegrand sys B C (m - k) recs₂ (fun j => s (eSc j).1) =
          ∑ y : {H : SimpleGraph (Fin (Fintype.card (ovGraph recs₂).ConnectedComponent)) // H.IsAcyclic},
            let G₂ := ovGraph recs₂; let q₂ := Fintype.card G₂.ConnectedComponent; let eComp2 := Fintype.equivFin G₂.ConnectedComponent
            let σ₂ := timeSortPerm (fun i : Fin (m - k) => s (eSc i).1)
            let L₂ := (List.finRange (m - k)).flatMap fun j => (recs₂ (σ₂ j)).2.auxModes.map fun a => (eComp2 (G₂.connectedComponentMk (σ₂ j)), a)
            (interSign (fun j => recs₂ (σ₂ j)) *
              (∏ j : Fin (m - k), (recs₂ (σ₂ j)).2.coeff sys B (recs₂ (σ₂ j)).1 (s (eSc (σ₂ j)).1)) *
              ∫ x₂ in Set.univ.pi (fun _ : Sym2 (Fin q₂) => Set.Icc (0 : ℝ) 1),
                iterEdgeDeriv y.1.edgeFinset.toList (pfaffianSingle C L₂) (bkarGramMatrix y.1 x₂)) •
            ((List.finRange (m - k)).foldr (fun j acc => (recs₂ (σ₂ j)).2.physOp * acc) 1) := by
        unfold b2DysonIntegrand; dsimp only
        let σ₂ := timeSortPerm (fun i : Fin (m - k) => s (eSc i).1)
        let G₂ := ovGraph recs₂
        let q₂ := Fintype.card G₂.ConnectedComponent
        let eComp2 := Fintype.equivFin G₂.ConnectedComponent
        let L₂ : List (Fin q₂ × MajoranaIdx T k₀) :=
          (List.finRange (m - k)).flatMap fun j => (recs₂ (σ₂ j)).2.auxModes.map fun a => (eComp2 (G₂.connectedComponentMk (σ₂ j)), a)
        have hpf2 : pfaffianList C (((List.finRange (m - k)).flatMap fun j => (recs₂ (σ₂ j)).2.auxModes).map fun a => Pi.single a (1 : ℂ)) =
            pfaffianSingle C L₂ (fun _ _ => 1) := by
          unfold pfaffianSingle
          have hL_snd : L₂.map Prod.snd = (List.finRange (m - k)).flatMap fun j => (recs₂ (σ₂ j)).2.auxModes := by
            simp [L₂, List.map_flatMap, List.map_map, Function.comp_def]
          have hlen1 : (((List.finRange (m - k)).flatMap fun j => (recs₂ (σ₂ j)).2.auxModes).map fun a => (Pi.single a (1 : ℂ) : MajoranaIdx T k₀ → ℂ)).length = L₂.length := by
            rw [List.length_map, ← hL_snd, List.length_map]
          have hlen2 : (L₂.map fun p => (Pi.single p (1 : ℂ) : Fin q₂ × MajoranaIdx T k₀ → ℂ)).length = L₂.length :=
            List.length_map _
          refine pfaffianList_congr_gram C (fun p₁ p₂ : Fin q₂ × MajoranaIdx T k₀ => ((1 : ℝ) : ℂ) * C p₁.2 p₂.2)
            L₂.length _ _ hlen1 hlen2 fun i j hi hj => ?_
          have hsnd : ∀ l (hl : l < L₂.length),
              ((List.finRange (m - k)).flatMap fun j => (recs₂ (σ₂ j)).2.auxModes)[l]'(by rw [← hL_snd, List.length_map]; exact hl) = (L₂[l]'hl).2 := by
            intro l hl
            have hl1 : l < (L₂.map Prod.snd).length := by rw [List.length_map]; exact hl
            have hl2 : l < ((List.finRange (m - k)).flatMap fun j => (recs₂ (σ₂ j)).2.auxModes).length := by rw [← hL_snd]; exact hl1
            have := congrArg (fun xs => xs[l]?) hL_snd
            rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2, List.getElem_map] at this
            exact (Option.some.inj this).symm
          simp only [List.getElem_map, hsnd i hi, hsnd j hj, dotProduct, Matrix.mulVec, Pi.single_apply,
            ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.ofReal_one]
        rw [hpf2, bkar_pfaffianSingle_scalar hBKAR C L₂, Finset.mul_sum, Finset.sum_smul]
        symm
        refine Finset.sum_bij (fun ℱ₂ _ => ℱ₂.1) (fun ℱ₂ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℱ₂.2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun ℱ₂ hℱ₂ => ⟨⟨ℱ₂, (Finset.mem_filter.mp hℱ₂).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hRHS1, hRHS2, Finset.sum_mul]
      simp_rw [Equiv.ofBijective_apply]
      apply Finset.sum_congr rfl; intro ⟨τ₁, hτ₁⟩ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ⟨ℱ₂, hℱ₂⟩ _
      convert (hspec.2.2 τ₁ hτ₁ ℱ₂ hℱ₂).2.2
    -- Step 4: Integrate `hpt_factor` over `s ∈ symDysonCube β m` using volume-preserving Fubini!
    have hcube_factor :
        ∀ (P : Finset (B2Label T K k₀)) (k : ℕ) (S : Finset (Fin m)) (hSc : S.card = k),
          let eS : Fin k ≃o S := S.orderIsoOfFin hSc
          let eSc : Fin (m - k) ≃o (Sᶜ : Finset (Fin m)) := Sᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hSc])
          ∫ s in symDysonCube β m,
            (∑ recs₁ ∈ (Finset.univ.filter fun recs₁ : Fin k → Ins => recsLabelUnion recs₁ = P),
              b2TreeIntegrand sys B C k recs₁ (fun j => s (eS j).1)) *
            (∑ recs₂ ∈ (Finset.univ.filter fun recs₂ : Fin (m - k) → Ins => ∀ j, (recs₂ j).2.labels (recs₂ j).1 ⊆ U \ P),
              b2DysonIntegrand sys B C (m - k) recs₂ (fun j => s (eSc j).1)) =
          (∫ s₁ in symDysonCube β k,
            ∑ recs₁ ∈ (Finset.univ.filter fun recs₁ : Fin k → Ins => recsLabelUnion recs₁ = P),
              b2TreeIntegrand sys B C k recs₁ s₁) *
          (∫ s₂ in symDysonCube β (m - k),
            ∑ recs₂ ∈ (Finset.univ.filter fun recs₂ : Fin (m - k) → Ins => ∀ j, (recs₂ j).2.labels (recs₂ j).1 ⊆ U \ P),
              b2DysonIntegrand sys B C (m - k) recs₂ s₂) := fun P k S hSc =>
      b2_cube_split_factor β S hSc
        (fun s₁ => ∑ recs₁ ∈ (Finset.univ.filter fun recs₁ : Fin k → Ins => recsLabelUnion recs₁ = P),
          b2TreeIntegrand sys B C k recs₁ s₁)
        (fun s₂ => ∑ recs₂ ∈ (Finset.univ.filter fun recs₂ : Fin (m - k) → Ins => ∀ j, (recs₂ j).2.labels (recs₂ j).1 ⊆ U \ P),
          b2DysonIntegrand sys B C (m - k) recs₂ s₂)
        (integrable_finset_sum' _ fun recs₁ _ => b2TreeIntegrand_integrableOn (β := β) sys B C k recs₁)
        (integrable_finset_sum' _ fun recs₂ _ => b2DysonIntegrand_integrableOn (β := β) sys B C (m - k) recs₂)
    -- Finally, rewrite `∫ s in symDysonCube β m, ∑ recs ∈ R_yes, b2DysonIntegrand` using `hpt_factor` + `hcube_factor`!
    have hae_inj : ∀ᵐ (s : Fin m → ℝ) ∂MeasureTheory.volume, Function.Injective s := by
      rw [MeasureTheory.ae_iff]; exact volume_dyson_diag_zero m
    have hint_rhs_term : ∀ (P : Finset (B2Label T K k₀)) (k : ℕ) (S : Finset (Fin m)) (hSc : S.card = k),
        let eS : Fin k ≃o S := S.orderIsoOfFin hSc
        let eSc : Fin (m - k) ≃o (Sᶜ : Finset (Fin m)) := Sᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hSc])
        MeasureTheory.IntegrableOn
          (fun s : Fin m → ℝ =>
            (∑ recs₁ ∈ (Finset.univ.filter fun recs₁ : Fin k → Ins => recsLabelUnion recs₁ = P),
              b2TreeIntegrand sys B C k recs₁ (fun j => s (eS j).1)) *
            (∑ recs₂ ∈ (Finset.univ.filter fun recs₂ : Fin (m - k) → Ins => ∀ j, (recs₂ j).2.labels (recs₂ j).1 ⊆ U \ P),
              b2DysonIntegrand sys B C (m - k) recs₂ (fun j => s (eSc j).1)))
          (symDysonCube β m) MeasureTheory.volume := fun P k S hSc =>
      b2_cube_split_integrableOn β S hSc
        (fun s₁ => ∑ recs₁ ∈ (Finset.univ.filter fun recs₁ : Fin k → Ins => recsLabelUnion recs₁ = P),
          b2TreeIntegrand sys B C k recs₁ s₁)
        (fun s₂ => ∑ recs₂ ∈ (Finset.univ.filter fun recs₂ : Fin (m - k) → Ins => ∀ j, (recs₂ j).2.labels (recs₂ j).1 ⊆ U \ P),
          b2DysonIntegrand sys B C (m - k) recs₂ s₂)
        (integrable_finset_sum' _ fun recs₁ _ => b2TreeIntegrand_integrableOn (β := β) sys B C k recs₁)
        (integrable_finset_sum' _ fun recs₂ _ => b2DysonIntegrand_integrableOn (β := β) sys B C (m - k) recs₂)
    have hcongr_ae :
        ∫ s in symDysonCube β m, ∑ recs ∈ R_yes, b2DysonIntegrand sys B C m recs s =
        ∫ s in symDysonCube β m,
          ∑ P ∈ U.powerset.filter (fun P => w ∈ P),
            ∑ k ∈ Finset.Icc 1 m,
              ∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard k).attach,
                let hSc : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
                let eS : Fin k ≃o S.1 := S.1.orderIsoOfFin hSc
                let eSc : Fin (m - k) ≃o (S.1ᶜ : Finset (Fin m)) := S.1ᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hSc])
                (∑ recs₁ ∈ (Finset.univ.filter fun recs₁ : Fin k → Ins => recsLabelUnion recs₁ = P),
                  b2TreeIntegrand sys B C k recs₁ (fun j => s (eS j).1)) *
                (∑ recs₂ ∈ (Finset.univ.filter fun recs₂ : Fin (m - k) → Ins => ∀ j, (recs₂ j).2.labels (recs₂ j).1 ⊆ U \ P),
                  b2DysonIntegrand sys B C (m - k) recs₂ (fun j => s (eSc j).1)) := by
      refine MeasureTheory.setIntegral_congr_ae (MeasurableSet.univ_pi fun _ => measurableSet_Icc) ?_
      filter_upwards [hae_inj] with s hs _
      exact hpt_factor s hs
    rw [hcongr_ae, integral_finset_sum' (U.powerset.filter (fun P => w ∈ P)) (fun P _ =>
      integrable_finset_sum' (Finset.Icc 1 m) fun k _ =>
        integrable_finset_sum' (((Finset.univ : Finset (Fin m)).powersetCard k).attach)
          fun S _ => hint_rhs_term P k S.1 (Finset.mem_powersetCard.mp S.2).2),
      Finset.smul_sum]
    apply Finset.sum_congr rfl; intro P _
    rw [integral_finset_sum' (Finset.Icc 1 m) (fun k _ =>
      integrable_finset_sum' (((Finset.univ : Finset (Fin m)).powersetCard k).attach)
        fun S _ => hint_rhs_term P k S.1 (Finset.mem_powersetCard.mp S.2).2),
      Finset.smul_sum]
    -- Split `Finset.range (m + 1)` on RHS into `0` (which is 0!) and `Finset.Icc 1 m`!
    have hrange_split :
        (∑ k ∈ Finset.range (m + 1), b2KactTerm (β := β) sys B C P k * b2ZTerm (β := β) sys B C (U \ P) (m - k)) =
        ∑ k ∈ Finset.Icc 1 m, b2KactTerm (β := β) sys B C P k * b2ZTerm (β := β) sys B C (U \ P) (m - k) := by
      rw [Finset.sum_range_succ', show b2KactTerm (β := β) sys B C P 0 = 0 from rfl, Matrix.zero_mul, add_zero]
      refine Finset.sum_bij (fun k _ => k + 1) (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
        (fun _ _ _ _ h => by omega) (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega), by have := Finset.mem_Icc.mp hk; omega⟩)
        (fun _ _ => rfl)
    rw [hrange_split]
    apply Finset.sum_congr rfl; intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    rw [integral_finset_sum' (((Finset.univ : Finset (Fin m)).powersetCard k).attach)
      (fun S _ => hint_rhs_term P k S.1 (Finset.mem_powersetCard.mp S.2).2)]
    simp_rw [fun S : {S // S ∈ (Finset.univ : Finset (Fin m)).powersetCard k} => hcube_factor P k S.1 (Finset.mem_powersetCard.mp S.2).2]
    rw [Finset.sum_const, Finset.card_attach, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    unfold b2KactTerm b2ZTerm
    rw [if_neg (by omega : k ≠ 0), Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    -- `((-1)^m / m!) * choose m k = ((-1)^k / k!) * ((-1)^(m - k) / (m - k)!)`!
    have hch := Nat.choose_mul_factorial_mul_factorial hkm
    have hchC : (m.choose k : ℂ) * (k.factorial : ℂ) * ((m - k).factorial : ℂ) = (m.factorial : ℂ) := by exact_mod_cast hch
    have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmk_ne : ((m - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
    have hpow : (-1 : ℂ) ^ m = (-1 : ℂ) ^ k * (-1 : ℂ) ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hkm]
    have hch_ne : (m.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
    rw [hpow, ← hchC]; field_simp [hk_ne, hmk_ne, hch_ne]


end PerturbedThermalTriviality
