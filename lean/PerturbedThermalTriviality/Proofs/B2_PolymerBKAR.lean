-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.MatrixBasics
public import PerturbedThermalTriviality.Proofs.CornerGeometry
public import PerturbedThermalTriviality.Proofs.MajoranaCAR
public import PerturbedThermalTriviality.Proofs.B2_CombesThomas
public import PerturbedThermalTriviality.Proofs.B2_Dilation
public import PerturbedThermalTriviality.Proofs.B2_Peeling
public import PerturbedThermalTriviality.Proofs.B2_Lemma63
public import PerturbedThermalTriviality.Proofs.B2_Lemma64_65

/-!
# Sections 6.3–6.4 (Lemmas 6.3, 6.4, 6.5): Spin-Lift Free-Fermion Intertwiner and BKAR Polymer Gas

Provides the two remaining analytical bridges for Theorem B2:
1. `lemma_6_3_spin_lift_loewner` (Lemma 6.3): Uniform exponential decay of `G, S, B, C`
   from `B2_CombesThomas` + `B2_Dilation` + `CornerGeometry`, yielding the Spin-lift
   intertwiner `L = (ρ_0)^{-1/2} (ρ_K^{(0)})^{1/2} = c_L • exp(quadOp Y)` with `c_L > 0`
   and `∑_{u,v} ‖Y u v‖ ≤ C₁ e^{-c₁ g}`.
2. `lemma_6_4_and_6_5_polymer_bkar` (Lemmas 6.4 & 6.5): Exact restricted partition operator
   `Z lam U` on `B2Label T K k₀ = T ⊕ MajoranaIdx K k₀` (Hermitian, parity-even, mode-local,
   scalar on `W = ∅`, matching `Z₀⁻¹ (ρ_K^{(0)})^{-1/2} Tr_{T \ K}(e^{-β H}) (ρ_K^{(0)})^{-1/2}`
   at `U = univ`), together with the duplicated-field BKAR polymer gas expansion `(6.4)` and
   insertion-level spanning-tree activity bound `(6.5)` ready for `prop_6_6_peeling_engine`.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

attribute [local instance] Classical.propDecidable

namespace PerturbedThermalTriviality

/-- **Lemma 6.3 (Assembly): Free-Fermion Spin-Lift Intertwiner and Corner `ℓ₁` Bound.**
For fixed `k₀ ≥ 1`, `r : ℕ`, `β > 0`, `J ≥ 0`, there exists a geometry-free decay rate
`c₁ > 0` such that for any fixed contact-geometry bounds `C_K > 0`, `C_asp ≥ 1`, there exist
`C₁ > 0` and `g₀ : ℕ` (independent of `H_side`, `Lx`, `Ly`, `g`) such that for every
`C : SideAnchoredContacts Lx Ly g H_side C_K C_asp` (`g ≥ g₀`) and every
`sys : QuadraticMajoranaHam (openRect Lx Ly) k₀ r J lam`, writing `ρ₀ := gibbsState β sys.H0`,
`ρK₀ := fermPartialTrace hKsubT ρ₀`, and `ρ_prod := prodFermContacts hKsub (fun i => fermPartialTrace (C.hSub i) ρ₀)`,
we have:
- `ρK₀`, every single-contact marginal, and `ρ_prod` are positive definite and parity-even;
- `(CFC.sqrt ρ_prod)⁻¹ * CFC.sqrt ρK₀ = (c_L : ℂ) • matExp (quadOp Y)` for some `c_L > 0`
  and `Y : Matrix (MajoranaIdx K k₀) (MajoranaIdx K k₀) ℂ` with
  `∑ u, ∑ v, ‖Y u v‖ ≤ C₁ * Real.exp (-c₁ * (g : ℝ))`. -/
theorem lemma_6_3_spin_lift_loewner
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
  exact lemma_6_3_spin_lift_loewner_proof k₀ r β J hk₀ hβ hJ

/-- **Lemmas 6.4 & 6.5 (Assembly): Restricted Partition Operator and Duplicated-Field BKAR Polymer Gas.**
Given `AbdesselamRivasseau1995BKAR`, for fixed `k₀ ≥ 1`, `r : ℕ`, `β > 0`, `J ≥ 0`, there exist
geometry-free constants `C₂, c₂, lam₀ > 0` with `C₂ * lam₀ < 1/4` such that for any finite
`K ⊆ T` and any `sys : QuadraticMajoranaHam T k₀ r J lam_max` with `lam_max ≤ lam₀`, there
exist `Z, Kact : ℝ → Finset (B2Label T K k₀) → ClOp K k₀` satisfying:
- All hypotheses of `prop_6_6_peeling_engine` (`Z 0 U = 1`, `Z lam ∅ = 1`, continuity on `[0, lam₀]`,
  Hermiticity, parity-evenness, polymer recursion `hZ_rec`, disjoint commutation `hK_comm`,
  exponential activity bound `hK_bound`, and majorant bound `hK_majorant ≤ 1/2`);
- Mode-locality: `Z lam U` is supported on any `W ⊆ K` containing all `Sum.inr u ∈ U`,
  commutes with `majorana u` whenever `Sum.inr u ∉ U`, and is a real scalar multiple of `1`
  whenever `U` contains no `Sum.inr _` modes;
- Exact full-volume identification at `lam = lam_max`, `U = univ`:
  `fermPartialTrace hKT (gibbsUnnorm β sys.H) = (gibbsUnnorm β sys.H0).trace • (CFC.sqrt ρK₀ * Z lam_max univ * CFC.sqrt ρK₀)`. -/
theorem lemma_6_4_and_6_5_polymer_bkar
    (hBKAR : AbdesselamRivasseau1995BKAR)
    (k₀ r : ℕ) (β J : ℝ)
    (hk₀ : 1 ≤ k₀) (hβ : 0 < β) (hJ : 0 ≤ J) :
    ∃ (C₂ c₂ lam₀ : ℝ), 0 < C₂ ∧ 0 < c₂ ∧ 0 < lam₀ ∧ C₂ * lam₀ < (1 : ℝ) / 4 ∧
      ∀ (T K : Finset Site) (hKT : K ⊆ T) (lam_max : ℝ)
        (sys : QuadraticMajoranaHam T k₀ r J lam_max),
        lam_max ≤ lam₀ →
        let ρK₀ : ClOp K k₀ := fermPartialTrace hKT (gibbsState β sys.H0)
        ∃ (Z Kact : ℝ → Finset (B2Label T K k₀) → ClOp K k₀),
          (∀ U : Finset (B2Label T K k₀), Z 0 U = 1) ∧
          (∀ lam ∈ Set.Icc 0 lam₀, Z lam ∅ = 1) ∧
          (∀ U : Finset (B2Label T K k₀),
            ContinuousOn (fun lam => Z lam U) (Set.Icc 0 lam₀)) ∧
          (∀ lam ∈ Set.Icc 0 lam₀, ∀ U, (Z lam U).IsHermitian) ∧
          (∀ lam ∈ Set.Icc 0 lam₀, ∀ U, IsParityEven (Z lam U)) ∧
          (∀ lam ∈ Set.Icc 0 lam₀, ∀ U (W : Finset Site),
            (∀ u : MajoranaIdx K k₀, Sum.inr u ∈ U → (u.1.1 : Site) ∈ W) →
            IsFermSupportedOn W (Z lam U)) ∧
          (∀ lam ∈ Set.Icc 0 lam₀, ∀ U (u : MajoranaIdx K k₀),
            Sum.inr u ∉ U → Z lam U * majorana u = majorana u * Z lam U) ∧
          (∀ lam ∈ Set.Icc 0 lam₀, ∀ U,
            (∀ u : MajoranaIdx K k₀, Sum.inr u ∉ U) → ∃ c : ℝ, Z lam U = (c : ℂ) • 1) ∧
          (∀ lam ∈ Set.Icc 0 lam₀, ∀ U w, w ∈ U →
            Z lam U = Z lam (U.erase w) +
              ∑ P ∈ U.powerset.filter (fun P => w ∈ P), Kact lam P * Z lam (U \ P)) ∧
          (∀ lam ∈ Set.Icc 0 lam₀, ∀ P V,
            Disjoint P V → Kact lam P * Z lam V = Z lam V * Kact lam P) ∧
          (∀ lam ∈ Set.Icc 0 lam₀, ∀ w : B2Label T K k₀, ∀ D : ℕ,
            ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter
                (fun P => w ∈ P ∧ D ≤ b2Diam P),
              opNorm (Kact lam P) * (4 : ℝ) ^ P.card ≤ C₂ * lam * Real.exp (-c₂ * (D : ℝ))) ∧
          (∀ lam ∈ Set.Icc 0 lam₀, ∀ w : B2Label T K k₀,
            ∑ P ∈ (Finset.univ : Finset (B2Label T K k₀)).powerset.filter (fun P => w ∈ P),
              opNorm (Kact lam P) * (P.card : ℝ) * ((20 : ℝ) / 9) ^ P.card *
                Real.exp (c₂ * (b2Diam P : ℝ) / 2) ≤ (1 : ℝ) / 2) ∧
          fermPartialTrace hKT (gibbsUnnorm β sys.H) =
            (gibbsUnnorm β sys.H0).trace •
              (CFC.sqrt ρK₀ * Z lam_max Finset.univ * CFC.sqrt ρK₀) := by
  obtain ⟨C₂, c₂, lam₀, hC₂, hc₂, hlam₀, hprod, hmain⟩ :=
    lemma_6_4_and_6_5_polymer_bkar_proof hBKAR k₀ r β J hk₀ hβ hJ
  refine ⟨C₂, c₂, lam₀, hC₂, hc₂, hlam₀, hprod, fun T K hKT lam_max sys hle => ?_⟩
  obtain ⟨Z, Kact, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    hmain T K hKT lam_max sys hle
  refine ⟨Z, Kact, h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10, ?_, ?_, h13⟩
  · intro lam hlam U w hw; convert h9 lam hlam U w hw
  · intro lam hlam w D; convert h11 lam hlam w D
  · intro lam hlam w; convert h12 lam hlam w

end PerturbedThermalTriviality
