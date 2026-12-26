-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.B1_PartA
public import PerturbedThermalTriviality.Proofs.B1_PartB

/-!
# Theorem B1 (Theorem 5.1): Perturbed Commuting 2D Spin Hamiltonians

Umbrella module re-exporting both complete proofs of Theorem B1 (Theorem 5.1):
- `theorem_B1_part_a_proof` (in `PerturbedThermalTriviality.Proofs.B1_PartA`):
  Logarithmic-range `(O(L_grid), ε)`-thermal triviality on 2D open squares.
- `theorem_B1_part_b_proof` (in `PerturbedThermalTriviality.Proofs.B1_PartB`):
  Operator-order corner contact factorization (`δ = 0`, `q = C_pref * exp (-c_R * g)`)
  on rectangles and their notched cores.
-/

@[expose] public section

namespace PerturbedThermalTriviality

/-- Combined Theorem B1 (Theorem 5.1) proof matching `theorem_B1` in `Paper/Statements.lean`. -/
theorem theorem_B1_proof
    (hBV : BravyiVyalyi2005Structure) :
    (∃ C_range : ℝ, 0 < C_range ∧
      ∀ (L_box d R : ℕ) (β J lam ε : ℝ)
        (sys : CommutingPerturbedSpinHam (openSquare L_box) d R J lam),
        0 < L_box → 0 < β → 0 < ε → ε < 1 → lam ≤ b1Lambda0 β J R →
        let n : ℕ := (openSquare L_box).card
        let p_del : ℝ := Real.exp (-2 * β * J * ((13 * R : ℕ) : ℝ) ^ 2)
        let L_grid : ℕ := Nat.ceil (40000 * (R : ℝ) * p_del⁻¹ * Real.log (8 * (n : ℝ) / ε))
        IsSpinThermallyTrivial (openSquare L_box) d (C_range * (L_grid : ℝ)) ε
          (gibbsState β sys.H)) ∧
    (∀ (R : ℕ), 1 ≤ R →
      ∃ (c_R : ℝ) (g₀ : ℕ), 0 < c_R ∧
        ∀ (C_K C_asp : ℝ), 0 < C_K → 1 ≤ C_asp →
          ∃ (C_pref : ℝ), 0 < C_pref ∧
            ∀ (Lx Ly g d : ℕ) (H_side β J lam : ℝ)
              (C : SideAnchoredContacts Lx Ly g H_side C_K C_asp)
              (D : Finset Site) (_hD : D ⊆ openRect Lx Ly)
              (hKi : ∀ i : Fin C.p, C.K i ⊆ D)
              (sys : CommutingPerturbedSpinHam (openRect Lx Ly) d R J lam),
              g₀ ≤ g → 0 < β → lam ≤ b1Lambda0 β J R →
              SatisfiesSpinCornerOrder hKi (C_pref * Real.exp (-c_R * (g : ℝ)))
                (gibbsUnnorm β (sys.HCore D))) :=
  ⟨theorem_B1_part_a_proof hBV, fun R hR =>
    theorem_B1_part_b_proof hBV R hR⟩

end PerturbedThermalTriviality
