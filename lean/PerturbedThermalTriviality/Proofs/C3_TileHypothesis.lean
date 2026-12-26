-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_ShiftedTiles

/-!
# Contact geometry and quantifiers of the graded reduction

The test uses one power of the logarithmic scale and a fixed aspect bound.
All rectangles, collars and side counts are specified before the translation.
The Hamiltonian on the physical core keeps only whole terms.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-- A depth-t rectangle in local tile coordinates, restricted to a longitudinal interval. -/
def tileLeg (Lx Ly t : ℕ) (s : RectSide) (lo hi : ℤ) : Finset Site :=
  (sideCollar Lx Ly (t - 1) s).filter fun x =>
    0 < t ∧ lo ≤ sideLongCoord s x ∧ sideLongCoord s x ≤ hi

/-- The closed maximum-metric neighborhood clipped at the tile boundary. -/
def tileEnlarge (T : Finset Site) (t : ℕ) (A : Finset Site) : Finset Site :=
  A.biUnion (linfBall T t)

/-- The notches are disjoint enlargements of the input legs. Each
associated contact lies within maximum distance t of its notch.
`TileContactInput` separately requires the shifted contacts to lie in D. -/
def IsNotchedCore {Lx Ly g : ℕ} {H C_K C_asp : ℝ}
    (C : SideAnchoredContacts Lx Ly g H C_K C_asp)
    (u : Site) (t : ℕ) (D : Finset Site) : Prop :=
  ∃ lo hi : Fin C.p → ℤ,
    let T := openRect Lx Ly
    let A := fun i => tileLeg Lx Ly t (C.side i) (lo i) (hi i)
    let B := fun i => tileEnlarge T t (A i)
    (∀ i, (A i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i, C.K i ⊆ tileEnlarge T t (B i)) ∧
    D = shiftedSites u (T \ Finset.univ.biUnion B)

/-- The tile exponent is chosen uniformly before L and ε. Integral
distances at least b/4 are exactly those at least (b+3)/4 in natural division. -/
def TileContactInput {L k₀ r : ℕ} {J : ℝ}
    (sys : LocalEvenFermHam (openSquare L) k₀ r J)
    (β a c₀ q ε : ℝ) (d : ℕ) : Prop :=
  let ℓ := Real.log (100 * ((openSquare L).card : ℝ) / ε)
  let b := Nat.ceil (a * Real.log ℓ)
  let H := Nat.ceil (ℓ ^ d)
  ∀ (u : Site) (Lx Ly : ℕ)
    (C : SideAnchoredContacts Lx Ly ((b + 3) / 4) H 1 3)
    (D : Finset Site) (hTsub : shiftedRect u Lx Ly ⊆ openSquare L)
    (hDsubT : D ⊆ shiftedRect u Lx Ly) (hKi : ∀ i, shiftedSites u (C.K i) ⊆ D),
    IsNotchedCore C u (b / 100) D → C.t_K ≤ 4 * (b / 100) →
    SatisfiesFermContactLoewner hKi q (c₀ * ℓ ^ (-3 : ℤ))
      (gibbsUnnorm β (sys.HCore (hDsubT.trans hTsub)))

/-- Uniform Case (a) reduction, with positive thresholds for the separation
and the two errors. The case q = 0 is included. -/
def GradedReduction : Prop :=
  ∀ (k₀ r : ℕ) (β J : ℝ), 1 ≤ k₀ → 0 < β → 0 ≤ J →
    ∃ a₀ cMax qMax : ℝ, 0 < a₀ ∧ 0 < cMax ∧ 0 < qMax ∧
    ∀ a c₀ q : ℝ, a₀ ≤ a → 0 < c₀ → c₀ ≤ cMax → 0 ≤ q → q ≤ qMax →
      ∃ (d : ℕ) (C_poly : ℝ) (deg : ℕ), 0 < d ∧ 0 < C_poly ∧
        ∀ (L : ℕ) (ε : ℝ) (sys : LocalEvenFermHam (openSquare L) k₀ r J),
          0 < L → 0 < ε → ε < 1 / 2 → TileContactInput sys β a c₀ q ε d →
          IsFermThermallyTrivial (openSquare L) k₀
            (C_poly * Real.log (((openSquare L).card : ℝ) / ε) ^ deg)
            ε (gibbsState β sys.H)

end PerturbedThermalTriviality
