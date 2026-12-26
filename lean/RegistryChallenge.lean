-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Compared statements and self-contained definitions (`RegistryChallenge.lean`)

This file contains the self-contained definitions (matching `PerturbedThermalTriviality.Defs`)
and the two compared main theorems (`PerturbedThermalTriviality.theorem_B1` and
`PerturbedThermalTriviality.theorem_B2_part_1`) for the paper *Weak Noncommuting
Perturbations Keep 2D Commuting Spins and Free Fermions Thermally Trivial at Every
Positive Temperature*:

1. Finite 2D lattice geometry (`Site`, `l1Dist`, `linfDist`, `openRect`, `openSquare`,
   `SideAnchoredContacts`).
2. Complex matrix spectral operator norm, unhalved trace norm, Loewner order,
   matrix exponential, and finite-temperature Gibbs states.
3. Quantum spin lattice operators, supports, embeddings, restrictions, partial trace,
   commuting perturbed spin Hamiltonians, contact order factorization, and
   `(ℓ, ε)`-thermal triviality (`[GoI, Definition 2.1]`).
4. Concrete Jordan--Wigner Majorana operators on finite 2D fermionic lattices, fermion
   parity, parity-even subalgebra `Cl⁺(Λ)`, CAR conditional expectation `ℰ_S`,
   mode-grouped fermionic partial trace, and quadratic Majorana Hamiltonians with
   parity-even perturbations.
5. Typed hypotheses for the two cited published results used by the compared theorems
   (`BravyiVyalyi2005Structure` for `[BV05]` and `AbdesselamRivasseau1995BKAR` for `[AR95]`).
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder ContDiff

namespace PerturbedThermalTriviality

/-! ## 1. Two-dimensional lattice geometry -/

/-- A site of the two-dimensional integer lattice `ℤ²`. -/
abbrev Site : Type := ℤ × ℤ

/-- Manhattan (`ℓ¹`) distance on `ℤ²`. -/
def l1Dist (x y : Site) : ℕ :=
  (x.1 - y.1).natAbs + (x.2 - y.2).natAbs

/-- Maximum (`ℓ∞`) distance on `ℤ²`. -/
def linfDist (x y : Site) : ℕ :=
  max (x.1 - y.1).natAbs (x.2 - y.2).natAbs

/-- `ℓ¹`-diameter of a finite set of lattice sites. -/
def l1Diam (Y : Finset Site) : ℕ :=
  Y.sup fun x => Y.sup fun y => l1Dist x y

/-- `ℓ∞`-diameter of a finite set of lattice sites. -/
def linfDiam (Y : Finset Site) : ℕ :=
  Y.sup fun x => Y.sup fun y => linfDist x y

/-- Closed `ℓ¹`-ball of radius `r` around `x` inside `Λ`. -/
def l1Ball (Λ : Finset Site) (r : ℕ) (x : Site) : Finset Site :=
  Λ.filter fun y => l1Dist x y ≤ r

/-- Closed `ℓ∞`-ball of radius `r` around `x` inside `Λ`. -/
def linfBall (Λ : Finset Site) (r : ℕ) (x : Site) : Finset Site :=
  Λ.filter fun y => linfDist x y ≤ r

/-- Finite open rectangle `[1, Lx] × [1, Ly] ⊂ ℤ²`. -/
def openRect (Lx Ly : ℕ) : Finset Site :=
  (Finset.Icc (1 : ℤ) (Lx : ℤ)) ×ˢ (Finset.Icc (1 : ℤ) (Ly : ℤ))

/-- Finite open square `[1, L] × [1, L] ⊂ ℤ²`. -/
def openSquare (L : ℕ) : Finset Site :=
  openRect L L

/-- The four sides of a two-dimensional rectangle. -/
inductive RectSide : Type
  | left
  | right
  | bottom
  | top
  deriving DecidableEq

/-- Inner boundary collar of thickness `t` along a side of `[1, Lx] × [1, Ly]`. -/
def sideCollar (Lx Ly t : ℕ) (s : RectSide) : Finset Site :=
  match s with
  | RectSide.left   => (openRect Lx Ly).filter fun x => x.1 ≤ 1 + (t : ℤ)
  | RectSide.right  => (openRect Lx Ly).filter fun x => (Lx : ℤ) ≤ x.1 + (t : ℤ)
  | RectSide.bottom => (openRect Lx Ly).filter fun x => x.2 ≤ 1 + (t : ℤ)
  | RectSide.top    => (openRect Lx Ly).filter fun x => (Ly : ℤ) ≤ x.2 + (t : ℤ)

/-- Longitudinal coordinate along a given side of a rectangle. -/
def sideLongCoord (s : RectSide) (x : Site) : ℤ :=
  match s with
  | RectSide.left   => x.2
  | RectSide.right  => x.2
  | RectSide.bottom => x.1
  | RectSide.top    => x.1

/-- Side-anchored boundary contact strips `K₁, …, K_p` on `[1, Lx] × [1, Ly]`
as in `[GoI, Section 2.4 and Lemma 2.6]`. -/
structure SideAnchoredContacts (Lx Ly g : ℕ) (H_side C_K C_asp : ℝ) where
  p : ℕ
  hp_pos : 1 ≤ p
  hp_le : p ≤ 6
  K : Fin p → Finset Site
  side : Fin p → RectSide
  t_K : ℕ
  hLx : 0 < Lx
  hLy : 0 < Ly
  hg : 0 < g
  hH : 0 < H_side
  hCK : 0 < C_K
  hCasp : 1 ≤ C_asp
  htK : (t_K : ℝ) ≤ C_K * (g : ℝ)
  hAspectX : C_asp⁻¹ * H_side ≤ (Lx : ℝ) ∧ (Lx : ℝ) ≤ C_asp * H_side
  hAspectY : C_asp⁻¹ * H_side ≤ (Ly : ℝ) ∧ (Ly : ℝ) ≤ C_asp * H_side
  hSub : ∀ i : Fin p, K i ⊆ openRect Lx Ly
  hNonempty : ∀ i : Fin p, (K i).Nonempty
  hCollar : ∀ i : Fin p, K i ⊆ sideCollar Lx Ly t_K (side i)
  hLeftCard : (Finset.univ.filter fun i : Fin p => side i = RectSide.left).card ≤ 2
  hRightCard : (Finset.univ.filter fun i : Fin p => side i = RectSide.right).card ≤ 2
  hBottomCard : (Finset.univ.filter fun i : Fin p => side i = RectSide.bottom).card ≤ 1
  hTopCard : (Finset.univ.filter fun i : Fin p => side i = RectSide.top).card ≤ 1
  hSep : ∀ i j : Fin p, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, g ≤ l1Dist x y
  hSameSide : ∀ i j : Fin p, i ≠ j → side i = side j →
    (∀ x ∈ K i, ∀ y ∈ K j, sideLongCoord (side i) x + (g : ℤ) ≤ sideLongCoord (side i) y) ∨
    (∀ x ∈ K i, ∀ y ∈ K j, sideLongCoord (side i) y + (g : ℤ) ≤ sideLongCoord (side i) x)

/-- Union `K = ⋃_i K_i` of all contact strips. -/
def SideAnchoredContacts.union {Lx Ly g : ℕ} {H_side C_K C_asp : ℝ}
    (C : SideAnchoredContacts Lx Ly g H_side C_K C_asp) : Finset Site :=
  Finset.univ.biUnion C.K

/-! ## 2. Matrix norms, Loewner order, matrix exponential, and Gibbs states -/

/-- Spectral (`L² → L²`) operator norm on complex matrices. -/
noncomputable def opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ℝ :=
  ‖A‖

/-- Unhalved trace norm `‖A‖₁ = Tr √(A† A)` on complex matrices. -/
noncomputable def traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ℝ :=
  (CFC.sqrt (Aᴴ * A)).trace.re

/-- Loewner partial order `A ≤ B` defined by `(B - A).PosSemidef`. -/
def loewnerLe {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : Prop :=
  (B - A).PosSemidef

/-- Matrix exponential `exp(A)` in the `L²`-operator normed ring. -/
noncomputable def matExp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  NormedSpace.exp A

/-- Unnormalized Gibbs operator `e^{-β H}`. -/
noncomputable def gibbsUnnorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ℝ) (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  matExp ((-β : ℂ) • H)

/-- Normalized Gibbs state `ρ_β = e^{-β H} / Tr(e^{-β H})`. -/
noncomputable def gibbsState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ℝ) (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((gibbsUnnorm β H).trace)⁻¹ • gibbsUnnorm β H

/-- Predicate that `U` is a unitary complex matrix (`Uᴴ * U = 1`). -/
def IsUnitaryMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) : Prop :=
  Uᴴ * U = 1

/-- Predicate that `ρ` is a density matrix (`ρ.PosSemidef` and `Tr(ρ) = 1`). -/
def IsDensityMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-! ## 3. Quantum spin lattice operators, Hamiltonians, and thermal triviality -/

/-- Computational basis of a spin system on `Λ` with local dimension `d`. -/
abbrev SpinBasis (Λ : Finset Site) (d : ℕ) : Type :=
  (x : Λ) → Fin d

/-- Operator algebra `B(H_Λ)` on the finite spin lattice `Λ`. -/
abbrev SpinOp (Λ : Finset Site) (d : ℕ) : Type :=
  Matrix (SpinBasis Λ d) (SpinBasis Λ d) ℂ

/-- An operator `A` on `Λ` is supported on `S` if it acts as identity on `Λ \ S`. -/
def SpinSupportedOn {Λ : Finset Site} {d : ℕ} (S : Finset Site) (A : SpinOp Λ d) : Prop :=
  (∀ σ τ : SpinBasis Λ d, (∃ x : Λ, (x : Site) ∉ S ∧ σ x ≠ τ x) → A σ τ = 0) ∧
  (∀ σ₁ τ₁ σ₂ τ₂ : SpinBasis Λ d,
    (∀ x : Λ, (x : Site) ∈ S → σ₁ x = σ₂ x ∧ τ₁ x = τ₂ x) →
    (∀ x : Λ, (x : Site) ∉ S → σ₁ x = τ₁ x ∧ σ₂ x = τ₂ x) →
    A σ₁ τ₁ = A σ₂ τ₂)

/-- Restrict a spin basis configuration from `Λ` to a subset `S ⊆ Λ`. -/
def restrictSpin {Λ S : Finset Site} {d : ℕ} (hS : S ⊆ Λ)
    (σ : SpinBasis Λ d) : SpinBasis S d :=
  fun x => σ ⟨x.1, hS x.2⟩

/-- Merge spin basis configurations on `S` and `Λ \ S` into a configuration on `Λ`. -/
def mergeSpin {Λ S : Finset Site} {d : ℕ}
    (σ : SpinBasis S d) (η : SpinBasis (Λ \ S) d) : SpinBasis Λ d :=
  fun x =>
    if hx : (x : Site) ∈ S then
      σ ⟨x.1, hx⟩
    else
      η ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩

/-- Embed a spin operator on `S ⊆ Λ` as `A_S ⊗ I_{Λ \ S}` on `Λ`. -/
def embedSpinOp {Λ S : Finset Site} {d : ℕ} (hS : S ⊆ Λ)
    (A : SpinOp S d) : SpinOp Λ d :=
  fun σ τ =>
    if ∀ x : Λ, (x : Site) ∉ S → σ x = τ x then
      A (restrictSpin hS σ) (restrictSpin hS τ)
    else
      0

/-- Partial trace `Tr_{Λ \ S}` from `SpinOp Λ d` to `SpinOp S d`. -/
def partialTraceSpin {Λ S : Finset Site} {d : ℕ}
    (A : SpinOp Λ d) : SpinOp S d :=
  fun σ τ => ∑ η : SpinBasis (Λ \ S) d, A (mergeSpin σ η) (mergeSpin τ η)

/-- Normalized restriction of an operator supported on `D ⊆ Λ` to `SpinOp D d`
(evaluating at the canonical zero configuration on `Λ \ D`, avoiding any factor of `d^{|Λ \ D|}`). -/
def restrictSpinOp {Λ D : Finset Site} {d : ℕ} (hd : 0 < d)
    (A : SpinOp Λ d) : SpinOp D d :=
  fun σ τ => A (mergeSpin σ (fun _ => ⟨0, hd⟩)) (mergeSpin τ (fun _ => ⟨0, hd⟩))

/-- A finite-range commuting spin Hamiltonian `H₀ = ∑ h_Y` plus arbitrary
Hermitian local perturbation `V = ∑ v_Y` on `Λ`, as in Theorem B1 (Theorem 5.1). -/
structure CommutingPerturbedSpinHam (Λ : Finset Site) (d R : ℕ) (J lam : ℝ) where
  hd : 1 ≤ d
  hR : 1 ≤ R
  hJ : 0 ≤ J
  hlam : 0 ≤ lam
  h : Finset Site → SpinOp Λ d
  v : Finset Site → SpinOp Λ d
  h_supp : ∀ Y : Finset Site, SpinSupportedOn Y (h Y)
  h_sub : ∀ Y : Finset Site, h Y ≠ 0 → Y ⊆ Λ
  h_diam : ∀ Y : Finset Site, h Y ≠ 0 → linfDiam Y ≤ R
  h_herm : ∀ Y : Finset Site, (h Y).IsHermitian
  h_comm : ∀ Y₁ Y₂ : Finset Site, h Y₁ * h Y₂ = h Y₂ * h Y₁
  h_bound : ∀ x ∈ Λ, ∑ Y ∈ Λ.powerset.filter (fun Y => x ∈ Y), opNorm (h Y) ≤ J
  v_supp : ∀ Y : Finset Site, SpinSupportedOn Y (v Y)
  v_sub : ∀ Y : Finset Site, v Y ≠ 0 → Y ⊆ Λ
  v_diam : ∀ Y : Finset Site, v Y ≠ 0 → linfDiam Y ≤ R
  v_herm : ∀ Y : Finset Site, (v Y).IsHermitian
  v_bound : ∀ x ∈ Λ, ∑ Y ∈ Λ.powerset.filter (fun Y => x ∈ Y), opNorm (v Y) ≤ lam

/-- Unperturbed commuting Hamiltonian `H₀ = ∑_{Y ⊆ Λ} h_Y`. -/
def CommutingPerturbedSpinHam.H0 {Λ : Finset Site} {d R : ℕ} {J lam : ℝ}
    (sys : CommutingPerturbedSpinHam Λ d R J lam) : SpinOp Λ d :=
  ∑ Y ∈ Λ.powerset, sys.h Y

/-- Perturbation `V = ∑_{Y ⊆ Λ} v_Y`. -/
def CommutingPerturbedSpinHam.V {Λ : Finset Site} {d R : ℕ} {J lam : ℝ}
    (sys : CommutingPerturbedSpinHam Λ d R J lam) : SpinOp Λ d :=
  ∑ Y ∈ Λ.powerset, sys.v Y

/-- Total perturbed Hamiltonian `H = H₀ + V`. -/
def CommutingPerturbedSpinHam.H {Λ : Finset Site} {d R : ℕ} {J lam : ℝ}
    (sys : CommutingPerturbedSpinHam Λ d R J lam) : SpinOp Λ d :=
  sys.H0 + sys.V

/-- Whole-term restriction of `H = H₀ + V` to a core `D ⊆ Λ` (keeping only terms with `Y ⊆ D`). -/
def CommutingPerturbedSpinHam.HCore {Λ : Finset Site} {d R : ℕ} {J lam : ℝ}
    (sys : CommutingPerturbedSpinHam Λ d R J lam) (D : Finset Site) : SpinOp D d :=
  ∑ Y ∈ D.powerset,
    restrictSpinOp (Nat.lt_of_lt_of_le Nat.zero_lt_one sys.hd) (sys.h Y + sys.v Y)

/-- Threshold `a = 10⁻¹² / (12R + 1)²` from Theorem B1. -/
noncomputable def b1ParamA (R : ℕ) : ℝ :=
  (10 : ℝ) ^ (-12 : ℤ) / ((12 * R + 1 : ℕ) : ℝ) ^ 2

/-- Threshold `λ₀(β, J, R) = β⁻¹ e^{-β J (2R+1)²} log(1 + a/2)` from Theorem B1. -/
noncomputable def b1Lambda0 (β J : ℝ) (R : ℕ) : ℝ :=
  β⁻¹ * Real.exp (-β * J * ((2 * R + 1 : ℕ) : ℝ) ^ 2) * Real.log (1 + b1ParamA R / 2)

/-- Spin basis with local ancilla registers `anc : Λ → ℕ` (`anc x ≥ 1`). -/
abbrev SpinBasisAnc (Λ : Finset Site) (d : ℕ) (anc : Λ → ℕ) : Type :=
  (x : Λ) → Fin d × Fin (anc x)

/-- Operator algebra on `Λ` with local ancilla registers. -/
abbrev SpinOpAnc (Λ : Finset Site) (d : ℕ) (anc : Λ → ℕ) : Type :=
  Matrix (SpinBasisAnc Λ d anc) (SpinBasisAnc Λ d anc) ℂ

/-- Operator on `Λ` with ancillas supported on `S ⊆ Λ`. -/
def SpinAncSupportedOn {Λ : Finset Site} {d : ℕ} {anc : Λ → ℕ}
    (S : Finset Site) (A : SpinOpAnc Λ d anc) : Prop :=
  (∀ σ τ : SpinBasisAnc Λ d anc, (∃ x : Λ, (x : Site) ∉ S ∧ σ x ≠ τ x) → A σ τ = 0) ∧
  (∀ σ₁ τ₁ σ₂ τ₂ : SpinBasisAnc Λ d anc,
    (∀ x : Λ, (x : Site) ∈ S → σ₁ x = σ₂ x ∧ τ₁ x = τ₂ x) →
    (∀ x : Λ, (x : Site) ∉ S → σ₁ x = τ₁ x ∧ σ₂ x = τ₂ x) →
    A σ₁ τ₁ = A σ₂ τ₂)

/-- Partial trace over all local ancilla registers. -/
def partialTraceSpinAnc {Λ : Finset Site} {d : ℕ} {anc : Λ → ℕ}
    (A : SpinOpAnc Λ d anc) : SpinOp Λ d :=
  fun σ τ => ∑ η : (x : Λ) → Fin (anc x), A (fun x => (σ x, η x)) (fun x => (τ x, η x))

/-- Tensor product of single-site density matrices on `Λ` with local ancillas. -/
def prodSpinAncState {Λ : Finset Site} {d : ℕ} {anc : Λ → ℕ}
    (loc : (x : Λ) → Matrix (Fin d × Fin (anc x)) (Fin d × Fin (anc x)) ℂ) :
    SpinOpAnc Λ d anc :=
  fun σ τ => ∏ x : Λ, loc x (σ x) (τ x)

/-- A single layer of disjoint local unitary gates of `ℓ∞`-diameter at most `diamBound`. -/
structure SpinCircuitLayer (Λ : Finset Site) (d : ℕ) (anc : Λ → ℕ) where
  diamBound : ℕ
  gates : List (Finset Site × SpinOpAnc Λ d anc)
  hDisj : gates.Pairwise fun g₁ g₂ => Disjoint g₁.1 g₂.1
  hSub : ∀ g ∈ gates, g.1 ⊆ Λ
  hDiam : ∀ g ∈ gates, linfDiam g.1 ≤ diamBound
  hSupp : ∀ g ∈ gates, SpinAncSupportedOn g.1 g.2
  hUnit : ∀ g ∈ gates, IsUnitaryMat g.2

/-- Total unitary of a single spin circuit layer. -/
def SpinCircuitLayer.unitary {Λ : Finset Site} {d : ℕ} {anc : Λ → ℕ}
    (layer : SpinCircuitLayer Λ d anc) : SpinOpAnc Λ d anc :=
  layer.gates.foldr (fun g acc => g.2 * acc) 1

/-- Total unitary of a sequence of spin circuit layers. -/
def spinCircuitUnitary {Λ : Finset Site} {d : ℕ} {anc : Λ → ℕ}
    (layers : List (SpinCircuitLayer Λ d anc)) : SpinOpAnc Λ d anc :=
  layers.foldr (fun layer acc => layer.unitary * acc) 1

/-- Total range `∑ r_k` of a spin circuit. -/
def spinCircuitRange {Λ : Finset Site} {d : ℕ} {anc : Λ → ℕ}
    (layers : List (SpinCircuitLayer Λ d anc)) : ℕ :=
  (layers.map SpinCircuitLayer.diamBound).sum

/-- Hastings `(ℓ, ε)`-thermal triviality (`[GoI, Definition 2.1]`, unbounded classical form). -/
def IsSpinThermallyTrivial (Λ : Finset Site) (d : ℕ) (ℓ ε : ℝ) (ρ : SpinOp Λ d) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ) (anc : Fin m → Λ → ℕ)
    (loc : (α : Fin m) → (x : Λ) → Matrix (Fin d × Fin (anc α x)) (Fin d × Fin (anc α x)) ℂ)
    (layers : (α : Fin m) → List (SpinCircuitLayer Λ d (anc α))),
    (∀ α : Fin m, 0 ≤ p α) ∧
    (∑ α : Fin m, p α = 1) ∧
    (∀ α : Fin m, ∀ x : Λ, 1 ≤ anc α x) ∧
    (∀ α : Fin m, ∀ x : Λ, IsDensityMat (loc α x)) ∧
    (∀ α : Fin m, (spinCircuitRange (layers α) : ℝ) ≤ ℓ) ∧
    traceNorm (ρ - ∑ α : Fin m, (p α : ℂ) •
      partialTraceSpinAnc
        (spinCircuitUnitary (layers α) * prodSpinAncState (loc α) *
          (spinCircuitUnitary (layers α))ᴴ)) ≤ ε

/-- Product of commuting positive operators supported on disjoint contact strips `K_1, …, K_p`. -/
def prodSpinContacts {K : Finset Site} {p d : ℕ} {Ki : Fin p → Finset Site}
    (hKi : ∀ i : Fin p, Ki i ⊆ K)
    (σ : (i : Fin p) → SpinOp (Ki i) d) : SpinOp K d :=
  (List.finRange p).foldr (fun i acc => embedSpinOp (hKi i) (σ i) * acc) 1

/-- Operator-order corner contact factorization (`[GoI, (3.1)]` with `δ = 0` and bad fraction `q`). -/
def SatisfiesSpinCornerOrder {D : Finset Site} {p d : ℕ} {Ki : Fin p → Finset Site}
    (_hKi : ∀ i : Fin p, Ki i ⊆ D) (q : ℝ) (W : SpinOp D d) : Prop :=
  let K : Finset Site := Finset.univ.biUnion Ki
  have hKsub : ∀ i : Fin p, Ki i ⊆ K := fun i _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
  ∃ (m : ℕ) (w : Fin m → SpinOp D d) (good : Finset (Fin m)),
    (∀ u : Fin m, (w u).PosSemidef) ∧
    W = ∑ u : Fin m, w u ∧
    (∀ u ∈ good, ∃ σ : (i : Fin p) → SpinOp (Ki i) d,
      (∀ i : Fin p, (σ i).PosSemidef) ∧
      partialTraceSpin (Λ := D) (S := K) (w u) = prodSpinContacts hKsub σ) ∧
    loewnerLe
      (partialTraceSpin (Λ := D) (S := K) (∑ u ∈ goodᶜ, w u))
      ((q : ℂ) • partialTraceSpin (Λ := D) (S := K) W)

/-! ## 4. Majorana fermion algebra `Cl(Λ)`, `Cl⁺(Λ)`, CAR conditional expectation, and fermionic triviality -/

/-- Complex fermion pair index `(site, pairIndex)` on `Λ` with `m₀ = 2 k₀` Majoranas per site. -/
abbrev FermPairIdx (Λ : Finset Site) (k₀ : ℕ) : Type :=
  Λ × Fin k₀

/-- Individual Majorana mode index `(site, pairIndex, 0 or 1)`. -/
abbrev MajoranaIdx (Λ : Finset Site) (k₀ : ℕ) : Type :=
  FermPairIdx Λ k₀ × Fin 2

/-- Fock basis on `Λ` with `k₀` complex fermion modes (`2 k₀` Majoranas) per site. -/
abbrev FockBasis (Λ : Finset Site) (k₀ : ℕ) : Type :=
  FermPairIdx Λ k₀ → Bool

/-- Full Clifford algebra `Cl(Λ)` represented concretely as complex matrices on Fock space. -/
abbrev ClOp (Λ : Finset Site) (k₀ : ℕ) : Type :=
  Matrix (FockBasis Λ k₀) (FockBasis Λ k₀) ℂ

/-- Strict lexicographic order on `Site = ℤ × ℤ`. -/
def siteLt (x y : Site) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

instance : DecidableRel siteLt := fun x y =>
  inferInstanceAs (Decidable (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)))

/-- Strict lexicographic order on `FermPairIdx Λ k₀`. -/
def fermPairLt {Λ : Finset Site} {k₀ : ℕ} (p q : FermPairIdx Λ k₀) : Prop :=
  siteLt p.1.1 q.1.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

instance {Λ : Finset Site} {k₀ : ℕ} : DecidableRel (@fermPairLt Λ k₀) := fun p q =>
  inferInstanceAs (Decidable (siteLt p.1.1 q.1.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))

/-- Non-strict total order on `MajoranaIdx Λ k₀` for canonical monomial ordering. -/
def majoranaLe {Λ : Finset Site} {k₀ : ℕ} (a b : MajoranaIdx Λ k₀) : Prop :=
  a = b ∨ fermPairLt a.1 b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

instance {Λ : Finset Site} {k₀ : ℕ} : DecidableRel (@majoranaLe Λ k₀) := fun a b =>
  inferInstanceAs (Decidable (a = b ∨ fermPairLt a.1 b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)))

/-- Jordan--Wigner parity sign `∏_{q < p} (-1)^{σ(q)}`. -/
def jwSign {Λ : Finset Site} {k₀ : ℕ} (p : FermPairIdx Λ k₀)
    (σ : FockBasis Λ k₀) : ℂ :=
  ∏ q ∈ Finset.univ.filter (fun q : FermPairIdx Λ k₀ => fermPairLt q p),
    if σ q then (-1 : ℂ) else 1

/-- Concrete Hermitian Majorana matrix `γ_a` (`{γ_a, γ_b} = 2 δ_{ab}`, `γ_a† = γ_a`). -/
def majorana {Λ : Finset Site} {k₀ : ℕ} (a : MajoranaIdx Λ k₀) : ClOp Λ k₀ :=
  fun σ τ =>
    if τ = Function.update σ a.1 (!σ a.1) then
      if a.2 = 0 then
        jwSign a.1 σ
      else
        jwSign a.1 σ * (if σ a.1 then Complex.I else -Complex.I)
    else
      0

/-- Total fermion parity operator `P = ∏_p (-1)^{n_p}` on `Cl(Λ)`. -/
def parityOp {Λ : Finset Site} {k₀ : ℕ} : ClOp Λ k₀ :=
  fun σ τ =>
    if σ = τ then
      ∏ p : FermPairIdx Λ k₀, if σ p then (-1 : ℂ) else 1
    else
      0

/-- Parity-even subalgebra `Cl⁺(Λ) = {X ∈ Cl(Λ) : P X = X P}`. -/
def IsParityEven {Λ : Finset Site} {k₀ : ℕ} (X : ClOp Λ k₀) : Prop :=
  parityOp * X = X * parityOp

/-- Subset of Majorana indices lying in `S`. -/
def modesOf (Λ : Finset Site) (k₀ : ℕ) (S : Finset Site) : Finset (MajoranaIdx Λ k₀) :=
  Finset.univ.filter fun a : MajoranaIdx Λ k₀ => (a.1.1 : Site) ∈ S

/-- Canonical sorted list of Majorana indices. -/
noncomputable def majoranaOrderedList {Λ : Finset Site} {k₀ : ℕ}
    (I : Finset (MajoranaIdx Λ k₀)) : List (MajoranaIdx Λ k₀) :=
  I.toList.mergeSort fun a b => decide (majoranaLe a b)

/-- Ordered Majorana monomial `γ_I = ∏_{a ∈ I} γ_a`. -/
noncomputable def majoranaMonomial {Λ : Finset Site} {k₀ : ℕ}
    (I : Finset (MajoranaIdx Λ k₀)) : ClOp Λ k₀ :=
  (majoranaOrderedList I).foldr (fun a acc => majorana a * acc) 1

/-- Fermionic support predicate: `X` lies in the `ℂ`-span of Majorana monomials on `S`. -/
def IsFermSupportedOn {Λ : Finset Site} {k₀ : ℕ}
    (S : Finset Site) (X : ClOp Λ k₀) : Prop :=
  X ∈ Submodule.span ℂ ((modesOf Λ k₀ S).powerset.image majoranaMonomial : Set (ClOp Λ k₀))

/-- Lift a Majorana index from `S ⊆ Λ` to `Λ`. -/
def liftMode {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (a : MajoranaIdx S k₀) : MajoranaIdx Λ k₀ :=
  ((⟨a.1.1.1, hS a.1.1.2⟩, a.1.2), a.2)

/-- Lift a finset of Majorana modes from `S ⊆ Λ` to `Λ`. -/
def liftModes {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (I : Finset (MajoranaIdx S k₀)) : Finset (MajoranaIdx Λ k₀) :=
  I.image (liftMode hS)

/-- Canonical `*`-algebra embedding `Cl(S) → Cl(Λ)` sending `γ_a^{(S)} ↦ γ_a^{(Λ)}`. -/
noncomputable def embedFerm {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (X : ClOp S k₀) : ClOp Λ k₀ :=
  ((2 : ℂ) ^ (k₀ * S.card))⁻¹ •
    ∑ I ∈ (Finset.univ : Finset (MajoranaIdx S k₀)).powerset,
      ((majoranaMonomial I)ᴴ * X).trace • majoranaMonomial (liftModes hS I)

/-- Normalized restriction `Cl(Λ) → Cl(S)` (left inverse to `embedFerm`, dividing by `2^{k₀ |Λ|}`). -/
noncomputable def restrictFermOp {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (X : ClOp Λ k₀) : ClOp S k₀ :=
  ((2 : ℂ) ^ (k₀ * Λ.card))⁻¹ •
    ∑ I ∈ (Finset.univ : Finset (MajoranaIdx S k₀)).powerset,
      ((majoranaMonomial (liftModes hS I))ᴴ * X).trace • majoranaMonomial I

/-- Mode-grouped fermionic partial trace `Tr_{Λ \ S} : Cl(Λ) → Cl(S)`
(equals `2^{k₀ |Λ \ S|} • restrictFermOp hS X`). -/
noncomputable def fermPartialTrace {Λ S : Finset Site} {k₀ : ℕ} (hS : S ⊆ Λ)
    (X : ClOp Λ k₀) : ClOp S k₀ :=
  ((2 : ℂ) ^ (k₀ * S.card))⁻¹ •
    ∑ I ∈ (Finset.univ : Finset (MajoranaIdx S k₀)).powerset,
      ((majoranaMonomial (liftModes hS I))ᴴ * X).trace • majoranaMonomial I

/-- CAR conditional expectation `ℰ_S(X) = 2^{-m₀ |Λ \ S|} ∑_{M ∈ M(Λ \ S)} M† X M`
from Lemma C.2, equation `(C.3)`. -/
noncomputable def carCondExp {Λ : Finset Site} {k₀ : ℕ}
    (S : Finset Site) (X : ClOp Λ k₀) : ClOp Λ k₀ :=
  ((2 : ℂ) ^ (2 * k₀ * (Λ \ S).card))⁻¹ •
    ∑ I ∈ (modesOf Λ k₀ (Λ \ S)).powerset,
      (majoranaMonomial I)ᴴ * X * majoranaMonomial I

/-- Quadratic Majorana Hamiltonian `H₀ = (i/4) γᵀ A₀ γ` plus finite-range parity-even
perturbation `V = ∑_{x ∈ Λ} λ V̂_x`, as in Theorem B2 (Theorem 6.1). -/
structure QuadraticMajoranaHam (Λ : Finset Site) (k₀ r : ℕ) (J lam : ℝ) where
  hk₀ : 1 ≤ k₀
  hJ : 0 ≤ J
  hlam : 0 ≤ lam
  A₀ : Matrix (MajoranaIdx Λ k₀) (MajoranaIdx Λ k₀) ℝ
  hSkew : A₀ᵀ = -A₀
  hRange : ∀ a b : MajoranaIdx Λ k₀, r < l1Dist a.1.1.1 b.1.1.1 → A₀ a b = 0
  hNorm : opNorm (A₀.map Complex.ofReal) ≤ J
  V_hat : Λ → ClOp Λ k₀
  hV_herm : ∀ x : Λ, (V_hat x).IsHermitian
  hV_even : ∀ x : Λ, IsParityEven (V_hat x)
  hV_supp : ∀ x : Λ, IsFermSupportedOn (l1Ball Λ r x.1) (V_hat x)
  hV_norm : ∀ x : Λ, opNorm (V_hat x) ≤ 1

/-- Quadratic reference Hamiltonian `H₀ = (i/4) ∑_{a,b} (A₀)_{ab} γ_a γ_b`. -/
noncomputable def QuadraticMajoranaHam.H0 {Λ : Finset Site} {k₀ r : ℕ} {J lam : ℝ}
    (sys : QuadraticMajoranaHam Λ k₀ r J lam) : ClOp Λ k₀ :=
  (Complex.I / 4) • ∑ a : MajoranaIdx Λ k₀, ∑ b : MajoranaIdx Λ k₀,
    (sys.A₀ a b : ℂ) • (majorana a * majorana b)

/-- Perturbation `V(λ) = ∑_{x ∈ Λ} λ V̂_x`. -/
noncomputable def QuadraticMajoranaHam.V {Λ : Finset Site} {k₀ r : ℕ} {J lam : ℝ}
    (sys : QuadraticMajoranaHam Λ k₀ r J lam) : ClOp Λ k₀ :=
  ∑ x : Λ, (lam : ℂ) • sys.V_hat x

/-- Total interacting Majorana Hamiltonian `H = H₀ + V`. -/
noncomputable def QuadraticMajoranaHam.H {Λ : Finset Site} {k₀ r : ℕ} {J lam : ℝ}
    (sys : QuadraticMajoranaHam Λ k₀ r J lam) : ClOp Λ k₀ :=
  sys.H0 + sys.V

/-- Product of commuting parity-even operators supported on disjoint contact strips `K_1, …, K_p`. -/
noncomputable def prodFermContacts {K : Finset Site} {p k₀ : ℕ} {Ki : Fin p → Finset Site}
    (hKi : ∀ i : Fin p, Ki i ⊆ K)
    (σ : (i : Fin p) → ClOp (Ki i) k₀) : ClOp K k₀ :=
  (List.finRange p).foldr (fun i acc => embedFerm (hKi i) (σ i) * acc) 1


/-! ## 5. Named typed hypotheses for cited external and companion results -/

/-- **[BV05] Commuting-algebra structure lemma**
(Bravyi & Vyalyi, *Quantum Information and Computation* 5(3):187–215, 2005, Lemma 8).
Every finite-dimensional unital `*`-subalgebra `𝒜 ⊆ B(H)` induces a unitary block
decomposition `H ≅ ⨁_α (V_α ⊗ W_α)` in which `𝒜` acts as `M_α ⊗ I` and its commutant
`𝒜'` acts as `I ⊗ N_α`. -/
def BravyiVyalyi2005Structure : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (𝒜 : StarSubalgebra ℂ (Matrix ι ι ℂ)),
    ∃ (k : ℕ) (n m : Fin k → ℕ)
      (e : ι ≃ Σ α : Fin k, Fin (n α) × Fin (m α))
      (U : Matrix ι ι ℂ),
      IsUnitaryMat U ∧
      (∀ A : Matrix ι ι ℂ, A ∈ 𝒜 →
        ∃ M : (α : Fin k) → Matrix (Fin (n α)) (Fin (n α)) ℂ,
          ∀ (α β : Fin k) (i₁ : Fin (n α)) (j₁ : Fin (m α))
            (i₂ : Fin (n β)) (j₂ : Fin (m β)),
            (U * A * Uᴴ) (e.symm ⟨α, (i₁, j₁)⟩) (e.symm ⟨β, (i₂, j₂)⟩) =
              if h : α = β then
                if j₁ = h ▸ j₂ then M α i₁ (h ▸ i₂) else 0
              else 0) ∧
      (∀ B : Matrix ι ι ℂ, (∀ A : Matrix ι ι ℂ, A ∈ 𝒜 → A * B = B * A) →
        ∃ N : (α : Fin k) → Matrix (Fin (m α)) (Fin (m α)) ℂ,
          ∀ (α β : Fin k) (i₁ : Fin (n α)) (j₁ : Fin (m α))
            (i₂ : Fin (n β)) (j₂ : Fin (m β)),
            (U * B * Uᴴ) (e.symm ⟨α, (i₁, j₁)⟩) (e.symm ⟨β, (i₂, j₂)⟩) =
              if h : α = β then
                if i₁ = h ▸ i₂ then N α j₁ (h ▸ j₂) else 0
              else 0)

/-- BKAR interpolation Gram matrix `t_{ab}(ℱ, s)` for a forest `ℱ` on `Fin q` and edge
parameters `s : Sym2 (Fin q) → ℝ` in `[0, 1]`: `t_{aa} = 1`, `t_{ab} = 0` if `a, b` lie
in distinct trees of `ℱ`, and `t_{ab} = min_{e ∈ path} s(e)` otherwise. -/
noncomputable def bkarGramMatrix {q : ℕ} (ℱ : SimpleGraph (Fin q))
    (s : Sym2 (Fin q) → ℝ) (a b : Fin q) : ℝ :=
  if a = b then 1
  else
    open Classical in
    if ℱ.Reachable a b then
      sInf {r : ℝ | ∃ w : ℱ.Walk a b, w.IsPath ∧
        r = (w.edges.map s).foldr min 1}
    else 0

/-- Symmetric edge perturbation direction `E_{ab}` for an unordered pair `e = s(a, b)`. -/
def symEdgeDir {q : ℕ} (e : Sym2 (Fin q)) (a b : Fin q) : ℝ :=
  if s(a, b) = e ∧ a ≠ b then 1 else 0

/-- Iterated directional partial derivative of `F` along a list of edges `es`. -/
noncomputable def iterEdgeDeriv {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (es : List (Sym2 (Fin q))) (F : (Fin q → Fin q → ℝ) → E) :
    (Fin q → Fin q → ℝ) → E :=
  es.foldr (fun e g => fun t => fderiv ℝ g t (symEdgeDir e)) F

/-- **[AR95] BKAR Forest Formula**
(Abdesselam & Rivasseau, *Lecture Notes in Physics* 446, pp. 7–36, 1995, Theorem III.1).
For any finite block set `Fin q` and smooth matrix-valued function `F` of symmetric
interpolation parameters `t_{ab}` (`t_{aa} = 1`), `F(1)` equals the sum over acyclic
forests `ℱ` on `Fin q` of the integral over the unit hypercube `s ∈ [0, 1]^{Sym2 (Fin q)}`
(which has Lebesgue measure `1` on non-edge coordinates, since `bkarGramMatrix ℱ s` depends
only on `e ∈ ℱ.edgeSet`) of the `|ℱ|`-fold mixed partial derivative along the edges of `ℱ`
evaluated at the PSD BKAR Gram matrix `bkarGramMatrix ℱ s`. -/
def AbdesselamRivasseau1995BKAR : Prop :=
  open Classical in
  ∀ (q : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (F : (Fin q → Fin q → ℝ) → Matrix ι ι ℂ),
    (∀ (ℱ : SimpleGraph (Fin q)) (s : Sym2 (Fin q) → ℝ),
      ℱ.IsAcyclic → (∀ e : Sym2 (Fin q), 0 ≤ s e ∧ s e ≤ 1) →
      (Matrix.of (fun a b : Fin q => (bkarGramMatrix ℱ s a b : ℂ))).PosSemidef) ∧
    (ContDiff ℝ ∞ F →
      F (fun _ _ => 1) =
        ∑ ℱ ∈ (Finset.univ.filter fun G : SimpleGraph (Fin q) => G.IsAcyclic),
          ∫ s in Set.univ.pi (fun _ : Sym2 (Fin q) => Set.Icc (0 : ℝ) 1),
            iterEdgeDeriv ℱ.edgeFinset.toList F (bkarGramMatrix ℱ s))


/-! ## Compared Main Theorems -/

/-- **Theorem B1 (Theorem 5.1, combined).**
Given `[BV05]` (`BravyiVyalyi2005Structure`), both Parts (a) and (b) hold simultaneously
under all stated hypotheses (with `c_R` and `g₀` depending only on `R`, and `C_pref`
depending only on `(R, C_K, C_asp)`). -/
theorem theorem_B1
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
                (gibbsUnnorm β (sys.HCore D))) := by
  sorry

/-- **Theorem B2 (Theorem 6.1), Part (1): Two-Sided Loewner Contact Factorization.**
Given `[AR95]` (`AbdesselamRivasseau1995BKAR`), for every `k₀ ≥ 1` (`m₀ = 2 k₀`), `r : ℕ`,
`β > 0`, `J ≥ 0`, there exist a geometry-free microscopic perturbation threshold `lam₀ > 0`
and decay rate `c > 0` (depending only on `(β, J, r, k₀)`), such that for every fixed
contact-geometry bounds `C_K > 0`, `C_asp ≥ 1`, there exist `C₀ > 0` and `g₀ : ℕ`
(independent of `H_side`, `Lx`, `Ly`, `g`) such that for any rectangle `openRect Lx Ly`
with side-anchored contacts `C : SideAnchoredContacts Lx Ly g H_side C_K C_asp` (`g ≥ g₀`)
and any `sys : QuadraticMajoranaHam (openRect Lx Ly) k₀ r J lam` with `0 ≤ lam ≤ lam₀`,
the unnormalized contact marginal `ρ_K = fermPartialTrace hK (gibbsUnnorm β sys.H)` satisfies
`(1 - C₀ e^{-c g}) ∏_i σ_i ≤ₗ ρ_K ≤ₗ (1 + C₀ e^{-c g}) ∏_i σ_i` for strictly positive
parity-even operators `σ_i > 0` supported on `C.K i`. -/
theorem theorem_B2_part_1
    (hBKAR : AbdesselamRivasseau1995BKAR)
    (k₀ r : ℕ) (β J : ℝ)
    (hk₀ : 1 ≤ k₀) (hβ : 0 < β) (hJ : 0 ≤ J) :
    ∃ (lam₀ c : ℝ), 0 < lam₀ ∧ 0 < c ∧
      ∀ (C_K C_asp : ℝ), 0 < C_K → 1 ≤ C_asp →
        ∃ (C₀ : ℝ) (g₀ : ℕ), 0 < C₀ ∧
          ∀ (Lx Ly g : ℕ) (H_side lam : ℝ)
            (C : SideAnchoredContacts Lx Ly g H_side C_K C_asp)
            (sys : QuadraticMajoranaHam (openRect Lx Ly) k₀ r J lam),
            g₀ ≤ g → lam ≤ lam₀ →
            let K : Finset Site := C.union
            have hKsub : ∀ i : Fin C.p, C.K i ⊆ K := fun i _ hx =>
              Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
            have hKsubT : K ⊆ openRect Lx Ly := Finset.biUnion_subset.mpr fun i _ => C.hSub i
            ∃ σ : (i : Fin C.p) → ClOp (C.K i) k₀,
              (∀ i : Fin C.p, (σ i).PosDef ∧ IsParityEven (σ i)) ∧
              loewnerLe
                (((1 - C₀ * Real.exp (-c * (g : ℝ)) : ℝ) : ℂ) • prodFermContacts hKsub σ)
                (fermPartialTrace hKsubT (gibbsUnnorm β sys.H)) ∧
              loewnerLe
                (fermPartialTrace hKsubT (gibbsUnnorm β sys.H))
                (((1 + C₀ * Real.exp (-c * (g : ℝ)) : ℝ) : ℂ) • prodFermContacts hKsub σ) := by
  sorry

end PerturbedThermalTriviality
