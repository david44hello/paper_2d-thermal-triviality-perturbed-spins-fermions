-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_LayoutInstrument

/-!
# A sequence of disjoint tile instruments

At a trial the other tiles are summed first. Their full operations
commute past the chosen outcome and preserve an even input supported
away from its core. Thus the tests apply to the current, generally
correlated resource without imposing independent outcome probabilities.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

open TrialAssembly TileInstrument LegProduct

/-- One tile with its physical decomposition data. -/
structure ContactTile (Λ : Finset Site) (k : ℕ) (p : ℝ) where
  x : Site
  T : Finset Site
  B : Finset Site
  D : Finset Site
  hT : T ⊆ Λ
  hB : B ⊆ T
  hD : D ⊆ T
  bd : Disjoint B D
  cover : B ∪ D = T
  j : ℕ
  hj : 1 ≤ j
  K : Fin j → Finset Site
  arm : Fin j → Finset Site
  disj : ∀ i l, i ≠ l → Disjoint (arm i) (arm l)
  sub : ∀ i, K i ⊆ arm i
  upper : ∀ i, arm i ⊆ B ∪ K i
  core : ∀ i, K i ⊆ D
  W : ClOp D k
  q : ℝ
  δ : ℝ
  hq : 0 ≤ q
  hd : 0 ≤ δ
  hp : 2*q ≤ p
  contact : SatisfiesFermContactLoewner core q δ W
  F : Fin j → ClOp T k
  hf : Local arm F
  Z : ClOp T k
  hz : IsParityEven Z
  herr : opNorm Z ≤ 1 / 9
  small : δ + 6 * opNorm Z < 1

namespace ContactTile

variable {Λ : Finset Site} {k : ℕ} {p : ℝ} (A : ContactTile Λ k p)

noncomputable def operator := (1 + A.Z) * prod A.F (List.finRange A.j)

lemma operator_even : IsParityEven A.operator :=
  isParityEven_mul (isParityEven_add isParityEven_one A.hz) (prod_local A.arm A.hf _).2

lemma input : A.W.PosSemidef ∧ IsParityEven A.W := by
  obtain ⟨m, ω, _, hw, hsum, _⟩ := A.contact
  rw [hsum]
  exact ⟨posSemidef_sum_b1 _ _ (fun i _ => (hw i).1), isParityEven_sum _ _ (fun i _ => (hw i).2)⟩

noncomputable def act (ω : ClOp A.D k) (R : ClOp Λ k) :=
  applyTile A.hT A.hD A.operator R ω

def Good (ω : ClOp A.D k) :=
  Clean A.hB A.hD A.arm A.operator ω (A.δ + 6*opNorm A.Z)

def Ready (R : ClOp Λ k) : Prop := IsFermSupportedOn (Λ \ A.D) R

lemma act_pos {ω : ClOp A.D k} {R : ClOp Λ k}
    (hr : R.PosSemidef) (hs : A.Ready R) (he : IsParityEven R)
    (hw : ω.PosSemidef) (hω : IsParityEven ω) :
    (A.act ω R).PosSemidef ∧ IsParityEven (A.act ω R) :=
  applyTile_positive_even A.hT A.hD hr hs he A.operator_even hw hω

noncomputable def left := embedFerm A.hT A.operator

noncomputable def right (ω : ClOp A.D k) :=
  embedFerm (A.hD.trans A.hT) ω * A.leftᴴ

lemma action (ω : ClOp A.D k) (R : ClOp Λ k) :
    A.act ω R = A.left * R * A.right ω := by
  simp only [act, applyTile, LinearMap.coe_mk, AddHom.coe_mk, left, right, Matrix.mul_assoc]

lemma left_local : IsFermSupportedOn A.T A.left ∧ IsParityEven A.left :=
  ⟨embedFerm_isFermSupportedOn _ _, embedFerm_isParityEven _ A.operator_even⟩

lemma right_local (ω : ClOp A.D k) : IsFermSupportedOn A.T (A.right ω) :=
  isFermSupportedOn_mul_cg (isFermSupportedOn_mono A.hD (embedFerm_isFermSupportedOn _ _))
    (isFermSupportedOn_conjTranspose A.left_local.1)

lemma right_even {ω : ClOp A.D k} (he : IsParityEven ω) : IsParityEven (A.right ω) :=
  isParityEven_mul (embedFerm_isParityEven _ he) (isParityEven_conjTranspose A.left_local.2)

lemma commute (B : ContactTile Λ k p) (hd : Disjoint A.T B.T)
    {ω : ClOp A.D k} {ρ : ClOp B.D k} (he : IsParityEven ω) (hf : IsParityEven ρ)
    (R : ClOp Λ k) : A.act ω (B.act ρ R) = B.act ρ (A.act ω R) := by
  have hl := lemma_C_2_part1_disjoint_even_comm _ _ _ _ hd A.left_local.1
    A.left_local.2 B.left_local.1 B.left_local.2
  have hr := lemma_C_2_part1_disjoint_even_comm _ _ _ _ hd (A.right_local ω)
    (A.right_even he) (B.right_local ρ) (B.right_even hf)
  simp only [action, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A.left B.left, hl, Matrix.mul_assoc, hr]

lemma ready_after (B : ContactTile Λ k p) (hd : Disjoint A.T B.T)
    {R : ClOp Λ k} (hs : A.Ready R) (ρ : ClOp B.D k) : A.Ready (B.act ρ R) := by
  have hsub : B.T ⊆ Λ \ A.D := fun _ hx =>
    Finset.mem_sdiff.mpr ⟨B.hT hx, fun h => Finset.disjoint_left.mp hd (A.hD h) hx⟩
  rw [action]
  exact isFermSupportedOn_mul_cg
    (isFermSupportedOn_mul_cg (isFermSupportedOn_mono hsub B.left_local.1) hs)
    (isFermSupportedOn_mono hsub (B.right_local _))

noncomputable def run (l : List (ContactTile Λ k p)) (R : ClOp Λ k) :=
  l.foldr (fun B acc => B.act B.W acc) R

lemma run_ready (l : List (ContactTile Λ k p)) {R : ClOp Λ k} (hs : A.Ready R)
    (hd : ∀ B ∈ l, Disjoint A.T B.T) : A.Ready (run l R) := by
  induction l with
  | nil => exact hs
  | cons B l ih =>
    exact A.ready_after B (hd _ List.mem_cons_self)
      (ih fun C h => hd C (List.mem_cons_of_mem _ h)) _

lemma run_commute (l : List (ContactTile Λ k p)) {ω : ClOp A.D k}
    (he : IsParityEven ω) (hd : ∀ B ∈ l, Disjoint A.T B.T) (R : ClOp Λ k) :
    A.act ω (run l R) = run l (A.act ω R) := by
  induction l with
  | nil => rfl
  | cons B l ih =>
    change A.act ω (B.act B.W (run l R)) = B.act B.W (run l (A.act ω R))
    rw [A.commute B (hd B List.mem_cons_self) he B.input.2,
      ih (fun C h => hd C (List.mem_cons_of_mem _ h))]

def Separate (A B : ContactTile Λ k p) := A.x ≠ B.x ∧ Disjoint A.T B.T

lemma run_positive (l : List (ContactTile Λ k p)) (hl : l.Pairwise Separate)
    {R : ClOp Λ k} (hr : R.PosSemidef) (he : IsParityEven R)
    (hs : ∀ A ∈ l, A.Ready R) :
    (run l R).PosSemidef ∧ IsParityEven (run l R) := by
  induction l with
  | nil => exact ⟨hr, he⟩
  | cons A l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hl
    obtain ⟨hp, he'⟩ := ih hl fun B h => hs B (List.mem_cons_of_mem _ h)
    exact A.act_pos hp (A.run_ready l (hs A List.mem_cons_self) (fun B h => (ha B h).2))
      he' A.input.1 A.input.2

/-- The output Y and its charged sites are recorded in processing order. -/
inductive Outcome : List (ContactTile Λ k p) → ClOp Λ k → Finset Site → ClOp Λ k → Prop where
  | done (R : ClOp Λ k) : Outcome [] R ∅ R
  | clean {A : ContactTile Λ k p} {l R U Y} {ω : ClOp A.D k}
      (hw : ω.PosSemidef) (he : IsParityEven ω) (hgood : A.Good ω)
      (h : Outcome l (A.act ω R) U Y) : Outcome (A :: l) R U Y
  | bad {A : ContactTile Λ k p} {l R U Y} {ω : ClOp A.D k}
      (hw : ω.PosSemidef) (he : IsParityEven ω)
      (h : Outcome l (A.act ω R) U Y) : Outcome (A :: l) R (insert A.x U) Y

variable {tiles : Finset Site} {cap : Site → ℕ} {E : Finset Site → Prop} {bound : ℝ}

lemma apply_trial (hc : 1 ≤ cap A.x) {R : ClOp Λ k}
    (hr : R.PosSemidef) (hs : A.Ready R) (he : IsParityEven R)
    (out : ClOp Λ k →ₗ[ℂ] ClOp Λ k) (htrace : ∀ Y, (out Y).trace = Y.trace)
    (hb : ∀ ω : ClOp A.D k, ω.PosSemidef → IsParityEven ω →
      Realizes tiles (spend A.x cap) (fun U => E (insert A.x U)) p bound (out (A.act ω R)))
    (hg : ∀ ω : ClOp A.D k, ω.PosSemidef → IsParityEven ω → A.Good ω →
      Realizes tiles (spend A.x cap) E p bound (out (A.act ω R))) :
    Realizes tiles cap E p bound (out (A.act A.W R)) :=
  charge_tile A.hT A.hB A.hD A.bd A.cover A.hj A.disj A.sub A.upper A.core
    A.x hc hr hs he A.hq A.hd A.hp A.contact A.F A.hf A.hz A.herr A.small out htrace hb hg

/-- Only the surviving terminal states require a word. A skipped
outcome never spends a second charge on a different tile. -/
theorem run_resolves (l : List (ContactTile Λ k p)) (hl : l.Pairwise Separate)
    {R : ClOp Λ k} (hr : R.PosSemidef) (he : IsParityEven R)
    (hs : ∀ A ∈ l, A.Ready R) (hc : ∀ A ∈ l, 1 ≤ cap A.x)
    (out : ClOp Λ k →ₗ[ℂ] ClOp Λ k) (htrace : ∀ Y, (out Y).trace = Y.trace)
    (hpos : ∀ Y : ClOp Λ k, Y.PosSemidef → (out Y).PosSemidef)
    (hout : ∀ U Y, Outcome l R U Y → E U → 0 < Y.trace.re →
      ∃ v : WordBranch Λ k bound, out Y = (Y.trace.re : ℂ) • v.target) :
    Realizes tiles cap E p bound (out (run l R)) := by
  induction l generalizing R cap E with
  | nil => refine Realizes.leaf (hpos R hr) ?_
           rw [htrace]
           exact hout _ _ (Outcome.done R)
  | cons A l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hl
    have hdis (B : ContactTile Λ k p) (hb : B ∈ l) := (ha B hb).2
    have hs' (B : ContactTile Λ k p) (hb : B ∈ l) := hs B (List.mem_cons_of_mem A hb)
    have hnext (B : ContactTile Λ k p) (hb : B ∈ l) : 1 ≤ spend A.x cap B.x := by
      simp only [spend, (ha B hb).1, ↓reduceIte, tsub_zero]
      exact hc B (List.mem_cons_of_mem A hb)
    have hready (ω : ClOp A.D k) (B : ContactTile Λ k p) (hb : B ∈ l) : B.Ready (A.act ω R) :=
      B.ready_after A (hdis B hb).symm (hs' B hb) ω
    obtain ⟨hp, he'⟩ := run_positive l hl hr he hs'
    have hA := hs A List.mem_cons_self
    refine A.apply_trial (R := run l R) (hc A List.mem_cons_self) hp (A.run_ready l hA hdis) he' out htrace ?_ ?_
    · intro ω hw heω
      rw [A.run_commute l heω hdis]
      obtain ⟨hp', he''⟩ := A.act_pos hr hA he hw heω
      exact ih hl hp' he'' (hready ω) hnext
        (fun U Y h => hout _ Y (.bad hw heω h))
    · intro ω hw heω hg
      rw [A.run_commute l heω hdis]
      obtain ⟨hp', he''⟩ := A.act_pos hr hA he hw heω
      exact ih hl hp' he'' (hready ω) hnext
        (fun U Y h => hout _ Y (.clean hw heω hg h))

/-- Formal link to an accepted vertical word. The middle trace comparison
is charged once for all the horizontal cuts of that word. -/
theorem branch (l : List (ContactTile Λ k p)) (hl : l.Pairwise Separate)
    {R : ClOp Λ k} (hr : R.PosSemidef) (he : IsParityEven R)
    (hs : ∀ A ∈ l, A.Ready R) (X : ClOp Λ k) {ε δ : ℝ}
    (hc : traceNorm (run l R - X) ≤ δ * X.trace.re)
    (hout : ∀ U Y, Outcome l R U Y →
      ¬ DefectTree.largeCluster tiles 4 (DefectTree.cutoff Λ.card ε) U →
      0 < Y.trace.re → ∃ v : WordBranch Λ k bound, Y = (Y.trace.re : ℂ) • v.target) :
    Approx tiles p bound ε δ X :=
  ⟨run l R, run_resolves l hl hr he hs (fun _ _ => by decide)
    LinearMap.id (fun _ => rfl) (fun _ h => h) hout, hc⟩

end ContactTile

end PerturbedThermalTriviality
