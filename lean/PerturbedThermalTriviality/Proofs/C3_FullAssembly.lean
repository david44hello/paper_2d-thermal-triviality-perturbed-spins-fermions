-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_InstrumentChain
public import PerturbedThermalTriviality.Proofs.C4_RetainedLeaf

/-!
# Assembly for a specified collection of seams and local cuts

The inputs are local approximation data. They specify the geometric
choices, the errors of the vertical and horizontal amplitudes, the
two-sided comparisons in thinning, and the local resource realization
at each surviving outcome. The discard estimate, charging, normalization
and conversion to bounded words are deductions.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace PhysicalCuts

open TrialAssembly CutAmplitude RetainedLeaf

variable {Λ : Finset Site} {k : ℕ} {p B ε : ℝ}

/-- A retained physical output, still unnormalized. -/
def LocalLeaf (B : ℝ) (Y : ClOp Λ k) : Prop :=
  ∃ (m n d r a : ℕ) (η : ℝ) (P : Regions Λ m n d r) (D : LocalData P (k+a) η)
    (post : List (FermCircuitLayer Λ (k+a))) (c : ℂ),
    (d : ℝ)^3 * η ≤ 1/100 ∧ (r : ℝ) ≤ B ∧ (fermCircuitRange post : ℝ) ≤ B ∧
    Y = c • physical (a := a) P D post

lemma terminal_positive {l : List (ContactTile Λ k p)} {R Y : ClOp Λ k} {U : Finset Site}
    (h : ContactTile.Outcome l R U Y) (hl : l.Pairwise ContactTile.Separate)
    (hr : R.PosSemidef) (he : IsParityEven R) (hs : ∀ A ∈ l, A.Ready R) :
    Y.PosSemidef := by
  induction h with
  | done => exact hr
  | @clean A l R U Y ω hw hω _ h ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hl
    obtain ⟨hp, he'⟩ := A.act_pos hr (hs A List.mem_cons_self) he hw hω
    exact ih hl hp he' fun C hc =>
      C.ready_after A (ha C hc).2.symm (hs _ (List.mem_cons_of_mem _ hc)) _
  | @bad A l R U Y ω hw hω h ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hl
    obtain ⟨hp, he'⟩ := A.act_pos hr (hs A List.mem_cons_self) he hw hω
    exact ih hl hp he' fun C hc =>
      C.ready_after A (ha C hc).2.symm (hs _ (List.mem_cons_of_mem _ hc)) _

/-- The three thinning stages may have different continuations in each
branch. Skips introduce no test. At the end only the clean tiles run
instruments, and the rest are included in the correlated resource. -/
inductive Thinning (tiles : Finset Site) (p B : ℝ) :
    (Site → ℕ) → (Finset Site → Prop) → ClOp Λ k → Prop where
  | terminal {cap : Site → ℕ} {E : Finset Site → Prop} (l : List (ContactTile Λ k p)) (hl : l.Pairwise ContactTile.Separate)
      {R : ClOp Λ k} (hr : R.PosSemidef) (he : IsParityEven R)
      (hs : ∀ A ∈ l, A.Ready R) (hc : ∀ A ∈ l, 1 ≤ cap A.x)
      (out : ClOp Λ k →ₗ[ℂ] ClOp Λ k) (htrace : ∀ Y, (out Y).trace = Y.trace)
      (hpos : ∀ Y : ClOp Λ k, Y.PosSemidef → (out Y).PosSemidef)
      (hout : ∀ U Y, ContactTile.Outcome l R U Y → E U → 0 < Y.trace.re → LocalLeaf B (out Y)) :
      Thinning tiles p B cap E (out (ContactTile.run l R))
  | split {ι : Type} [Fintype ι] [DecidableEq ι] {cap : Site → ℕ} {E : Finset Site → Prop} (x : Site) (hc : 1 ≤ cap x)
      (L : Matrix ι ι ℂ →ₗ[ℂ] ClOp Λ k) (hL : ∀ Z, Z.PosSemidef → (L Z).PosSemidef)
      {M N : Matrix ι ι ℂ} (hm : M.PosSemidef) (hn : N.PosSemidef)
      {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hp : 2*z ≤ p)
      (hl : loewnerLe (((1-z : ℝ) : ℂ) • M) N)
      (hu : loewnerLe N (((1+z : ℝ) : ℂ) • M))
      (ha : Thinning tiles p B (spend x cap) E (L (((1-z : ℝ) : ℂ) • N)))
      (hb : Thinning tiles p B (spend x cap) (fun U => E (insert x U)) (L (M - ((1-z : ℝ) : ℂ) • N))) :
      Thinning tiles p B cap E (L M)

lemma Thinning.resolve {cap : Site → ℕ} {tiles : Finset Site} {E : Finset Site → Prop}
    {X : ClOp Λ k} (h : Thinning tiles p B cap E X) :
    Realizes tiles cap E p B X := by
  induction h with
  | terminal l hl hr he hs hc out htrace hpos hout =>
    refine ContactTile.run_resolves l hl hr he hs hc out htrace hpos ?_
    intro U Y hy hsel ht
    obtain ⟨m, n, d, r, a, η, P, D, post, c, hd, hr', hp, hY⟩ := hout U Y hy hsel ht
    have hz := realize P D post hd hr' hp (hpos _ (terminal_positive hy hl hr he hs)) hY
    rwa [htrace] at hz
  | split x hc L hL hm hn hz hz' hp hl hu _ _ ha hb =>
    exact Realizes.thin x hc L hL hm hn hz hz' hp hl hu ha hb

/-- Relative amplitude accuracy sufficient for all retained branches.
The target is specified by its unnormalized density. -/
def Accurate (ε : ℝ) (X Y : ClOp Λ k) : Prop :=
  ∃ U V : ClOp Λ k, X = U * Uᴴ ∧ Y = V * Vᴴ ∧ hs (V-U) ≤ (ε / 32) * hs U

lemma Accurate.trace_bound {X Y : ClOp Λ k} (h : Accurate ε X Y)
    (hε : 0 < ε) (hε' : ε < 1/2) :
    traceNorm (Y-X) ≤ (ε/10) * X.trace.re := by
  obtain ⟨U, V, rfl, rfl, hh⟩ := h
  exact (squared_amplitude_error (by positivity) hh).trans
    (mul_le_mul_of_nonneg_right (by nlinarith)
      (posSemidef_trace_re_nonneg (Matrix.posSemidef_self_mul_conjTranspose U)))

lemma Accurate.initial {X Y : ClOp Λ k} (h : Accurate ε X Y)
    (hε : 0 < ε) (hε' : ε < 1/2) (ht : 0 < X.trace.re) :
    0 < Y.trace.re ∧ traceNorm (X.trace⁻¹ • X - Y.trace⁻¹ • Y) ≤ ε/4 := by
  have herr := h.trace_bound hε hε'
  obtain ⟨U, V, rfl, rfl, _⟩ := h
  obtain ⟨hp, he⟩ := normalize_error (Matrix.posSemidef_self_mul_conjTranspose _)
    (Matrix.posSemidef_self_mul_conjTranspose _) ht (by linarith : ε/10 < 1) herr
  rw [← traceNorm_neg, neg_sub] at he
  exact ⟨hp, he.trans (by linarith)⟩

open GapTrial

lemma place_first {α : Type*} [Fintype α] (l : List α) (hl : l.Nodup) :
    ∃ tail, (Finset.univ : Finset α).toList.Perm (l ++ tail) := by
  have h := List.subperm_of_subset hl
    (show l ⊆ (Finset.univ : Finset α).toList from fun i _ => Finset.mem_toList.mpr (Finset.mem_univ i))
  obtain ⟨s, hp, hs⟩ := List.subperm_iff.mp h
  obtain ⟨t, ht⟩ := hs.exists_perm_append
  exact ⟨t, hp.symm.trans ht⟩

noncomputable def congruence (A : ClOp Λ k) : ClOp Λ k →ₗ[ℂ] ClOp Λ k where
  toFun X := A * X * Aᴴ
  map_add' := by intros; simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by intros; simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]

/-- A cut schedule only has to supply a horizontal construction for a
complete vertical word with a simultaneous success in every window. -/
theorem assemble {α β γ ι : Type} [Fintype γ] [Fintype β] [DecidableEq β] [DecidableEq γ]
    {r : ℕ} {J rate : ℝ} (V : γ → VerticalSeam Λ k r J α β)
    (I : Finset ι) (w : ι → List ((γ × β) × (γ × β))) (tiles : Finset Site)
    (hnd : ∀ i ∈ I, (pairs (w i)).Nodup)
    (hn : 0 < Λ.card) (hε : 0 < ε) (hε' : ε < 1/2)
    (hw : I.card ≤ Λ.card) (ht : Fintype.card (γ × β) ≤ Λ.card) (hcard : tiles.card ≤ Λ.card)
    (hd : ∀ i j, i ≠ j → Disjoint (V i).zone (V j).zone)
    (hr : 0 ≤ rate) (hr' : rate ≤ 1) (hp : ∀ i, rate ≤ 1 / (32 * (V i).D ^ 4))
    (A X : ClOp Λ k) (hpos : 0 < X.trace.re) :
    let ℓ := Real.log (100 * (Λ.card : ℝ) / ε)
    let W := combine (fun i => (V i).weight ℓ) Finset.univ
    (∀ i, (V i).clearanceCost ℓ ≤ 3 * (V i).m) →
    (∀ i ∈ I, ℓ ≤ rate ^ 2 * (w i).length) →
    Accurate ε X (congruence A (W ∅ ∅)) →
    (∀ s f, Disjoint s f → s ∪ f = Finset.univ →
      (∀ i ∈ I, ∃ q ∈ w i, q.1 ∈ s ∧ q.2 ∈ s) →
      ∃ Y, Accurate ε (congruence A (W s f)) Y ∧
        Thinning tiles p B (fun _ => 8)
          (fun U => ¬ DefectTree.largeCluster tiles 4 (DefectTree.cutoff Λ.card ε) U) Y) →
    TileResolution (X.trace⁻¹ • X) ε p B := by
  intro ℓ W hc hm hv hb
  let E := fun i (s : Finset (γ × β)) => ¬ ∃ q ∈ w i, q.1 ∈ s ∧ q.2 ∈ s
  have hn' : (1 : ℝ) ≤ Λ.card := by exact_mod_cast (show 1 ≤ Λ.card from hn)
  have hℓ : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hf := VerticalSeam.parallel V hℓ hc hd hp
  have hperm := fun i hi => place_first (pairs (w i)) (hnd i hi)
  obtain ⟨ht', hinit⟩ := hv.initial hε hε' hpos
  refine from_windows hf hr hr' I E w _ (Finset.nodup_toList _) hperm ?_ hn hε hε' hw
    (by simpa using ht) le_rfl hm (congruence A) (fun _ h => h.mul_mul_conjTranspose_same A)
    hcard _ ht' hinit ?_
  · intro i _ q hq U h1 h2 hbad
    exact hbad ⟨q, hq, h1, h2⟩
  · intro s f hsf hu he
    have hex (i : ι) (hi : i ∈ I) : ∃ q ∈ w i, q.1 ∈ s ∧ q.2 ∈ s :=
      Classical.byContradiction fun h => he ⟨i, hi, h⟩
    obtain ⟨Y, ha, hthin⟩ := hb s f hsf (by simpa using hu) hex
    exact ⟨Y, hthin.resolve, ha.trace_bound hε hε'⟩

section Frames

open LegProduct

variable {α β γ : Type} [Fintype γ] [DecidableEq γ] [DecidableEq β]
  {r : ℕ} {J ℓ : ℝ} (V : γ → VerticalSeam Λ k r J α β)

noncomputable def root :=
  prod (fun i => timeOrderedExp ((V i).G.truncated (V i).z (V i).N) 0 1)
    (Finset.univ : Finset γ).toList

omit [DecidableEq β] in
lemma root_local (S : VerticalSeam Λ k r J α β) :
    IsFermSupportedOn S.zone (timeOrderedExp (S.G.truncated S.z S.N) 0 1) ∧
    IsParityEven (timeOrderedExp (S.G.truncated S.z S.N) 0 1) := by
  rw [← S.original]
  let L := S.kept ∅ (0,0)
  have hs (u : ℝ) : IsFermSupportedOn S.zone (S.generator ∅ u) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    exact isFermSupportedOn_mono
      (show qbpBall Λ (S.G.center i.2) r i.1 ⊆ S.zone from
        fun _ hx => Finset.mem_biUnion.mpr ⟨i, S.live_sub ∅ hi, hx⟩) (L.supp i hi u)
  have he (u : ℝ) : IsParityEven (S.generator ∅ u) :=
    isParityEven_sum _ _ fun i hi => L.even i hi u
  exact ⟨timeOrderedExp_isFermSupportedOn (S.generator_continuous _) hs he 0 1,
    timeOrderedExp_isParityEven (S.generator_continuous _) he 0 1⟩

/-- The original combined weight is precisely the Gram matrix of the
vertical propagator product. -/
lemma initial_gram (hℓ : 0 ≤ ℓ) (hc : ∀ i, (V i).clearanceCost ℓ ≤ 3 * (V i).m)
    (hd : ∀ i j, i ≠ j → Disjoint (V i).zone (V j).zone) :
    combine (fun i => (V i).weight ℓ) Finset.univ ∅ ∅ = (root V)ᴴ * root V := by
  have hl : Local (fun i => (V i).zone)
      (fun i => timeOrderedExp ((V i).G.truncated (V i).z (V i).N) 0 1) :=
    fun i => root_local (V i)
  rw [root, prod_gram _ hd hl _ (Finset.nodup_toList _)]
  unfold combine prod
  simp only [slice, Finset.filter_empty, Finset.image_empty]
  apply foldr_mul_congr_b1
  intro i _
  exact ((V i).seam_split hℓ (hc i)).2.2.1

/-- The vertical approximation may be checked directly on the two
amplitudes. The root of the original state can be any square factor. -/
theorem initial_of_amplitudes (hℓ : 0 ≤ ℓ) (hc : ∀ i, (V i).clearanceCost ℓ ≤ 3 * (V i).m)
    (hd : ∀ i j, i ≠ j → Disjoint (V i).zone (V j).zone)
    (A Ω : ClOp Λ k) (ha : hs (A * (root V)ᴴ - Ω) ≤ ε / 32 * hs Ω) :
    Accurate ε (Ω * Ωᴴ) (congruence A (combine (fun i => (V i).weight ℓ) Finset.univ ∅ ∅)) := by
  refine ⟨Ω, A * (root V)ᴴ, rfl, ?_, ha⟩
  rw [initial_gram V hℓ hc hd]
  simp only [congruence, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

end Frames

end PhysicalCuts

end PerturbedThermalTriviality
