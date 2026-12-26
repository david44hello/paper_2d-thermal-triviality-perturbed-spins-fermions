-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_ParallelSeams
public import PerturbedThermalTriviality.Proofs.C3_Reduction
public import PerturbedThermalTriviality.Proofs.C4_Polar

/-!
# From the selected seam outcomes to a single trial tree

Each vertical outcome can choose its own horizontal cuts and thinning
tree. Their unnormalized errors add in proportion to the traces. The
same tile charge bound holds across the mixture by taking a maximum.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace TrialAssembly

variable {Λ : Finset Site} {k : ℕ} {B p ε : ℝ}

/-- The remaining charge allowance is a function of the tile. E tests
the final charged set, including the history preceding this subtree. -/
def Realizes (tiles : Finset Site) (cap : Site → ℕ) (E : Finset Site → Prop)
    (p B : ℝ) (X : ClOp Λ k) : Prop :=
  ∃ t : DefectTree (ClOp Λ k), (∀ x ∈ tiles, t.attempts x ≤ cap x) ∧
    DefectTree.Resolves p t X ∧ DefectTree.Covered (WordBranch.target (bound := B)) t E

variable {tiles : Finset Site} {cap : Site → ℕ} {E : Finset Site → Prop} {X Y : ClOp Λ k}

lemma Realizes.positive (h : Realizes tiles cap E p B X) : X.PosSemidef := by
  obtain ⟨_, _, h, _⟩ := h
  exact h.valid_mass.2.2

lemma Realizes.leaf (hx : X.PosSemidef)
    (h : E ∅ → 0 < X.trace.re → ∃ v : WordBranch Λ k B, X = (X.trace.re : ℂ) • v.target) :
    Realizes tiles cap E p B X :=
  ⟨_, fun _ _ => Nat.zero_le _, .leaf hx, h⟩

lemma Realizes.zero : Realizes tiles cap E p B (0 : ClOp Λ k) :=
  .leaf Matrix.PosSemidef.zero (by simp)

lemma Realizes.mix (hx : Realizes tiles cap E p B X) (hy : Realizes tiles cap E p B Y) :
    Realizes tiles cap E p B (X+Y) := by
  obtain ⟨a, ha, hr, hc⟩ := hx
  obtain ⟨b, hb, hs, hd⟩ := hy
  exact ⟨.mix a b, fun x h => max_le (ha x h) (hb x h), .mix hr hs, hc, hd⟩

lemma Realizes.sum {α : Type*} (I : Finset α) (f : α → ClOp Λ k)
    (hf : ∀ i ∈ I, Realizes tiles cap E p B (f i)) :
    Realizes tiles cap E p B (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self _ _)).mix
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

def spend (x : Site) (cap : Site → ℕ) (y : Site) := cap y - if x = y then 1 else 0

private lemma charge {a b : DefectTree (ClOp Λ k)} {x : Site}
    (hc : 1 ≤ cap x) (ha : ∀ y ∈ tiles, a.attempts y ≤ spend x cap y)
    (hb : ∀ y ∈ tiles, b.attempts y ≤ spend x cap y) :
    ∀ y ∈ tiles, (DefectTree.trial x a b).attempts y ≤ cap y := by
  intro y hy
  have hh := max_le (ha y hy) (hb y hy)
  rw [DefectTree.attempts]
  unfold spend at hh
  by_cases he : x = y
  · subst y; simp only [ite_true] at hh ⊢; omega
  · simp only [he, Ne.symm he, ↓reduceIte, tsub_zero, add_zero] at hh ⊢; exact hh

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Discharge a two-child trial against the actual positive continuation. -/
lemma Realizes.split (x : Site) (hc : 1 ≤ cap x)
    (L : Matrix ι ι ℂ →ₗ[ℂ] ClOp Λ k) (hL : ∀ Z, Z.PosSemidef → (L Z).PosSemidef)
    {G N : Matrix ι ι ℂ} (hn : loewnerLe N ((p : ℂ) • (G + N)))
    (hg : Realizes tiles (spend x cap) E p B (L G))
    (hb : Realizes tiles (spend x cap) (fun U => E (insert x U)) p B (L N)) :
    Realizes tiles cap E p B (L (G+N)) := by
  obtain ⟨a, ha, hr, hcov⟩ := hg
  obtain ⟨b, hb, hs, hcov'⟩ := hb
  exact ⟨.trial x a b, charge hc ha hb, .split x L hL hn hr hs, hcov, hcov'⟩

lemma Realizes.thin (x : Site) (hc : 1 ≤ cap x)
    (L : Matrix ι ι ℂ →ₗ[ℂ] ClOp Λ k) (hL : ∀ Z, Z.PosSemidef → (L Z).PosSemidef)
    {M N : Matrix ι ι ℂ} (hm : M.PosSemidef) (hn : N.PosSemidef)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hp : 2*z ≤ p)
    (hl : loewnerLe (((1-z : ℝ) : ℂ) • M) N)
    (hu : loewnerLe N (((1+z : ℝ) : ℂ) • M))
    (ha : Realizes tiles (spend x cap) E p B (L (((1-z : ℝ) : ℂ) • N)))
    (hb : Realizes tiles (spend x cap) (fun U => E (insert x U)) p B
      (L (M - ((1-z : ℝ) : ℂ) • N))) :
    Realizes tiles cap E p B (L M) := by
  obtain ⟨a, ha, hr, hcov⟩ := ha
  obtain ⟨b, hb, hs, hcov'⟩ := hb
  exact ⟨.trial x a b, charge hc ha hb,
    DefectTree.resolves_thinning hm hn hz hz' hp hl hu L hL x hr hs, hcov, hcov'⟩

/-- A branch can carry a relative trace error before the cutoff. -/
def Approx (tiles : Finset Site) (p B ε δ : ℝ) (X : ClOp Λ k) : Prop :=
  ∃ Y, Realizes tiles (fun _ => 8)
    (fun U => ¬ DefectTree.largeCluster tiles 4 (DefectTree.cutoff Λ.card ε) U) p B Y ∧
    traceNorm (Y - X) ≤ δ * X.trace.re

variable {δ : ℝ}

lemma Approx.zero : Approx tiles p B ε δ (0 : ClOp Λ k) :=
  ⟨0, Realizes.zero, by simp [CutAmplitude.traceNorm_psd Matrix.PosSemidef.zero]⟩

lemma Approx.add (hx : Approx tiles p B ε δ X) (hy : Approx tiles p B ε δ Y) :
    Approx tiles p B ε δ (X+Y) := by
  obtain ⟨A, ha, he⟩ := hx
  obtain ⟨C, hc, hf⟩ := hy
  refine ⟨A+C, ha.mix hc, ?_⟩
  rw [show A+C-(X+Y) = (A-X)+(C-Y) by abel, Matrix.trace_add, Complex.add_re, mul_add]
  exact (traceNorm_add_le _ _).trans (add_le_add he hf)

lemma Approx.finish {ρ : ClOp Λ k} (h : Approx tiles p B ε δ X)
    (hcard : tiles.card ≤ Λ.card) (hx : X.PosSemidef) (ht : 0 < X.trace.re)
    (hd : δ < 1) (he : traceNorm (ρ - X.trace⁻¹ • X) + 2*δ ≤ 12*ε/25) :
    TileResolution ρ ε p B := by
  obtain ⟨Y, hr, herr⟩ := h
  obtain ⟨hy, hdist⟩ := CutAmplitude.normalize_error hx hr.positive ht hd herr
  obtain ⟨t, ha, hs, hc⟩ := hr
  refine ⟨tiles, t, Y, hcard, ha, hs, hy, ?_, hc⟩
  rw [← CutAmplitude.traceNorm_neg, neg_sub] at hdist
  have htri := traceNorm_add_le (ρ - X.trace⁻¹ • X) (X.trace⁻¹ • X - Y.trace⁻¹ • Y)
  rw [sub_add_sub_cancel] at htri
  exact htri.trans ((add_le_add le_rfl hdist).trans he)

open GapTrial

variable {α β : Type*} [DecidableEq α]

omit [Fintype ι] [DecidableEq ι] in
/-- It suffices to give the continuation for complete accepted outcomes.
Rejected outcomes carry a zero matrix and need no choices of data. -/
lemma selected_tree (W : Finset α → Finset α → Matrix ι ι ℂ) (ok : Finset α → Prop)
    (L : Matrix ι ι ℂ →ₗ[ℂ] ClOp Λ k)
    {s f : Finset α} {l : List α} (hpre : Prefix s f l)
    (h : ∀ a b : Finset α, Disjoint a b → a ∪ b = s ∪ f ∪ l.toFinset → ok a →
      Approx tiles p B ε δ (L (W a b))) :
    Approx tiles p B ε δ (L (binarySum (selected ok W) l s f)) := by
  classical
  induction l generalizing s f with
  | nil =>
    rw [binarySum, selected]
    split
    · next hs => exact h s f hpre.disjoint (by simp) hs
    · rw [map_zero]; exact .zero
  | cons i l ih =>
    rw [binarySum, map_add]
    apply Approx.add
    · apply ih hpre.yes
      intro a b hd he
      apply h a b hd
      rw [he]; ext; simp
    · apply ih hpre.no
      intro a b hd he
      apply h a b hd
      rw [he]; ext; simp

/-- An initial comparison of one quarter of the error, the window
discard, and one tenth relative error per accepted branch together
fit inside the budget before the component cutoff. -/
theorem from_windows {W : Finset α → Finset α → Matrix ι ι ℂ}
    {rate loss : ℝ} (h : Family W rate loss) (hr : 0 ≤ rate) (hr' : rate ≤ 1)
    (I : Finset β) (E : β → Finset α → Prop) (w : β → List (α × α))
    (order : List α) (hnd : order.Nodup)
    (hperm : ∀ i ∈ I, ∃ l, order.Perm (pairs (w i) ++ l))
    (hexcl : ∀ i ∈ I, ∀ q ∈ w i, ∀ U, q.1 ∈ U → q.2 ∈ U → ¬ E i U)
    (hn : 0 < Λ.card) (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hw : I.card ≤ Λ.card) (ht : order.length ≤ Λ.card)
    (hl : loss ≤ Real.exp (-Real.log (100 * (Λ.card : ℝ) / ε)) / 8)
    (hm : ∀ i ∈ I, Real.log (100 * (Λ.card : ℝ) / ε) ≤ rate ^ 2 * (w i).length)
    (L : Matrix ι ι ℂ →ₗ[ℂ] ClOp Λ k) (hL : ∀ Z, Z.PosSemidef → (L Z).PosSemidef)
    (hcard : tiles.card ≤ Λ.card)
    (ρ : ClOp Λ k) (hpos : 0 < (L (W ∅ ∅)).trace.re)
    (hstart : traceNorm (ρ - (L (W ∅ ∅)).trace⁻¹ • L (W ∅ ∅)) ≤ ε / 4)
    (hbranch : ∀ s f : Finset α, Disjoint s f → s ∪ f = order.toFinset →
      (¬ ∃ i ∈ I, E i s) → Approx tiles p B ε (ε/10) (L (W s f))) :
    TileResolution ρ ε p B := by
  have hl' : loss ≤ 1 := by
    have hn' : (1 : ℝ) ≤ Λ.card := by exact_mod_cast (show 1 ≤ Λ.card from hn)
    have ht' : 1 ≤ 100 * (Λ.card : ℝ) / ε := by rw [le_div_iff₀ hε]; linarith
    have hexp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.log_nonneg ht'))
    linarith
  let ok := fun s => ¬ ∃ i ∈ I, E i s
  let Z := binarySum (selected ok W) order ∅ ∅
  obtain ⟨hz, hle, hcost⟩ := h.accept_windows hr hr' hl' I E w order hnd hperm hexcl _
    (total_window_error I w order hn hε hw ht hl hm)
  obtain ⟨ht', hdist⟩ := after_positive_map hz (h.pos _ _) hle (by linarith) hcost L hL hpos
  have hpre : Prefix ∅ ∅ order := ⟨by simp, hnd, by simp⟩
  have ha : Approx tiles p B ε (ε/10) (L Z) := selected_tree W ok L hpre
    (fun a b hd he => hbranch a b hd (by simpa using he))
  apply ha.finish hcard (hL _ hz) ht' (by linarith)
  have hback : traceNorm ((L (W ∅ ∅)).trace⁻¹ • L (W ∅ ∅) - (L Z).trace⁻¹ • L Z) ≤
      2 * (9 * ε / 800) := by
    rw [← CutAmplitude.traceNorm_neg, neg_sub]
    exact hdist
  have htri := traceNorm_add_le (ρ - (L (W ∅ ∅)).trace⁻¹ • L (W ∅ ∅))
    ((L (W ∅ ∅)).trace⁻¹ • L (W ∅ ∅) - (L Z).trace⁻¹ • L Z)
  rw [sub_add_sub_cancel] at htri
  linarith only [htri, hstart, hback, hε]

/-- Test an instrument on its current positive input. Only the summed
bad effects need an order comparison. The two outcome sets may have
different output supports and different continuations. -/
lemma Realizes.instrument {A : Finset Site} {d m : ℕ} (x : Site) (hc : 1 ≤ cap x)
    (R : ClOp A d) (hr : R.PosSemidef) (G : Fin m → ClOp A d) (Y : Fin m → ClOp Λ k)
    (good : Finset (Fin m)) (htrace : ∀ i, (Y i).trace = (R * G i).trace)
    {q : ℝ} (hp : q ≤ p)
    (hbad : loewnerLe (∑ i ∈ goodᶜ, G i) ((q : ℂ) • ∑ i, G i))
    (hg : ∀ i ∈ good, Realizes tiles (spend x cap) E p B (Y i))
    (hb : ∀ i ∈ goodᶜ, Realizes tiles (spend x cap) (fun U => E (insert x U)) p B (Y i)) :
    Realizes tiles cap E p B (∑ i, Y i) := by
  have hsum (s : Finset (Fin m)) :
      (∑ i ∈ s, Y i).trace = (R * ∑ i ∈ s, G i).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun i _ => htrace i
  have ht := TileKraus.positive_trace_test hr hbad
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ← hsum, ← hsum] at ht
  have hsg := Realizes.sum good Y hg
  have hsb := Realizes.sum goodᶜ Y hb
  have hpos : 0 ≤ (∑ i, Y i).trace.re := by
    rw [← Finset.sum_add_sum_compl good Y]
    exact posSemidef_trace_re_nonneg (hsg.positive.add hsb.positive)
  obtain ⟨a, ha, hga, hca⟩ := hsg
  obtain ⟨b, hb, hgb, hcb⟩ := hsb
  have hle := ht.trans (mul_le_mul_of_nonneg_right hp hpos)
  rw [← Finset.sum_add_sum_compl good Y] at hle ⊢
  exact ⟨.trial x a b, charge hc ha hb, .test x hle hga hgb, hca, hcb⟩

/-- At an actual stack the trace identity needed by the instrument
step is cyclicity followed by its Gram identity. -/
lemma stack_trace {A D T : Finset Site} {a d t : ℕ}
    (V : FockBasis D d → Matrix (FockBasis T t) (FockBasis A a) ℂ)
    (F : ClOp T t) (ω : ClOp D d) (hω : ω.PosSemidef) (R : ClOp A a) :
    let L := TileKraus.stack V F ω
    (L * R * Lᴴ).trace = (R * TileKraus.effect V F ω).trace := by
  intro L
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  exact congrArg (fun Z => (R * Z).trace) (TileKraus.stack_gram V F hω)

open TileKraus

section KrausOutput

variable {A D T : Finset Site} {a d t j : ℕ}

/-- Physical output after summing the retained environment index. -/
noncomputable def outputMap (V : FockBasis D d → Matrix (FockBasis T t) (FockBasis A a) ℂ)
    (F : ClOp T t) (R : ClOp A a) : ClOp D d →ₗ[ℂ] ClOp T t where
  toFun ω := ∑ i, ∑ l, ω i l • ((F * V i) * R * (F * V l)ᴴ)
  map_add' := by
    intro X Y; simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro c X; simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

lemma output_trace (V : FockBasis D d → Matrix (FockBasis T t) (FockBasis A a) ℂ)
    (F : ClOp T t) (R : ClOp A a) (ω : ClOp D d) :
    (outputMap V F R ω).trace = (R * effect V F ω).trace := by
  change (∑ i, ∑ l, ω i l • ((F * V i) * R * (F * V l)ᴴ)).trace = _
  rw [effect, contract, Finset.sum_comm (f := fun i l => ω l i • ((V i)ᴴ * (Fᴴ * F) * V l))]
  simp only [Matrix.trace_sum, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma output_columns (V : FockBasis D d → Matrix (FockBasis T t) (FockBasis A a) ℂ)
    (F : ClOp T t) (R : ClOp A a) {ω : ClOp D d} (hω : ω.PosSemidef) :
    outputMap V F R ω =
      ∑ i, F * column V (CFC.sqrt ω) i * R * (F * column V (CFC.sqrt ω) i)ᴴ := by
  let S := CFC.sqrt ω
  have hs : S * Sᴴ = ω := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ω)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self ω hω.nonneg
  conv_lhs => rw [← hs]
  change (∑ i, ∑ l, (S * Sᴴ) i l • ((F * V i) * R * (F * V l)ᴴ)) =
    ∑ i, F * column V S i * R * (F * column V S i)ᴴ
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_smul, column,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.smul_sum, smul_smul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm]

lemma output_positive (V : FockBasis D d → Matrix (FockBasis T t) (FockBasis A a) ℂ)
    (F : ClOp T t) {R : ClOp A a} (hr : R.PosSemidef) {ω : ClOp D d} (hω : ω.PosSemidef) :
    (outputMap V F R ω).PosSemidef := by
  rw [output_columns V F R hω]
  exact posSemidef_sum_b1 _ _ fun i _ => hr.mul_mul_conjTranspose_same _

/-- A tile can be charged using its input effect, even if an outcome
records an orthogonal flag at the output. Good outcomes inherit the
contact polar form and bad outcomes spend one charge. -/
theorem Realizes.contact (x : Site) (hc : 1 ≤ cap x)
    (e : FermPairIdx A a ↪ FermPairIdx T t) {Ki : Fin j → Finset Site} (hKi : ∀ i, Ki i ⊆ D)
    {q δ : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ δ) (hp : 2*q ≤ p)
    {W : ClOp D d} (hcontact : SatisfiesFermContactLoewner hKi q δ W)
    {V : FockBasis D d → Matrix (FockBasis T t) (FockBasis A a) ℂ}
    (hv : GradedColumns V) {F₀ Z : ClOp T t} (hf : IsParityEven F₀)
    (he : IsParityEven Z) (herr : opNorm Z ≤ (1 : ℝ) / 9) (hsmall : δ + 6 * opNorm Z < 1)
    (hloc : TestsOn (Finset.univ.biUnion Ki) V F₀)
    {R : ClOp A a} (hr : R.PosSemidef)
    (L : ClOp D d →ₗ[ℂ] ClOp Λ k)
    (ht : ∀ ω : ClOp D d, ω.PosSemidef → IsParityEven ω →
      (L ω).trace = (R * effect V ((1 + Z) * F₀) ω).trace)
    (hb : ∀ ω : ClOp D d, ω.PosSemidef → IsParityEven ω →
      Realizes tiles (spend x cap) (fun U => E (insert x U)) p B (L ω))
    (hg : let K := Finset.univ.biUnion Ki
      have hIK : ∀ i, Ki i ⊆ K := fun i _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
      have hKD : K ⊆ D := Finset.biUnion_subset.mpr fun i _ => hKi i
      ∀ (ω : ClOp D d) (σ : (i : Fin j) → ClOp (Ki i) d) (M : ClOp A a)
        (U : Matrix (FockBasis D d × FockBasis T t) (FockBasis D d × FockBasis T t) ℂ),
        ω.PosSemidef → IsParityEven ω → (∀ i, (σ i).PosDef ∧ IsParityEven (σ i)) →
        M.PosSemidef → IsParityEven M → ‖M - 1‖ ≤ δ + 6 * opNorm Z →
        IsUnitaryMat U → stackParity D T d t * U = U * stackParity D T d t →
        stack V ((1+Z) * F₀) ω = U * blankInclusion D d e * M *
          CFC.sqrt (effect V F₀ (extendMarginal hKD (prodFermContacts hIK σ))) →
        Realizes tiles (spend x cap) E p B (L ω)) :
    Realizes tiles cap E p B (L W) := by
  obtain ⟨m, ω, good, hsum, hω, hbad, hgood⟩ :=
    contact_polar e hKi hq hd hcontact hv hf he herr hsmall hloc
  rw [hsum, map_sum]
  refine Realizes.instrument x hc R hr _ (fun u => L (ω u)) good
    (fun i => ht _ (hω i).1 (hω i).2) hp hbad ?_ ?_
  · intro i hi
    obtain ⟨σ, M, U, hσ, hM, heM, hnorm, hU, hpar, hstack⟩ := hgood i hi
    exact hg _ σ M U (hω i).1 (hω i).2 hσ hM heM hnorm hU hpar hstack
  · exact fun i _ => hb _ (hω i).1 (hω i).2

end KrausOutput

/-- A nonzero rare outcome can carry an orthogonal flag. Its trace is
one tenth of the total although its output is not dominated in order
by one tenth of the total output. -/
theorem orthogonal_test (x : Site) :
    ∃ G N : Matrix (Fin 2) (Fin 2) ℂ, G * N = 0 ∧ N.trace.re = 1 ∧
      DefectTree.Resolves (1/10) (.trial x (.leaf G 9) (.leaf N 1)) (G+N) ∧
      ¬ loewnerLe N (((1/10 : ℝ) : ℂ) • (G+N)) := by
  let G := Matrix.diagonal (fun i : Fin 2 => if i = 0 then (9 : ℂ) else 0)
  let N := Matrix.diagonal (fun i : Fin 2 => if i = 1 then (1 : ℂ) else 0)
  have hg : G.PosSemidef := by
    apply Matrix.PosSemidef.diagonal; intro i
    by_cases hi : i = 0 <;> norm_num [hi, Complex.nonneg_iff]
  have hn : N.PosSemidef := by
    apply Matrix.PosSemidef.diagonal; intro i
    by_cases hi : i = 1 <;> norm_num [hi, Complex.nonneg_iff]
  have h9 : G.trace.re = 9 := by norm_num [G, Matrix.trace, Fin.sum_univ_two]
  have h1 : N.trace.re = 1 := by norm_num [N, Matrix.trace, Fin.sum_univ_two]
  have hz : G * N = 0 := by
    ext i j
    norm_num [G, N, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
    intro h₁ h₂; rw [h₂, h₁]; decide
  have hsq : N * N = N := by
    rw [show N = Matrix.diagonal _ from rfl, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; split <;> simp
  refine ⟨G, N, hz, h1, ?_, ?_⟩
  · rw [← h9, ← h1]
    exact .test x (by rw [Matrix.trace_add, Complex.add_re, h9, h1]; norm_num) (.leaf hg) (.leaf hn)
  · intro h
    have ht := loewnerLe_trace_re (loewnerLe_conj h N)
    rw [hn.isHermitian.eq, hsq, hsq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.add_mul, hz, hsq, zero_add, hsq, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, h1] at ht
    norm_num at ht

end TrialAssembly

end PerturbedThermalTriviality
