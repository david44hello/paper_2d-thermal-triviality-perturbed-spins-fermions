-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_LegProduct

/-!
# Tile instruments with correlated inputs

For a positive even input supported outside the core, the reduction
to a tile factors through its collar with identity on the core under
the given partition. The input may be correlated across tiles.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace TileInstrument

open LegProduct TileKraus

variable {Λ B D T : Finset Site} {k : ℕ}

lemma trace_pair (hT : T ⊆ Λ) (X : ClOp T k) (Y : ClOp Λ k) :
    (embedFerm hT X * Y).trace = (X * fermPartialTrace hT Y).trace := by
  have h := trace_dual hT Xᴴ Y
  rwa [embedFerm_conjTranspose_ba, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose] at h

/-- The reduced weight on T of an even operator supported off the core
is supported on the collar B. -/
lemma reduced_support (hT : T ⊆ Λ) (hB : B ⊆ T) (hd : Disjoint B D) (ht : B ∪ D = T)
    {R : ClOp Λ k} (hs : IsFermSupportedOn (Λ \ D) R) (he : IsParityEven R) :
    IsFermSupportedOn B (fermPartialTrace hT R) := by
  have hu : T ∩ (Λ \ D) = B := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hx, _, hn⟩
      rw [← ht] at hx
      exact (Finset.mem_union.mp hx).resolve_right hn
    · intro hx
      exact ⟨hB hx, hT (hB hx), Finset.disjoint_left.mp hd hx⟩
  have h := EvenExpectation.localized hs he T
  rw [hu, EvenExpectation.project hT he, extendMarginal] at h
  apply support_in hT hB
  have hn : (fraction T Λ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fraction_pos _ _ _).ne'
  have h' := isFermSupportedOn_smul (fraction T Λ k : ℂ)⁻¹ h
  change IsFermSupportedOn B ((fraction T Λ k : ℂ)⁻¹ •
    ((fraction T Λ k : ℂ) • embedFerm hT (fermPartialTrace hT R))) at h'
  rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at h'

noncomputable def collarInput (hT : T ⊆ Λ) (hB : B ⊆ T) (R : ClOp Λ k) :=
  (fraction B T k : ℂ) • fermPartialTrace hB (fermPartialTrace hT R)

lemma collar_positive (hT : T ⊆ Λ) (hB : B ⊆ T) {R : ClOp Λ k} (hr : R.PosSemidef) :
    (collarInput hT hB R).PosSemidef :=
  ((fermPartialTrace_posSemidef_and_even hB _).1
    ((fermPartialTrace_posSemidef_and_even hT _).1 hr)).smul
    (complex_ofReal_nonneg_b1 (fraction_pos _ _ _).le)

lemma reduced_eq (hT : T ⊆ Λ) (hB : B ⊆ T) (hd : Disjoint B D) (ht : B ∪ D = T)
    {R : ClOp Λ k} (hs : IsFermSupportedOn (Λ \ D) R) (he : IsParityEven R) :
    fermPartialTrace hT R = embedFerm hB (collarInput hT hB R) := by
  have ht' := (fermPartialTrace_posSemidef_and_even hT R).2.2 he
  have h := EvenExpectation.project hB ht'
  rw [EvenExpectation.fixed (reduced_support hT hB hd ht hs he) ht'] at h
  rw [collarInput, embedFerm_smul]
  exact h

/-- Unnormalized output after multiplying the global input by the
new core weight and applying the physical tile congruence. -/
noncomputable def applyTile (hT : T ⊆ Λ) (hD : D ⊆ T) (F : ClOp T k) (R : ClOp Λ k) :
    ClOp D k →ₗ[ℂ] ClOp Λ k where
  toFun ω := embedFerm hT F * (R * embedFerm (hD.trans hT) ω) * (embedFerm hT F)ᴴ
  map_add' := by intros; simp only [embedFerm_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' := by intros; simp only [RingHom.id_apply, embedFerm_smul, Matrix.smul_mul, Matrix.mul_smul]

theorem applyTile_trace (hT : T ⊆ Λ) (hB : B ⊆ T) (hD : D ⊆ T)
    (hd : Disjoint B D) (ht : B ∪ D = T)
    {R : ClOp Λ k} (hs : IsFermSupportedOn (Λ \ D) R) (he : IsParityEven R)
    (F : ClOp T k) {ω : ClOp D k} (hω : IsParityEven ω) :
    (applyTile hT hD F R ω).trace =
      (collarInput hT hB R * effect (BlockColumns.column hB hD) F ω).trace := by
  let X := embedFerm hD ω * (Fᴴ * F)
  have hf : embedFerm hT X =
      embedFerm (hD.trans hT) ω * ((embedFerm hT F)ᴴ * embedFerm hT F) := by
    unfold X
    rw [embedFerm_mul, embed_comp, embedFerm_mul, embedFerm_conjTranspose_ba]
  have hfirst : (applyTile hT hD F R ω).trace = (embedFerm hT X * R).trace := by
    rw [hf]
    simp only [applyTile, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (embedFerm hT F), Matrix.mul_assoc R, Matrix.trace_mul_comm R]
    simp only [Matrix.mul_assoc]
  rw [hfirst, trace_pair, reduced_eq hT hB hd ht hs he, Matrix.trace_mul_comm X,
    trace_pair, BlockColumns.effect_as_trace hB hD hd ht F hω]

lemma applyTile_positive_even (hT : T ⊆ Λ) (hD : D ⊆ T)
    {R : ClOp Λ k} (hr : R.PosSemidef) (hs : IsFermSupportedOn (Λ \ D) R) (he : IsParityEven R)
    {F : ClOp T k} (hf : IsParityEven F) {ω : ClOp D k} (hw : ω.PosSemidef) (hω : IsParityEven ω) :
    (applyTile hT hD F R ω).PosSemidef ∧ IsParityEven (applyTile hT hD F R ω) := by
  have hc := BlockColumns.even_commutes (hD.trans hT) Finset.sdiff_disjoint hs he ω
  have hp := posSemidef_mul_comm_b1 hr (embed_pos (hD.trans hT) hw) hc
  have hF := embedFerm_isParityEven hT hf
  exact ⟨hp.mul_mul_conjTranspose_same _, isParityEven_mul
    (isParityEven_mul hF (isParityEven_mul he (embedFerm_isParityEven _ hω)))
    (isParityEven_conjTranspose hF)⟩

def inclusion (hB : B ⊆ T) : FermPairIdx B k ↪ FermPairIdx T k where
  toFun x := (⟨x.1.1, hB x.1.2⟩, x.2)
  inj' := by
    intro x y h
    exact Prod.ext (Subtype.ext (congrArg (fun p : FermPairIdx T k => p.1.1) h))
      (congrArg (fun p : FermPairIdx T k => p.2) h)

open TrialAssembly

/-- A physical branch on a clean tile. Each leg weight is positive and
even on its whole leg. The filter is controlled on the full input space. -/
def Clean {j : ℕ} (hB : B ⊆ T) (hD : D ⊆ T)
    (arm : Fin j → Finset Site) (F : ClOp T k) (ω : ClOp D k) (η : ℝ) : Prop :=
  ∃ (G : Fin j → ClOp B k) (M : ClOp B k)
    (U : Matrix (FockBasis D k × FockBasis T k) (FockBasis D k × FockBasis T k) ℂ),
    (∀ i, (G i).PosSemidef ∧ IsParityEven (G i) ∧ IsFermSupportedOn (B ∩ arm i) (G i)) ∧
    Local (fun i => B ∩ arm i) (fun i => CFC.sqrt (G i)) ∧
    M.PosSemidef ∧ IsParityEven M ∧ ‖M-1‖ ≤ η ∧
    IsUnitaryMat U ∧ stackParity D T k k * U = U * stackParity D T k k ∧
    stack (BlockColumns.column hB hD) F ω =
      U * blankInclusion D k (inclusion (k := k) hB) * M * prod (fun i => CFC.sqrt (G i)) (List.finRange j)

/-- Given the core contact decomposition, trial capacity, error bounds,
positive trace-preserving output and branch continuations, use the arm
supports to derive locality of the tests and factor the reference. -/
theorem charge_tile {j : ℕ} {Ki : Fin j → Finset Site} {arm : Fin j → Finset Site}
    (hT : T ⊆ Λ) (hB : B ⊆ T) (hD : D ⊆ T) (hbd : Disjoint B D) (ht : B ∪ D = T)
    (hj : 1 ≤ j) (ha : ∀ i l, i ≠ l → Disjoint (arm i) (arm l))
    (hk : ∀ i, Ki i ⊆ arm i) (hk' : ∀ i, arm i ⊆ B ∪ Ki i) (hKi : ∀ i, Ki i ⊆ D)
    {tiles : Finset Site} {cap : Site → ℕ} {E : Finset Site → Prop} {p bound : ℝ}
    (x : Site) (hc : 1 ≤ cap x)
    {R : ClOp Λ k} (hr : R.PosSemidef) (hs : IsFermSupportedOn (Λ \ D) R) (he : IsParityEven R)
    {q δ : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ δ) (hp : 2*q ≤ p)
    {W : ClOp D k} (hcontact : SatisfiesFermContactLoewner hKi q δ W)
    (F : Fin j → ClOp T k) (hf : Local arm F)
    {Z : ClOp T k} (hz : IsParityEven Z) (herr : opNorm Z ≤ (1 : ℝ) / 9)
    (hsmall : δ + 6 * opNorm Z < 1)
    (out : ClOp Λ k →ₗ[ℂ] ClOp Λ k) (htrace : ∀ Y, (out Y).trace = Y.trace)
    (hb : ∀ ω : ClOp D k, ω.PosSemidef → IsParityEven ω →
      Realizes tiles (spend x cap) (fun U => E (insert x U)) p bound
        (out (applyTile hT hD ((1+Z) * prod F (List.finRange j)) R ω)))
    (hg : ∀ ω : ClOp D k, ω.PosSemidef → IsParityEven ω →
      Clean hB hD arm ((1+Z) * prod F (List.finRange j)) ω (δ + 6 * opNorm Z) →
      Realizes tiles (spend x cap) E p bound (out (applyTile hT hD ((1+Z) * prod F (List.finRange j)) R ω))) :
    Realizes tiles cap E p bound (out (applyTile hT hD ((1+Z) * prod F (List.finRange j)) R W)) := by
  let K := Finset.univ.biUnion Ki
  have hiK : ∀ i, Ki i ⊆ K := fun i _ hi => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩
  have hKD : K ⊆ D := Finset.biUnion_subset.mpr fun i _ => hKi i
  obtain ⟨hfs, hfe⟩ := prod_local arm hf (List.finRange j)
  have hsub : (List.finRange j).toFinset.biUnion arm ⊆ B ∪ K := by
    refine Finset.biUnion_subset.mpr fun i _ => ?_
    exact (hk' i).trans (Finset.union_subset_union (Finset.Subset.refl _) (hiK i))
  have htest := BlockColumns.contact_tests hB hD hbd hKD (isFermSupportedOn_mono hsub hfs)
  refine Realizes.contact x hc (inclusion hB) hKi hq hd hp hcontact
    (BlockColumns.graded hB hD) hfe hz herr hsmall htest (collar_positive hT hB hr)
    (out.comp (applyTile hT hD ((1+Z) * prod F (List.finRange j)) R))
    (fun ω _ hw => (htrace _).trans (applyTile_trace hT hB hD hbd ht hs he _ hw)) hb ?_
  intro K' hiK' hKD' ω σ M U hω heω hσ hm heM hnorm hu heU hstack
  obtain ⟨G, hG, _, hsqrt, hloc⟩ := reference hB hD hbd ht hiK' hKD' hj arm ha hk F hf σ hσ
  rw [hsqrt] at hstack
  exact hg ω hω heω ⟨G, M, U, hG, hloc, hm, heM, hnorm, hu, heU, hstack⟩

end TileInstrument

end PerturbedThermalTriviality
