-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_BlockOutput

/-!
# Factorization of the reference effect across tile legs

The input register is the full collar, including any spectators.
A normalized partial trace discards the core. On disjoint even
factors it acts on each arm separately.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace LegProduct

open TileKraus

variable {B D T K : Finset Site} {k p : ℕ}

lemma embed_comp (hK : K ⊆ B) (hB : B ⊆ T) (A : ClOp K k) :
    embedFerm hB (embedFerm hK A) = embedFerm (hK.trans hB) A := by
  rw [clOp_monomial_expansion A]
  simp only [embedFerm_smul, embedFerm_sum, embedFerm_majoranaMonomial]
  congr 1; apply Finset.sum_congr rfl; intro I _; congr 2
  ext a
  simp only [liftModes, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨b, hbI, rfl⟩, rfl⟩; exact ⟨b, hbI, rfl⟩
  · rintro ⟨b, hbI, rfl⟩; exact ⟨liftMode hK b, ⟨b, hbI, rfl⟩, rfl⟩

lemma embed_inj (hB : B ⊆ T) : Function.Injective (embedFerm (k₀ := k) hB) :=
  Function.LeftInverse.injective (restrictFermOp_embedFerm_ba hB)

lemma support_in (hB : B ⊆ T) (hK : K ⊆ B) {X : ClOp B k}
    (hs : IsFermSupportedOn K (embedFerm hB X)) : IsFermSupportedOn K X := by
  have he := embedFerm_restrictFermOp_ba (hK.trans hB) hs
  rw [← embed_comp hK hB] at he
  rw [← embed_inj hB he]
  exact embedFerm_isFermSupportedOn _ _

lemma embed_pos (hB : B ⊆ T) {X : ClOp B k} (hx : X.PosSemidef) :
    (embedFerm hB X).PosSemidef := by
  have hs : X = (CFC.sqrt X)ᴴ * CFC.sqrt X := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self X hx.nonneg]
  rw [hs, embedFerm_mul, embedFerm_conjTranspose_ba]
  exact Matrix.posSemidef_conjTranspose_mul_self _

variable {α : Type*} (R : α → Finset Site)

noncomputable def prod (f : α → ClOp T k) (l : List α) :=
  l.foldr (fun i acc => f i * acc) 1

def Local (R : α → Finset Site) (f : α → ClOp T k) :=
  ∀ i, IsFermSupportedOn (R i) (f i) ∧ IsParityEven (f i)

lemma prod_local [DecidableEq α] {f : α → ClOp T k} (hf : Local R f) (l : List α) :
    IsFermSupportedOn (l.toFinset.biUnion R) (prod f l) ∧ IsParityEven (prod f l) := by
  induction l with
  | nil => exact ⟨isFermSupportedOn_one _, isParityEven_one⟩
  | cons i l ih =>
    rw [List.toFinset_cons, Finset.biUnion_insert]
    exact ⟨isFermSupportedOn_mul_cg (isFermSupportedOn_mono Finset.subset_union_left (hf i).1)
      (isFermSupportedOn_mono Finset.subset_union_right ih.1), isParityEven_mul (hf i).2 ih.2⟩

variable (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j))

include hd in
lemma first_disjoint [DecidableEq α] {i : α} {l : List α} (hi : i ∉ l) :
    Disjoint (R i) (l.toFinset.biUnion R) := by
  rw [Finset.disjoint_biUnion_right]
  intro j hj
  exact hd i j (by rintro rfl; exact hi (List.mem_toFinset.mp hj))

include hd in
lemma prod_mul {f g : α → ClOp T k} (hf : Local R f) (hg : Local R g)
    (l : List α) (hl : l.Nodup) :
    prod f l * prod g l = prod (fun i => f i * g i) l := by
  classical
  induction l with
  | nil => simp [prod]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hfl := prod_local R hf l
    have hc := lemma_C_2_part1_disjoint_even_comm _ _ _ _
      (first_disjoint R hd hi).symm hfl.1 hfl.2 (hg i).1 (hg i).2
    change f i * prod f l * (g i * prod g l) =
      f i * g i * prod (fun i => f i * g i) l
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (prod f l), hc, Matrix.mul_assoc, ih hl,
      Matrix.mul_assoc]

include hd in
lemma prod_gram {f : α → ClOp T k} (hf : Local R f) (l : List α) (hl : l.Nodup) :
    (prod f l)ᴴ * prod f l = prod (fun i => (f i)ᴴ * f i) l := by
  classical
  have he : (prod f l)ᴴ = prod (fun i => (f i)ᴴ) l := by
    induction l with
    | nil => simp [prod]
    | cons i l ih =>
      obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
      have hfl := prod_local R hf l
      have hc := lemma_C_2_part1_disjoint_even_comm _ _ _ _
        (first_disjoint R hd hi) (hf i).1 (hf i).2 hfl.1 hfl.2
      change (f i * prod f l)ᴴ = (f i)ᴴ * prod (fun i => (f i)ᴴ) l
      rw [hc, Matrix.conjTranspose_mul, ih hl]
  rw [he]
  exact prod_mul R hd (fun i => ⟨isFermSupportedOn_conjTranspose (hf i).1,
    isParityEven_conjTranspose (hf i).2⟩) hf l hl

include hd in
lemma prod_expect (B : Finset Site) {f : α → ClOp T k}
    (hf : Local R f) (l : List α) (hl : l.Nodup) :
    carCondExp B (prod f l) = prod (fun i => carCondExp B (f i)) l := by
  classical
  induction l with
  | nil => exact (lemma_C_2_part2_carCondExp B B B (1 : ClOp T k) isParityEven_one).1
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hfl := prod_local R hf l
    change carCondExp B (f i * prod f l) = carCondExp B (f i) * prod (fun i => carCondExp B (f i)) l
    rw [EvenExpectation.disjoint_mul _ (first_disjoint R hd hi)
      (hf i).1 (hf i).2 hfl.1 hfl.2, ih hl]

lemma embed_prod (hB : B ⊆ T) (f : α → ClOp B k) (l : List α) :
    embedFerm hB (prod f l) = prod (fun i => embedFerm hB (f i)) l := by
  induction l with
  | nil => exact embedFerm_one _
  | cons i l ih =>
    change embedFerm hB (f i * prod f l) = embedFerm hB (f i) * prod (fun i => embedFerm hB (f i)) l
    rw [embedFerm_mul, ih]

noncomputable def fraction (B T : Finset Site) (k : ℕ) : ℝ :=
  2 ^ (k * B.card) / 2 ^ (k * T.card)

lemma fraction_pos (B T : Finset Site) (k : ℕ) : 0 < fraction B T k := by
  unfold fraction; positivity

noncomputable def leg (hB : B ⊆ T) (hD : D ⊆ T) (F : ClOp T k) (ω : ClOp D k) :=
  (fraction B T k : ℂ) • effect (BlockColumns.column hB hD) F ω

lemma leg_embedding (hB : B ⊆ T) (hD : D ⊆ T) (hbd : Disjoint B D) (ht : B ∪ D = T)
    {F : ClOp T k} (hf : IsParityEven F) {ω : ClOp D k} (he : IsParityEven ω) :
    embedFerm hB (leg hB hD F ω) = carCondExp B (embedFerm hD ω * (Fᴴ * F)) := by
  rw [EvenExpectation.project_effect hB hD hbd ht hf he, leg, embedFerm_smul]
  rfl

lemma leg_props (hB : B ⊆ T) (hD : D ⊆ T) (hbd : Disjoint B D) (ht : B ∪ D = T)
    {S : Finset Site} {F : ClOp T k} (hf : IsParityEven F) (hs : IsFermSupportedOn S F)
    {ω : ClOp D k} (hω : ω.PosSemidef) (he : IsParityEven ω)
    (hl : IsFermSupportedOn S (embedFerm hD ω)) :
    (leg hB hD F ω).PosSemidef ∧ IsParityEven (leg hB hD F ω) ∧
      IsFermSupportedOn (B ∩ S) (leg hB hD F ω) := by
  refine ⟨(effect_positive _ _ hω).smul (complex_ofReal_nonneg_b1 (fraction_pos _ _ _).le),
    isParityEven_smul _ (effect_even (BlockColumns.graded _ _) hf hω he), ?_⟩
  apply support_in hB Finset.inter_subset_left
  rw [leg_embedding hB hD hbd ht hf he]
  exact EvenExpectation.localized
    (isFermSupportedOn_mul_cg hl (isFermSupportedOn_mul_cg (isFermSupportedOn_conjTranspose hs) hs))
    (isParityEven_mul (embedFerm_isParityEven _ he) (isParityEven_mul
      (isParityEven_conjTranspose hf) hf)) B

include hd in
lemma factor (hB : B ⊆ T) (hD : D ⊆ T) (hbd : Disjoint B D) (ht : B ∪ D = T)
    (F : α → ClOp T k) (ω : α → ClOp D k)
    (hf : Local R F) (hw : Local R (fun i => embedFerm hD (ω i)))
    (he : ∀ i, IsParityEven (ω i))
    (l : List α) (hl : l.Nodup) (c : ℝ) :
    effect (BlockColumns.column hB hD) (prod F l) ((c : ℂ) • prod ω l) =
      ((c / fraction B T k : ℝ) : ℂ) • prod (fun i => leg hB hD (F i) (ω i)) l := by
  classical
  have hg : Local R (fun i => (F i)ᴴ * F i) := fun i =>
    ⟨isFermSupportedOn_mul_cg (isFermSupportedOn_conjTranspose (hf i).1) (hf i).1,
      isParityEven_mul (isParityEven_conjTranspose (hf i).2) (hf i).2⟩
  have hlocal : Local R (fun i => embedFerm hD (ω i) * ((F i)ᴴ * F i)) := fun i =>
    ⟨isFermSupportedOn_mul_cg (hw i).1 (hg i).1, isParityEven_mul (hw i).2 (hg i).2⟩
  have hew : IsParityEven ((c : ℂ) • prod ω l) := by
    apply isParityEven_smul
    clear hl
    induction l with
    | nil => exact isParityEven_one
    | cons i l ih => exact isParityEven_mul (he i) ih
  have hmain := EvenExpectation.project_effect hB hD hbd ht (prod_local R hf l).2 hew
  rw [embedFerm_smul, embed_prod, prod_gram R hd hf l hl, Matrix.smul_mul, prod_mul R hd hw hg l hl,
    carCondExp_smul_complex, prod_expect R hd _ hlocal l hl] at hmain
  have hid : (fun i => carCondExp B (embedFerm hD (ω i) * ((F i)ᴴ * F i))) =
      (fun i => embedFerm hB (leg hB hD (F i) (ω i))) :=
    funext fun i => (leg_embedding hB hD hbd ht (hf i).2 (he i)).symm
  rw [hid, ← embed_prod] at hmain
  apply embed_inj hB
  rw [embedFerm_smul, Complex.ofReal_div, div_eq_inv_mul, ← smul_smul, hmain]
  change _ = (fraction B T k : ℂ)⁻¹ • ((fraction B T k : ℂ) • _)
  rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (fraction_pos _ _ _).ne'), one_smul]

lemma scale_one [DecidableEq α] (f : α → ClOp T k) (i : α) (c : ℂ)
    (l : List α) (hl : l.Nodup) (hi : i ∈ l) :
    prod (fun j => if j = i then c • f j else f j) l = c • prod f l := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hl
    by_cases h : j = i
    · subst j
      have he : prod (fun j => if j = i then c • f j else f j) l = prod f l := by
        refine foldr_mul_congr_b1 _ _ _ fun j hj' => ?_
        have hne : j ≠ i := by rintro rfl; contradiction
        simp [hne]
      change (if i = i then c • f i else f i) * prod _ l = c • (f i * prod f l)
      rw [he]; simp
    · have hin := (List.mem_cons.mp hi).resolve_left (Ne.symm h)
      change (if j = i then c • f j else f j) * prod _ l = c • (f j * prod f l)
      rw [ih hl hin]; simp [h]

include hd in
lemma positive_sqrt_product (G : α → ClOp B k)
    (hg : ∀ i, (G i).PosSemidef ∧ IsParityEven (G i) ∧ IsFermSupportedOn (R i) (G i))
    (l : List α) (hl : l.Nodup) :
    CFC.sqrt (prod G l) = prod (fun i => CFC.sqrt (G i)) l ∧
    Local R (fun i => CFC.sqrt (G i)) := by
  let H := fun i => CFC.sqrt (G i)
  have hh : Local R H := fun i =>
    ⟨GapTrial.sqrt_supported (hg i).1 (hg i).2.2 (hg i).2.1,
     parityOp_mul_cfc_sqrt (hg i).1 (hg i).2.1⟩
  have hp : (prod H l).PosSemidef := by
    refine posSemidef_foldr_mul_b1 H l
      (fun i _ => Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (G i))) ?_
    intro i _ j _
    by_cases h : i = j
    · subst j; rfl
    exact lemma_C_2_part1_disjoint_even_comm _ _ _ _ (hd i j h) (hh i).1 (hh i).2
      (hh j).1 (hh j).2
  have he : (fun i => H i * H i) = G :=
    funext fun i => CFC.sqrt_mul_sqrt_self _ (hg i).1.nonneg
  have hsq := prod_mul R hd hh hh l hl
  rw [he] at hsq
  exact ⟨by rw [← hsq, CFC.sqrt_mul_self _ hp.nonneg], hh⟩

/-- With disjoint arms, each containing its contact, a product of
truncated tile factors has a product reference on the input block.
One leg absorbs the dimension ratio from the normalized traces. -/
theorem reference (hB : B ⊆ T) (hD : D ⊆ T) (hbd : Disjoint B D) (ht : B ∪ D = T)
    {Ki : Fin p → Finset Site} (hIK : ∀ i, Ki i ⊆ K) (hKD : K ⊆ D) (hp : 1 ≤ p)
    (arm : Fin p → Finset Site) (ha : ∀ i j, i ≠ j → Disjoint (arm i) (arm j))
    (hk : ∀ i, Ki i ⊆ arm i) (F : Fin p → ClOp T k) (hf : Local arm F)
    (σ : (i : Fin p) → ClOp (Ki i) k) (hσ : ∀ i, (σ i).PosDef ∧ IsParityEven (σ i)) :
    let A := fun i => B ∩ arm i
    let L := List.finRange p
    let P := effect (BlockColumns.column hB hD) (prod F L)
      (extendMarginal hKD (prodFermContacts hIK σ))
    ∃ G : Fin p → ClOp B k,
      (∀ i, (G i).PosSemidef ∧ IsParityEven (G i) ∧ IsFermSupportedOn (A i) (G i)) ∧
      P = prod G L ∧ CFC.sqrt P = prod (fun i => CFC.sqrt (G i)) L ∧
      Local A (fun i => CFC.sqrt (G i)) := by
  intro A L P
  let ω := fun i => embedFerm ((hIK i).trans hKD) (σ i)
  have hω (i : Fin p) : (ω i).PosSemidef := embed_pos _ (hσ i).1.posSemidef
  have he (i : Fin p) : IsParityEven (ω i) := embedFerm_isParityEven _ (hσ i).2
  have hw : Local arm (fun i => embedFerm hD (ω i)) := by
    intro i
    refine ⟨?_, embedFerm_isParityEven hD (he i)⟩
    simp only [ω, embed_comp]
    exact isFermSupportedOn_mono (hk i) (embedFerm_isFermSupportedOn _ _)
  have hm : extendMarginal hKD (prodFermContacts hIK σ) =
      (fraction K D k : ℂ) • prod ω L := by
    change (fraction K D k : ℂ) • embedFerm hKD (prod (fun i => embedFerm (hIK i) (σ i)) L) = _
    rw [embed_prod]
    simp only [embed_comp, ω]
  let i₀ : Fin p := ⟨0, hp⟩
  let c := fraction K D k / fraction B T k
  have hc : 0 ≤ c := (div_pos (fraction_pos _ _ _) (fraction_pos _ _ _)).le
  let g := fun i => leg hB hD (F i) (ω i)
  let G := fun i => if i = i₀ then (c : ℂ) • g i else g i
  have hg (i : Fin p) : (G i).PosSemidef ∧ IsParityEven (G i) ∧ IsFermSupportedOn (A i) (G i) := by
    obtain ⟨hv, hev, hs⟩ := leg_props hB hD hbd ht (hf i).2 (hf i).1 (hω i) (he i) (hw i).1
    unfold G
    split
    · exact ⟨hv.smul (complex_ofReal_nonneg_b1 hc), isParityEven_smul _ hev, isFermSupportedOn_smul _ hs⟩
    · exact ⟨hv, hev, hs⟩
  have hprod : P = prod G L := by
    unfold P
    rw [hm, factor arm ha hB hD hbd ht F ω hf hw he L (List.nodup_finRange _) _]
    exact (scale_one g i₀ (c : ℂ) L (List.nodup_finRange _) (List.mem_finRange i₀)).symm
  have had (i j : Fin p) (h : i ≠ j) : Disjoint (A i) (A j) :=
    (ha i j h).mono Finset.inter_subset_right Finset.inter_subset_right
  refine ⟨G, hg, hprod, ?_⟩
  rw [hprod]
  exact positive_sqrt_product A had G hg L (List.nodup_finRange _)

end LegProduct

end PerturbedThermalTriviality
