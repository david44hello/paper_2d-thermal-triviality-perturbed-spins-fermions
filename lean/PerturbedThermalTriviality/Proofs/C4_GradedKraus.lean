-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C5_BlockingAssembly
public import PerturbedThermalTriviality.Proofs.B1_Common

/-!
# Graded Kraus stacks and comparison of effects in Lemma C.4

The stack takes a general family of columns. In the physical application
these come from appending a core basis vector and applying the collar map.
The environment index labels columns of the square root of the core weight.
The construction does not project the parity of individual legs.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality
namespace TileKraus

section Effects

variable {ι η κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  [Fintype κ] [DecidableEq κ]

/-- The j-th environment component before the cut operator acts. -/
noncomputable def column (V : κ → Matrix η ι ℂ) (S : Matrix κ κ ℂ) (j : κ) :=
  ∑ a, S a j • V a

/-- The full stack retains the environment rather than summing amplitudes over it. -/
noncomputable def stack (V : κ → Matrix η ι ℂ) (F : Matrix η η ℂ) (ρ : Matrix κ κ ℂ) :
    Matrix (κ × η) ι ℂ :=
  fun p x => (F * column V (CFC.sqrt ρ) p.1) p.2 x

/-- Contraction with an operator M on the output. Both input indices remain free. -/
noncomputable def contract (V : κ → Matrix η ι ℂ) (M : Matrix η η ℂ) (ρ : Matrix κ κ ℂ) :=
  ∑ a, ∑ b, ρ b a • ((V a)ᴴ * M * V b)

noncomputable def effect (V : κ → Matrix η ι ℂ) (F : Matrix η η ℂ) (ρ : Matrix κ κ ℂ) :=
  contract V (Fᴴ * F) ρ

omit [Fintype ι] [DecidableEq ι] [DecidableEq η] [DecidableEq κ] in
lemma contract_factor (V : κ → Matrix η ι ℂ) (M : Matrix η η ℂ) (S : Matrix κ κ ℂ) :
    contract V M (S * Sᴴ) = ∑ j, (column V S j)ᴴ * M * column V S j := by
  simp only [contract, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_smul,
    column, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_comm]

omit [Fintype ι] [DecidableEq ι] [DecidableEq η] in
lemma contract_sqrt (V : κ → Matrix η ι ℂ) (M : Matrix η η ℂ) {ρ : Matrix κ κ ℂ}
    (hρ : ρ.PosSemidef) :
    contract V M ρ = ∑ j, (column V (CFC.sqrt ρ) j)ᴴ * M * column V (CFC.sqrt ρ) j := by
  have hs := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  rw [← contract_factor, hs.eq, CFC.sqrt_mul_sqrt_self ρ (Matrix.nonneg_iff_posSemidef.mpr hρ)]

omit [Fintype ι] [DecidableEq ι] [DecidableEq η] in
theorem stack_gram (V : κ → Matrix η ι ℂ) (F : Matrix η η ℂ) {ρ : Matrix κ κ ℂ}
    (hρ : ρ.PosSemidef) : (stack V F ρ)ᴴ * stack V F ρ = effect V F ρ := by
  rw [effect, contract_sqrt V _ hρ]
  have he (j : κ) :
      (column V (CFC.sqrt ρ) j)ᴴ * (Fᴴ * F) * column V (CFC.sqrt ρ) j =
        (F * column V (CFC.sqrt ρ) j)ᴴ * (F * column V (CFC.sqrt ρ) j) := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  simp_rw [he]
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stack]

omit [Fintype ι] [DecidableEq ι] [DecidableEq η] in
lemma effect_positive (V : κ → Matrix η ι ℂ) (F : Matrix η η ℂ) {ρ : Matrix κ κ ℂ}
    (hρ : ρ.PosSemidef) : (effect V F ρ).PosSemidef := by
  rw [← stack_gram V F hρ]
  exact Matrix.posSemidef_conjTranspose_mul_self _

omit [Fintype ι] [DecidableEq ι] [DecidableEq η] [DecidableEq κ] in
lemma effect_smul (V : κ → Matrix η ι ℂ) (F : Matrix η η ℂ) (ρ : Matrix κ κ ℂ) (c : ℂ) :
    effect V F (c • ρ) = c • effect V F ρ := by
  simp only [effect, contract, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

omit [Fintype ι] [DecidableEq ι] [DecidableEq η] [DecidableEq κ] in
lemma effect_sum {α : Type*} (V : κ → Matrix η ι ℂ) (F : Matrix η η ℂ)
    (s : Finset α) (ρ : α → Matrix κ κ ℂ) :
    effect V F (∑ i ∈ s, ρ i) = ∑ i ∈ s, effect V F (ρ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [effect, contract]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [effect, contract, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

omit [DecidableEq η] in
lemma effect_mono (V : κ → Matrix η ι ℂ) (F : Matrix η η ℂ) {ρ σ : Matrix κ κ ℂ}
    (h : loewnerLe ρ σ) : loewnerLe (effect V F ρ) (effect V F σ) := by
  have he : effect V F (σ - ρ) = effect V F σ - effect V F ρ := by
    simp only [effect, contract, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  unfold loewnerLe
  rw [← he]
  exact effect_positive V F h

lemma contract_mono (V : κ → Matrix η ι ℂ) {M N : Matrix η η ℂ}
    {ρ : Matrix κ κ ℂ} (hρ : ρ.PosSemidef) (hMN : loewnerLe M N) :
    loewnerLe (contract V M ρ) (contract V N ρ) := by
  rw [contract_sqrt V M hρ, contract_sqrt V N hρ]
  apply loewnerLe_sum; intro j _
  unfold loewnerLe at *
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact hMN.conjTranspose_mul_mul_same _

omit [Fintype ι] [DecidableEq ι] [DecidableEq η] [DecidableEq κ] in
lemma contract_smul (V : κ → Matrix η ι ℂ) (M : Matrix η η ℂ) (ρ : Matrix κ κ ℂ) (c : ℂ) :
    contract V (c • M) ρ = c • contract V M ρ := by
  simp only [contract, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  exact smul_comm _ _ _

/-- The perturbation estimate survives contraction against every positive core weight. -/
theorem effect_perturbation (V : κ → Matrix η ι ℂ) (F₀ E : Matrix η η ℂ)
    (hE : opNorm E ≤ (1 : ℝ) / 9) {ρ : Matrix κ κ ℂ} (hρ : ρ.PosSemidef) :
    let F := (1 + E) * F₀
    loewnerLe (((1 - 3 * opNorm E : ℝ) : ℂ) • effect V F₀ ρ) (effect V F ρ) ∧
    loewnerLe (effect V F ρ) (((1 + 3 * opNorm E : ℝ) : ℂ) • effect V F₀ ρ) := by
  obtain ⟨hl, hu⟩ := lemma_C_4_part1_F_sandwich F₀ E hE
  have hl' := contract_mono V hρ hl
  have hu' := contract_mono V hρ hu
  rw [contract_smul] at hl' hu'
  exact ⟨hl', hu'⟩

end Effects

end TileKraus

namespace TileKraus

section Order

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A relative disturbance of size t ≤ 1/3 doubles the bad fraction at most. -/
lemma bad_comparison {B G B₀ G₀ : Matrix ι ι ℂ} {t q : ℝ}
    (hG₀ : G₀.PosSemidef) (ht : 0 ≤ t) (ht' : t ≤ 1 / 3) (hq : 0 ≤ q)
    (hbad : loewnerLe B₀ ((q : ℂ) • G₀))
    (hB : loewnerLe B (((1 + t : ℝ) : ℂ) • B₀))
    (hG : loewnerLe (((1 - t : ℝ) : ℂ) • G₀) G) :
    loewnerLe B (((2 * q : ℝ) : ℂ) • G) := by
  have h1 := loewnerLe_smul_real (show 0 ≤ 1 + t by linarith) hbad
  have h2 := loewnerLe_smul_real (show 0 ≤ 2 * q by positivity) hG
  rw [smul_smul, ← Complex.ofReal_mul] at h1 h2
  exact loewnerLe_trans (loewnerLe_trans hB h1)
    (loewnerLe_trans (loewnerLe_smul_mono hG₀ (by nlinarith)) h2)

/-- Compare to the product reference after a contact error δ and a cut error t. -/
lemma good_comparison {G H P : Matrix ι ι ℂ} {t δ : ℝ}
    (hP : P.PosSemidef) (ht : 0 ≤ t) (ht' : t ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hlo : loewnerLe (((1 - δ : ℝ) : ℂ) • P) H)
    (hhi : loewnerLe H (((1 + δ : ℝ) : ℂ) • P))
    (hl : loewnerLe (((1 - t : ℝ) : ℂ) • H) G)
    (hu : loewnerLe G (((1 + t : ℝ) : ℂ) • H)) :
    loewnerLe (((1 - (δ + 2 * t) : ℝ) : ℂ) • P) G ∧
    loewnerLe G (((1 + (δ + 2 * t) : ℝ) : ℂ) • P) := by
  have h1 := loewnerLe_smul_real (sub_nonneg.mpr ht') hlo
  have h2 := loewnerLe_smul_real (show 0 ≤ 1 + t by positivity) hhi
  rw [smul_smul, ← Complex.ofReal_mul] at h1 h2
  exact ⟨loewnerLe_trans (loewnerLe_smul_mono hP (by nlinarith)) (loewnerLe_trans h1 hl),
    loewnerLe_trans (loewnerLe_trans hu h2) (loewnerLe_smul_mono hP (by nlinarith))⟩

end Order

section Grading

variable {A D T : Finset Site} {a d t : ℕ}

/-- The sign belongs to the whole core, including odd states of individual legs. -/
def basisSign (k : FockBasis D d) : ℂ := parityOp k k

lemma parity_diagonal : (parityOp : ClOp D d) = Matrix.diagonal basisSign := by
  ext i j
  by_cases h : i = j <;> simp [basisSign, parityOp, h]

lemma basisSign_sq (k : FockBasis D d) : basisSign k * basisSign k = 1 := by
  have hh := congrFun (congrFun (parityOp_sq_local (Λ := D) (k₀ := d)) k) k
  rwa [parity_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
    Matrix.one_apply_eq] at hh

lemma basisSign_star (k : FockBasis D d) : star (basisSign k) = basisSign k := by
  exact congrFun (congrFun (parityOp_isHermitian_local (Λ := D) (k₀ := d)).eq k) k

/-- Appending a core basis vector of sign p changes total parity by p. -/
def GradedColumns (V : FockBasis D d → Matrix (FockBasis T t) (FockBasis A a) ℂ) : Prop :=
  ∀ k, parityOp * V k = basisSign k • (V k * parityOp)

lemma column_graded {V : FockBasis D d → Matrix (FockBasis T t) (FockBasis A a) ℂ}
    (hV : GradedColumns V) {S : ClOp D d} (hS : IsParityEven S) (j : FockBasis D d) :
    parityOp * column V S j = basisSign j • (column V S j * parityOp) := by
  have hcoef (k : FockBasis D d) : basisSign k * S k j = S k j * basisSign j := by
    have h := congrFun (congrFun hS k) j
    rwa [parity_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  unfold column
  rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [Matrix.mul_smul, hV, Matrix.smul_mul, smul_smul, smul_smul, mul_comm,
    hcoef, mul_comm]

/-- The parity operator on the retained environment and the physical output. -/
def stackParity (D T : Finset Site) (d t : ℕ) :
    Matrix (FockBasis D d × FockBasis T t) (FockBasis D d × FockBasis T t) ℂ :=
  Matrix.diagonal fun p => basisSign p.1 * basisSign p.2

lemma stackParity_hermitian (D T : Finset Site) (d t : ℕ) :
    (stackParity D T d t).IsHermitian := by
  unfold stackParity Matrix.IsHermitian
  rw [Matrix.diagonal_conjTranspose]
  congr 1; funext p; simp [basisSign_star, star_mul']

theorem stack_intertwines {V : FockBasis D d → Matrix (FockBasis T t) (FockBasis A a) ℂ}
    (hV : GradedColumns V) {F : ClOp T t} (hF : IsParityEven F)
    {ρ : ClOp D d} (hρ : ρ.PosSemidef) (he : IsParityEven ρ) :
    stackParity D T d t * stack V F ρ = stack V F ρ * parityOp := by
  ext ⟨j,y⟩ x
  let W := F * column V (CFC.sqrt ρ) j
  have hW : parityOp * W = basisSign j • (W * parityOp) := by
    unfold W
    rw [← Matrix.mul_assoc, hF, Matrix.mul_assoc, column_graded hV (parityOp_mul_cfc_sqrt hρ he),
      Matrix.mul_smul, Matrix.mul_assoc]
  have h := congrFun (congrFun hW y) x
  rw [parity_diagonal, Matrix.diagonal_mul, parity_diagonal, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_diagonal] at h
  rw [stackParity, Matrix.diagonal_mul, parity_diagonal, Matrix.mul_diagonal]
  change basisSign j * basisSign y * W y x = W y x * basisSign x
  rw [mul_assoc, h, ← mul_assoc, basisSign_sq, one_mul]

theorem effect_even {V : FockBasis D d → Matrix (FockBasis T t) (FockBasis A a) ℂ}
    (hV : GradedColumns V) {F : ClOp T t} (hF : IsParityEven F)
    {ρ : ClOp D d} (hρ : ρ.PosSemidef) (he : IsParityEven ρ) :
    IsParityEven (effect V F ρ) := by
  have h := stack_intertwines hV hF hρ he
  have h' := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (stackParity_hermitian D T d t).eq,
    parityOp_isHermitian_local.eq] at h'
  unfold IsParityEven
  rw [← stack_gram V F hρ, ← Matrix.mul_assoc, ← h', Matrix.mul_assoc, h, Matrix.mul_assoc]

end Grading

end TileKraus

namespace TileKraus

section Marginals

variable {D K : Finset Site} {d : ℕ}

/-- The trace pairing uses the unnormalized mode-grouped partial trace. -/
lemma trace_dual (hK : K ⊆ D) (B : ClOp K d) (X : ClOp D d) :
    ((embedFerm hK B)ᴴ * X).trace = (Bᴴ * fermPartialTrace hK X).trace := by
  unfold embedFerm fermPartialTrace
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum,
    Matrix.trace_sum]
  have hs : star (((2 : ℂ) ^ (d * K.card))⁻¹) = ((2 : ℂ) ^ (d * K.card))⁻¹ := by simp
  rw [hs]
  congr 1
  apply Finset.sum_congr rfl; intro I _
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_comm]

/-- A maximally mixed spectator on D minus K. -/
noncomputable def extendMarginal (hK : K ⊆ D) (Z : ClOp K d) : ClOp D d :=
  (((2 : ℝ) ^ (d * K.card) / 2 ^ (d * D.card) : ℝ) : ℂ) • embedFerm hK Z

lemma marginal_extend (hK : K ⊆ D) (Z : ClOp K d) :
    fermPartialTrace hK (extendMarginal hK Z) = Z := by
  have hscale (X : ClOp D d) :
      fermPartialTrace hK X = ((2 : ℂ) ^ (d * D.card) / 2 ^ (d * K.card)) •
        restrictFermOp hK X := by
    unfold fermPartialTrace restrictFermOp
    rw [smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), one_div]
  have hsmul (c : ℂ) (X : ClOp D d) : restrictFermOp hK (c • X) = c • restrictFermOp hK X := by
    unfold restrictFermOp
    rw [smul_comm c]
    congr 1
    rw [Finset.smul_sum]
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_smul]
  rw [hscale, extendMarginal, hsmul, restrictFermOp_embedFerm_ba, smul_smul]
  push_cast
  rw [div_mul_div_cancel₀ (pow_ne_zero _ (by norm_num)), div_self (pow_ne_zero _ (by norm_num)),
    one_smul]

lemma extend_positive (hK : K ⊆ D) {Z : ClOp K d} (hz : Z.PosSemidef) :
    (extendMarginal hK Z).PosSemidef := by
  have hsq : Z = (CFC.sqrt Z)ᴴ * CFC.sqrt Z := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Z)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self Z (Matrix.nonneg_iff_posSemidef.mpr hz)]
  unfold extendMarginal
  apply Matrix.PosSemidef.smul _ (complex_ofReal_nonneg_b1 (by positivity))
  rw [hsq, embedFerm_mul, embedFerm_conjTranspose_ba]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma extend_mono (hK : K ⊆ D) {Z Y : ClOp K d} (h : loewnerLe Z Y) :
    loewnerLe (extendMarginal hK Z) (extendMarginal hK Y) := by
  have ht := extend_positive hK h
  have hsub : embedFerm hK (Y - Z) = embedFerm hK Y - embedFerm hK Z := by
    rw [sub_eq_add_neg, embedFerm_add, ← neg_one_smul ℂ Z, embedFerm_smul, neg_one_smul,
      sub_eq_add_neg]
  unfold loewnerLe extendMarginal
  unfold extendMarginal at ht
  rwa [hsub, smul_sub] at ht

variable {ι η : Type*} [Fintype η]

/-- Test of the core weight obtained by keeping both input matrix indices. -/
def testOp (V : FockBasis D d → Matrix η ι ℂ) (F : Matrix η η ℂ) (x y : ι) : ClOp D d :=
  fun a b => ((V a)ᴴ * (Fᴴ * F) * V b) x y

lemma effect_entry (V : FockBasis D d → Matrix η ι ℂ) (F : Matrix η η ℂ)
    (X : ClOp D d) (x y : ι) :
    effect V F X x y = (testOp V F x y * X).trace := by
  simp only [effect, contract, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, testOp]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  exact mul_comm _ _

/-- Locality is a support condition on the test, independent of the core weight.
In particular it does not require a product decomposition of the core. -/
def TestsOn (K : Finset Site) (V : FockBasis D d → Matrix η ι ℂ) (F : Matrix η η ℂ) : Prop :=
  ∀ x y, IsFermSupportedOn K (testOp V F x y)

theorem effect_of_marginal (hK : K ⊆ D)
    {V : FockBasis D d → Matrix η ι ℂ} {F : Matrix η η ℂ}
    (hloc : TestsOn K V F) (X : ClOp D d) :
    effect V F X = effect V F (extendMarginal hK (fermPartialTrace hK X)) := by
  ext x y
  rw [effect_entry, effect_entry]
  let B := restrictFermOp hK (testOp V F x y)ᴴ
  have hB : (embedFerm hK B)ᴴ = testOp V F x y := by
    unfold B
    rw [embedFerm_restrictFermOp_ba hK (isFermSupportedOn_conjTranspose (hloc x y)),
      Matrix.conjTranspose_conjTranspose]
  rw [← hB, trace_dual, trace_dual, marginal_extend]

end Marginals

end TileKraus

namespace TileKraus

section Instrument

variable {D K : Finset Site} {d : ℕ} {ι η : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]

omit [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η] in
lemma extend_smul (hK : K ⊆ D) (Z : ClOp K d) (c : ℂ) :
    extendMarginal hK (c • Z) = c • extendMarginal hK Z := by
  unfold extendMarginal
  rw [embedFerm_smul, smul_comm]

omit [DecidableEq η] in
/-- Positive comparison of a pair of effects using only the two contact marginals. -/
lemma compare_marginals (hK : K ⊆ D)
    {V : FockBasis D d → Matrix η ι ℂ} {F : Matrix η η ℂ} (hloc : TestsOn K V F)
    {X Y : ClOp D d} (h : loewnerLe (fermPartialTrace hK X) (fermPartialTrace hK Y)) :
    loewnerLe (effect V F X) (effect V F Y) := by
  rw [effect_of_marginal hK hloc X, effect_of_marginal hK hloc Y]
  exact effect_mono V F (extend_mono hK h)

theorem bad_effect (hK : K ⊆ D)
    {V : FockBasis D d → Matrix η ι ℂ} {F₀ : Matrix η η ℂ} (hloc : TestsOn K V F₀)
    (E : Matrix η η ℂ) (hE : opNorm E ≤ (1 : ℝ) / 9)
    {q : ℝ} (hq : 0 ≤ q) {X Y : ClOp D d} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hbad : loewnerLe (fermPartialTrace hK X) ((q : ℂ) • fermPartialTrace hK Y)) :
    let F := (1 + E) * F₀
    loewnerLe (effect V F X) (((2 * q : ℝ) : ℂ) • effect V F Y) := by
  have hbad' := effect_mono V F₀ (extend_mono hK hbad)
  rw [extend_smul, effect_smul, ← effect_of_marginal hK hloc X,
    ← effect_of_marginal hK hloc Y] at hbad'
  exact bad_comparison (effect_positive V F₀ hy) (mul_nonneg (by norm_num) (opNorm_nonneg E))
    (by linarith) hq hbad' (effect_perturbation V F₀ E hE hx).2
    (effect_perturbation V F₀ E hE hy).1

theorem good_effect (hK : K ⊆ D)
    {V : FockBasis D d → Matrix η ι ℂ} {F₀ : Matrix η η ℂ} (hloc : TestsOn K V F₀)
    (E : Matrix η η ℂ) (hE : opNorm E ≤ (1 : ℝ) / 9)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    {X : ClOp D d} (hx : X.PosSemidef) {P : ClOp K d} (hp : P.PosSemidef)
    (hlo : loewnerLe (((1 - δ : ℝ) : ℂ) • P) (fermPartialTrace hK X))
    (hhi : loewnerLe (fermPartialTrace hK X) (((1 + δ : ℝ) : ℂ) • P)) :
    let G := effect V ((1 + E) * F₀) X
    let G₀ := effect V F₀ (extendMarginal hK P)
    let ε := δ + 6 * opNorm E
    loewnerLe (((1 - ε : ℝ) : ℂ) • G₀) G ∧ loewnerLe G (((1 + ε : ℝ) : ℂ) • G₀) := by
  have hl := effect_mono V F₀ (extend_mono hK hlo)
  have hu := effect_mono V F₀ (extend_mono hK hhi)
  rw [extend_smul, effect_smul, ← effect_of_marginal hK hloc X] at hl hu
  have h := good_comparison (effect_positive V F₀ (extend_positive hK hp))
    (t := 3 * opNorm E) (mul_nonneg (by norm_num) (opNorm_nonneg E)) (by linarith) hδ hδ'
    hl hu (effect_perturbation V F₀ E hE hx).1 (effect_perturbation V F₀ E hE hx).2
  rw [show 2 * (3 * opNorm E) = 6 * opNorm E by ring] at h
  exact h

end Instrument

end TileKraus

namespace TileKraus

section Core

variable {A D T : Finset Site} {a d t p : ℕ}

private lemma psd_of_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X P : Matrix ι ι ℂ} {u : ℝ} (hu : 0 < u) (hx : X.PosSemidef)
    (hh : loewnerLe X ((u : ℂ) • P)) : P.PosSemidef := by
  have h : ((u : ℂ) • P).PosSemidef := by
    simpa using (Matrix.PosSemidef.add hh hx)
  have hi := h.smul (complex_ofReal_nonneg_b1 (inv_nonneg.mpr hu.le))
  rw [smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hu.ne'), one_smul] at hi
  exact hi

/-- Use the actual decomposition of the core. Locality is required only for
the tests of the truncated operator. The product reference is contracted
against that operator before whitening. -/
theorem contact_effect_bounds {Ki : Fin p → Finset Site} (hKi : ∀ i, Ki i ⊆ D)
    {q δ : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    {W : ClOp D d} (hcontact : SatisfiesFermContactLoewner hKi q δ W)
    {V : FockBasis D d → Matrix (FockBasis T t) (FockBasis A a) ℂ}
    (hv : GradedColumns V) {F₀ E : ClOp T t} (hf : IsParityEven F₀)
    (he : IsParityEven E) (herr : opNorm E ≤ (1 : ℝ) / 9)
    (hloc : TestsOn (Finset.univ.biUnion Ki) V F₀) :
    let K := Finset.univ.biUnion Ki
    have hIK : ∀ i, Ki i ⊆ K := fun i _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
    have hKD : K ⊆ D := Finset.biUnion_subset.mpr fun i _ => hKi i
    let F := (1 + E) * F₀
    let ε := δ + 6 * opNorm E
    ∃ (m : ℕ) (ω : Fin m → ClOp D d) (good : Finset (Fin m)),
      W = ∑ u, ω u ∧
      (∀ u, (ω u).PosSemidef ∧ IsParityEven (ω u)) ∧
      (∀ u, (stack V F (ω u))ᴴ * stack V F (ω u) = effect V F (ω u) ∧
        (effect V F (ω u)).PosSemidef ∧ IsParityEven (effect V F (ω u))) ∧
      loewnerLe (∑ u ∈ goodᶜ, effect V F (ω u))
        (((2 * q : ℝ) : ℂ) • (∑ u, effect V F (ω u))) ∧
      (∀ u ∈ good, ∃ σ : (i : Fin p) → ClOp (Ki i) d,
        (∀ i, (σ i).PosDef ∧ IsParityEven (σ i)) ∧
        let G₀ := effect V F₀ (extendMarginal hKD (prodFermContacts hIK σ))
        G₀.PosSemidef ∧ IsParityEven G₀ ∧
        loewnerLe (((1 - ε : ℝ) : ℂ) • G₀) (effect V F (ω u)) ∧
        loewnerLe (effect V F (ω u)) (((1 + ε : ℝ) : ℂ) • G₀)) := by
  intro K hIK hKD F ε
  obtain ⟨m, ω, good, hω, hsum, hbad, hgood⟩ := hcontact
  have hF : IsParityEven F := isParityEven_mul (isParityEven_add isParityEven_one he) hf
  refine ⟨m, ω, good, hsum, hω, fun u => ⟨stack_gram V F (hω u).1,
    effect_positive V F (hω u).1, effect_even hv hF (hω u).1 (hω u).2⟩, ?_, ?_⟩
  · rw [← effect_sum V F goodᶜ ω, ← effect_sum V F Finset.univ ω, ← hsum]
    have hW : W.PosSemidef := by
      rw [hsum]
      exact posSemidef_sum_b1 _ _ (fun i _ => (hω i).1)
    exact bad_effect hKD hloc E herr hq (posSemidef_sum_b1 _ _ (fun i _ => (hω i).1)) hW hbad
  · intro u hu
    obtain ⟨σ, hσ, hl, hh⟩ := hgood u hu
    have hP : (prodFermContacts hIK σ).PosSemidef :=
      psd_of_upper (show 0 < 1 + δ by positivity)
        ((fermPartialTrace_posSemidef_and_even hKD _).1 (hω u).1) hh
    have hpe : IsParityEven (prodFermContacts hIK σ) := by
      unfold prodFermContacts
      induction List.finRange p with
      | nil => exact isParityEven_one
      | cons i l ih => exact isParityEven_mul (embedFerm_isParityEven (hIK i) (hσ i).2) ih
    have hext : IsParityEven (extendMarginal hKD (prodFermContacts hIK σ)) :=
      isParityEven_smul _ (embedFerm_isParityEven hKD hpe)
    exact ⟨σ, hσ, effect_positive V F₀ (extend_positive hKD hP),
      effect_even hv hf (extend_positive hKD hP) hext,
      good_effect hKD hloc E herr hd hd' (hω u).1 hP hl hh⟩

end Core

section TensorOrder

variable {Λ : Finset Site} {k₀ : ℕ} {α : Type*}

/-- Order for disjoint, even, positive tile effects. A tile's two alternative
effects need not commute with each other. -/
theorem disjoint_effect_order (region : α → Finset Site) (f g : α → ClOp Λ k₀)
    (hd : ∀ i j, i ≠ j → Disjoint (region i) (region j))
    (hf : ∀ i, (f i).PosSemidef ∧ IsParityEven (f i) ∧ IsFermSupportedOn (region i) (f i))
    (hg : ∀ i, (g i).PosSemidef ∧ IsParityEven (g i) ∧ IsFermSupportedOn (region i) (g i))
    (hle : ∀ i, loewnerLe (f i) (g i)) (l : List α) (hl : l.Nodup) :
    loewnerLe (l.foldr (fun i acc => f i * acc) 1) (l.foldr (fun i acc => g i * acc) 1) := by
  have hff (i j : α) : f i * f j = f j * f i := by
    by_cases h : i = j
    · rw [h]
    exact lemma_C_2_part1_disjoint_even_comm _ _ _ _ (hd i j h)
      (hf i).2.2 (hf i).2.1 (hf j).2.2 (hf j).2.1
  have hgg (i j : α) : g i * g j = g j * g i := by
    by_cases h : i = j
    · rw [h]
    exact lemma_C_2_part1_disjoint_even_comm _ _ _ _ (hd i j h)
      (hg i).2.2 (hg i).2.1 (hg j).2.2 (hg j).2.1
  induction l with
  | nil => exact loewnerLe_refl _
  | cons i l ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hl
    have hpos := posSemidef_foldr_mul_b1 f l (fun j _ => (hf j).1) (fun j _ k _ => hff j k)
    have h1 := foldr_mul_comm_left_b1 f l (f i) (fun j _ => hff i j)
    have h2 := foldr_mul_comm_left_b1 f l (g i) (fun j hj =>
      lemma_C_2_part1_disjoint_even_comm _ _ _ _ (hd i j (fun h => hnot (h ▸ hj)))
        (hg i).2.2 (hg i).2.1 (hf j).2.2 (hf j).2.1)
    have h3 := foldr_mul_comm_left_b1 g l (g i) (fun j _ => hgg i j)
    simp only [List.foldr_cons]
    apply loewnerLe_trans (loewnerLe_mul_comm_right (hle i) hpos h1 h2)
    rw [h2, h3]
    exact loewnerLe_mul_comm_right (ih hnd) (hg i).1 h2.symm h3.symm

lemma positive_trace_test {W X Y : ClOp Λ k₀} (hw : W.PosSemidef)
    (h : loewnerLe X Y) : (W * X).trace.re ≤ (W * Y).trace.re := by
  let S := CFC.sqrt W
  have hsq : S * S = W := CFC.sqrt_mul_sqrt_self W (Matrix.nonneg_iff_posSemidef.mpr hw)
  have hh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian.eq
  have he (Z : ClOp Λ k₀) : (Sᴴ * Z * S).trace = (W * Z).trace := by
    rw [hh, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hsq]
  have ht := loewnerLe_trace_re (loewnerLe_conj h S)
  rwa [he, he] at ht

/-- The resource W may have arbitrary correlations and need not commute
with the tile effects. This is the trace estimate before normalization. -/
theorem bad_tiles_trace_bound (region : α → Finset Site) (B G : α → ClOp Λ k₀)
    (hd : ∀ i j, i ≠ j → Disjoint (region i) (region j))
    (hB : ∀ i, (B i).PosSemidef ∧ IsParityEven (B i) ∧ IsFermSupportedOn (region i) (B i))
    (hG : ∀ i, (G i).PosSemidef ∧ IsParityEven (G i) ∧ IsFermSupportedOn (region i) (G i))
    {q : ℝ} (hq : 0 ≤ q) (hle : ∀ i, loewnerLe (B i) (((2 * q : ℝ) : ℂ) • G i))
    (l : List α) (hl : l.Nodup) {W : ClOp Λ k₀} (hw : W.PosSemidef) :
    (W * l.foldr (fun i acc => B i * acc) 1).trace.re ≤
      (2 * q) ^ l.length * (W * l.foldr (fun i acc => G i * acc) 1).trace.re := by
  let c := 2 * q
  let f := fun i => (c : ℂ) • G i
  have hf (i : α) : (f i).PosSemidef ∧ IsParityEven (f i) ∧ IsFermSupportedOn (region i) (f i) :=
    ⟨(hG i).1.smul (complex_ofReal_nonneg_b1 (by unfold c; positivity)),
      isParityEven_smul _ (hG i).2.1, isFermSupportedOn_smul _ (hG i).2.2⟩
  have hs (xs : List α) : xs.foldr (fun i acc => f i * acc) 1 =
      ((c ^ xs.length : ℝ) : ℂ) • xs.foldr (fun i acc => G i * acc) 1 := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.foldr_cons, List.foldr_cons, ih, List.length_cons, pow_succ', Complex.ofReal_mul]
      dsimp only [f]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h := positive_trace_test hw (disjoint_effect_order region B f hd hB hf hle l hl)
  rw [hs, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  exact h

end TensorOrder

end TileKraus

namespace TileKraus

/-- A two-dimensional core with two active Kraus columns has a nonzero effect. -/
theorem two_column_example :
    let V := fun _ : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let L := stack V 1 1
    Lᴴ * L = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧ Lᴴ * L ≠ 0 := by
  intro V L
  have he : Lᴴ * L = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    unfold L
    rw [stack_gram V 1 Matrix.PosSemidef.one]
    simp [effect, contract, V, Matrix.one_apply, two_smul]
  refine ⟨he, ?_⟩
  rw [he]
  exact smul_ne_zero (by norm_num) one_ne_zero

end TileKraus

end PerturbedThermalTriviality
