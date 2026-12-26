-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_BlockColumns
public import PerturbedThermalTriviality.Proofs.C3_TrialAssembly

/-!
# Physical action of the graded columns

When the input block and the appended core partition the tile, their
joined columns are complete. Contraction of the output on an even core
weight is the original CAR product conjugated by the tile operator.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace BlockColumns

variable {B D T : Finset Site} {k : ℕ}
  (hB : B ⊆ T) (hD : D ⊆ T) (hd : Disjoint B D) (ht : B ∪ D = T)

lemma card_fock (S : Finset Site) (k : ℕ) : Fintype.card (FockBasis S k) = 2 ^ (k * S.card) := by
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm S.card k]

include hd ht in
lemma complete :
    ∑ a : FockBasis D k, column hB hD a * (column hB hD a)ᴴ = 1 := by
  let V := column (k := k) hB hD
  let P := ∑ a, V a * (V a)ᴴ
  have hor (a : FockBasis D k) : P * V a = V a := by
    unfold P
    rw [Matrix.sum_mul, Finset.sum_eq_single a]
    · rw [Matrix.mul_assoc, gram hB hD hd]; simp
    · intro b _ hba
      rw [Matrix.mul_assoc, gram hB hD hd]; simp [hba]
    · simp
  have hsq : P * P = P := by
    conv_lhs => rhs; unfold P
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [← Matrix.mul_assoc, hor]
  have hherm : Pᴴ = P := by simp only [P, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  have htr : P.trace = (1 : ClOp T k).trace := by
    have hcard : T.card = B.card + D.card := by rw [← ht, Finset.card_union_of_disjoint hd]
    have h (a : FockBasis D k) : (V a * (V a)ᴴ).trace = (1 : ClOp B k).trace := by
      rw [Matrix.trace_mul_comm, gram hB hD hd]; simp
    simp only [P, Matrix.trace_sum, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Matrix.trace_one, card_fock, hcard, mul_add, pow_add]
    push_cast
    ring
  have hp : (1-P).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (1-P)
    simpa only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hherm, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsq, sub_self, sub_zero] using h
  have hz := posSemidef_eq_zero_of_trace_re_eq_zero hp (by rw [Matrix.trace_sub, htr]; simp)
  exact (sub_eq_zero.mp hz).symm

lemma even_commutes {S : Finset Site} (h : S ⊆ T)
    {Y : ClOp T k} {K : Finset Site} (hdis : Disjoint K S)
    (hy : IsFermSupportedOn K Y) (he : IsParityEven Y) (X : ClOp S k) :
    Y * embedFerm h X = embedFerm h X * Y := by
  rw [clOp_monomial_expansion X]
  simp only [embedFerm_smul, embedFerm_sum, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl; intro I _
  rw [embedFerm_majoranaMonomial]
  have hh (i : MajoranaIdx T k) (hi : i ∈ liftModes h I) : i.1.1.1 ∉ K := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    exact fun h => Finset.disjoint_left.mp hdis h a.1.1.2
  rw [even_supp_comm_monomial hy he hh]

include hd in
lemma right_even {ω : ClOp D k} (he : IsParityEven ω) (a : FockBasis D k) :
    embedFerm hD ω * column hB hD a = ∑ b, ω b a • column hB hD b := by
  ext u x
  change (embedFerm hD ω * joint hB hD x a) u vacuum = _
  rw [joint, ← Matrix.mul_assoc, even_commutes hB hd.symm (embedFerm_isFermSupportedOn hD ω)
    (embedFerm_isParityEven hD he), Matrix.mul_assoc, ← embedFerm_mul, create_mul, embedFerm_sum,
    Matrix.mul_sum, Matrix.sum_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro b _
  rw [embedFerm_smul, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply]
  rfl

include hd ht in
lemma reconstruct (R : ClOp B k) {ω : ClOp D k} (he : IsParityEven ω) :
    ∑ a, ∑ b, ω a b • (column hB hD a * R * (column hB hD b)ᴴ) =
      embedFerm hB R * embedFerm hD ω := by
  conv_rhs =>
    rw [← Matrix.mul_one (embedFerm hD ω), ← complete hB hD hd ht]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [← Matrix.mul_assoc (embedFerm hD ω), right_even hB hD hd he, Matrix.sum_mul,
    Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, left_action]

include hd ht in
theorem physical_output (R : ClOp B k) (F : ClOp T k)
    {ω : ClOp D k} (he : IsParityEven ω) :
    TrialAssembly.outputMap (column hB hD) F R ω =
      F * (embedFerm hB R * embedFerm hD ω) * Fᴴ := by
  rw [← reconstruct hB hD hd ht R he]
  simp only [TrialAssembly.outputMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

include hd ht in
theorem effect_as_trace (F : ClOp T k) {ω : ClOp D k} (he : IsParityEven ω) :
    TileKraus.effect (column hB hD) F ω =
      fermPartialTrace hB (embedFerm hD ω * (Fᴴ * F)) := by
  let G := TileKraus.effect (column hB hD) F ω
  let Z := fermPartialTrace hB (embedFerm hD ω * (Fᴴ * F))
  have test (R : ClOp B k) : (Rᴴ * G).trace = (Rᴴ * Z).trace := by
    unfold G Z
    rw [← TrialAssembly.output_trace, physical_output hB hD hd ht Rᴴ F he,
      ← TileKraus.trace_dual, embedFerm_conjTranspose_ba, Matrix.mul_assoc,
      Matrix.trace_mul_comm F]
    simp only [Matrix.mul_assoc]
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  change ((G - Z)ᴴ * (G - Z)).trace = 0
  rw [Matrix.mul_sub, Matrix.trace_sub, test, sub_self]

end BlockColumns

namespace EvenExpectation

variable {T B D R S : Finset Site} {k : ℕ}

lemma trace (S : Finset Site) (X : ClOp T k) : (carCondExp S X).trace = X.trace := by
  have hu (I : Finset (MajoranaIdx T k)) :
      ((majoranaMonomial I)ᴴ * X * majoranaMonomial I).trace = X.trace := by
    have h := isUnitaryMat_conjTranspose (majoranaMonomial_isUnitary I)
    unfold IsUnitaryMat at h
    rw [Matrix.conjTranspose_conjTranspose] at h
    rw [Matrix.trace_mul_cycle, h, Matrix.one_mul]
  have h1 : carCondExp S (1 : ClOp T k) = 1 :=
    (lemma_C_2_part2_carCondExp S S S 1 isParityEven_one).1
  conv_rhs => rw [← Matrix.one_mul X, ← h1]
  unfold carCondExp
  simp only [Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum, hu,
    Matrix.mul_one, show ∀ I : Finset (MajoranaIdx T k),
      (majoranaMonomial I)ᴴ * majoranaMonomial I = 1 from majoranaMonomial_isUnitary,
    Matrix.one_mul]

lemma outside {I : Finset (MajoranaIdx T k)}
    (hi : I ∈ (modesOf T k (T \ B)).powerset) (i : MajoranaIdx T k) (h : i ∈ I) :
    i.1.1.1 ∉ B :=
  (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp hi h)).2).2

lemma keep_right {Y : ClOp T k} (hs : IsFermSupportedOn B Y) (he : IsParityEven Y) (X : ClOp T k) :
    carCondExp B (X * Y) = carCondExp B X * Y := by
  unfold carCondExp
  conv_rhs => rw [Matrix.smul_mul, Matrix.sum_mul]
  refine congrArg (fun A : ClOp T k => ((2 : ℂ) ^ (2 * k * (T \ B).card))⁻¹ • A) ?_
  apply Finset.sum_congr rfl; intro I hi
  simp only [Matrix.mul_assoc]
  rw [even_supp_comm_monomial hs he (outside hi)]

lemma keep_left {Y : ClOp T k} (hs : IsFermSupportedOn B Y) (he : IsParityEven Y) (X : ClOp T k) :
    carCondExp B (Y * X) = Y * carCondExp B X := by
  unfold carCondExp
  conv_rhs => rw [Matrix.mul_smul, Matrix.mul_sum]
  refine congrArg (fun A : ClOp T k => ((2 : ℂ) ^ (2 * k * (T \ B).card))⁻¹ • A) ?_
  apply Finset.sum_congr rfl; intro I hi
  have hh := congrArg Matrix.conjTranspose
    (even_supp_comm_monomial (isFermSupportedOn_conjTranspose hs)
      (isParityEven_conjTranspose he) (outside hi))
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hh
  rw [← Matrix.mul_assoc, hh]
  simp only [Matrix.mul_assoc]

lemma fixed {X : ClOp T k} (hs : IsFermSupportedOn B X) (he : IsParityEven X) :
    carCondExp B X = X := by
  have h := keep_left hs he 1
  rw [Matrix.mul_one, (lemma_C_2_part2_carCondExp B B B X he).1, Matrix.mul_one] at h
  exact h

lemma project (hB : B ⊆ T) {X : ClOp T k} (he : IsParityEven X) :
    carCondExp B X = TileKraus.extendMarginal hB (fermPartialTrace hB X) := by
  let Y := carCondExp B X
  let Z := TileKraus.extendMarginal hB (fermPartialTrace hB X)
  have hye : IsParityEven Y := (lemma_C_2_part2_carCondExp B B B X he).2.1
  have hys : IsFermSupportedOn B Y := (lemma_C_2_part2_carCondExp B B B X he).2.2.1
  have hze : IsParityEven Z := isParityEven_smul _
    (embedFerm_isParityEven hB ((fermPartialTrace_posSemidef_and_even hB X).2.2 he))
  have hzs : IsFermSupportedOn B Z := isFermSupportedOn_smul _ (embedFerm_isFermSupportedOn hB _)
  have hs := isFermSupportedOn_sub hys hzs
  have ht := isParityEven_sub hye hze
  have htr : ((Y-Z)ᴴ * Y).trace = ((Y-Z)ᴴ * X).trace := by
    rw [show Y = carCondExp B X from rfl, ← keep_left (isFermSupportedOn_conjTranspose hs)
      (isParityEven_conjTranspose ht), trace]
  have htr' : ((Y-Z)ᴴ * X).trace = ((Y-Z)ᴴ * Z).trace := by
    rw [← embedFerm_restrictFermOp_ba hB hs, TileKraus.trace_dual, TileKraus.trace_dual,
      show fermPartialTrace hB Z = fermPartialTrace hB X from TileKraus.marginal_extend hB _]
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  change ((Y-Z)ᴴ * (Y-Z)).trace = 0
  rw [Matrix.mul_sub, Matrix.trace_sub, htr, htr', sub_self]

lemma shrink {X : ClOp T k} (hs : IsFermSupportedOn R X) (he : IsParityEven X)
    (B : Finset Site) :
    carCondExp B X = carCondExp (B ∩ R) X := by
  conv_lhs => rw [← fixed hs he]
  exact (lemma_C_2_part2_carCondExp B B R X he).2.2.2.2.2.1

lemma localized {X : ClOp T k} (hs : IsFermSupportedOn R X) (he : IsParityEven X)
    (B : Finset Site) : IsFermSupportedOn (B ∩ R) (carCondExp B X) := by
  rw [shrink hs he]
  exact (lemma_C_2_part2_carCondExp _ B R X he).2.2.1

lemma even {X : ClOp T k} (he : IsParityEven X) (B : Finset Site) :
    IsParityEven (carCondExp B X) :=
  (lemma_C_2_part2_carCondExp B B B X he).2.1

/-- For factors in disjoint even subalgebras the conditional expectation
onto an arbitrary site set is multiplicative. -/
theorem disjoint_mul (B : Finset Site) {X Y : ClOp T k}
    (hd : Disjoint R S) (hx : IsFermSupportedOn R X) (ex : IsParityEven X)
    (hy : IsFermSupportedOn S Y) (ey : IsParityEven Y) :
    carCondExp B (X * Y) = carCondExp B X * carCondExp B Y := by
  have hsub : B ∩ (B ∪ S) = B := Finset.inter_eq_left.mpr Finset.subset_union_left
  have hinter : (B ∪ S) ∩ R = B ∩ R := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    have hx : x ∈ R → x ∉ S := fun hr => Finset.disjoint_left.mp hd hr
    tauto
  have hh : carCondExp (B ∪ S) X = carCondExp B X := by
    rw [shrink hx ex, hinter, ← shrink hx ex]
  have hxy := (lemma_C_2_part2_carCondExp B B (B ∪ S) (X*Y)
    (isParityEven_mul ex ey)).2.2.2.2.2.1
  rw [hsub, keep_right (isFermSupportedOn_mono Finset.subset_union_right hy) ey, hh,
    keep_left (lemma_C_2_part2_carCondExp B B B X ex).2.2.1 (even ex B)] at hxy
  exact hxy.symm

lemma project_effect (hB : B ⊆ T) (hD : D ⊆ T) (hd : Disjoint B D) (ht : B ∪ D = T)
    {F : ClOp T k} (hf : IsParityEven F) {ω : ClOp D k} (he : IsParityEven ω) :
    carCondExp B (embedFerm hD ω * (Fᴴ * F)) =
      TileKraus.extendMarginal hB (TileKraus.effect (BlockColumns.column hB hD) F ω) := by
  rw [BlockColumns.effect_as_trace hB hD hd ht F he]
  exact project hB (isParityEven_mul (embedFerm_isParityEven hD he)
    (isParityEven_mul (isParityEven_conjTranspose hf) hf))

end EvenExpectation

end PerturbedThermalTriviality
