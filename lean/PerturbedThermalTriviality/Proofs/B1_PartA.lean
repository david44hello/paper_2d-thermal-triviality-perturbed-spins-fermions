-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.B1_Common
public import PerturbedThermalTriviality.Proofs.B1_GridGeom
public import PerturbedThermalTriviality.Proofs.B1_CircuitSynth
public import PerturbedThermalTriviality.Proofs.B1_WordTriviality

/-!
# Theorem B1 (Theorem 5.1), Part (a): Logarithmic-Range Thermal Triviality

Proves `theorem_B1_part_a_proof` matching `theorem_B1_part_a` in `Paper/Statements.lean`:
1. Small-box case (`L_box < 3 * L_grid`): single global gate via `b1_single_gate_triviality`.
2. Large-box case (`3 * L_grid ≤ L_box`):
   - Commuting-factor polymer expansion (`b1_commuting_factor_decomposition`).
   - MGF bound `∑_ℱ exp(Z_v(ℱ)) • ω ℱ ≤ₗ exp(k/8) • W` and spoiling discard (`≤ ε/8`).
   - Large-polymer discard (`60 R |P| ≥ L_grid`, `≤ ε/8`).
   - Deletion splitting `e^{-β H_x} = e^{-β J₀} I + F_x` on unspoiled candidates and
     no-deletion discard (`≤ ε/8`), giving total discarded weight `≤ 3ε/8` and trace-norm
     error `≤ 3ε/4 < ε` after renormalization.
   - 2-Lipschitz deformed Hastings grid (`b1_deformed_grid_properties`): every remaining
     factor meets at most 2 King-adjacent deformed cells.
   - Cell-wise successive `[BV05]` decomposition (`bv05_multi_commuting_algebras`) +
     9-layer circuit synthesis (`b1_factorized_sector_triviality`).
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-! ## 1. Commuting-sum expansion helper (`finset_foldr_add_b1`) -/

private lemma finset_foldr_add_b1 {α R : Type*} [DecidableEq α] [Ring R]
    (g h : α → R) (s : Finset α)
    (hgg : ∀ x ∈ s, ∀ y ∈ s, g x * g y = g y * g x)
    (hhh : ∀ x ∈ s, ∀ y ∈ s, h x * h y = h y * h x)
    (hgh : ∀ x ∈ s, ∀ y ∈ s, g x * h y = h y * g x) :
    s.toList.foldr (fun x acc => (g x + h x) * acc) 1 =
      ∑ t ∈ s.powerset,
        (t.toList.foldr (fun x acc => g x * acc) 1) *
          ((s \ t).toList.foldr (fun x acc => h x * acc) 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcomm_sum : ∀ x ∈ insert a s, ∀ y ∈ insert a s,
        (g x + h x) * (g y + h y) = (g y + h y) * (g x + h x) := by
      intro x hx y hy
      simp only [add_mul, mul_add, hgg x hx y hy, hhh x hx y hy, hgh x hx y hy,
        (hgh y hy x hx).symm]
      abel
    rw [finset_foldr_insert_b1 (fun x => g x + h x) ha hcomm_sum]
    rw [ih
      (fun x hx y hy => hgg x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      (fun x hx y hy => hhh x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      (fun x hx y hy => hgh x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))]
    rw [add_mul, Finset.mul_sum, Finset.mul_sum]
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [add_comm]
        congr 1
        · apply Finset.sum_congr rfl; intro t ht
          have hts : t ⊆ s := Finset.mem_powerset.mp ht
          have hat : a ∉ t := fun h => ha (hts h)
          have hsdiff : insert a s \ t = insert a (s \ t) := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hzs, hzt⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hzs, hzt⟩
            · rintro (rfl | ⟨hzs, hzt⟩)
              · exact ⟨Or.inl rfl, hat⟩
              · exact ⟨Or.inr hzs, hzt⟩
          rw [hsdiff, finset_foldr_insert_b1 h (fun h => ha (Finset.mem_sdiff.mp h).1)]
          · rw [← mul_assoc,
              foldr_mul_comm_left_b1 g t.toList (h a) (fun x hx =>
                (hgh x (Finset.mem_insert_of_mem (hts (Finset.mem_toList.mp hx))) a
                  (Finset.mem_insert_self a s)).symm),
              mul_assoc]
          · intro x hx y hy
            have hx' : x ∈ insert a s := by
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hx).1
            have hy' : y ∈ insert a s := by
              rcases Finset.mem_insert.mp hy with rfl | hy
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hy).1
            exact hhh x hx' y hy'
        · apply Finset.sum_congr rfl; intro t ht
          have hts : t ⊆ s := Finset.mem_powerset.mp ht
          have hat : a ∉ t := fun h => ha (hts h)
          have hsdiff : insert a s \ insert a t = s \ t := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hzs, hzt⟩
              · exact False.elim (hzt (Or.inl rfl))
              · exact ⟨hzs, fun h => hzt (Or.inr h)⟩
            · rintro ⟨hzs, hzt⟩
              refine ⟨Or.inr hzs, ?_⟩
              rintro (rfl | h)
              · exact ha hzs
              · exact hzt h
          rw [hsdiff, finset_foldr_insert_b1 g hat]
          · rw [mul_assoc]
          · intro x hx y hy
            have hx' : x ∈ insert a s := by
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (hts hx)
            have hy' : y ∈ insert a s := by
              rcases Finset.mem_insert.mp hy with rfl | hy
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (hts hy)
            exact hgg x hx' y hy'
      · intro t₁ ht₁ t₂ ht₂ heq
        have ha1 : a ∉ t₁ := fun h => ha (Finset.mem_powerset.mp ht₁ h)
        have ha2 : a ∉ t₂ := fun h => ha (Finset.mem_powerset.mp ht₂ h)
        have := congrArg (fun u => u.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro t ht htim
      obtain ⟨t', _, rfl⟩ := Finset.mem_image.mp htim
      exact ha (Finset.mem_powerset.mp ht (Finset.mem_insert_self a t'))

/-! ## 2. Abstract deletion-splitting algebra (`b1_deletion_expand` & `b1_deletion_subset_bound`) -/

private lemma b1_deletion_expand {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (A C : Matrix ι ι ℂ) (E F : κ → Matrix ι ι ℂ) (U : Finset κ) (w d_sc : ℝ)
    (hEF : ∀ x ∈ U, E x = (d_sc : ℂ) • (1 : Matrix ι ι ℂ) + F x)
    (hFF : ∀ x ∈ U, ∀ y ∈ U, F x * F y = F y * F x) :
    (w : ℂ) • (A * (U.toList.foldr (fun x acc => E x * acc) 1) * C) =
      ∑ S ∈ U.powerset,
        ((w * d_sc ^ S.card : ℝ) : ℂ) •
          (A * ((U \ S).toList.foldr (fun x acc => F x * acc) 1) * C) := by
  have hsplit : U.toList.foldr (fun x acc => E x * acc) 1 =
      U.toList.foldr (fun x acc => ((d_sc : ℂ) • (1 : Matrix ι ι ℂ) + F x) * acc) 1 :=
    foldr_mul_congr_b1 _ _ _ fun x hx => hEF x (Finset.mem_toList.mp hx)
  have hexpand : U.toList.foldr (fun x acc => E x * acc) 1 =
      ∑ S ∈ U.powerset,
        ((d_sc ^ S.card : ℝ) : ℂ) • ((U \ S).toList.foldr (fun x acc => F x * acc) 1) := by
    rw [hsplit, finset_foldr_add_b1 (fun _ => (d_sc : ℂ) • (1 : Matrix ι ι ℂ)) F U
      (fun _ _ _ _ => rfl) hFF (fun _ _ _ _ => by simp)]
    apply Finset.sum_congr rfl; intro S _
    have hDprod : S.toList.foldr (fun _ acc => ((d_sc : ℂ) • (1 : Matrix ι ι ℂ)) * acc) 1 =
        ((d_sc ^ S.card : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      have h1 := finset_foldr_smul_b1 (fun _ : κ => (d_sc : ℂ)) (fun _ => (1 : Matrix ι ι ℂ)) S.toList
      have h2 : S.toList.foldr (fun _ (acc : Matrix ι ι ℂ) => 1 * acc) 1 = 1 := by
        induction S.toList with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      have h3 : (S.toList.map fun _ => (d_sc : ℂ)).prod = ((d_sc ^ S.card : ℝ) : ℂ) := by
        simp [List.map_const', List.prod_replicate, Finset.length_toList, Complex.ofReal_pow]
      simpa only [h2, h3] using h1
    rw [hDprod, Matrix.smul_mul, Matrix.one_mul]
  rw [hexpand]
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, Complex.ofReal_mul, Matrix.mul_assoc]

private lemma b1_deletion_subset_bound {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (A C : Matrix ι ι ℂ) (E F : κ → Matrix ι ι ℂ) (U Uv : Finset κ) (w d_sc p_del : ℝ)
    (hUv : Uv ⊆ U) (hw : 0 ≤ w) (hp1 : p_del ≤ 1)
    (hA_pos : A.PosSemidef) (hC_pos : C.PosSemidef)
    (hE_pos : ∀ x ∈ U, (E x).PosSemidef) (hF_pos : ∀ x ∈ U, (F x).PosSemidef)
    (hEF : ∀ x ∈ U, E x = (d_sc : ℂ) • (1 : Matrix ι ι ℂ) + F x)
    (hFle : ∀ x ∈ Uv, loewnerLe (F x) (((1 - p_del : ℝ) : ℂ) • E x))
    (hAC : A * C = C * A)
    (hEE : ∀ x ∈ U, ∀ y ∈ U, E x * E y = E y * E x)
    (hFF : ∀ x ∈ U, ∀ y ∈ U, F x * F y = F y * F x)
    (hFE : ∀ x ∈ U, ∀ y ∈ U, F x * E y = E y * F x)
    (hAE : ∀ x ∈ U, A * E x = E x * A)
    (hAF : ∀ x ∈ U, A * F x = F x * A)
    (hCE : ∀ x ∈ U, C * E x = E x * C)
    (hCF : ∀ x ∈ U, C * F x = F x * C) :
    loewnerLe
      (∑ S ∈ (U \ Uv).powerset,
        ((w * d_sc ^ S.card : ℝ) : ℂ) •
          (A * ((U \ S).toList.foldr (fun x acc => F x * acc) 1) * C))
      ((((1 - p_del) ^ Uv.card : ℝ) : ℂ) •
        ((w : ℂ) • (A * (U.toList.foldr (fun x acc => E x * acc) 1) * C))) := by
  let P_F : Matrix ι ι ℂ := Uv.toList.foldr (fun x acc => F x * acc) 1
  let P_E : Matrix ι ι ℂ := Uv.toList.foldr (fun x acc => E x * acc) 1
  let Q_E : Matrix ι ι ℂ := (U \ Uv).toList.foldr (fun x acc => E x * acc) 1
  let Rest : Matrix ι ι ℂ := (w : ℂ) • (A * Q_E * C)
  have hmem_sdiff : ∀ {x}, x ∈ U \ Uv → x ∈ U := fun hx => (Finset.mem_sdiff.mp hx).1
  have hAQ : A * Q_E = Q_E * A :=
    foldr_mul_comm_left_b1 E (U \ Uv).toList A fun x hx => hAE x (hmem_sdiff (Finset.mem_toList.mp hx))
  have hCQ : Q_E * C = C * Q_E :=
    (foldr_mul_comm_left_b1 E (U \ Uv).toList C fun x hx => hCE x (hmem_sdiff (Finset.mem_toList.mp hx))).symm
  have hAPF : A * P_F = P_F * A :=
    foldr_mul_comm_left_b1 F Uv.toList A fun x hx => hAF x (hUv (Finset.mem_toList.mp hx))
  have hAPE : A * P_E = P_E * A :=
    foldr_mul_comm_left_b1 E Uv.toList A fun x hx => hAE x (hUv (Finset.mem_toList.mp hx))
  have hQPF : Q_E * P_F = P_F * Q_E :=
    foldr_mul_comm_left_b1 F Uv.toList Q_E fun x hx =>
      (foldr_mul_comm_left_b1 E (U \ Uv).toList (F x) fun y hy =>
        hFE x (hUv (Finset.mem_toList.mp hx)) y (hmem_sdiff (Finset.mem_toList.mp hy))).symm
  have hQPE : Q_E * P_E = P_E * Q_E :=
    foldr_mul_comm_left_b1 E Uv.toList Q_E fun x hx =>
      (foldr_mul_comm_left_b1 E (U \ Uv).toList (E x) fun y hy =>
        hEE x (hUv (Finset.mem_toList.mp hx)) y (hmem_sdiff (Finset.mem_toList.mp hy))).symm
  have hCPF : C * P_F = P_F * C :=
    foldr_mul_comm_left_b1 F Uv.toList C fun x hx => hCF x (hUv (Finset.mem_toList.mp hx))
  have hCPE : C * P_E = P_E * C :=
    foldr_mul_comm_left_b1 E Uv.toList C fun x hx => hCE x (hUv (Finset.mem_toList.mp hx))
  have hRest_pos : Rest.PosSemidef := by
    have hQ_pos : Q_E.PosSemidef :=
      posSemidef_foldr_mul_b1 E (U \ Uv).toList (fun x hx => hE_pos x (hmem_sdiff (Finset.mem_toList.mp hx)))
        (fun x hx y hy => hEE x (hmem_sdiff (Finset.mem_toList.mp hx)) y (hmem_sdiff (Finset.mem_toList.mp hy)))
    have hAQC : (A * Q_E) * C = C * (A * Q_E) := by
      rw [Matrix.mul_assoc, hCQ, ← Matrix.mul_assoc, hAC, Matrix.mul_assoc]
    exact (posSemidef_mul_comm_b1 (posSemidef_mul_comm_b1 hA_pos hQ_pos hAQ) hC_pos hAQC).smul
      (complex_ofReal_nonneg_b1 hw)
  have hUv_le : loewnerLe P_F ((((1 - p_del) ^ Uv.card : ℝ) : ℂ) • P_E) := by
    have hfold := loewnerLe_foldr_mul_b1 F (fun x => (((1 - p_del : ℝ) : ℂ) • E x)) Uv.toList
      (fun x hx => hF_pos x (hUv (Finset.mem_toList.mp hx)))
      (fun x hx => (hE_pos x (hUv (Finset.mem_toList.mp hx))).smul (complex_ofReal_nonneg_b1 (by linarith)))
      (fun x hx => hFle x (Finset.mem_toList.mp hx))
      (fun x hx y hy => hFF x (hUv (Finset.mem_toList.mp hx)) y (hUv (Finset.mem_toList.mp hy)))
      (fun x hx y hy => by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          hEE x (hUv (Finset.mem_toList.mp hx)) y (hUv (Finset.mem_toList.mp hy))])
      (fun x hx y hy => by
        rw [Matrix.mul_smul, Matrix.smul_mul,
          hFE x (hUv (Finset.mem_toList.mp hx)) y (hUv (Finset.mem_toList.mp hy))])
    rw [finset_foldr_smul_b1] at hfold
    have hprod : (Uv.toList.map fun _ => ((1 - p_del : ℝ) : ℂ)).prod = (((1 - p_del) ^ Uv.card : ℝ) : ℂ) := by
      simp [List.map_const', List.prod_replicate, Finset.length_toList, Complex.ofReal_pow]
    rwa [hprod] at hfold
  have hcomm_F : P_F * Rest = Rest * P_F := by
    simp only [Rest, Matrix.mul_smul, Matrix.smul_mul]; congr 1; symm
    simp only [Matrix.mul_assoc]
    rw [hCPF, ← Matrix.mul_assoc Q_E, hQPF, Matrix.mul_assoc, ← Matrix.mul_assoc A, hAPF, Matrix.mul_assoc]
  have hcomm_E : P_E * Rest = Rest * P_E := by
    simp only [Rest, Matrix.mul_smul, Matrix.smul_mul]; congr 1; symm
    simp only [Matrix.mul_assoc]
    rw [hCPE, ← Matrix.mul_assoc Q_E, hQPE, Matrix.mul_assoc, ← Matrix.mul_assoc A, hAPE, Matrix.mul_assoc]
  have hmul := loewnerLe_mul_comm_right hUv_le hRest_pos hcomm_F
    (by rw [smul_mul_assoc, hcomm_E, ← mul_smul_comm])
  have hL_eq : P_F * Rest =
      ∑ S ∈ (U \ Uv).powerset,
        ((w * d_sc ^ S.card : ℝ) : ℂ) •
          (A * ((U \ S).toList.foldr (fun x acc => F x * acc) 1) * C) := by
    have h1 : P_F * Rest = (w : ℂ) • ((A * P_F) * Q_E * C) := by
      simp only [Rest, Matrix.mul_smul, Matrix.mul_assoc]; congr 1
      rw [← Matrix.mul_assoc P_F, ← hAPF, Matrix.mul_assoc]
    rw [h1, b1_deletion_expand (A * P_F) C E F (U \ Uv) w d_sc
      (fun x hx => hEF x (hmem_sdiff hx))
      (fun x hx y hy => hFF x (hmem_sdiff hx) y (hmem_sdiff hy))]
    apply Finset.sum_congr rfl; intro S hS
    have hSsub : S ⊆ U \ Uv := Finset.mem_powerset.mp hS
    have hset : U \ S = Uv ∪ ((U \ Uv) \ S) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxU, hxS⟩
        by_cases hxUv : x ∈ Uv
        · exact Or.inl hxUv
        · exact Or.inr ⟨⟨hxU, hxUv⟩, hxS⟩
      · rintro (hxUv | ⟨⟨hxU, _⟩, hxS⟩)
        · exact ⟨hUv hxUv, fun hxS => (Finset.mem_sdiff.mp (hSsub hxS)).2 hxUv⟩
        · exact ⟨hxU, hxS⟩
    have hdisj : Disjoint Uv ((U \ Uv) \ S) := by
      rw [Finset.disjoint_left]; intro x hxUv h2
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 hxUv
    rw [hset, finset_foldr_union_b1 F hdisj fun x hx y hy => by
      have hxU : x ∈ U := by
        rcases Finset.mem_union.mp hx with h | h
        · exact hUv h
        · exact hmem_sdiff (Finset.mem_sdiff.mp h).1
      have hyU : y ∈ U := by
        rcases Finset.mem_union.mp hy with h | h
        · exact hUv h
        · exact hmem_sdiff (Finset.mem_sdiff.mp h).1
      exact hFF x hxU y hyU]
    simp only [P_F, Matrix.mul_assoc]
  have hR_eq : (((1 - p_del) ^ Uv.card : ℝ) : ℂ) • (P_E * Rest) =
      ((((1 - p_del) ^ Uv.card : ℝ) : ℂ) •
        ((w : ℂ) • (A * (U.toList.foldr (fun x acc => E x * acc) 1) * C))) := by
    congr 1
    have hU_split : U = Uv ∪ (U \ Uv) := (Finset.union_sdiff_of_subset hUv).symm
    conv_rhs => rw [hU_split]
    rw [finset_foldr_union_b1 E Finset.disjoint_sdiff fun x hx y hy => by
      rw [← hU_split] at hx hy; exact hEE x hx y hy]
    simp only [Rest, P_E, Q_E, Matrix.mul_smul, Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc (Uv.toList.foldr _ 1), ← hAPE, Matrix.mul_assoc]
  rwa [Matrix.smul_mul, hL_eq, hR_eq] at hmul

/-! ## 3. Main proof of Theorem B1, Part (a) (`theorem_B1_part_a_proof`) -/

set_option maxHeartbeats 1200000 in
open Classical in
private lemma b1_partA_bad_discard_bounds
    {L_box d R : ℕ} {β J lam ε : ℝ}
    (sys : CommutingPerturbedSpinHam (openSquare L_box) d R J lam)
    (hLbox : 0 < L_box) (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hW_posDef : (gibbsUnnorm β sys.H).PosDef)
    (hsmall_box : 3 * Nat.ceil (40000 * (R : ℝ) *
      (Real.exp (-2 * β * J * ((13 * R : ℕ) : ℝ) ^ 2))⁻¹ *
      Real.log (8 * ((openSquare L_box).card : ℝ) / ε)) ≤ L_box)
    (ω : Finset (Finset Site) → SpinOp (openSquare L_box) d)
    (hω_pos : ∀ ℱ ∈ (openSquare L_box).powerset.powerset.filter (IsB1ValidFamily R (openSquare L_box)),
      (ω ℱ).PosSemidef)
    (htail : ∀ ℱ₀ ∈ (openSquare L_box).powerset.powerset.filter (IsB1ValidFamily R (openSquare L_box)),
      loewnerLe (∑ ℱ ∈ ((openSquare L_box).powerset.powerset.filter (IsB1ValidFamily R (openSquare L_box))).filter
          (fun ℱ => ℱ₀ ⊆ ℱ), ω ℱ)
        ((((3 * Real.exp 1 * b1ParamA R / 2) ^ (∑ P ∈ ℱ₀, P.card) : ℝ) : ℂ) • gibbsUnnorm β sys.H)) :
    let Λ := openSquare L_box
    let p_del := Real.exp (-2 * β * J * ((13 * R : ℕ) : ℝ) ^ 2)
    let L_grid := Nat.ceil (40000 * (R : ℝ) * p_del⁻¹ * Real.log (8 * (Λ.card : ℝ) / ε))
    let q := L_box / L_grid
    let k := L_grid / (4500 * R)
    let valid := Λ.powerset.powerset.filter (IsB1ValidFamily R Λ)
    let Vertex := Fin (q - 1) × Fin (q - 1)
    let spoilsCand : Finset Site → Vertex → Fin k → Prop := fun P v t =>
      ∃ u ∈ P, linfDist u (candSite L_box L_grid R v t) ≤ 100 * R * P.card
    let spoiledCands : Finset (Finset Site) → Vertex → Finset (Fin k) := fun ℱ v =>
      Finset.univ.filter fun t => ∃ P ∈ ℱ, spoilsCand P v t
    let badSpoiled := valid.filter fun ℱ => ∃ v : Vertex, k < 2 * (spoiledCands ℱ v).card
    let badLarge := valid.filter fun ℱ => ∃ P ∈ ℱ, L_grid ≤ 60 * R * P.card
    loewnerLe (∑ ℱ ∈ badSpoiled, ω ℱ) (((ε / 8 : ℝ) : ℂ) • gibbsUnnorm β sys.H) ∧
    loewnerLe (∑ ℱ ∈ badLarge, ω ℱ) (((ε / 8 : ℝ) : ℂ) • gibbsUnnorm β sys.H) := by
  dsimp only
  let Λ : Finset Site := openSquare L_box
  let W : SpinOp Λ d := gibbsUnnorm β sys.H
  let n : ℕ := Λ.card
  let p_del : ℝ := Real.exp (-2 * β * J * ((13 * R : ℕ) : ℝ) ^ 2)
  let y : ℝ := Real.log (8 * (n : ℝ) / ε)
  let L_grid : ℕ := Nat.ceil (40000 * (R : ℝ) * p_del⁻¹ * y)
  have hn_eq : n = L_box * L_box := by
    simp [n, Λ, openSquare, openRect, Finset.card_product, Int.card_Icc]
  have hn_pos : 1 ≤ n := by rw [hn_eq]; exact Nat.mul_pos hLbox hLbox
  obtain ⟨hp_pos, hp_le1, hy2, hL_gt, hk_ge16, hk8, hpk2⟩ :=
    b1_grid_param_bounds sys.hR hn_pos hβ sys.hJ hε0 hε1
  change 80000 * R < L_grid at hL_gt
  let q : ℕ := L_box / L_grid
  let k : ℕ := L_grid / (4500 * R)
  have hexp_ny : (n : ℝ) * Real.exp (-y) = ε / 8 := by
    have hpos : 0 < 8 * (n : ℝ) / ε := by positivity
    rw [Real.exp_neg, Real.exp_log hpos]
    field_simp [hε0.ne', (show (n : ℝ) ≠ 0 by positivity)]
  let valid : Finset (Finset (Finset Site)) := Λ.powerset.powerset.filter (IsB1ValidFamily R Λ)
  let ν : ℝ := 3 * Real.exp 1 * b1ParamA R / 2
  let Vertex := Fin (q - 1) × Fin (q - 1)
  have hVert_card : (Fintype.card Vertex : ℝ) ≤ (n : ℝ) := by
    have h1 : (q - 1) * (q - 1) ≤ L_box * L_box := by
      have hq1 : q - 1 ≤ L_box := le_trans (Nat.sub_le q 1) (Nat.div_le_self L_box L_grid)
      exact Nat.mul_le_mul hq1 hq1
    rw [hn_eq]
    have : Fintype.card Vertex = (q - 1) * (q - 1) := by simp [Vertex]
    rw [this]; exact_mod_cast h1
  let spoilsCand : Finset Site → Vertex → Fin k → Prop := fun P v t =>
    ∃ u ∈ P, linfDist u (candSite L_box L_grid R v t) ≤ 100 * R * P.card
  let spoilsWin : Finset Site → Vertex → Prop := fun P v => ∃ t : Fin k, spoilsCand P v t
  let spoiledCands : Finset (Finset Site) → Vertex → Finset (Fin k) := fun ℱ v =>
    Finset.univ.filter fun t => ∃ P ∈ ℱ, spoilsCand P v t
  let badSpoiled : Finset (Finset (Finset Site)) :=
    valid.filter fun ℱ => ∃ v : Vertex, k < 2 * (spoiledCands ℱ v).card
  let badLarge : Finset (Finset (Finset Site)) :=
    valid.filter fun ℱ => ∃ P ∈ ℱ, L_grid ≤ 60 * R * P.card
  -- Step 2: MGF bound for `badSpoiled`: `∑ ℱ ∈ badSpoiled, ω ℱ ≤ₗ (ε / 8) • W`!
  have hbadSpoiled_le : loewnerLe (∑ ℱ ∈ badSpoiled, ω ℱ) (((ε / 8 : ℝ) : ℂ) • W) := by
    have hwin_le : ∀ v : Vertex,
        loewnerLe (∑ ℱ ∈ valid.filter (fun ℱ => k < 2 * (spoiledCands ℱ v).card), ω ℱ)
          (((Real.exp (-(k : ℝ) / 8) : ℝ) : ℂ) • W) := by
      intro v
      let Sv : Finset (Finset Site) :=
        Λ.powerset.filter fun P => IsB1Connected R P ∧ spoilsWin P v
      let Zv : Finset (Finset Site) → ℕ := fun ℱ => ∑ P ∈ ℱ ∩ Sv, P.card
      -- Step 2a: `k < 2 * (spoiledCands ℱ v).card → (k : ℝ) / 4 ≤ Zv ℱ`!
      have hZv_ge : ∀ ℱ ∈ valid, k < 2 * (spoiledCands ℱ v).card → (k : ℝ) / 4 ≤ (Zv ℱ : ℝ) := by
        intro ℱ hℱ hk_lt
        have hval := (Finset.mem_filter.mp hℱ).2
        have hsub : spoiledCands ℱ v ⊆ (ℱ ∩ Sv).biUnion fun P =>
            Finset.univ.filter fun t => spoilsCand P v t := by
          intro t ht
          obtain ⟨_, P, hPℱ, hPt⟩ := Finset.mem_filter.mp ht
          have hPmem : P ∈ ℱ ∩ Sv := Finset.mem_inter.mpr ⟨hPℱ,
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hval.1 P hPℱ).1, (hval.1 P hPℱ).2, ⟨t, hPt⟩⟩⟩
          exact Finset.mem_biUnion.mpr ⟨P, hPmem, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hPt⟩⟩
        have hcard : (spoiledCands ℱ v).card ≤ 2 * Zv ℱ := by
          calc (spoiledCands ℱ v).card
              ≤ ((ℱ ∩ Sv).biUnion fun P => Finset.univ.filter fun t => spoilsCand P v t).card :=
                Finset.card_le_card hsub
            _ ≤ ∑ P ∈ ℱ ∩ Sv, (Finset.univ.filter fun t => spoilsCand P v t).card := Finset.card_biUnion_le
            _ ≤ ∑ P ∈ ℱ ∩ Sv, (2 * P.card) := Finset.sum_le_sum fun P hP =>
                card_spoiled_by_poly_le sys.hR v (Finset.mem_filter.mp (Finset.mem_inter.mp hP).2).2.1
            _ = 2 * Zv ℱ := (Finset.mul_sum _ _ _).symm
        have hnat : k ≤ 4 * Zv ℱ := by omega
        have hcast : (k : ℝ) ≤ 4 * (Zv ℱ : ℝ) := by exact_mod_cast hnat
        linarith
      -- Step 2b: MGF bound `∑ ℱ ∈ valid, exp(Zv ℱ) • ω ℱ ≤ₗ exp(k / 8) • W`!
      have hmgf : loewnerLe (∑ ℱ ∈ valid, ((Real.exp (Zv ℱ : ℝ) : ℝ) : ℂ) • ω ℱ)
          (((Real.exp ((k : ℝ) / 8) : ℝ) : ℂ) • W) := by
        -- Expand `exp(Zv ℱ) = ∏_{P ∈ ℱ ∩ Sv} (1 + (exp |P| - 1)) = ∑_{ℱ₀ ⊆ ℱ ∩ Sv} ∏_{P ∈ ℱ₀} (exp |P| - 1)`!
        have hexp_expand : ∀ ℱ : Finset (Finset Site),
            Real.exp (Zv ℱ : ℝ) = ∑ ℱ₀ ∈ (ℱ ∩ Sv).powerset, ∏ P ∈ ℱ₀, (Real.exp (P.card : ℝ) - 1) := by
          intro ℱ
          simp only [Zv, Nat.cast_sum, Real.exp_sum]
          have h1 : ∀ P : Finset Site, Real.exp (P.card : ℝ) = 1 + (Real.exp (P.card : ℝ) - 1) := fun _ => by ring
          rw [Finset.prod_congr rfl fun P _ => h1 P, Finset.prod_one_add]
        -- Swap sum over `ℱ ∈ valid` and `ℱ₀ ∈ valid.filter (· ⊆ Sv)`!
        have hswap : ∑ ℱ ∈ valid, ((Real.exp (Zv ℱ : ℝ) : ℝ) : ℂ) • ω ℱ =
            ∑ ℱ₀ ∈ valid.filter (fun ℱ₀ => ℱ₀ ⊆ Sv),
              (((∏ P ∈ ℱ₀, (Real.exp (P.card : ℝ) - 1)) : ℝ) : ℂ) •
                (∑ ℱ ∈ valid.filter (fun ℱ => ℱ₀ ⊆ ℱ), ω ℱ) := by
          simp_rw [hexp_expand, Complex.ofReal_sum, Finset.sum_smul]
          -- Rewrite both sides as sums over pairs `(ℱ, ℱ₀)` with `ℱ ∈ valid, ℱ₀ ∈ valid, ℱ₀ ⊆ Sv, ℱ₀ ⊆ ℱ`!
          have hLHS : ∑ ℱ ∈ valid, ∑ ℱ₀ ∈ (ℱ ∩ Sv).powerset,
                (((∏ P ∈ ℱ₀, (Real.exp (P.card : ℝ) - 1)) : ℝ) : ℂ) • ω ℱ =
              ∑ ℱ ∈ valid, ∑ ℱ₀ ∈ valid.filter (fun ℱ₀ => ℱ₀ ⊆ Sv),
                if ℱ₀ ⊆ ℱ then (((∏ P ∈ ℱ₀, (Real.exp (P.card : ℝ) - 1)) : ℝ) : ℂ) • ω ℱ else 0 := by
            apply Finset.sum_congr rfl; intro ℱ hℱ
            have hval := (Finset.mem_filter.mp hℱ).2
            rw [← Finset.sum_filter]
            apply Finset.sum_congr _ fun _ _ => rfl
            ext ℱ₀
            rw [Finset.mem_powerset, Finset.subset_inter_iff, Finset.mem_filter, Finset.mem_filter]
            dsimp only [valid]
            rw [Finset.mem_filter, Finset.mem_powerset]
            constructor
            · rintro ⟨hsubℱ, hsubSv⟩
              refine ⟨⟨⟨fun P hP => Finset.mem_powerset.mpr (hval.1 P (hsubℱ hP)).1,
                ⟨fun P hP => hval.1 P (hsubℱ hP),
                 fun P hP Q hQ hne => hval.2 P (hsubℱ hP) Q (hsubℱ hQ) hne⟩⟩, hsubSv⟩, hsubℱ⟩
            · rintro ⟨⟨_, hsubSv⟩, hsubℱ⟩; exact ⟨hsubℱ, hsubSv⟩
          rw [hLHS, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro ℱ₀ _
          rw [Finset.smul_sum]
          conv_rhs => rw [Finset.sum_filter]
        rw [hswap]
        -- Apply tail bound `(5.2)` to each `ℱ₀`!
        have hstep1 : loewnerLe
            (∑ ℱ₀ ∈ valid.filter (fun ℱ₀ => ℱ₀ ⊆ Sv),
              (((∏ P ∈ ℱ₀, (Real.exp (P.card : ℝ) - 1)) : ℝ) : ℂ) •
                (∑ ℱ ∈ valid.filter (fun ℱ => ℱ₀ ⊆ ℱ), ω ℱ))
            ((((∑ ℱ₀ ∈ valid.filter (fun ℱ₀ => ℱ₀ ⊆ Sv),
                (∏ P ∈ ℱ₀, (Real.exp (P.card : ℝ) - 1)) * ν ^ (∑ P ∈ ℱ₀, P.card)) : ℝ) : ℂ) • W) := by
          rw [Complex.ofReal_sum, Finset.sum_smul]
          apply loewnerLe_sum; intro ℱ₀ hℱ₀
          have hnn : 0 ≤ ∏ P ∈ ℱ₀, (Real.exp (P.card : ℝ) - 1) :=
            Finset.prod_nonneg fun P _ => by
              have : (1 : ℝ) ≤ Real.exp (P.card : ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
              linarith
          have h := loewnerLe_smul_real hnn (htail ℱ₀ (Finset.mem_filter.mp hℱ₀).1)
          simpa only [smul_smul, ← Complex.ofReal_mul] using h
        -- Bound the scalar sum by `∏_{P ∈ Sv} (1 + (e * ν)^|P|) ≤ exp (∑_{P ∈ Sv} (e * ν)^|P|) ≤ exp (k / 8)`!
        have hscalar_le :
            ∑ ℱ₀ ∈ valid.filter (fun ℱ₀ => ℱ₀ ⊆ Sv),
              (∏ P ∈ ℱ₀, (Real.exp (P.card : ℝ) - 1)) * ν ^ (∑ P ∈ ℱ₀, P.card) ≤
            Real.exp ((k : ℝ) / 8) := by
          have hν_pos : 0 < ν := by have := b1ParamA_pos_b1 R; positivity
          have hprod_le_real : ∀ (s : Finset (Finset Site)) (f g : Finset Site → ℝ),
              (∀ x ∈ s, 0 ≤ f x) → (∀ x ∈ s, f x ≤ g x) → ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
            intro s f g h0 hle
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.prod_cons, Finset.prod_cons]
              exact mul_le_mul (hle a (Finset.mem_cons_self a s))
                (ih (fun x hx => h0 x (Finset.mem_cons_of_mem hx)) (fun x hx => hle x (Finset.mem_cons_of_mem hx)))
                (Finset.prod_nonneg fun x hx => h0 x (Finset.mem_cons_of_mem hx))
                (le_trans (h0 a (Finset.mem_cons_self a s)) (hle a (Finset.mem_cons_self a s)))
          have h1 : ∑ ℱ₀ ∈ valid.filter (fun ℱ₀ => ℱ₀ ⊆ Sv),
                (∏ P ∈ ℱ₀, (Real.exp (P.card : ℝ) - 1)) * ν ^ (∑ P ∈ ℱ₀, P.card) ≤
              ∑ ℱ₀ ∈ Sv.powerset, ∏ P ∈ ℱ₀, (Real.exp 1 * ν) ^ P.card := by
            have hsub : valid.filter (fun ℱ₀ => ℱ₀ ⊆ Sv) ⊆ Sv.powerset := fun ℱ₀ h =>
              Finset.mem_powerset.mpr (Finset.mem_filter.mp h).2
            calc _ ≤ ∑ ℱ₀ ∈ valid.filter (fun ℱ₀ => ℱ₀ ⊆ Sv), ∏ P ∈ ℱ₀, (Real.exp 1 * ν) ^ P.card := by
                  apply Finset.sum_le_sum; intro ℱ₀ _
                  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
                  refine hprod_le_real ℱ₀ _ _ ?_ ?_
                  · intro P _
                    have : (1 : ℝ) ≤ Real.exp (P.card : ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
                    exact mul_nonneg (by linarith) (pow_nonneg hν_pos.le _)
                  · intro P _
                    rw [mul_pow, ← Real.exp_natCast_mul, mul_one]
                    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hν_pos.le _)
              _ ≤ ∑ ℱ₀ ∈ Sv.powerset, ∏ P ∈ ℱ₀, (Real.exp 1 * ν) ^ P.card :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
          have h2 : ∑ ℱ₀ ∈ Sv.powerset, ∏ P ∈ ℱ₀, (Real.exp 1 * ν) ^ P.card ≤
              Real.exp (∑ P ∈ Sv, (Real.exp 1 * ν) ^ P.card) := by
            have hprod : ∑ ℱ₀ ∈ Sv.powerset, ∏ P ∈ ℱ₀, (Real.exp 1 * ν) ^ P.card =
                ∏ P ∈ Sv, (1 + (Real.exp 1 * ν) ^ P.card) := (Finset.prod_one_add Sv).symm
            rw [hprod, Real.exp_sum]
            refine hprod_le_real Sv _ _ (fun _ _ => by positivity) (fun P _ => ?_)
            linarith [Real.add_one_le_exp ((Real.exp 1 * ν) ^ P.card)]
          -- Bound `∑ P ∈ Sv, (e * ν)^|P| ≤ k / 8` using `b1_mgf_sum_le`!
          have h3 : ∑ P ∈ Sv, (Real.exp 1 * ν) ^ P.card ≤ (k : ℝ) / 8 := by
            let SvOfSize : ℕ → Finset (Finset Site) := fun s => Sv.filter fun P => P.card = s
            have hsplit : ∑ P ∈ Sv, (Real.exp 1 * ν) ^ P.card =
                ∑ s ∈ Finset.Icc 1 Λ.card, ((SvOfSize s).card : ℝ) * (Real.exp 1 * ν) ^ s := by
              have hbi : Sv = (Finset.Icc 1 Λ.card).biUnion SvOfSize := by
                ext P; simp only [Finset.mem_biUnion, Finset.mem_Icc, SvOfSize, Finset.mem_filter]
                constructor
                · intro hP
                  have hPsub : P ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
                  have hPpos : 1 ≤ P.card := Finset.card_pos.mpr (Finset.mem_filter.mp hP).2.1.1
                  exact ⟨P.card, ⟨hPpos, Finset.card_le_card hPsub⟩, hP, rfl⟩
                · rintro ⟨_, _, hP, _⟩; exact hP
              conv_lhs => rw [hbi]
              rw [Finset.sum_biUnion]
              · apply Finset.sum_congr rfl; intro s _
                rw [Finset.sum_congr rfl fun P hP => by rw [(Finset.mem_filter.mp hP).2]]
                simp
              · intro s₁ _ s₂ _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]; intro P h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            rw [hsplit]
            let D_deg : ℕ := (12 * R + 1) ^ 2
            have hcard_s : ∀ s ∈ Finset.Icc 1 Λ.card,
                ((SvOfSize s).card : ℝ) ≤
                  (k : ℝ) * ((201 * R : ℕ) : ℝ) ^ 2 * (s : ℝ) ^ 2 * ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) := by
              intro s hs
              have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
              have hsub : SvOfSize s ⊆
                  (Finset.univ : Finset (Fin k)).biUnion fun t =>
                    (linfBall Λ (100 * R * s) (candSite L_box L_grid R v t)).biUnion fun u =>
                      Λ.powerset.filter fun P => u ∈ P ∧ P.card = s ∧ IsB1Connected R P := by
                intro P hP
                obtain ⟨hPSv, hcard⟩ := Finset.mem_filter.mp hP
                obtain ⟨hPΛ, hconn, t, u, huP, hdist⟩ := Finset.mem_filter.mp hPSv
                rw [hcard] at hdist
                refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
                  Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr
                    ⟨Finset.mem_powerset.mp hPΛ huP, by rw [linfDist_symm_b1]; exact hdist⟩,
                    Finset.mem_filter.mpr ⟨hPΛ, huP, hcard, hconn⟩⟩⟩
              have h1 : (SvOfSize s).card ≤
                  ∑ t : Fin k, ∑ u ∈ linfBall Λ (100 * R * s) (candSite L_box L_grid R v t),
                    (Λ.powerset.filter fun P => u ∈ P ∧ P.card = s ∧ IsB1Connected R P).card := by
                calc (SvOfSize s).card ≤ _ := Finset.card_le_card hsub
                  _ ≤ ∑ t : Fin k, _ := Finset.card_biUnion_le
                  _ ≤ _ := Finset.sum_le_sum fun t _ => Finset.card_biUnion_le
              have h1r : ((SvOfSize s).card : ℝ) ≤
                  ∑ t : Fin k, ∑ u ∈ linfBall Λ (100 * R * s) (candSite L_box L_grid R v t),
                    ((Λ.powerset.filter fun P => u ∈ P ∧ P.card = s ∧ IsB1Connected R P).card : ℝ) := by
                exact_mod_cast h1
              have hball_le : ∀ t : Fin k,
                  ((linfBall Λ (100 * R * s) (candSite L_box L_grid R v t)).card : ℝ) ≤
                    ((201 * R : ℕ) : ℝ) ^ 2 * (s : ℝ) ^ 2 := by
                intro t
                have hb := card_linfBall_le Λ (100 * R * s) (candSite L_box L_grid R v t)
                have h201 : (2 * (100 * R * s) + 1) ^ 2 ≤ (201 * R) ^ 2 * s ^ 2 := by
                  have : 2 * (100 * R * s) + 1 ≤ 201 * R * s := by have := sys.hR; nlinarith
                  calc (2 * (100 * R * s) + 1) ^ 2 ≤ (201 * R * s) ^ 2 := Nat.pow_le_pow_left this 2
                    _ = (201 * R) ^ 2 * s ^ 2 := mul_pow _ _ 2
                have hnat := le_trans hb h201
                have : ((linfBall Λ (100 * R * s) (candSite L_box L_grid R v t)).card : ℝ) ≤
                    (((201 * R) ^ 2 * s ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
                simpa only [Nat.cast_mul, Nat.cast_pow] using this
              calc ((SvOfSize s).card : ℝ)
                  ≤ ∑ t : Fin k, ∑ u ∈ linfBall Λ (100 * R * s) (candSite L_box L_grid R v t),
                      ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) :=
                    le_trans h1r (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u hu =>
                      card_connected_rooted_le Λ R s u sys.hR hs1 (Finset.mem_filter.mp hu).1)
                _ = ∑ t : Fin k, ((linfBall Λ (100 * R * s) (candSite L_box L_grid R v t)).card : ℝ) *
                      ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) := by simp
                _ ≤ ∑ _t : Fin k, (((201 * R : ℕ) : ℝ) ^ 2 * (s : ℝ) ^ 2) * ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) :=
                    Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hball_le t) (by positivity)
                _ = (k : ℝ) * ((201 * R : ℕ) : ℝ) ^ 2 * (s : ℝ) ^ 2 * ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) := by
                    simp [mul_assoc]
            calc ∑ s ∈ Finset.Icc 1 Λ.card, ((SvOfSize s).card : ℝ) * (Real.exp 1 * ν) ^ s
                ≤ ∑ s ∈ Finset.Icc 1 Λ.card,
                    ((k : ℝ) * ((201 * R : ℕ) : ℝ) ^ 2 * (s : ℝ) ^ 2 * ((4 * D_deg : ℕ) : ℝ) ^ (s - 1)) *
                      (Real.exp 1 * ν) ^ s :=
                  Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_right (hcard_s s hs) (by positivity)
              _ = (k : ℝ) * ((201 * R : ℕ) : ℝ) ^ 2 *
                    ∑ s ∈ Finset.Icc 1 Λ.card, (s : ℝ) ^ 2 * ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) * (Real.exp 1 * ν) ^ s := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
              _ ≤ (k : ℝ) / 8 := b1_mgf_sum_le R k Λ.card sys.hR
          exact le_trans (le_trans h1 h2) (Real.exp_le_exp.mpr h3)
        exact loewnerLe_trans hstep1 (loewnerLe_smul_mono hW_posDef.posSemidef hscalar_le)
      -- Step 2c: Markov inequality: `1 ≤ exp(Zv ℱ - k / 4)` on bad-window `ℱ`!
      have hmarkov : loewnerLe
          (∑ ℱ ∈ valid.filter (fun ℱ => k < 2 * (spoiledCands ℱ v).card), ω ℱ)
          (((Real.exp (-(k : ℝ) / 4) : ℝ) : ℂ) • ∑ ℱ ∈ valid, ((Real.exp (Zv ℱ : ℝ) : ℝ) : ℂ) • ω ℱ) := by
        rw [Finset.smul_sum]
        refine loewnerLe_trans ?_ (loewnerLe_sub_sum_subset (Finset.filter_subset (fun ℱ => k < 2 * (spoiledCands ℱ v).card) valid)
          (fun ℱ => ((Real.exp (-(k : ℝ) / 4) : ℝ) : ℂ) • ((Real.exp (Zv ℱ : ℝ) : ℝ) : ℂ) • ω ℱ)
          (fun ℱ hℱ => ((hω_pos ℱ hℱ).smul (complex_ofReal_nonneg_b1 (Real.exp_pos _).le)).smul
            (complex_ofReal_nonneg_b1 (Real.exp_pos _).le)))
        apply loewnerLe_sum; intro ℱ hℱ
        obtain ⟨hℱv, hklt⟩ := Finset.mem_filter.mp hℱ
        rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
        have h1 : (1 : ℝ) ≤ Real.exp (-(k : ℝ) / 4 + (Zv ℱ : ℝ)) :=
          Real.one_le_exp (by linarith [hZv_ge ℱ hℱv hklt])
        simpa using loewnerLe_smul_mono (hω_pos ℱ hℱv) h1
      have hcomb := loewnerLe_trans hmarkov (loewnerLe_smul_real (Real.exp_pos _).le hmgf)
      rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add] at hcomb
      have heq : -(k : ℝ) / 4 + (k : ℝ) / 8 = -(k : ℝ) / 8 := by ring
      rwa [heq] at hcomb
    -- Union bound over all `v : Vertex` (`|Vertex| ≤ n`, `exp(-k/8) ≤ exp(-y)`):
    have hunion : loewnerLe (∑ ℱ ∈ badSpoiled, ω ℱ)
        (∑ v : Vertex, ∑ ℱ ∈ valid.filter (fun ℱ => k < 2 * (spoiledCands ℱ v).card), ω ℱ) := by
      have hswap : ∑ v : Vertex, ∑ ℱ ∈ valid.filter (fun ℱ => k < 2 * (spoiledCands ℱ v).card), ω ℱ =
          ∑ ℱ ∈ valid, ∑ v : Vertex, if k < 2 * (spoiledCands ℱ v).card then ω ℱ else 0 := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      rw [hswap]
      refine loewnerLe_trans ?_ (loewnerLe_sub_sum_subset (Finset.filter_subset (fun ℱ => ∃ v : Vertex, k < 2 * (spoiledCands ℱ v).card) valid) _
        (fun ℱ hℱ => posSemidef_sum_b1 _ _ fun v _ => by
          split_ifs
          · exact hω_pos ℱ hℱ
          · exact Matrix.PosSemidef.zero))
      apply loewnerLe_sum; intro ℱ hℱ
      obtain ⟨hℱv, v, hv⟩ := Finset.mem_filter.mp hℱ
      have hsing : ω ℱ = ∑ u ∈ ({v} : Finset Vertex), if k < 2 * (spoiledCands ℱ u).card then ω ℱ else 0 := by
        rw [Finset.sum_singleton, if_pos hv]
      conv_lhs => rw [hsing]
      exact loewnerLe_sub_sum_subset (Finset.singleton_subset_iff.mpr (Finset.mem_univ v)) _ fun u _ => by
        split_ifs
        · exact hω_pos ℱ hℱv
        · exact Matrix.PosSemidef.zero
    have hsum_v : loewnerLe
        (∑ v : Vertex, ∑ ℱ ∈ valid.filter (fun ℱ => k < 2 * (spoiledCands ℱ v).card), ω ℱ)
        (((((Fintype.card Vertex : ℝ) * Real.exp (-(k : ℝ) / 8)) : ℝ) : ℂ) • W) := by
      have h := loewnerLe_sum (Finset.univ : Finset Vertex) _ _ (fun v _ => hwin_le v)
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        ← Complex.ofReal_natCast, ← Complex.ofReal_mul] at h
      exact h
    have hsc : (Fintype.card Vertex : ℝ) * Real.exp (-(k : ℝ) / 8) ≤ ε / 8 := by
      have hexp_le : Real.exp (-(k : ℝ) / 8) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
      calc (Fintype.card Vertex : ℝ) * Real.exp (-(k : ℝ) / 8)
          ≤ (n : ℝ) * Real.exp (-y) := mul_le_mul hVert_card hexp_le (Real.exp_pos _).le (by positivity)
        _ = ε / 8 := hexp_ny
    exact loewnerLe_trans (loewnerLe_trans hunion hsum_v) (loewnerLe_smul_mono hW_posDef.posSemidef hsc)
  -- Step 3: Large-polymer discard: `∑ ℱ ∈ badLarge, ω ℱ ≤ₗ (ε / 8) • W`!
  have hbadLarge_le : loewnerLe (∑ ℱ ∈ badLarge, ω ℱ) (((ε / 8 : ℝ) : ℂ) • W) := by
    let largePolys : Finset (Finset Site) :=
      Λ.powerset.filter fun P => IsB1Connected R P ∧ L_grid ≤ 60 * R * P.card
    have hcover : loewnerLe (∑ ℱ ∈ badLarge, ω ℱ)
        (∑ P ∈ largePolys, ∑ ℱ ∈ valid.filter (fun ℱ => ({P} : Finset (Finset Site)) ⊆ ℱ), ω ℱ) := by
      have hswap : ∑ P ∈ largePolys, ∑ ℱ ∈ valid.filter (fun ℱ => ({P} : Finset (Finset Site)) ⊆ ℱ), ω ℱ =
          ∑ ℱ ∈ valid, ∑ P ∈ largePolys, if P ∈ ℱ then ω ℱ else 0 := by
        simp_rw [Finset.sum_filter, Finset.singleton_subset_iff]; rw [Finset.sum_comm]
      rw [hswap]
      refine loewnerLe_trans ?_ (loewnerLe_sub_sum_subset (Finset.filter_subset (fun ℱ => ∃ P ∈ ℱ, L_grid ≤ 60 * R * P.card) valid) _
        (fun ℱ hℱ => posSemidef_sum_b1 _ _ fun P _ => by
          split_ifs
          · exact hω_pos ℱ hℱ
          · exact Matrix.PosSemidef.zero))
      apply loewnerLe_sum; intro ℱ hℱ
      obtain ⟨hℱv, P, hPℱ, hPlarge⟩ := Finset.mem_filter.mp hℱ
      have hval := (Finset.mem_filter.mp hℱv).2
      have hPmem : P ∈ largePolys := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hval.1 P hPℱ).1, (hval.1 P hPℱ).2, hPlarge⟩
      have hsing : ω ℱ = ∑ Q ∈ ({P} : Finset (Finset Site)), if Q ∈ ℱ then ω ℱ else 0 := by simp [hPℱ]
      conv_lhs => rw [hsing]
      exact loewnerLe_sub_sum_subset (Finset.singleton_subset_iff.mpr hPmem) _ fun Q _ => by
        split_ifs
        · exact hω_pos ℱ hℱv
        · exact Matrix.PosSemidef.zero
    have htail_sum : loewnerLe
        (∑ P ∈ largePolys, ∑ ℱ ∈ valid.filter (fun ℱ => ({P} : Finset (Finset Site)) ⊆ ℱ), ω ℱ)
        (((∑ P ∈ largePolys, ν ^ P.card : ℝ) : ℂ) • W) := by
      rw [Complex.ofReal_sum, Finset.sum_smul]
      apply loewnerLe_sum; intro P hP
      obtain ⟨hPΛ, hconn, _⟩ := Finset.mem_filter.mp hP
      have hsing : ({P} : Finset (Finset Site)) ∈ valid := by
        simp only [valid, Finset.mem_filter, Finset.mem_powerset, IsB1ValidFamily]
        refine ⟨fun Q hQ => by rw [Finset.mem_singleton.mp hQ]; exact hPΛ,
          ⟨fun Q hQ => by rw [Finset.mem_singleton.mp hQ]; exact ⟨Finset.mem_powerset.mp hPΛ, hconn⟩,
           fun Q₁ hQ₁ Q₂ hQ₂ hne => absurd ((Finset.mem_singleton.mp hQ₁).trans (Finset.mem_singleton.mp hQ₂).symm) hne⟩⟩
      have h := htail {P} hsing
      simpa only [Finset.sum_singleton] using h
    -- Bound `∑ P ∈ largePolys, ν ^ P.card ≤ ε / 8` using `b1_large_poly_sum_le`!
    let s_large : ℕ := (L_grid + 60 * R - 1) / (60 * R)
    have hslarge_ge_y : y ≤ (s_large : ℝ) := by
      have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast sys.hR
      have hL_ge : 40000 * (R : ℝ) * y ≤ (L_grid : ℝ) := by
        have h1 : 1 ≤ p_del⁻¹ := (one_le_inv₀ hp_pos).mpr hp_le1
        have h2 : 40000 * (R : ℝ) * p_del⁻¹ * y ≤ (L_grid : ℝ) := Nat.le_ceil _
        nlinarith
      have hnat : L_grid ≤ 60 * R * s_large := by
        have hpos : 0 < 60 * R := by have := sys.hR; omega
        have hmod : 60 * R * s_large + (L_grid + 60 * R - 1) % (60 * R) = L_grid + 60 * R - 1 :=
          Nat.div_add_mod (L_grid + 60 * R - 1) (60 * R)
        have hlt := Nat.mod_lt (L_grid + 60 * R - 1) hpos
        omega
      have hcast : (L_grid : ℝ) ≤ 60 * (R : ℝ) * (s_large : ℝ) := by exact_mod_cast hnat
      nlinarith
    have hscalar : ∑ P ∈ largePolys, ν ^ P.card ≤ ε / 8 := by
      have hle_s : ∀ P ∈ largePolys, s_large ≤ P.card := by
        intro P hP
        have h1 := (Finset.mem_filter.mp hP).2.2
        have hpos : 0 < 60 * R := by have := sys.hR; omega
        change (L_grid + 60 * R - 1) / (60 * R) ≤ P.card
        rw [Nat.div_le_iff_le_mul_add_pred hpos]
        have hcomm : P.card * (60 * R) = 60 * R * P.card := Nat.mul_comm _ _
        omega
      have hs_pos : 1 ≤ s_large := by
        have : (1 : ℝ) < (s_large : ℝ) := by linarith
        exact_mod_cast this.le
      let LOfSize : ℕ → Finset (Finset Site) := fun s => largePolys.filter fun P => P.card = s
      have hsplit : ∑ P ∈ largePolys, ν ^ P.card =
          ∑ s ∈ Finset.Icc s_large Λ.card, ((LOfSize s).card : ℝ) * ν ^ s := by
        have hbi : largePolys = (Finset.Icc s_large Λ.card).biUnion LOfSize := by
          ext P; simp only [Finset.mem_biUnion, Finset.mem_Icc, LOfSize, Finset.mem_filter]
          constructor
          · intro hP
            have hPΛ : P ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
            exact ⟨P.card, ⟨hle_s P hP, Finset.card_le_card hPΛ⟩, hP, rfl⟩
          · rintro ⟨_, _, hP, _⟩; exact hP
        conv_lhs => rw [hbi]
        rw [Finset.sum_biUnion]
        · apply Finset.sum_congr rfl; intro s _
          rw [Finset.sum_congr rfl fun P hP => by rw [(Finset.mem_filter.mp hP).2]]; simp
        · intro s₁ _ s₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro P h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hsplit]
      let D_deg : ℕ := (12 * R + 1) ^ 2
      have hcard_s : ∀ s ∈ Finset.Icc s_large Λ.card,
          ((LOfSize s).card : ℝ) ≤ (n : ℝ) * ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) := by
        intro s hs
        have hs1 : 1 ≤ s := le_trans hs_pos (Finset.mem_Icc.mp hs).1
        have hsub : LOfSize s ⊆ Λ.biUnion fun x =>
            Λ.powerset.filter fun P => x ∈ P ∧ P.card = s ∧ IsB1Connected R P := by
          intro P hP
          obtain ⟨hPl, hcard⟩ := Finset.mem_filter.mp hP
          obtain ⟨hPΛ, hconn, _⟩ := Finset.mem_filter.mp hPl
          obtain ⟨x, hxP⟩ := hconn.1
          exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_powerset.mp hPΛ hxP,
            Finset.mem_filter.mpr ⟨hPΛ, hxP, hcard, hconn⟩⟩
        have h1 : ((LOfSize s).card : ℝ) ≤ ∑ x ∈ Λ,
            ((Λ.powerset.filter fun P => x ∈ P ∧ P.card = s ∧ IsB1Connected R P).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
        calc ((LOfSize s).card : ℝ)
            ≤ ∑ _x ∈ Λ, ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) :=
              le_trans h1 (Finset.sum_le_sum fun x hx => card_connected_rooted_le Λ R s x sys.hR hs1 hx)
          _ = (n : ℝ) * ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) := by simp [n]
      have hν_pos : 0 < ν := by have := b1ParamA_pos_b1 R; positivity
      calc ∑ s ∈ Finset.Icc s_large Λ.card, ((LOfSize s).card : ℝ) * ν ^ s
          ≤ ∑ s ∈ Finset.Icc s_large Λ.card, ((n : ℝ) * ((4 * D_deg : ℕ) : ℝ) ^ (s - 1)) * ν ^ s :=
            Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_right (hcard_s s hs) (by positivity)
        _ = (n : ℝ) * ∑ s ∈ Finset.Icc s_large Λ.card, ((4 * D_deg : ℕ) : ℝ) ^ (s - 1) * ν ^ s := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
        _ ≤ (n : ℝ) * Real.exp (-y) :=
            mul_le_mul_of_nonneg_left (b1_large_poly_sum_le R s_large Λ.card y sys.hR hy2 hslarge_ge_y) (by positivity)
        _ = ε / 8 := hexp_ny
    exact loewnerLe_trans (loewnerLe_trans hcover htail_sum) (loewnerLe_smul_mono hW_posDef.posSemidef hscalar)
  exact ⟨hbadSpoiled_le, hbadLarge_le⟩

set_option maxHeartbeats 2000000 in
open Classical in
/-- Proof of Theorem B1 (Theorem 5.1), Part (a) (`theorem_B1_part_a`). -/
theorem theorem_B1_part_a_proof
    (hBV : BravyiVyalyi2005Structure) :
    ∃ C_range : ℝ, 0 < C_range ∧
      ∀ (L_box d R : ℕ) (β J lam ε : ℝ)
        (sys : CommutingPerturbedSpinHam (openSquare L_box) d R J lam),
        0 < L_box → 0 < β → 0 < ε → ε < 1 → lam ≤ b1Lambda0 β J R →
        let n : ℕ := (openSquare L_box).card
        let p_del : ℝ := Real.exp (-2 * β * J * ((13 * R : ℕ) : ℝ) ^ 2)
        let L_grid : ℕ := Nat.ceil (40000 * (R : ℝ) * p_del⁻¹ * Real.log (8 * (n : ℝ) / ε))
        IsSpinThermallyTrivial (openSquare L_box) d (C_range * (L_grid : ℝ)) ε
          (gibbsState β sys.H) := by
  refine ⟨100, by norm_num, ?_⟩
  intro L_box d R β J lam ε sys hLbox hβ hε0 hε1 hlam
  dsimp only
  let Λ : Finset Site := openSquare L_box
  let W : SpinOp Λ d := gibbsUnnorm β sys.H
  let ρ_gibbs : SpinOp Λ d := gibbsState β sys.H
  let n : ℕ := Λ.card
  let p_del : ℝ := Real.exp (-2 * β * J * ((13 * R : ℕ) : ℝ) ^ 2)
  let y : ℝ := Real.log (8 * (n : ℝ) / ε)
  let L_grid : ℕ := Nat.ceil (40000 * (R : ℝ) * p_del⁻¹ * y)
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one sys.hd
  haveI : Nonempty (SpinBasis Λ d) := ⟨fun _ => ⟨0, hd_pos⟩⟩
  have hn_eq : n = L_box * L_box := by
    simp [n, Λ, openSquare, openRect, Finset.card_product, Int.card_Icc]
  have hn_pos : 1 ≤ n := by rw [hn_eq]; exact Nat.mul_pos hLbox hLbox
  have hH_herm : sys.H.IsHermitian := by
    simp only [CommutingPerturbedSpinHam.H, CommutingPerturbedSpinHam.H0,
      CommutingPerturbedSpinHam.V, Matrix.IsHermitian, Matrix.conjTranspose_add,
      Matrix.conjTranspose_sum]
    congr 1
    · exact Finset.sum_congr rfl fun Y _ => (sys.h_herm Y).eq
    · exact Finset.sum_congr rfl fun Y _ => (sys.v_herm Y).eq
  have hW_posDef : W.PosDef := by
    have h := matExp_real_smul_posDef hH_herm (-β)
    simpa only [W, gibbsUnnorm, Complex.ofReal_neg] using h
  have hW_tr_pos : 0 < W.trace.re := posDef_trace_re_pos hW_posDef
  have hρ_dens : IsDensityMat ρ_gibbs := by
    have htr_eq := posSemidef_trace_eq_ofReal hW_posDef.posSemidef
    have hne : W.trace ≠ 0 := by rw [htr_eq]; exact_mod_cast hW_tr_pos.ne'
    refine ⟨hW_posDef.posSemidef.smul (by rw [htr_eq]; exact_mod_cast inv_nonneg.mpr hW_tr_pos.le), ?_⟩
    change ((W.trace)⁻¹ • W).trace = 1
    rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hne]
  -- Case 1: Small box `L_box < 3 * L_grid` — single global gate prepares `gibbsState β sys.H` exactly!
  by_cases hsmall_box : L_box < 3 * L_grid
  · obtain ⟨m, p, anc, loc, layers, hp0, hpsum, hanc, hloc, hrange, htn⟩ :=
      b1_single_gate_triviality hρ_dens
    have hdiam_le : (linfDiam Λ : ℝ) ≤ 100 * (L_grid : ℝ) := by
      have hdiam_nat : linfDiam Λ ≤ L_box := by
        rw [linfDiam_le_iff]
        intro x hx y hy
        simp only [Λ, openSquare, openRect, Finset.mem_product, Finset.mem_Icc] at hx hy
        simp only [linfDist, max_le_iff]; omega
      have h1 : linfDiam Λ ≤ 100 * L_grid := by omega
      exact_mod_cast h1
    exact ⟨m, p, anc, loc, layers, hp0, hpsum, hanc, hloc,
      fun α => le_trans (hrange α) hdiam_le, le_trans htn hε0.le⟩
  -- Case 2: Large box `3 * L_grid ≤ L_box`!
  push Not at hsmall_box
  have hExp_pos : ∀ {M : SpinOp Λ d}, M.IsHermitian → (matExp ((-β : ℂ) • M)).PosSemidef :=
    fun hM => by simpa only [Complex.ofReal_neg] using matExp_real_smul_posSemidef hM (-β)
  obtain ⟨hp_pos, hp_le1, hy2, hL_gt, hk_ge16, hk8, hpk2⟩ :=
    b1_grid_param_bounds sys.hR hn_pos hβ sys.hJ hε0 hε1
  change 80000 * R < L_grid at hL_gt
  let q : ℕ := L_box / L_grid
  let k : ℕ := L_grid / (4500 * R)
  have hL_pos_nat : 0 < L_grid := lt_of_le_of_lt (Nat.zero_le _) hL_gt
  have hq3 : 3 ≤ q := (Nat.le_div_iff_mul_le hL_pos_nat).mpr hsmall_box
  have hL1000 : 1000 ≤ L_grid := by
    have h1 : 1000 ≤ 80000 * R := by have := sys.hR; omega
    exact le_trans h1 hL_gt.le
  have hexp_ny : (n : ℝ) * Real.exp (-y) = ε / 8 := by
    have hpos : 0 < 8 * (n : ℝ) / ε := by positivity
    rw [Real.exp_neg, Real.exp_log hpos]
    field_simp [hε0.ne', (show (n : ℝ) ≠ 0 by positivity)]
  -- Step 1: Run commuting-factor polymer decomposition on `Λ`.
  let valid : Finset (Finset (Finset Site)) := Λ.powerset.powerset.filter (IsB1ValidFamily R Λ)
  let L2 : Finset Site → Finset Site := fun P => P.biUnion fun x => linfBall Λ (2 * R) x
  let L3 : Finset Site → Finset Site := fun P => P.biUnion fun x => linfBall Λ (3 * R) x
  let unassigned : Finset (Finset Site) → Finset (Finset Site) :=
    fun ℱ => Λ.powerset.filter fun Y => sys.h Y ≠ 0 ∧ ∀ P ∈ ℱ, Disjoint Y (L2 P)
  let ν : ℝ := 3 * Real.exp 1 * b1ParamA R / 2
  obtain ⟨CP, w_scalar, ω, hw_pos, hCP_spec, hCP_comm, hCY_comm, hh_comm, hω_eq, hω_pos, hgibbs, htail⟩ :=
    b1_commuting_factor_decomposition sys hβ hlam
  -- Interior vertices `Vertex := Fin (q - 1) × Fin (q - 1)` (at most `n` vertices!).
  let Vertex := Fin (q - 1) × Fin (q - 1)
  have hVert_card : (Fintype.card Vertex : ℝ) ≤ (n : ℝ) := by
    have h1 : (q - 1) * (q - 1) ≤ L_box * L_box := by
      have hq1 : q - 1 ≤ L_box := le_trans (Nat.sub_le q 1) (Nat.div_le_self L_box L_grid)
      exact Nat.mul_le_mul hq1 hq1
    rw [hn_eq]
    have : Fintype.card Vertex = (q - 1) * (q - 1) := by simp [Vertex]
    rw [this]; exact_mod_cast h1
  -- Spoiling predicates for each interior vertex `v : Vertex`:
  let spoilsCand : Finset Site → Vertex → Fin k → Prop := fun P v t =>
    ∃ u ∈ P, linfDist u (candSite L_box L_grid R v t) ≤ 100 * R * P.card
  let spoilsWin : Finset Site → Vertex → Prop := fun P v => ∃ t : Fin k, spoilsCand P v t
  let spoiledCands : Finset (Finset Site) → Vertex → Finset (Fin k) := fun ℱ v =>
    Finset.univ.filter fun t => ∃ P ∈ ℱ, spoilsCand P v t
  let unspoiledCands : Finset (Finset Site) → Vertex → Finset (Fin k) := fun ℱ v =>
    Finset.univ.filter fun t => ∀ P ∈ ℱ, ¬ spoilsCand P v t
  let badSpoiled : Finset (Finset (Finset Site)) :=
    valid.filter fun ℱ => ∃ v : Vertex, k < 2 * (spoiledCands ℱ v).card
  let badLarge : Finset (Finset (Finset Site)) :=
    valid.filter fun ℱ => ∃ P ∈ ℱ, L_grid ≤ 60 * R * P.card
  let survFams : Finset (Finset (Finset Site)) :=
    valid.filter fun ℱ => ℱ ∉ badSpoiled ∧ ℱ ∉ badLarge
  -- Steps 2–3: Spoiled-window and large-polymer discard bounds (`≤ ε / 8` each)!
  obtain ⟨hbadSpoiled_le, hbadLarge_le⟩ :=
    b1_partA_bad_discard_bounds sys hLbox hβ hε0 hε1 hW_posDef hsmall_box ω hω_pos htail
  -- Step 4: Deletion splitting on each `ℱ ∈ survFams`!
  let J₀ : ℝ := J * ((13 * R : ℕ) : ℝ) ^ 2
  let U_all : Finset (Finset Site) → Finset (Vertex × Fin k) := fun ℱ =>
    Finset.univ.filter fun vt => vt.2 ∈ unspoiledCands ℱ vt.1
  let B_cand : Finset (Finset Site) → Vertex × Fin k → Finset (Finset Site) := fun ℱ vt =>
    (unassigned ℱ).filter fun Y => ¬ Disjoint Y (linfBall Λ (6 * R) (candSite L_box L_grid R vt.1 vt.2))
  let remUnassigned : Finset (Finset Site) → Finset (Finset Site) := fun ℱ =>
    (unassigned ℱ).filter fun Y => ∀ vt ∈ U_all ℱ, Disjoint Y (linfBall Λ (6 * R) (candSite L_box L_grid R vt.1 vt.2))
  let H_cand : Finset (Finset Site) → Vertex × Fin k → SpinOp Λ d := fun ℱ vt =>
    ∑ Y ∈ B_cand ℱ vt, sys.h Y
  let D_cand : SpinOp Λ d := ((Real.exp (-β * J₀) : ℝ) : ℂ) • (1 : SpinOp Λ d)
  let F_cand : Finset (Finset Site) → Vertex × Fin k → SpinOp Λ d := fun ℱ vt =>
    matExp ((-β : ℂ) • H_cand ℱ vt) - D_cand
  -- Verify `B_cand ℱ vt` are pairwise disjoint, `opNorm (H_cand ℱ vt) ≤ J₀`, and `0 ≤ F_cand ≤ (1 - p_del) e^{-β H_cand}`!
  have hBcand_disj : ∀ ℱ (u w : Vertex × Fin k), u ≠ w → Disjoint (B_cand ℱ u) (B_cand ℱ w) := by
    intro ℱ u w hne
    rw [Finset.disjoint_left]; intro Y hYu hYw
    obtain ⟨hYun, hndu⟩ := Finset.mem_filter.mp hYu
    obtain ⟨_, hndw⟩ := Finset.mem_filter.mp hYw
    have hhne : sys.h Y ≠ 0 := (Finset.mem_filter.mp hYun).2.1
    obtain ⟨a, haY, hab⟩ := Finset.not_disjoint_iff.mp hndu
    obtain ⟨b, hbY, hbb⟩ := Finset.not_disjoint_iff.mp hndw
    have h1 : linfDist (candSite L_box L_grid R u.1 u.2) a ≤ 6 * R := (Finset.mem_filter.mp hab).2
    have h2 : linfDist (candSite L_box L_grid R w.1 w.2) b ≤ 6 * R := (Finset.mem_filter.mp hbb).2
    have h3 : linfDist a b ≤ R := le_trans (linfDist_le_linfDiam haY hbY) (sys.h_diam Y hhne)
    have hsep := candSite_sep sys.hR hq3 hL_gt hne
    have ht1 := linfDist_triangle_b1 (candSite L_box L_grid R u.1 u.2) a b
    have ht2 := linfDist_triangle_b1 (candSite L_box L_grid R u.1 u.2) b (candSite L_box L_grid R w.1 w.2)
    rw [linfDist_symm_b1 b _] at ht2
    have hR := sys.hR
    omega
  have hHcand_norm : ∀ ℱ vt, opNorm (H_cand ℱ vt) ≤ J₀ := by
    intro ℱ vt
    have hsub : B_cand ℱ vt ⊆ (linfBall Λ (6 * R) (candSite L_box L_grid R vt.1 vt.2)).biUnion
        fun z => Λ.powerset.filter fun Y => z ∈ Y := by
      intro Y hY
      obtain ⟨hYu, hnd⟩ := Finset.mem_filter.mp hY
      obtain ⟨z, hzY, hzb⟩ := Finset.not_disjoint_iff.mp hnd
      exact Finset.mem_biUnion.mpr ⟨z, hzb, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hYu).1, hzY⟩⟩
    have h1 : opNorm (H_cand ℱ vt) ≤ ∑ Y ∈ B_cand ℱ vt, opNorm (sys.h Y) := norm_sum_le _ _
    have h2 : ∑ Y ∈ B_cand ℱ vt, opNorm (sys.h Y) ≤
        ∑ z ∈ linfBall Λ (6 * R) (candSite L_box L_grid R vt.1 vt.2),
          ∑ Y ∈ Λ.powerset.filter (fun Y => z ∈ Y), opNorm (sys.h Y) := by
      have hsum_biU : ∀ (A : Finset Site) (F : Site → Finset (Finset Site)),
          ∑ Y ∈ A.biUnion F, opNorm (sys.h Y) ≤ ∑ z ∈ A, ∑ Y ∈ F z, opNorm (sys.h Y) := by
        intro A F
        induction A using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hun : ∑ Y ∈ F a ∪ s.biUnion F, opNorm (sys.h Y) ≤
              (∑ Y ∈ F a, opNorm (sys.h Y)) + ∑ Y ∈ s.biUnion F, opNorm (sys.h Y) := by
            rw [← Finset.sum_union_inter]
            linarith [Finset.sum_nonneg fun Y (_ : Y ∈ F a ∩ s.biUnion F) => opNorm_nonneg (sys.h Y)]
          linarith
      calc _ ≤ ∑ Y ∈ (linfBall Λ (6 * R) (candSite L_box L_grid R vt.1 vt.2)).biUnion
              (fun z => Λ.powerset.filter fun Y => z ∈ Y), opNorm (sys.h Y) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => opNorm_nonneg _
        _ ≤ _ := hsum_biU _ _
    have hcard_le : ((linfBall Λ (6 * R) (candSite L_box L_grid R vt.1 vt.2)).card : ℝ) ≤
        ((13 * R : ℕ) : ℝ) ^ 2 := by
      have hb := card_linfBall_le Λ (6 * R) (candSite L_box L_grid R vt.1 vt.2)
      have h13 : (2 * (6 * R) + 1) ^ 2 ≤ (13 * R) ^ 2 := by
        apply Nat.pow_le_pow_left; have := sys.hR; omega
      exact_mod_cast le_trans hb h13
    calc opNorm (H_cand ℱ vt)
        ≤ ∑ z ∈ linfBall Λ (6 * R) (candSite L_box L_grid R vt.1 vt.2), J :=
          le_trans (le_trans h1 h2) (Finset.sum_le_sum fun z hz => sys.h_bound z (Finset.mem_filter.mp hz).1)
      _ = ((linfBall Λ (6 * R) (candSite L_box L_grid R vt.1 vt.2)).card : ℝ) * J := by simp
      _ ≤ ((13 * R : ℕ) : ℝ) ^ 2 * J := mul_le_mul_of_nonneg_right hcard_le sys.hJ
      _ = J₀ := by simp only [J₀]; ring
  have hHcand_herm : ∀ ℱ vt, (H_cand ℱ vt).IsHermitian := by
    intro ℱ vt; simp only [H_cand, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun Y _ => (sys.h_herm Y).eq
  have hFcand_bounds : ∀ ℱ vt,
      (F_cand ℱ vt).PosSemidef ∧
      loewnerLe (F_cand ℱ vt) (((1 - p_del : ℝ) : ℂ) • matExp ((-β : ℂ) • H_cand ℱ vt)) := by
    intro ℱ vt
    obtain ⟨hlo, hhi⟩ := matExp_loewner_bounds_b1 (hHcand_herm ℱ vt) hβ.le (hHcand_norm ℱ vt)
    refine ⟨hlo, ?_⟩
    -- `D_cand = p_del • (exp(β J₀) • 1) ≥ p_del • matExp(-β H_cand)`, so `F_cand ≤ (1 - p_del) • matExp(-β H_cand)`!
    have hD_ge : loewnerLe ((p_del : ℂ) • matExp ((-β : ℂ) • H_cand ℱ vt)) D_cand := by
      have h1 := loewnerLe_smul_real hp_pos.le hhi
      have hsc : (p_del : ℂ) • ((Real.exp (β * J₀) : ℂ) • (1 : SpinOp Λ d)) = D_cand := by
        simp only [p_del, D_cand, J₀]
        rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 3; ring
      rwa [hsc] at h1
    unfold loewnerLe at hD_ge ⊢
    have heq : ((1 - p_del : ℝ) : ℂ) • matExp ((-β : ℂ) • H_cand ℱ vt) - F_cand ℱ vt =
        D_cand - (p_del : ℂ) • matExp ((-β : ℂ) • H_cand ℱ vt) := by
      simp only [F_cand, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
    rwa [heq]
  -- Define `ω_del ℱ S` for `ℱ ∈ survFams` and `S ⊆ U_all ℱ`:
  let ω_del : Finset (Finset Site) → Finset (Vertex × Fin k) → SpinOp Λ d := fun ℱ S =>
    ((w_scalar ℱ * (Real.exp (-β * J₀)) ^ S.card : ℝ) : ℂ) •
      ((ℱ.toList.foldr (fun P acc => CP P * acc) 1) *
       ((U_all ℱ \ S).toList.foldr (fun vt acc => F_cand ℱ vt * acc) 1) *
       ((remUnassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1))
  let survS : Finset (Finset Site) → Finset (Finset (Vertex × Fin k)) := fun ℱ =>
    (U_all ℱ).powerset.filter fun S => ∀ v : Vertex, ∃ t : Fin k, (v, t) ∈ S
  let badS : Finset (Finset Site) → Finset (Finset (Vertex × Fin k)) := fun ℱ =>
    (U_all ℱ).powerset.filter fun S => ∃ v : Vertex, ∀ t : Fin k, (v, t) ∉ S
  -- Commutativity of `F_cand ℱ vt` with `CP P`, `F_cand ℱ vt'`, `matExp (-β h_Y)`!
  have hEcand_comm : ∀ ℱ u w,
      matExp ((-β : ℂ) • H_cand ℱ u) * matExp ((-β : ℂ) • H_cand ℱ w) =
      matExp ((-β : ℂ) • H_cand ℱ w) * matExp ((-β : ℂ) • H_cand ℱ u) := by
    intro ℱ u w
    apply matExp_comm_of_comm_b1
    have hH_comm : H_cand ℱ u * H_cand ℱ w = H_cand ℱ w * H_cand ℱ u := by
      simp only [H_cand, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun Y₁ _ => Finset.sum_congr rfl fun Y₂ _ => sys.h_comm Y₁ Y₂
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hH_comm]
  have hF_comm_F : ∀ ℱ u w, F_cand ℱ u * F_cand ℱ w = F_cand ℱ w * F_cand ℱ u := by
    intro ℱ u w
    have hE_comm := hEcand_comm ℱ u w
    simp only [F_cand, D_cand, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_sub, hE_comm]; abel
  have hEcand_comm_Y : ∀ ℱ vt Y,
      matExp ((-β : ℂ) • H_cand ℱ vt) * matExp ((-β : ℂ) • sys.h Y) =
      matExp ((-β : ℂ) • sys.h Y) * matExp ((-β : ℂ) • H_cand ℱ vt) := by
    intro ℱ vt Y
    apply matExp_comm_of_comm_b1
    have hH_comm : H_cand ℱ vt * sys.h Y = sys.h Y * H_cand ℱ vt := by
      simp only [H_cand, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun Y' _ => sys.h_comm Y' Y
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hH_comm]
  have hEcand_comm_CP : ∀ ℱ ∈ valid, ∀ P ∈ ℱ, ∀ vt,
      CP P * matExp ((-β : ℂ) • H_cand ℱ vt) = matExp ((-β : ℂ) • H_cand ℱ vt) * CP P := by
    intro ℱ hℱ P hP vt
    have hE_eq : matExp ((-β : ℂ) • H_cand ℱ vt) =
        (B_cand ℱ vt).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1 := by
      simp only [H_cand, Finset.smul_sum]
      exact matExp_sum_comm_b1 _ _ fun Y₁ _ Y₂ _ => by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, sys.h_comm Y₁ Y₂]
    rw [hE_eq]
    exact foldr_mul_comm_left_b1 (fun Y => matExp ((-β : ℂ) • sys.h Y)) (B_cand ℱ vt).toList (CP P) fun Y hY =>
      hCY_comm ℱ hℱ P hP Y (Finset.mem_filter.mp (Finset.mem_toList.mp hY)).1
  have hF_comm_Y : ∀ ℱ vt Y, F_cand ℱ vt * matExp ((-β : ℂ) • sys.h Y) =
      matExp ((-β : ℂ) • sys.h Y) * F_cand ℱ vt := by
    intro ℱ vt Y
    have hE_comm := hEcand_comm_Y ℱ vt Y
    simp only [F_cand, D_cand, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hE_comm]
  have hF_comm_CP : ∀ ℱ ∈ valid, ∀ P ∈ ℱ, ∀ vt, CP P * F_cand ℱ vt = F_cand ℱ vt * CP P := by
    intro ℱ hℱ P hP vt
    have hc := hEcand_comm_CP ℱ hℱ P hP vt
    simp only [F_cand, D_cand, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hc]
  -- Exact splitting identity `ω ℱ = ∑ S ∈ (U_all ℱ).powerset, ω_del ℱ S` and positivity of `ω_del ℱ S`!
  have hω_del_pos : ∀ ℱ ∈ valid, ∀ S : Finset (Vertex × Fin k), (ω_del ℱ S).PosSemidef := by
    intro ℱ hℱ S
    have hval := (Finset.mem_filter.mp hℱ).2
    have h1 : (ℱ.toList.foldr (fun P acc => CP P * acc) 1).PosSemidef :=
      posSemidef_foldr_mul_b1 CP _ (fun P hP => (hCP_spec P (hval.1 P (Finset.mem_toList.mp hP)).2).1)
        (fun P hP Q hQ => by
          by_cases h : P = Q
          · subst h; rfl
          · exact hCP_comm P Q (hval.2 P (Finset.mem_toList.mp hP) Q (Finset.mem_toList.mp hQ) h))
    have h2 : ((U_all ℱ \ S).toList.foldr (fun vt acc => F_cand ℱ vt * acc) 1).PosSemidef :=
      posSemidef_foldr_mul_b1 (F_cand ℱ) _ (fun vt _ => (hFcand_bounds ℱ vt).1) (fun u _ w _ => hF_comm_F ℱ u w)
    have h3 : ((remUnassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1).PosSemidef :=
      posSemidef_foldr_mul_b1 (fun Y => matExp ((-β : ℂ) • sys.h Y)) _
        (fun Y _ => hExp_pos (sys.h_herm Y)) (fun Y₁ _ Y₂ _ => hh_comm Y₁ Y₂)
    have hc12 : (ℱ.toList.foldr (fun P acc => CP P * acc) 1) *
        ((U_all ℱ \ S).toList.foldr (fun vt acc => F_cand ℱ vt * acc) 1) =
        ((U_all ℱ \ S).toList.foldr (fun vt acc => F_cand ℱ vt * acc) 1) *
        (ℱ.toList.foldr (fun P acc => CP P * acc) 1) :=
      foldr_mul_comm_left_b1 (F_cand ℱ) (U_all ℱ \ S).toList
        (ℱ.toList.foldr (fun P acc => CP P * acc) 1) fun vt _ =>
        (foldr_mul_comm_left_b1 CP ℱ.toList (F_cand ℱ vt) fun P hP =>
          (hF_comm_CP ℱ hℱ P (Finset.mem_toList.mp hP) vt).symm).symm
    have hc123 : ((ℱ.toList.foldr (fun P acc => CP P * acc) 1) *
        ((U_all ℱ \ S).toList.foldr (fun vt acc => F_cand ℱ vt * acc) 1)) *
        ((remUnassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1) =
        ((remUnassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1) *
        ((ℱ.toList.foldr (fun P acc => CP P * acc) 1) *
        ((U_all ℱ \ S).toList.foldr (fun vt acc => F_cand ℱ vt * acc) 1)) :=
      foldr_mul_comm_left_b1 (fun Y => matExp ((-β : ℂ) • sys.h Y)) (remUnassigned ℱ).toList
        ((ℱ.toList.foldr (fun P acc => CP P * acc) 1) *
         ((U_all ℱ \ S).toList.foldr (fun vt acc => F_cand ℱ vt * acc) 1))
        fun Y hY => by
          have hYu : Y ∈ unassigned ℱ := (Finset.mem_filter.mp (Finset.mem_toList.mp hY)).1
          have hP_Y : (ℱ.toList.foldr (fun P acc => CP P * acc) 1) * matExp ((-β : ℂ) • sys.h Y) =
              matExp ((-β : ℂ) • sys.h Y) * (ℱ.toList.foldr (fun P acc => CP P * acc) 1) :=
            (foldr_mul_comm_left_b1 CP ℱ.toList (matExp ((-β : ℂ) • sys.h Y))
              fun P hP => (hCY_comm ℱ hℱ P (Finset.mem_toList.mp hP) Y hYu).symm).symm
          have hF_Y : ((U_all ℱ \ S).toList.foldr (fun vt acc => F_cand ℱ vt * acc) 1) * matExp ((-β : ℂ) • sys.h Y) =
              matExp ((-β : ℂ) • sys.h Y) * ((U_all ℱ \ S).toList.foldr (fun vt acc => F_cand ℱ vt * acc) 1) :=
            (foldr_mul_comm_left_b1 (F_cand ℱ) (U_all ℱ \ S).toList (matExp ((-β : ℂ) • sys.h Y))
              fun vt _ => (hF_comm_Y ℱ vt Y).symm).symm
          rw [Matrix.mul_assoc, hF_Y, ← Matrix.mul_assoc, hP_Y, Matrix.mul_assoc]
    have hsc_nn : 0 ≤ w_scalar ℱ * (Real.exp (-β * J₀)) ^ S.card :=
      mul_nonneg (hw_pos ℱ hℱ).le (pow_nonneg (Real.exp_pos _).le _)
    exact (posSemidef_mul_comm_b1 (posSemidef_mul_comm_b1 h1 h2 hc12) h3 hc123).smul
      (complex_ofReal_nonneg_b1 hsc_nn)
  -- Exact factorization `ω ℱ = w_scalar ℱ • (∏_ℱ CP) * (∏_{U_all ℱ} e^{-β H_cand}) * (∏_{rem} e^{-β h_Y})`:
  have hω_Y_fac : ∀ ℱ ∈ valid,
      ω ℱ = (w_scalar ℱ : ℂ) •
        ((ℱ.toList.foldr (fun P acc => CP P * acc) 1) *
         ((U_all ℱ).toList.foldr (fun vt acc => matExp ((-β : ℂ) • H_cand ℱ vt) * acc) 1) *
         ((remUnassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1)) := by
    intro ℱ hℱ
    rw [hω_eq ℱ hℱ]
    refine congrArg ((w_scalar ℱ : ℂ) • ·) ?_
    have hpart : unassigned ℱ = ((U_all ℱ).biUnion (B_cand ℱ)) ∪ remUnassigned ℱ := by
      ext Y; simp only [Finset.mem_union, Finset.mem_biUnion, B_cand, remUnassigned, Finset.mem_filter]
      constructor
      · intro hY
        by_cases h : ∃ vt ∈ U_all ℱ, ¬ Disjoint Y (linfBall Λ (6 * R) (candSite L_box L_grid R vt.1 vt.2))
        · obtain ⟨vt, hvt, hnd⟩ := h; exact Or.inl ⟨vt, hvt, hY, hnd⟩
        · push Not at h; exact Or.inr ⟨hY, h⟩
      · rintro (⟨_, _, hY, _⟩ | ⟨hY, _⟩) <;> exact hY
    have hdisj : Disjoint ((U_all ℱ).biUnion (B_cand ℱ)) (remUnassigned ℱ) := by
      rw [Finset.disjoint_left]; intro Y h1 h2
      obtain ⟨vt, hvt, hYb⟩ := Finset.mem_biUnion.mp h1
      exact (Finset.mem_filter.mp hYb).2 ((Finset.mem_filter.mp h2).2 vt hvt)
    have hY_fac : (unassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1 =
        ((U_all ℱ).toList.foldr (fun vt acc => matExp ((-β : ℂ) • H_cand ℱ vt) * acc) 1) *
        ((remUnassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1) := by
      conv_lhs => rw [hpart]
      rw [finset_foldr_union_b1 (fun Y => matExp ((-β : ℂ) • sys.h Y)) hdisj fun Y₁ _ Y₂ _ => hh_comm Y₁ Y₂]
      refine congrArg (· * _) ?_
      rw [finset_foldr_biUnion_b1 (fun Y => matExp ((-β : ℂ) • sys.h Y)) (U_all ℱ) (B_cand ℱ)
        (fun u _ w _ hne => hBcand_disj ℱ u w hne) (fun Y₁ _ Y₂ _ => hh_comm Y₁ Y₂)]
      apply foldr_mul_congr_b1; intro vt _
      simp only [H_cand, Finset.smul_sum]
      exact (matExp_sum_comm_b1 _ _ fun Y₁ _ Y₂ _ => by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, sys.h_comm Y₁ Y₂]).symm
    rw [hY_fac, Matrix.mul_assoc]
  have hω_del_sum : ∀ ℱ ∈ valid, ω ℱ = ∑ S ∈ (U_all ℱ).powerset, ω_del ℱ S := fun ℱ hℱ => by
    rw [hω_Y_fac ℱ hℱ]
    exact b1_deletion_expand
      (ℱ.toList.foldr (fun P acc => CP P * acc) 1)
      ((remUnassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1)
      (fun vt => matExp ((-β : ℂ) • H_cand ℱ vt)) (F_cand ℱ) (U_all ℱ)
      (w_scalar ℱ) (Real.exp (-β * J₀))
      (fun vt _ => by simp only [F_cand, D_cand, add_sub_cancel]) (fun u _ w _ => hF_comm_F ℱ u w)
  -- Bound `∑ S ∈ badS ℱ, ω_del ℱ S ≤ₗ (ε / 8) • ω ℱ` for every `ℱ ∈ survFams`!
  have hbadS_le : ∀ ℱ ∈ survFams, loewnerLe (∑ S ∈ badS ℱ, ω_del ℱ S) (((ε / 8 : ℝ) : ℂ) • ω ℱ) := by
    intro ℱ hℱs
    have hℱv : ℱ ∈ valid := (Finset.mem_filter.mp hℱs).1
    have hval := (Finset.mem_filter.mp hℱv).2
    have hnotSp : ℱ ∉ badSpoiled := (Finset.mem_filter.mp hℱs).2.1
    have hunsp_ge : ∀ v : Vertex, k ≤ 2 * (unspoiledCands ℱ v).card := by
      intro v
      have hle : 2 * (spoiledCands ℱ v).card ≤ k := by
        by_contra hgt; push Not at hgt
        exact hnotSp (Finset.mem_filter.mpr ⟨hℱv, v, hgt⟩)
      have hsum_k : (spoiledCands ℱ v).card + (unspoiledCands ℱ v).card = k := by
        have hdisj : Disjoint (spoiledCands ℱ v) (unspoiledCands ℱ v) := by
          rw [Finset.disjoint_left]; intro t h1 h2
          obtain ⟨_, P, hP, hPt⟩ := Finset.mem_filter.mp h1
          exact (Finset.mem_filter.mp h2).2 P hP hPt
        have hunion : spoiledCands ℱ v ∪ unspoiledCands ℱ v = Finset.univ := by
          ext t; simp only [Finset.mem_union, spoiledCands, unspoiledCands, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]
          by_cases h : ∃ P ∈ ℱ, spoilsCand P v t
          · exact Or.inl h
          · push Not at h; exact Or.inr h
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      omega
    -- Precompute positivity and commutativity of `A_ℱ`, `C_ℱ` ONCE for all `v : Vertex`!
    have hA_pos : (ℱ.toList.foldr (fun P acc => CP P * acc) 1).PosSemidef :=
      posSemidef_foldr_mul_b1 CP ℱ.toList (fun P hP => (hCP_spec P (hval.1 P (Finset.mem_toList.mp hP)).2).1)
        (fun P hP Q hQ => by
          by_cases h : P = Q
          · subst h; rfl
          · exact hCP_comm P Q (hval.2 P (Finset.mem_toList.mp hP) Q (Finset.mem_toList.mp hQ) h))
    have hC_pos : ((remUnassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1).PosSemidef :=
      posSemidef_foldr_mul_b1 (fun Y => matExp ((-β : ℂ) • sys.h Y)) (remUnassigned ℱ).toList
        (fun Y _ => hExp_pos (sys.h_herm Y)) (fun Y₁ _ Y₂ _ => hh_comm Y₁ Y₂)
    have hAC : (ℱ.toList.foldr (fun P acc => CP P * acc) 1) *
        ((remUnassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1) =
        ((remUnassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1) *
        (ℱ.toList.foldr (fun P acc => CP P * acc) 1) :=
      foldr_mul_comm_left_b1 (fun Y => matExp ((-β : ℂ) • sys.h Y)) (remUnassigned ℱ).toList
        (ℱ.toList.foldr (fun P acc => CP P * acc) 1) fun Y hY =>
        (foldr_mul_comm_left_b1 CP ℱ.toList (matExp ((-β : ℂ) • sys.h Y)) fun P hP =>
          (hCY_comm ℱ hℱv P (Finset.mem_toList.mp hP) Y
            (Finset.mem_filter.mp (Finset.mem_toList.mp hY)).1).symm).symm
    -- For each fixed vertex `v`, sum over `S ⊆ U_all ℱ` disjoint from `{v} × unspoiledCands ℱ v`:
    have hv_le : ∀ v : Vertex,
        loewnerLe (∑ S ∈ (U_all ℱ).powerset.filter (fun S => ∀ t : Fin k, (v, t) ∉ S), ω_del ℱ S)
          (((Real.exp (-y) : ℝ) : ℂ) • ω ℱ) := by
      intro v
      let Uv : Finset (Vertex × Fin k) := (U_all ℱ).filter fun vt => vt.1 = v
      have hUv_sub : Uv ⊆ U_all ℱ := Finset.filter_subset _ _
      have hUv_card : Uv.card = (unspoiledCands ℱ v).card := by
        have himg : Uv = (unspoiledCands ℱ v).image fun t => (v, t) := by
          ext ⟨u, t⟩
          simp only [Uv, U_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨ht, rfl⟩; exact ⟨t, ht, rfl⟩
          · rintro ⟨t', ht', heq⟩; cases heq; exact ⟨ht', rfl⟩
        rw [himg, Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).2]
      have hfilt_eq : (U_all ℱ).powerset.filter (fun S => ∀ t : Fin k, (v, t) ∉ S) = (U_all ℱ \ Uv).powerset := by
        ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff,
          Finset.disjoint_left, Uv, U_all, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hSU, hno⟩; refine ⟨hSU, fun ⟨u, t⟩ hS ⟨_, hu⟩ => ?_⟩; subst hu; exact hno t hS
        · rintro ⟨hSU, hdisj⟩; refine ⟨hSU, fun t hS => hdisj hS ⟨(Finset.mem_filter.mp (hSU hS)).2, rfl⟩⟩
      rw [hfilt_eq]
      have hmul := b1_deletion_subset_bound
        (ℱ.toList.foldr (fun P acc => CP P * acc) 1)
        ((remUnassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1)
        (fun vt => matExp ((-β : ℂ) • H_cand ℱ vt)) (F_cand ℱ) (U_all ℱ) Uv
        (w_scalar ℱ) (Real.exp (-β * J₀)) p_del hUv_sub (hw_pos ℱ hℱv).le hp_le1
        hA_pos hC_pos (fun vt _ => hExp_pos (hHcand_herm ℱ vt)) (fun vt _ => (hFcand_bounds ℱ vt).1)
        (fun vt _ => by simp only [F_cand, D_cand, add_sub_cancel]) (fun vt _ => (hFcand_bounds ℱ vt).2)
        hAC (fun u _ w _ => hEcand_comm ℱ u w) (fun u _ w _ => hF_comm_F ℱ u w)
        (fun u _ w _ => by
          have hEc := hEcand_comm ℱ u w
          simp only [F_cand, D_cand, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, hEc])
        (fun vt _ => (foldr_mul_comm_left_b1 CP ℱ.toList (matExp ((-β : ℂ) • H_cand ℱ vt))
          fun P hP => (hEcand_comm_CP ℱ hℱv P (Finset.mem_toList.mp hP) vt).symm).symm)
        (fun vt _ => (foldr_mul_comm_left_b1 CP ℱ.toList (F_cand ℱ vt)
          fun P hP => (hF_comm_CP ℱ hℱv P (Finset.mem_toList.mp hP) vt).symm).symm)
        (fun vt _ => (foldr_mul_comm_left_b1 (fun Y => matExp ((-β : ℂ) • sys.h Y)) (remUnassigned ℱ).toList
          (matExp ((-β : ℂ) • H_cand ℱ vt)) fun Y _ => hEcand_comm_Y ℱ vt Y).symm)
        (fun vt _ => (foldr_mul_comm_left_b1 (fun Y => matExp ((-β : ℂ) • sys.h Y)) (remUnassigned ℱ).toList
          (F_cand ℱ vt) fun Y _ => hF_comm_Y ℱ vt Y).symm)
      rw [← hω_Y_fac ℱ hℱv] at hmul
      -- Bound `(1 - p_del) ^ Uv.card ≤ exp (-p_del * Uv.card) ≤ exp (-y)`!
      have hsc : (1 - p_del) ^ Uv.card ≤ Real.exp (-y) := by
        have h1 : 1 - p_del ≤ Real.exp (-p_del) := by linarith [Real.add_one_le_exp (-p_del)]
        have h2 : (1 - p_del) ^ Uv.card ≤ (Real.exp (-p_del)) ^ Uv.card :=
          pow_le_pow_left₀ (by linarith) h1 Uv.card
        rw [← Real.exp_natCast_mul] at h2
        have hUv_ge : (k : ℝ) / 2 ≤ (Uv.card : ℝ) := by
          have hnat : k ≤ 2 * Uv.card := hUv_card ▸ hunsp_ge v
          have hcast : (k : ℝ) ≤ 2 * (Uv.card : ℝ) := by exact_mod_cast hnat
          linarith
        have hexp_le : Real.exp ((Uv.card : ℝ) * -p_del) ≤ Real.exp (-y) :=
          Real.exp_le_exp.mpr (by nlinarith)
        exact le_trans h2 hexp_le
      exact loewnerLe_trans hmul (loewnerLe_smul_mono (hω_pos ℱ hℱv) hsc)
    -- Union bound over `v : Vertex`!
    have hunion : loewnerLe (∑ S ∈ badS ℱ, ω_del ℱ S)
        (∑ v : Vertex, ∑ S ∈ (U_all ℱ).powerset.filter (fun S => ∀ t : Fin k, (v, t) ∉ S), ω_del ℱ S) := by
      have hswap : ∑ v : Vertex, ∑ S ∈ (U_all ℱ).powerset.filter (fun S => ∀ t : Fin k, (v, t) ∉ S), ω_del ℱ S =
          ∑ S ∈ (U_all ℱ).powerset, ∑ v : Vertex, if ∀ t : Fin k, (v, t) ∉ S then ω_del ℱ S else 0 := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      rw [hswap]
      refine loewnerLe_trans ?_ (loewnerLe_sub_sum_subset (Finset.filter_subset (fun S => ∃ v : Vertex, ∀ t : Fin k, (v, t) ∉ S) (U_all ℱ).powerset) _
        (fun S _ => posSemidef_sum_b1 _ _ fun v _ => by
          split_ifs
          · exact hω_del_pos ℱ hℱv S
          · exact Matrix.PosSemidef.zero))
      apply loewnerLe_sum; intro S hS
      obtain ⟨_, v, hv⟩ := Finset.mem_filter.mp hS
      have hsing : ω_del ℱ S = ∑ u ∈ ({v} : Finset Vertex), if ∀ t : Fin k, (u, t) ∉ S then ω_del ℱ S else 0 := by
        rw [Finset.sum_singleton, if_pos hv]
      conv_lhs => rw [hsing]
      exact loewnerLe_sub_sum_subset (Finset.singleton_subset_iff.mpr (Finset.mem_univ v)) _ fun u _ => by
        split_ifs
        · exact hω_del_pos ℱ hℱv S
        · exact Matrix.PosSemidef.zero
    have hsum_v : loewnerLe
        (∑ v : Vertex, ∑ S ∈ (U_all ℱ).powerset.filter (fun S => ∀ t : Fin k, (v, t) ∉ S), ω_del ℱ S)
        (((((Fintype.card Vertex : ℝ) * Real.exp (-y)) : ℝ) : ℂ) • ω ℱ) := by
      have h := loewnerLe_sum (Finset.univ : Finset Vertex) _ _ (fun v _ => hv_le v)
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        ← Complex.ofReal_natCast, ← Complex.ofReal_mul] at h
      exact h
    have hsc : (Fintype.card Vertex : ℝ) * Real.exp (-y) ≤ ε / 8 := by
      calc (Fintype.card Vertex : ℝ) * Real.exp (-y)
          ≤ (n : ℝ) * Real.exp (-y) := mul_le_mul_of_nonneg_right hVert_card (Real.exp_pos _).le
        _ = ε / 8 := hexp_ny
    exact loewnerLe_trans (loewnerLe_trans hunion hsum_v) (loewnerLe_smul_mono (hω_pos ℱ hℱv) hsc)
  -- Step 5: Assemble `W = W_good + W_bad` with `W_bad ≤ₗ (3 * ε / 8) • W`, giving trace-norm error `≤ 3 * ε / 4 < ε`!
  let W_good : SpinOp Λ d := ∑ ℱ ∈ survFams, ∑ S ∈ survS ℱ, ω_del ℱ S
  let W_bad : SpinOp Λ d := W - W_good
  have hW_good_pos : W_good.PosSemidef :=
    posSemidef_sum_b1 _ _ fun ℱ hℱ => posSemidef_sum_b1 _ _ fun S _ =>
      hω_del_pos ℱ (Finset.mem_filter.mp hℱ).1 S
  have hW_bad_eq : W_bad =
      (∑ ℱ ∈ valid \ survFams, ω ℱ) + (∑ ℱ ∈ survFams, ∑ S ∈ badS ℱ, ω_del ℱ S) := by
    have hW_split : W = (∑ ℱ ∈ survFams, ω ℱ) + ∑ ℱ ∈ valid \ survFams, ω ℱ := by
      rw [show W = ∑ ℱ ∈ valid, ω ℱ from hgibbs, ← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hsurv_split : ∑ ℱ ∈ survFams, ω ℱ =
        W_good + ∑ ℱ ∈ survFams, ∑ S ∈ badS ℱ, ω_del ℱ S := by
      simp only [W_good, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ℱ hℱ
      rw [hω_del_sum ℱ (Finset.mem_filter.mp hℱ).1]
      have hpart : (U_all ℱ).powerset = survS ℱ ∪ badS ℱ := by
        ext S; simp only [Finset.mem_union, survS, badS, Finset.mem_filter]
        constructor
        · intro hS
          by_cases h : ∀ v : Vertex, ∃ t : Fin k, (v, t) ∈ S
          · exact Or.inl ⟨hS, h⟩
          · push Not at h; exact Or.inr ⟨hS, h⟩
        · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
      have hdisj : Disjoint (survS ℱ) (badS ℱ) := by
        rw [Finset.disjoint_left]; intro S h1 h2
        obtain ⟨_, v, hv⟩ := Finset.mem_filter.mp h2
        obtain ⟨t, ht⟩ := (Finset.mem_filter.mp h1).2 v
        exact hv t ht
      rw [hpart, Finset.sum_union hdisj]
    simp only [W_bad]
    rw [hW_split, hsurv_split]; abel
  have hW_bad_pos : W_bad.PosSemidef := by
    rw [hW_bad_eq]
    exact (posSemidef_sum_b1 _ _ fun ℱ hℱ => hω_pos ℱ (Finset.mem_sdiff.mp hℱ).1).add
      (posSemidef_sum_b1 _ _ fun ℱ hℱ => posSemidef_sum_b1 _ _ fun S _ =>
        hω_del_pos ℱ (Finset.mem_filter.mp hℱ).1 S)
  have hW_bad_le : loewnerLe W_bad (((3 * ε / 8 : ℝ) : ℂ) • W) := by
    rw [hW_bad_eq]
    have h1 : loewnerLe (∑ ℱ ∈ valid \ survFams, ω ℱ) ((∑ ℱ ∈ badSpoiled, ω ℱ) + (∑ ℱ ∈ badLarge, ω ℱ)) := by
      have hsub : valid \ survFams ⊆ badSpoiled ∪ badLarge := by
        intro ℱ hℱ
        obtain ⟨hℱv, hns⟩ := Finset.mem_sdiff.mp hℱ
        simp only [survFams, Finset.mem_filter, not_and, not_not] at hns
        by_cases h1 : ℱ ∈ badSpoiled
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (hns hℱv h1)
      have hle1 : loewnerLe (∑ ℱ ∈ valid \ survFams, ω ℱ) (∑ ℱ ∈ badSpoiled ∪ badLarge, ω ℱ) :=
        loewnerLe_sub_sum_subset hsub ω fun ℱ hℱ => by
          rcases Finset.mem_union.mp hℱ with h | h
          · exact hω_pos ℱ (Finset.mem_filter.mp h).1
          · exact hω_pos ℱ (Finset.mem_filter.mp h).1
      have hle2 : loewnerLe (∑ ℱ ∈ badSpoiled ∪ badLarge, ω ℱ) ((∑ ℱ ∈ badSpoiled, ω ℱ) + ∑ ℱ ∈ badLarge, ω ℱ) := by
        rw [← Finset.sum_union_inter]
        unfold loewnerLe
        have heq : (∑ ℱ ∈ badSpoiled ∪ badLarge, ω ℱ) + (∑ ℱ ∈ badSpoiled ∩ badLarge, ω ℱ) -
            (∑ ℱ ∈ badSpoiled ∪ badLarge, ω ℱ) = ∑ ℱ ∈ badSpoiled ∩ badLarge, ω ℱ := by abel
        rw [heq]
        exact posSemidef_sum_b1 _ _ fun ℱ hℱ => hω_pos ℱ (Finset.mem_filter.mp (Finset.mem_inter.mp hℱ).1).1
      exact loewnerLe_trans hle1 hle2
    have h2 : loewnerLe (∑ ℱ ∈ survFams, ∑ S ∈ badS ℱ, ω_del ℱ S) (((ε / 8 : ℝ) : ℂ) • W) := by
      have ha := loewnerLe_sum survFams _ _ hbadS_le
      rw [← Finset.smul_sum] at ha
      have hb := loewnerLe_smul_real (show 0 ≤ ε / 8 by positivity)
        (loewnerLe_sub_sum_subset (Finset.filter_subset (fun ℱ => ℱ ∉ badSpoiled ∧ ℱ ∉ badLarge) valid) ω hω_pos)
      rw [← hgibbs] at hb
      exact loewnerLe_trans ha hb
    have htot := loewnerLe_add (loewnerLe_trans h1 (loewnerLe_add hbadSpoiled_le hbadLarge_le)) h2
    have hsc : (((ε / 8 : ℝ) : ℂ) • W + ((ε / 8 : ℝ) : ℂ) • W) + ((ε / 8 : ℝ) : ℂ) • W =
        (((3 * ε / 8 : ℝ) : ℂ) • W) := by
      rw [← add_smul, ← add_smul]; refine congrArg (· • W) ?_; push_cast; ring
    rwa [hsc] at htot
  have htr_bad_le : W_bad.trace.re ≤ (3 * ε / 8) * W.trace.re := by
    have h := loewnerLe_trace_re hW_bad_le
    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at h
    exact h
  have happrox : traceNorm (gibbsState β sys.H - (W_good.trace)⁻¹ • W_good) ≤ ε := by
    have htn := traceNorm_gibbs_renorm_le hW_posDef hW_good_pos hW_bad_pos
      (by simp [W_bad] : W = W_good + W_bad) (by positivity) (by linarith) htr_bad_le
    exact le_trans htn (by linarith)
  have hW_good_tr_pos : 0 < W_good.trace.re := by
    have hsum : W.trace.re = W_good.trace.re + W_bad.trace.re := by
      have : W = W_good + W_bad := by simp [W_bad]
      rw [this, Matrix.trace_add, Complex.add_re]
    nlinarith
  -- Step 6: Show `(W_good.trace)⁻¹ • W_good` is `(100 * L_grid, 0)`-trivial by convex mixture over surviving `(ℱ, S)`!
  apply b1_triviality_of_approx _ happrox
  let SurvPair := Σ ℱ : {ℱ // ℱ ∈ survFams}, {S // S ∈ survS ℱ.1}
  let q_pair : SurvPair → ℝ := fun p => (ω_del p.1.1 p.2.1).trace.re / W_good.trace.re
  let ρ_pair : SurvPair → SpinOp Λ d := fun p => ((ω_del p.1.1 p.2.1).trace)⁻¹ • ω_del p.1.1 p.2.1
  have hqp_nn : ∀ p : SurvPair, 0 ≤ q_pair p := fun p =>
    div_nonneg (posSemidef_trace_re_nonneg (hω_del_pos p.1.1 (Finset.mem_filter.mp p.1.2).1 p.2.1))
      hW_good_tr_pos.le
  have hqp_sum : ∑ p : SurvPair, q_pair p = 1 := by
    simp only [q_pair, ← Finset.sum_div]
    have htr_sum : ∑ p : SurvPair, (ω_del p.1.1 p.2.1).trace.re = W_good.trace.re := by
      simp only [W_good, Matrix.trace_sum, Complex.re_sum]
      rw [Fintype.sum_sigma, ← Finset.sum_coe_sort survFams]
      apply Finset.sum_congr rfl; intro ℱ _
      rw [← Finset.sum_coe_sort (survS ℱ.1)]
    rw [htr_sum, div_self hW_good_tr_pos.ne']
  have hW_good_mix : (W_good.trace)⁻¹ • W_good = ∑ p : SurvPair, (q_pair p : ℂ) • ρ_pair p := by
    have hWg_tr : W_good.trace = (W_good.trace.re : ℂ) := posSemidef_trace_eq_ofReal hW_good_pos
    have hsum_pair : W_good = ∑ p : SurvPair, ω_del p.1.1 p.2.1 := by
      simp only [W_good]; rw [Fintype.sum_sigma, ← Finset.sum_coe_sort survFams]
      apply Finset.sum_congr rfl; intro ℱ _
      rw [← Finset.sum_coe_sort (survS ℱ.1)]
    rw [hWg_tr]
    conv_lhs => arg 2; rw [hsum_pair]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro p _
    have hpos := hω_del_pos p.1.1 (Finset.mem_filter.mp p.1.2).1 p.2.1
    by_cases h0 : (ω_del p.1.1 p.2.1).trace.re = 0
    · have hω0 := posSemidef_eq_zero_of_trace_re_eq_zero hpos h0
      simp [q_pair, ρ_pair, hω0]
    · have htr_p : (ω_del p.1.1 p.2.1).trace = ((ω_del p.1.1 p.2.1).trace.re : ℂ) :=
        posSemidef_trace_eq_ofReal hpos
      simp only [q_pair, ρ_pair, smul_smul]
      rw [htr_p, Complex.ofReal_re]
      refine congrArg (· • ω_del p.1.1 p.2.1) ?_
      have hne1 : (W_good.trace.re : ℂ) ≠ 0 := by exact_mod_cast hW_good_tr_pos.ne'
      have hne2 : ((ω_del p.1.1 p.2.1).trace.re : ℂ) ≠ 0 := by exact_mod_cast h0
      push_cast; field_simp [hne1, hne2]
  rw [hW_good_mix]
  apply b1_triviality_convex_mix q_pair ρ_pair hqp_nn hqp_sum
  -- Step 7: On EACH surviving pair `⟨⟨ℱ, hℱs⟩, ⟨S, hSs⟩⟩` with `0 < (ω_del ℱ S).trace.re`,
  -- deform the Hastings grid to the chosen deleted candidates and apply `b1_partA_bv05_word_triviality`!
  rintro ⟨⟨ℱ, hℱs⟩, ⟨S, hSs⟩⟩ hqp_pos
  have htr_del_pos : 0 < (ω_del ℱ S).trace.re :=
    (div_pos_iff_of_pos_right hW_good_tr_pos).mp hqp_pos
  have hℱv : ℱ ∈ valid := (Finset.mem_filter.mp hℱs).1
  have hval := (Finset.mem_filter.mp hℱv).2
  have hnotLarge : ℱ ∉ badLarge := (Finset.mem_filter.mp hℱs).2.2
  have hSsub : S ⊆ U_all ℱ := Finset.mem_powerset.mp (Finset.mem_filter.mp hSs).1
  have hSall : ∀ v : Vertex, ∃ t : Fin k, (v, t) ∈ S := (Finset.mem_filter.mp hSs).2
  -- Choose one deleted candidate `chosen v` per interior vertex `v`:
  let chosenIdx : Vertex → Fin k := fun v => Classical.choose (hSall v)
  have hchosen_memS : ∀ v : Vertex, (v, chosenIdx v) ∈ S := fun v => Classical.choose_spec (hSall v)
  have hchosen_unsp : ∀ v : Vertex, chosenIdx v ∈ unspoiledCands ℱ v := fun v =>
    (Finset.mem_filter.mp (hSsub (hchosen_memS v))).2
  let chosen : Vertex → Site := fun v => candSite L_box L_grid R v (chosenIdx v)
  obtain ⟨Ψ, cell, _, _, _, _, _, hCellSub, hCellNe, hCellDisj, hCellCover, hCellDiam, hAdjDist, hSmall⟩ :=
    b1_deformed_grid_properties hq3 hL1000 chosen
      (fun v => (candSite_dist_vertex sys.hR v (chosenIdx v)).1)
      (fun v => (candSite_dist_vertex sys.hR v (chosenIdx v)).2)
  have hAdjDist' : ∀ c₁ c₂, ((c₁.1.1 : ℤ) - c₂.1.1).natAbs ≤ 1 →
      ((c₁.2.1 : ℤ) - c₂.2.1).natAbs ≤ 1 →
      ∀ x ∈ cell c₁, ∀ y ∈ cell c₂, linfDist x y ≤ 5 * L_grid := fun c₁ c₂ h1 h2 =>
    hAdjDist c₁ c₂ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  -- Collect ALL remaining commuting factors of `ω_del ℱ S` as a single finite list/type `Factor`!
  -- Factor type: `ℱ ⊕ (U_all ℱ \ S) ⊕ remUnassigned ℱ`!
  let FacIdx := {P // P ∈ ℱ} ⊕ {vt // vt ∈ U_all ℱ \ S} ⊕ {Y // Y ∈ remUnassigned ℱ}
  let facSupp : FacIdx → Finset Site := fun f =>
    match f with
    | Sum.inl P => L3 P.1
    | Sum.inr (Sum.inl vt) => linfBall Λ (7 * R) (candSite L_box L_grid R vt.1.1 vt.1.2)
    | Sum.inr (Sum.inr Y) => Y.1
  let facOp : FacIdx → SpinOp Λ d := fun f =>
    match f with
    | Sum.inl P => CP P.1
    | Sum.inr (Sum.inl vt) => F_cand ℱ vt.1
    | Sum.inr (Sum.inr Y) => matExp ((-β : ℂ) • sys.h Y.1)
  -- Check support, positivity, commutativity, AND the ≤2-cell property for EVERY `f : FacIdx`!
  have hfac_sub : ∀ f : FacIdx, facSupp f ⊆ Λ := by
    rintro (⟨P, _⟩ | ⟨vt, _⟩ | ⟨Y, hY⟩)
    · intro x hx; obtain ⟨_, _, hb⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_filter.mp hb).1
    · exact Finset.filter_subset _ _
    · exact Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hY).1).1
  have hfac_supp : ∀ f : FacIdx, SpinSupportedOn (facSupp f) (facOp f) := by
    rintro (⟨P, hP⟩ | ⟨vt, _⟩ | ⟨Y, _⟩)
    · exact (hCP_spec P (hval.1 P hP).2).2
    · -- `F_cand ℱ vt = matExp(-β H_cand) - D_cand` supported on `linfBall Λ (7 * R) (candSite ...)`:
      apply spinSupportedOn_sub_b1 _ (spinSupportedOn_smul_b1 _ spinSupportedOn_one_b1)
      apply spinSupportedOn_matExp_b1; apply spinSupportedOn_smul_b1; apply spinSupportedOn_sum_b1
      intro Y hY
      obtain ⟨hYu, hnd⟩ := Finset.mem_filter.mp hY
      have hYΛ : Y ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp hYu).1
      have hhne : sys.h Y ≠ 0 := (Finset.mem_filter.mp hYu).2.1
      apply spinSupportedOn_mono' _ (sys.h_supp Y)
      intro z hzY
      obtain ⟨a, haY, hab⟩ := Finset.not_disjoint_iff.mp hnd
      have h1 : linfDist (candSite L_box L_grid R vt.1 vt.2) a ≤ 6 * R := (Finset.mem_filter.mp hab).2
      have h2 : linfDist a z ≤ R := le_trans (linfDist_le_linfDiam haY hzY) (sys.h_diam Y hhne)
      have htri := linfDist_triangle_b1 (candSite L_box L_grid R vt.1 vt.2) a z
      exact Finset.mem_filter.mpr ⟨hYΛ hzY, show linfDist (candSite L_box L_grid R vt.1 vt.2) z ≤ 7 * R by omega⟩
    · exact spinSupportedOn_matExp_b1 (spinSupportedOn_smul_b1 _ (sys.h_supp Y))
  have hfac_pos : ∀ f : FacIdx, (facOp f).PosSemidef := by
    rintro (⟨P, hP⟩ | ⟨vt, _⟩ | ⟨Y, _⟩)
    · exact (hCP_spec P (hval.1 P hP).2).1
    · exact (hFcand_bounds ℱ vt).1
    · exact hExp_pos (sys.h_herm Y)
  have hfac_comm : ∀ f₁ f₂ : FacIdx, facOp f₁ * facOp f₂ = facOp f₂ * facOp f₁ := by
    rintro (⟨P₁, hP₁⟩ | ⟨u₁, _⟩ | ⟨Y₁, hY₁⟩) (⟨P₂, hP₂⟩ | ⟨u₂, _⟩ | ⟨Y₂, hY₂⟩)
    · by_cases h : P₁ = P₂
      · subst h; rfl
      · exact hCP_comm P₁ P₂ (hval.2 P₁ hP₁ P₂ hP₂ h)
    · exact hF_comm_CP ℱ hℱv P₁ hP₁ u₂
    · exact hCY_comm ℱ hℱv P₁ hP₁ Y₂ (Finset.mem_filter.mp hY₂).1
    · exact (hF_comm_CP ℱ hℱv P₂ hP₂ u₁).symm
    · exact hF_comm_F ℱ u₁ u₂
    · exact hF_comm_Y ℱ u₁ Y₂
    · exact (hCY_comm ℱ hℱv P₂ hP₂ Y₁ (Finset.mem_filter.mp hY₁).1).symm
    · exact (hF_comm_Y ℱ u₂ Y₁).symm
    · exact hh_comm Y₁ Y₂
  -- KEY GEOMETRIC PROPERTY: EVERY `f : FacIdx` meets AT MOST 2 cells, and if it meets 2 cells they are King-adjacent!
  let metCells : FacIdx → Finset (Fin q × Fin q) := fun f =>
    Finset.univ.filter fun c => ¬ Disjoint (facSupp f) (cell c)
  have hfac_atmost2 : ∀ f : FacIdx,
      (metCells f).card ≤ 2 ∧
      ∀ c₁ ∈ metCells f, ∀ c₂ ∈ metCells f,
        ((c₁.1.1 : ℤ) - c₂.1.1).natAbs ≤ 1 ∧ ((c₁.2.1 : ℤ) - c₂.2.1).natAbs ≤ 1 := by
    intro f
    rcases f with ⟨P, hP⟩ | ⟨vt, hvt⟩ | ⟨Y, hY⟩
    · -- Case 1: Polymer `C_P` (`d' = 6 * R * P.card < L_grid / 10`)!
      have hd'_lt : 10 * (6 * R * P.card) < L_grid := by
        by_contra hge; push Not at hge
        have h60 : L_grid ≤ 60 * R * P.card := by nlinarith
        exact hnotLarge (Finset.mem_filter.mpr ⟨hℱv, P, hP, h60⟩)
      have hdiam : linfDiam (L3 P) ≤ 6 * R * P.card := linfDiam_ball3_le Λ (hval.1 P hP).2
      obtain ⟨hadj, h3⟩ := hSmall (L3 P) (6 * R * P.card) (hfac_sub (Sum.inl ⟨P, hP⟩)) hdiam hd'_lt
      refine ⟨?_, fun c₁ hc₁ c₂ hc₂ => hadj c₁ c₂ (Finset.mem_filter.mp hc₁).2 (Finset.mem_filter.mp hc₂).2⟩
      by_contra hge3; push Not at hge3
      obtain ⟨v, hv⟩ := h3 (show 3 ≤ (Finset.univ.filter fun c => ¬ Disjoint (L3 P) (cell c)).card from hge3)
      obtain ⟨u, huP⟩ := (hval.1 P hP).2.1
      have huL3 : u ∈ L3 P := Finset.mem_biUnion.mpr ⟨u, huP,
        Finset.mem_filter.mpr ⟨(hval.1 P hP).1 huP, by simp [linfDist_self_b1]⟩⟩
      have hdist : linfDist u (candSite L_box L_grid R v (chosenIdx v)) ≤ 4 * (6 * R * P.card) := hv u huL3
      have hspoil : spoilsCand P v (chosenIdx v) := ⟨u, huP, by nlinarith⟩
      exact (Finset.mem_filter.mp (hchosen_unsp v)).2 P hP hspoil
    · -- Case 2: Failure factor `F_cand` (`d' = 14 * R < L_grid / 10`)!
      have hR := sys.hR
      have hd'_lt : 10 * (14 * R) < L_grid := by omega
      have hdiam : linfDiam (linfBall Λ (7 * R) (candSite L_box L_grid R vt.1 vt.2)) ≤ 14 * R := by
        rw [linfDiam_le_iff]; intro a ha b hb
        have h1 := (Finset.mem_filter.mp ha).2
        have h2 := (Finset.mem_filter.mp hb).2
        have ht := linfDist_triangle_b1 a (candSite L_box L_grid R vt.1 vt.2) b
        rw [linfDist_symm_b1 a (candSite L_box L_grid R vt.1 vt.2)] at ht; omega
      obtain ⟨hadj, h3⟩ := hSmall _ (14 * R) (hfac_sub (Sum.inr (Sum.inl ⟨vt, hvt⟩))) hdiam hd'_lt
      refine ⟨?_, fun c₁ hc₁ c₂ hc₂ => hadj c₁ c₂ (Finset.mem_filter.mp hc₁).2 (Finset.mem_filter.mp hc₂).2⟩
      by_contra hge3; push Not at hge3
      obtain ⟨v, hv⟩ := h3 (show 3 ≤ (Finset.univ.filter fun c =>
        ¬ Disjoint (linfBall Λ (7 * R) (candSite L_box L_grid R vt.1 vt.2)) (cell c)).card from hge3)
      have hmem : candSite L_box L_grid R vt.1 vt.2 ∈ linfBall Λ (7 * R) (candSite L_box L_grid R vt.1 vt.2) :=
        Finset.mem_filter.mpr ⟨candSite_mem_openSquare sys.hR hq3 hL_gt vt.1 vt.2, by simp [linfDist_self_b1]⟩
      have hdist : linfDist (candSite L_box L_grid R vt.1 vt.2) (candSite L_box L_grid R v (chosenIdx v)) ≤ 4 * (14 * R) :=
        hv _ hmem
      have hne : vt ≠ (v, chosenIdx v) := fun heq => (Finset.mem_sdiff.mp hvt).2 (heq ▸ hchosen_memS v)
      have hsep := candSite_sep sys.hR hq3 hL_gt hne
      omega
    · -- Case 3: Remaining unassigned term `e^{-β h_Y}` (`d' = R < L_grid / 10`)!
      have hR := sys.hR
      have hd'_lt : 10 * R < L_grid := by omega
      have hYu := (Finset.mem_filter.mp hY).1
      have hhne : sys.h Y ≠ 0 := (Finset.mem_filter.mp hYu).2.1
      have hdiam : linfDiam Y ≤ R := sys.h_diam Y hhne
      obtain ⟨hadj, h3⟩ := hSmall Y R (hfac_sub (Sum.inr (Sum.inr ⟨Y, hY⟩))) hdiam hd'_lt
      refine ⟨?_, fun c₁ hc₁ c₂ hc₂ => hadj c₁ c₂ (Finset.mem_filter.mp hc₁).2 (Finset.mem_filter.mp hc₂).2⟩
      by_contra hge3; push Not at hge3
      obtain ⟨v, hv⟩ := h3 (show 3 ≤ (Finset.univ.filter fun c => ¬ Disjoint Y (cell c)).card from hge3)
      have hYne : Y.Nonempty := by
        by_contra hemp
        have hY0 : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
        have hc0 : (metCells (Sum.inr (Sum.inr ⟨Y, hY⟩))).card = 0 := by
          simp [metCells, facSupp, hY0]
        omega
      obtain ⟨z, hzY⟩ := hYne
      have hdist : linfDist z (chosen v) ≤ 4 * R := hv z hzY
      have hdisj := (Finset.mem_filter.mp hY).2 (v, chosenIdx v) (hSsub (hchosen_memS v))
      have hzball : z ∈ linfBall Λ (6 * R) (chosen v) :=
        Finset.mem_filter.mpr ⟨hfac_sub (Sum.inr (Sum.inr ⟨Y, hY⟩)) hzY, by rw [linfDist_symm_b1]; omega⟩
      exact (Finset.disjoint_left.mp hdisj) hzY hzball
  -- Partition `FacIdx` into: 0-cell (scalars), 1-cell (`S_op c`), and 2-cell (`E_op e`)!
  let edges : Finset ((Fin q × Fin q) × (Fin q × Fin q)) := Finset.univ.filter IsKingEdge
  have hEdgesKing : ∀ e ∈ edges, IsKingEdge e := fun e he => (Finset.mem_filter.mp he).2
  let zeroFacs : Finset FacIdx := Finset.univ.filter fun f => (metCells f).card = 0
  let oneFacs : (Fin q × Fin q) → Finset FacIdx := fun c =>
    Finset.univ.filter fun f => metCells f = {c}
  let twoFacs : {e // e ∈ edges} → Finset FacIdx := fun e =>
    Finset.univ.filter fun f => metCells f = {e.1.1, e.1.2}
  -- Every `f : FacIdx` belongs to EXACTLY ONE of `zeroFacs`, `oneFacs c`, or `twoFacs e`!
  have hfac_zero_supp : ∀ f ∈ zeroFacs, facSupp f = ∅ := by
    intro f hf
    have h0 : (metCells f).card = 0 := (Finset.mem_filter.mp hf).2
    rw [Finset.eq_empty_iff_forall_notMem]; intro x hxf
    have hxΛ : x ∈ Finset.univ.biUnion cell := hCellCover.symm ▸ hfac_sub f hxf
    obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.mp hxΛ
    have hc : c ∈ metCells f := Finset.mem_filter.mpr ⟨Finset.mem_univ c, Finset.not_disjoint_iff.mpr ⟨x, hxf, hxc⟩⟩
    exact Finset.notMem_empty c (Finset.card_eq_zero.mp h0 ▸ hc)
  have hfac_sub_union : ∀ f : FacIdx, facSupp f ⊆ (metCells f).biUnion cell := by
    intro f x hxf
    have hxΛ : x ∈ Finset.univ.biUnion cell := hCellCover.symm ▸ hfac_sub f hxf
    obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.mp hxΛ
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c,
      Finset.not_disjoint_iff.mpr ⟨x, hxf, hxc⟩⟩, hxc⟩
  -- For each `f ∈ zeroFacs`, `facOp f = (c_f : ℂ) • 1` with `0 ≤ c_f` (and `0 < c_f` since `0 < (ω_del ℱ S).trace.re`!)
  let σ₀_Λ : SpinBasis Λ d := fun _ => ⟨0, hd_pos⟩
  let c0_fac : FacIdx → ℝ := fun f => (facOp f σ₀_Λ σ₀_Λ).re
  have hzero_eq : ∀ f ∈ zeroFacs, facOp f = (c0_fac f : ℂ) • (1 : SpinOp Λ d) ∧ 0 ≤ c0_fac f := by
    intro f hf
    have hsupp0 : SpinSupportedOn ∅ (facOp f) := by rw [← hfac_zero_supp f hf]; exact hfac_supp f
    obtain ⟨c, hc⟩ := spinSupportedOn_empty_eq_smul_one hd_pos hsupp0
    have hce : facOp f σ₀_Λ σ₀_Λ = c := by rw [hc]; simp
    have him : c.im = 0 := by
      have hconj : star (facOp f σ₀_Λ σ₀_Λ) = facOp f σ₀_Λ σ₀_Λ :=
        congrFun (congrFun (hfac_pos f).isHermitian.eq σ₀_Λ) σ₀_Λ
      rw [hce] at hconj; exact Complex.conj_eq_iff_im.mp hconj
    have hre_nn : 0 ≤ c.re := by
      have h := (hfac_pos f).re_dotProduct_nonneg (Pi.single σ₀_Λ (1 : ℂ))
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply, hce] using h
    have hceq : c = (c0_fac f : ℂ) := by
      apply Complex.ext
      · simp [c0_fac, hce]
      · simp [him]
    exact ⟨by rw [hc, hceq], by simpa [c0_fac, hce] using hre_nn⟩
  let S_op : (Fin q × Fin q) → SpinOp Λ d := fun c =>
    (oneFacs c).toList.foldr (fun f acc => facOp f * acc) 1
  let E_op : {e // e ∈ edges} → SpinOp Λ d := fun e =>
    (twoFacs e).toList.foldr (fun f acc => facOp f * acc) 1
  let c_w : ℝ := w_scalar ℱ * (Real.exp (-β * J₀)) ^ S.card * ∏ f ∈ zeroFacs, c0_fac f
  -- Show `ω_del ℱ S = c_w • (∏_e E_op e) * (∏_c S_op c)`!
  have hω_del_eq_word : ω_del ℱ S =
      (c_w : ℂ) •
        (((Finset.univ : Finset {e // e ∈ edges}).toList.foldr (fun e acc => E_op e * acc) 1) *
         ((Finset.univ : Finset (Fin q × Fin q)).toList.foldr (fun c acc => S_op c * acc) 1)) := by
    -- First show `(Finset.univ : Finset FacIdx).toList.foldr facOp = (∏_ℱ CP) * (∏_{U\S} F_cand) * (∏_{rem} e^{-β h_Y})`.
    have huniv_fac : (Finset.univ : Finset FacIdx).toList.foldr (fun f acc => facOp f * acc) 1 =
        (ℱ.toList.foldr (fun P acc => CP P * acc) 1) *
        ((U_all ℱ \ S).toList.foldr (fun vt acc => F_cand ℱ vt * acc) 1) *
        ((remUnassigned ℱ).toList.foldr (fun Y acc => matExp ((-β : ℂ) • sys.h Y) * acc) 1) := by
      let A1 : Finset FacIdx := Finset.univ.image Sum.inl
      let A2 : Finset FacIdx := Finset.univ.image (fun vt => Sum.inr (Sum.inl vt))
      let A3 : Finset FacIdx := Finset.univ.image (fun Y => Sum.inr (Sum.inr Y))
      have hun : (Finset.univ : Finset FacIdx) = (A1 ∪ A2) ∪ A3 := by
        ext f; rcases f with P | vt | Y <;> simp [A1, A2, A3]
      have hd12 : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]; intro f h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
      have hd123 : Disjoint (A1 ∪ A2) A3 := by
        rw [Finset.disjoint_left]; intro f h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
        rcases Finset.mem_union.mp h1 with h | h <;>
          (obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h; cases h')
      rw [hun, finset_foldr_union_b1 facOp hd123 (fun x _ y _ => hfac_comm x y),
        finset_foldr_union_b1 facOp hd12 (fun x _ y _ => hfac_comm x y)]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
      · have hp : A1.toList.Perm (ℱ.attach.toList.map Sum.inl) :=
            (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
              ((Finset.nodup_toList _).map Sum.inl_injective)).mpr fun f => by
                simp only [A1, Finset.mem_toList, Finset.mem_image, Finset.mem_univ, true_and,
                  List.mem_map, Finset.mem_attach]
        rw [foldr_mul_perm_b1 facOp hp (fun x _ y _ => hfac_comm x y), List.foldr_map]
        have hp2 : (ℱ.attach.toList.map Subtype.val).Perm ℱ.toList :=
          (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map Subtype.val_injective)
            (Finset.nodup_toList _)).mpr fun P => by
              simp only [List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and]
              exact ⟨fun ⟨a, h⟩ => h ▸ a.2, fun h => ⟨⟨P, h⟩, rfl⟩⟩
        rw [← foldr_mul_perm_b1 CP hp2 (fun P hP Q hQ => by
          have hP' : P ∈ ℱ := Finset.mem_toList.mp (hp2.mem_iff.mp hP)
          have hQ' : Q ∈ ℱ := Finset.mem_toList.mp (hp2.mem_iff.mp hQ)
          by_cases h : P = Q
          · subst h; rfl
          · exact hCP_comm P Q (hval.2 P hP' Q hQ' h)), List.foldr_map]
      · have hp : A2.toList.Perm ((U_all ℱ \ S).attach.toList.map fun vt => Sum.inr (Sum.inl vt)) :=
            (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
              ((Finset.nodup_toList _).map (Sum.inr_injective.comp Sum.inl_injective))).mpr fun f => by
                simp only [A2, Finset.mem_toList, Finset.mem_image, Finset.mem_univ, true_and,
                  List.mem_map, Finset.mem_attach]; rfl
        rw [foldr_mul_perm_b1 facOp hp (fun x _ y _ => hfac_comm x y), List.foldr_map]
        have hp2 : ((U_all ℱ \ S).attach.toList.map Subtype.val).Perm (U_all ℱ \ S).toList :=
          (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map Subtype.val_injective)
            (Finset.nodup_toList _)).mpr fun vt => by
              simp only [List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and]
              exact ⟨fun ⟨a, h⟩ => h ▸ a.2, fun h => ⟨⟨vt, h⟩, rfl⟩⟩
        rw [← foldr_mul_perm_b1 (F_cand ℱ) hp2 (fun u _ w _ => hF_comm_F ℱ u w), List.foldr_map]
      · have hp : A3.toList.Perm ((remUnassigned ℱ).attach.toList.map fun Y => Sum.inr (Sum.inr Y)) :=
          (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
            ((Finset.nodup_toList _).map (Sum.inr_injective.comp Sum.inr_injective))).mpr fun f => by
              simp only [A3, Finset.mem_toList, Finset.mem_image, Finset.mem_univ, true_and,
                List.mem_map, Finset.mem_attach]; rfl
        rw [foldr_mul_perm_b1 facOp hp (fun x _ y _ => hfac_comm x y), List.foldr_map]
        have hp2 : ((remUnassigned ℱ).attach.toList.map Subtype.val).Perm (remUnassigned ℱ).toList :=
          (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map Subtype.val_injective)
            (Finset.nodup_toList _)).mpr fun Y => by
              simp only [List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and]
              exact ⟨fun ⟨a, h⟩ => h ▸ a.2, fun h => ⟨⟨Y, h⟩, rfl⟩⟩
        rw [← foldr_mul_perm_b1 (fun Y => matExp ((-β : ℂ) • sys.h Y)) hp2 (fun Y₁ _ Y₂ _ => hh_comm Y₁ Y₂),
          List.foldr_map]
    -- Second: partition `Finset.univ : Finset FacIdx` into `zeroFacs ∪ (⋃_e twoFacs e) ∪ (⋃_c oneFacs c)`!
    have hpart_fac : (Finset.univ : Finset FacIdx) =
        zeroFacs ∪ ((Finset.univ.biUnion twoFacs) ∪ (Finset.univ.biUnion oneFacs)) := by
      ext f; simp only [Finset.mem_univ, true_iff, Finset.mem_union, Finset.mem_biUnion,
        zeroFacs, twoFacs, oneFacs, Finset.mem_filter, true_and]
      obtain ⟨hle2, hadj⟩ := hfac_atmost2 f
      have hcases : (metCells f).card = 0 ∨ (metCells f).card = 1 ∨ (metCells f).card = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · exact Or.inl h0
      · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
        exact Or.inr (Or.inr ⟨c, hc⟩)
      · obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp h2
        have hlt_or : cellLt a b ∨ cellLt b a := by
          simp only [cellLt]
          have hne_pair : a.1.1 ≠ b.1.1 ∨ a.2.1 ≠ b.2.1 := by
            by_contra h; push Not at h; exact hab (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
          omega
        rcases hlt_or with hlt | hlt
        · have ha_m : a ∈ metCells f := hpair ▸ Finset.mem_insert_self a {b}
          have hb_m : b ∈ metCells f := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          have hke : IsKingEdge (a, b) := ⟨hlt, (hadj a ha_m b hb_m).1, (hadj a ha_m b hb_m).2⟩
          exact Or.inr (Or.inl ⟨⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hke⟩⟩, hpair⟩)
        · have ha_m : a ∈ metCells f := hpair ▸ Finset.mem_insert_self a {b}
          have hb_m : b ∈ metCells f := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          have hke : IsKingEdge (b, a) := ⟨hlt, (hadj b hb_m a ha_m).1, (hadj b hb_m a ha_m).2⟩
          refine Or.inr (Or.inl ⟨⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hke⟩⟩, ?_⟩)
          rw [hpair, Finset.pair_comm]
    have hdisj_two : ∀ e₁ e₂ : {e // e ∈ edges}, e₁ ≠ e₂ → Disjoint (twoFacs e₁) (twoFacs e₂) := by
      intro e₁ e₂ hne; rw [Finset.disjoint_left]; intro f h1 h2
      have hEq : ({e₁.1.1, e₁.1.2} : Finset (Fin q × Fin q)) = {e₂.1.1, e₂.1.2} :=
        (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
      have hlt1 := (hEdgesKing e₁.1 e₁.2).1
      have hlt2 := (hEdgesKing e₂.1 e₂.2).1
      have hne1 : e₁.1.1 ≠ e₁.1.2 := by
        intro h; rcases hlt1 with h' | ⟨_, h'⟩ <;> simp [h] at h'
      have hne2 : e₂.1.1 ≠ e₂.1.2 := by
        intro h; rcases hlt2 with h' | ⟨_, h'⟩ <;> simp [h] at h'
      have hm1 : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset _) := hEq ▸ Finset.mem_insert_self _ _
      have hm2 : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset _) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with ha | ha <;> rcases hm2 with hb | hb
      · exact hne1 (ha.trans hb.symm)
      · exact hne (Subtype.ext (Prod.ext ha hb))
      · rw [ha, hb] at hlt1
        rcases hlt1 with h1' | ⟨h1a, h1b⟩ <;> rcases hlt2 with h2' | ⟨h2a, h2b⟩ <;> omega
      · exact hne1 (ha.trans hb.symm)
    have hdisj_one : ∀ c₁ c₂ : Fin q × Fin q, c₁ ≠ c₂ → Disjoint (oneFacs c₁) (oneFacs c₂) := by
      intro c₁ c₂ hne; rw [Finset.disjoint_left]; intro f h1 h2
      exact hne (Finset.singleton_injective ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    have hdisj_21 : Disjoint (Finset.univ.biUnion twoFacs) (Finset.univ.biUnion oneFacs) := by
      rw [Finset.disjoint_left]; intro f h1 h2
      obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp h2
      have hne_e : e.1.1 ≠ e.1.2 := by
        intro hEq; rcases (hEdgesKing e.1 e.2).1 with h | ⟨_, h⟩ <;> simp [hEq] at h
      have hcard := congrArg Finset.card ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp hc).2)
      rw [Finset.card_pair hne_e, Finset.card_singleton] at hcard; omega
    have hdisj_0 : Disjoint zeroFacs ((Finset.univ.biUnion twoFacs) ∪ (Finset.univ.biUnion oneFacs)) := by
      rw [Finset.disjoint_left]; intro f h0 h12
      have hc0 : (metCells f).card = 0 := (Finset.mem_filter.mp h0).2
      rcases Finset.mem_union.mp h12 with h2 | h1
      · obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp h2
        have hne_e : e.1.1 ≠ e.1.2 := by
          intro hEq; rcases (hEdgesKing e.1 e.2).1 with h | ⟨_, h⟩ <;> simp [hEq] at h
        rw [(Finset.mem_filter.mp he).2, Finset.card_pair hne_e] at hc0; omega
      · obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp h1
        rw [(Finset.mem_filter.mp hc).2, Finset.card_singleton] at hc0; omega
    have hzero_prod : zeroFacs.toList.foldr (fun f acc => facOp f * acc) 1 =
        ((∏ f ∈ zeroFacs, c0_fac f : ℝ) : ℂ) • (1 : SpinOp Λ d) := by
      rw [foldr_mul_congr_b1 facOp (fun f => (c0_fac f : ℂ) • (1 : SpinOp Λ d)) zeroFacs.toList
        fun f hf => (hzero_eq f (Finset.mem_toList.mp hf)).1]
      rw [finset_foldr_smul_b1]
      have h1 : zeroFacs.toList.foldr (fun _ (acc : SpinOp Λ d) => 1 * acc) 1 = 1 := by
        induction zeroFacs.toList with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      have h2 : (zeroFacs.toList.map fun f => (c0_fac f : ℂ)).prod = ((∏ f ∈ zeroFacs, c0_fac f : ℝ) : ℂ) := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList, Complex.ofReal_prod]; rfl
      rw [h1, h2]
    simp only [ω_del]
    rw [← huniv_fac]
    conv_lhs => rw [hpart_fac]
    rw [finset_foldr_union_b1 facOp hdisj_0 (fun x _ y _ => hfac_comm x y),
      finset_foldr_union_b1 facOp hdisj_21 (fun x _ y _ => hfac_comm x y),
      finset_foldr_biUnion_b1 facOp Finset.univ twoFacs (fun a _ b _ h => hdisj_two a b h) (fun x _ y _ => hfac_comm x y),
      finset_foldr_biUnion_b1 facOp Finset.univ oneFacs (fun a _ b _ h => hdisj_one a b h) (fun x _ y _ => hfac_comm x y),
      hzero_prod, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    simp only [c_w, E_op, S_op, Complex.ofReal_mul]
  -- Check `0 < c_w` (since `0 < (ω_del ℱ S).trace.re` and every `c0_fac f ≥ 0`!)
  have hcw_pos : 0 < c_w := by
    have hnn : 0 ≤ c_w :=
      mul_nonneg (mul_nonneg (hw_pos ℱ hℱv).le (pow_nonneg (Real.exp_pos _).le _))
        (Finset.prod_nonneg fun f hf => (hzero_eq f hf).2)
    by_contra hle; push Not at hle
    have h0 : c_w = 0 := le_antisymm hle hnn
    rw [hω_del_eq_word, h0, Complex.ofReal_zero, zero_smul, Matrix.trace_zero, Complex.zero_re] at htr_del_pos
    exact lt_irrefl 0 htr_del_pos
  -- Check `E_op`, `S_op` support, positivity, and commutativity, and apply `b1_partA_bv05_word_triviality`!
  have hE_pos : ∀ e : {e // e ∈ edges}, (E_op e).PosSemidef := fun e =>
    posSemidef_foldr_mul_b1 facOp _ (fun f _ => hfac_pos f) (fun f₁ _ f₂ _ => hfac_comm f₁ f₂)
  have hS_pos : ∀ c : Fin q × Fin q, (S_op c).PosSemidef := fun c =>
    posSemidef_foldr_mul_b1 facOp _ (fun f _ => hfac_pos f) (fun f₁ _ f₂ _ => hfac_comm f₁ f₂)
  have hE_supp : ∀ e : {e // e ∈ edges}, SpinSupportedOn (cell e.1.1 ∪ cell e.1.2) (E_op e) := fun e =>
    spinSupportedOn_foldr_b1 facOp _ fun f hf => by
      have hmet : metCells f = {e.1.1, e.1.2} := (Finset.mem_filter.mp (Finset.mem_toList.mp hf)).2
      apply spinSupportedOn_mono' _ (hfac_supp f)
      have hsub := hfac_sub_union f
      rw [hmet, Finset.biUnion_insert, Finset.singleton_biUnion] at hsub
      exact hsub
  have hS_supp : ∀ c : Fin q × Fin q, SpinSupportedOn (cell c) (S_op c) := fun c =>
    spinSupportedOn_foldr_b1 facOp _ fun f hf => by
      have hmet : metCells f = {c} := (Finset.mem_filter.mp (Finset.mem_toList.mp hf)).2
      apply spinSupportedOn_mono' _ (hfac_supp f)
      have hsub := hfac_sub_union f
      rw [hmet, Finset.singleton_biUnion] at hsub
      exact hsub
  have hEE_comm : ∀ e₁ e₂ : {e // e ∈ edges}, E_op e₁ * E_op e₂ = E_op e₂ * E_op e₁ := fun e₁ e₂ =>
    foldr_mul_comm_left_b1 facOp (twoFacs e₂).toList (E_op e₁) fun f₂ _ =>
      (foldr_mul_comm_left_b1 facOp (twoFacs e₁).toList (facOp f₂) fun f₁ _ =>
        (hfac_comm f₁ f₂).symm).symm
  have hES_comm : ∀ e c, E_op e * S_op c = S_op c * E_op e := fun e c =>
    foldr_mul_comm_left_b1 facOp (oneFacs c).toList (E_op e) fun f₂ _ =>
      (foldr_mul_comm_left_b1 facOp (twoFacs e).toList (facOp f₂) fun f₁ _ =>
        (hfac_comm f₁ f₂).symm).symm
  have htriv43 := b1_partA_bv05_word_triviality hBV hd_pos cell hCellSub hCellNe hCellDisj hCellCover
    hCellDiam hAdjDist' edges hEdgesKing E_op hE_pos hE_supp S_op hS_pos hS_supp hEE_comm hES_comm
    c_w hcw_pos (by rwa [← hω_del_eq_word])
  rw [← hω_del_eq_word] at htriv43
  obtain ⟨m, p, anc, loc, layers, hp0, hpsum, hanc, hloc, hrange, htn⟩ := htriv43
  have h43_le_100 : ((43 * L_grid : ℕ) : ℝ) ≤ 100 * (L_grid : ℝ) := by push_cast; linarith
  exact ⟨m, p, anc, loc, layers, hp0, hpsum, hanc, hloc, fun α => le_trans (hrange α) h43_le_100, htn⟩

end PerturbedThermalTriviality
