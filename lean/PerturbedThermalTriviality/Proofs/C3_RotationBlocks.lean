-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_UnitarySeeds

/-!
# Local circuits for the unitary part of a parallel cut

Combine the time-dependent generators before applying two-dimensional
blocking. Disjoint seam bands preserve the single-band site estimate.
The range depends only on the local constants, the shell cutoff and
the logarithmic scale.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace StripCuts

open IndexedEvolution CutAmplitude

variable {Λ : Finset Site} {k r m : ℕ} {J ℓ : ℝ}
  (K : LocalEvenFermHam Λ k r J) (v : Bool) (x : ℕ → ℤ) (N : ℕ)
  (hg : Spaced x r N m)

include hg in
lemma bands_disjoint (Λ : Finset Site) (i j : Fin m) (h : i ≠ j) :
    Disjoint (band Λ v (x i.val) r N) (band Λ v (x j.val) r N) := by
  rcases lt_or_gt_of_ne h with hlt|hlt
  · exact disjoint x N hg Λ v hlt j.isLt
  · exact (disjoint x N hg Λ v hlt i.isLt).symm

lemma on_band (j : ℕ) (s : ℝ) :
    IsFermSupportedOn (band Λ v (x j) r N) ((line K v x j).truncated 0 N s) := by
  let A := line K v x j
  refine Submodule.sum_mem _ fun i hi =>
    isFermSupportedOn_mono (ball_in_band K v x N (j := j) (p := N) hi le_rfl) ?_
  exact (lemma_C_2_part2_carCondExp _ Λ Λ _
    (qbpGenerator_isParityEven 0 (A.herm s) (A.even s) (A.seed_even i hi))).2.2.1

include hg in
lemma joint :
    timeOrderedExp (fun t => ∑ i : Fin m, (line K v x i.val).truncated 0 N t) 0 1 =
      forward K v x N 0 m := by
  let D := fun i : Fin m => (line K v x i.val).truncated 0 N
  let I := (Finset.univ : Finset (Fin m))
  have he : (fun t => ∑ i, D i t) = fun t => (I.toList.map (fun i => D i t)).sum := by
    funext t
    rw [← Multiset.sum_coe,← Multiset.map_coe,Finset.coe_toList]
    rfl
  rw [← by_univ K v x N hg]
  change timeOrderedExp (fun t => ∑ i, D i t) 0 1 = _
  rw [he]
  refine timeOrderedExp_list_sum_of_commute _ (Finset.nodup_toList _) D
    (fun i _ => (line K v x i.val).continuous_truncated 0 N) ?_ 0 1
  intro i _ j _ hne s t
  exact lemma_C_2_part1_disjoint_even_comm _ _ _ _ (bands_disjoint v x N hg Λ i j hne)
    (on_band K v x N i.val s) ((line K v x i.val).truncated_even 0 N s)
    (on_band K v x N j.val t) ((line K v x j.val).truncated_even 0 N t)

noncomputable def rotationRange (r N : ℕ) (ℓ J : ℝ) :=
  let W := qbpMoment 0 0 * J
  let R := VerticalSeam.radius r N
  Bounds.reach (2*R) ℓ W (Bounds.overlap R W)

include hg in
theorem circuit (hn : 0 < Λ.card) (hm : m ≤ Λ.card) (hl : 1 ≤ ℓ)
    (hc : (Λ.card : ℝ) ≤ Real.exp ℓ) :
    ∃ u : List (FermCircuitLayer Λ k),
      fermCircuitRange u = rotationRange r N ℓ J ∧
      opNorm (forward K v x N 0 m - fermCircuitUnitary u) ≤ Real.exp (-ℓ) := by
  let A := fun i : Fin m => line K v x i.val
  have hv (i) (X) (_ : X ∈ (A i).seeds) : ((A i).V X).IsHermitian :=
    (system K v x i.val).h_herm X
  have hc' (i) (X) (hx : X ∈ (A i).seeds) : (A i).center X ∈ Λ :=
    Finset.mem_powerset.mp (AxisCut.sub (system K v x i.val) v (x i.val) hx)
      (AxisCut.centered _ _ _ _ hx)
  let R := fun i : Fin m => band Λ v (x i.val) r N
  let W := qbpMoment 0 0 * J
  have hw : 0 ≤ W := mul_nonneg (qbpMoment_nonneg _ _) K.hJ
  have ht : ∑ p ∈ (bundle A hv N).labels, (bundle A hv N).weight p ≤ W * Real.exp (2*ℓ) := by
    rw [bundle_total]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      (fun i _ => strength_le (A i) rfl (hc' i))) (qbpMoment_nonneg _ _)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,two_mul,Real.exp_add]
    calc
      _ = W * (m * (Λ.card:ℝ)) := by unfold W; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul ((show (m:ℝ) ≤ Λ.card by exact_mod_cast hm).trans hc)
          hc (Nat.cast_nonneg _) (Real.exp_pos _).le) hw
  have hs := bundle_site A hv N R (bands_disjoint v x N hg Λ)
    (fun i _ hx => ball_in_band K v x N (j := i.val) hx le_rfl) hc' (fun _ => rfl) K.hJ
  obtain ⟨u,hu,he⟩ := Bounds.extract (bundle A hv N) (Finset.card_pos.mp hn) hl hw
    (mul_nonneg (Nat.cast_nonneg _) hw) (fun p _ => bundle_diam A hv N p) (fun y _ => hs y) ht
  refine ⟨u,hu,?_⟩
  simp_rw [bundle_sum] at he
  rw [joint K v x N hg] at he
  exact he

lemma volume_scale {n : ℕ} {ε : ℝ} (hn : 0 < n) (he : 0 < ε) (he' : ε < 1/2)
    (hlog : ℓ = Real.log (100 * (n : ℝ) / ε)) :
    Real.log n ≤ ℓ ∧ Real.exp (-ℓ) ≤ ε/100 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd : (n : ℝ) * Real.exp (-ℓ) = ε/100 := by
    rw [hlog, Real.exp_neg, Real.exp_log (by positivity : 0 < 100 * (n : ℝ) / ε)]
    field_simp
  constructor
  · rw [← Real.exp_le_exp,Real.exp_log (by positivity),hlog,Real.exp_log (by positivity),
      le_div_iff₀ he]
    nlinarith
  · rw [← hd]
    exact le_mul_of_one_le_left (Real.exp_pos _).le hn'

/-- The unshifted unitary may be replaced before carrying out any
trials. Unitarity bounds the size of the intermediate amplitude,
including all shifted factors on the right. -/
lemma replace_unitary {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) {U V Y Ω : ClOp Λ k}
    (hu : IsUnitaryMat U) (hop : opNorm (U - V) ≤ ε/100)
    (hy : hs (U*Y - Ω) ≤ ε/50 * hs Ω) :
    hs (V*Y - Ω) ≤ ε/32 * hs Ω := by
  have hY : hs Y ≤ (1 + ε/50) * hs Ω := by
    have h := hs_add (U*Y - Ω) Ω
    rw [sub_add_cancel,hs_unitary hu] at h
    linarith
  have hn : opNorm (V - U) ≤ ε/100 := by rw [opNorm,norm_sub_rev]; exact hop
  have ht := hs_add ((V - U)*Y) (U*Y - Ω)
  rw [sub_mul,sub_add_sub_cancel,← sub_mul] at ht
  refine ht.trans ((add_le_add ((hs_left _ _).trans
    (mul_le_mul hn hY (hs_nonneg _) (by positivity))) hy).trans ?_)
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (hs_nonneg _)

noncomputable def blockScale (Λ : Finset Site) (ℓ : ℝ) := max ℓ (Real.log Λ.card)

include hg in
theorem blocks_exist (hn : 0 < Λ.card) (hm : m ≤ Λ.card) (hl : 1 ≤ ℓ) :
    ∃ u : List (FermCircuitLayer Λ k),
      fermCircuitRange u = rotationRange r N (blockScale Λ ℓ) J ∧
      opNorm (forward K v x N 0 m - fermCircuitUnitary u) ≤ Real.exp (-ℓ) := by
  have hv : (Λ.card : ℝ) ≤ Real.exp (blockScale Λ ℓ) := by
    exact (Real.log_le_iff_le_exp (by positivity)).mp (le_max_right _ _)
  obtain ⟨u,hu,he⟩ := circuit K v x N hg hn hm (hl.trans (le_max_left _ _)) hv
  exact ⟨u,hu,he.trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _)))⟩

include hg in
theorem blocked_approximation {ε : ℝ} (hn : 0 < Λ.card) (he : 0 < ε) (he' : ε < 1/2)
    (hlog : ℓ = Real.log (100 * (Λ.card : ℝ) / ε))
    (hm : m ≤ Λ.card) (hM : threshold r J ≤ ℓ) (hN : 3*ℓ ≤ N)
    {V : ClOp Λ k} (hv : opNorm (forward K v x N 0 m - V) ≤ Real.exp (-ℓ)) :
    hs (V * thermal (system K v x m).H * (forward K v x N (1/2) m)ᴴ - thermal K.H) ≤
      ε / 32 * hs (thermal K.H) := by
  have h := approximation K v x N hg hn he he' hlog hm hM hN
  unfold state left at h
  rw [Matrix.mul_assoc] at h ⊢
  exact replace_unitary he he' (unitary K v x N m) (hv.trans (volume_scale hn he he' hlog).2) h

end StripCuts

end PerturbedThermalTriviality
