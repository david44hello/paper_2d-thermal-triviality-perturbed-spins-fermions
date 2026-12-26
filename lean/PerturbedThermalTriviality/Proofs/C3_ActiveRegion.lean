-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_AxisCuts

/-!
# Exact localization on a disconnected component

When every surviving whole term is inside the region or disjoint
from it, an exterior Hamiltonian drops out of the real-time orbit of
an interior seed. Both Gaussian evolutions then have interior support.
This applies even at the free boundary.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

open MeasureTheory

namespace ActiveRegion

variable {Λ R : Finset Site} {k r : ℕ} {J : ℝ} {A B V : ClOp Λ k}

lemma exp_support (ha : IsFermSupportedOn R A) (ea : IsParityEven A) :
    IsFermSupportedOn R (matExp A) := by
  have h := timeOrderedExp_isFermSupportedOn (D := fun _ => A) continuous_const
    (fun _ => ha) (fun _ => ea) 0 1
  rwa [timeOrderedExp_const, sub_zero, Complex.ofReal_one, one_smul] at h

lemma orbit (hb : B.IsHermitian) (hab : Commute A B) (hvb : Commute V B) (u : ℝ) :
    qbpOrbit (A+B) V u = qbpOrbit A V u := by
  let c := Complex.I * (u : ℂ)
  have hu := unitary_mul_conjTranspose (matExp_i_smul_hermitian_isUnitary hb u)
  have h : matExp (c • (A+B)) = matExp (c • A) * matExp (c • B) := by
    rw [smul_add]
    exact Matrix.exp_add_of_commute _ _ ((hab.smul_left c).smul_right c)
  have hc : V * matExp (c • B) = matExp (c • B) * V :=
    commute_matExp_of_commute (hvb.smul_right c)
  unfold qbpOrbit
  rw [h, Matrix.conjTranspose_mul, Matrix.mul_assoc _ _ V, ← hc]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (matExp (c • B)), hu, Matrix.one_mul]

lemma generator_support (ha : IsFermSupportedOn R A) (ea : IsParityEven A)
    (hh : A.IsHermitian) (hv : IsFermSupportedOn R V) (ev : IsParityEven V) (z : ℝ) :
    IsFermSupportedOn R (qbpGenerator z A V) := by
  let E := carCondExpCLM Λ k R
  have hfix : E (qbpAverage z A V) = qbpAverage z A V := by
    unfold qbpAverage
    rw [← E.integral_comp_comm (integrable_qbpIntegrand z hh V)]
    apply integral_congr_ae
    filter_upwards with t
    change carCondExp R (qbpKernel z t • _) = _
    rw [carCondExp_smul_complex]
    congr 1
    change E (∫ u in (0 : ℝ)..t, qbpOrbit A V u) = _
    rw [← E.intervalIntegral_comp_comm ((continuous_qbpOrbit A V).intervalIntegrable 0 t)]
    apply intervalIntegral.integral_congr
    intro u _
    have es : IsParityEven (matExp ((Complex.I * (u : ℂ)) • A)) :=
      commute_matExp_of_commute (isParityEven_smul _ ea)
    have hs := exp_support (isFermSupportedOn_smul (Complex.I * (u : ℂ)) ha)
      (isParityEven_smul _ ea)
    exact EvenExpectation.fixed (isFermSupportedOn_mul_cg (isFermSupportedOn_mul_cg hs hv)
      (isFermSupportedOn_conjTranspose hs))
      (isParityEven_mul (isParityEven_mul es ev) (isParityEven_conjTranspose es))
  have hfix' : carCondExp R (qbpGenerator z A V) = qbpGenerator z A V := by
    rw [qbpGenerator, carCondExp_smul_complex, show carCondExp R (qbpAverage z A V) = _ from hfix]
  rw [← hfix']
  exact (lemma_C_2_part2_carCondExp R R R _ (qbpGenerator_isParityEven z hh ea ev)).2.2.1

def Isolated (K : LocalEvenFermHam Λ k r J) (R : Finset Site) :=
  ∀ X, K.h X ≠ 0 → X ⊆ R ∨ Disjoint X R

variable (K : LocalEvenFermHam Λ k r J) (s : Finset (Finset Site))

lemma path_split (hi : Isolated K R) (t : ℝ) :
    ∃ A B : ClOp Λ k, (∑ X ∈ Λ.powerset, restoreTerm K s X t) = A+B ∧
      A.IsHermitian ∧ B.IsHermitian ∧ IsParityEven A ∧ IsParityEven B ∧
      IsFermSupportedOn R A ∧ IsFermSupportedOn (Λ \ R) B := by
  let F := fun X => restoreTerm K s X t
  have hh (p : Finset (Finset Site)) : (∑ X ∈ p, F X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun X _ => (restoreTerm_hermitian K s X t).eq
  have he (p : Finset (Finset Site)) := isParityEven_sum p F (fun X _ => restoreTerm_even K s X t)
  have hs (X : Finset Site) : IsFermSupportedOn X (F X) := by
    unfold F restoreTerm
    split
    · exact isFermSupportedOn_smul _ (K.h_supp X)
    · exact K.h_supp X
  refine ⟨_, _, (Finset.sum_filter_add_sum_filter_not Λ.powerset (fun X => X ⊆ R) F).symm,
    hh _, hh _, he _, he _, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun X hx => isFermSupportedOn_mono (Finset.mem_filter.mp hx).2 (hs X)
  refine Submodule.sum_mem _ fun X hx => ?_
  by_cases hz : K.h X = 0
  · have h0 : F X = 0 := by simp [F, restoreTerm, hz]
    rw [h0]
    exact Submodule.zero_mem _
  have hd := (hi X hz).resolve_left (Finset.mem_filter.mp hx).2
  exact isFermSupportedOn_mono (fun _ hy => Finset.mem_sdiff.mpr
    ⟨K.h_sub X hz hy, Finset.disjoint_left.mp hd hy⟩) (hs X)

lemma seed_support (hi : Isolated K R) (t z : ℝ)
    (hv : IsFermSupportedOn R V) (ev : IsParityEven V) :
    IsFermSupportedOn R (qbpGenerator z (∑ X ∈ Λ.powerset, restoreTerm K s X t) V) := by
  obtain ⟨A,B,h,hh,hb,ea,eb,ha,hs⟩ := path_split K s hi t
  have hd : Disjoint R (Λ \ R) := Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_sdiff.mp hy).2 hx
  have hab : Commute A B := lemma_C_2_part1_disjoint_even_comm _ _ _ _ hd ha ea hs eb
  have hvb : Commute V B := lemma_C_2_part1_disjoint_even_comm _ _ _ _ hd hv ev hs eb
  rw [h, show qbpGenerator z (A+B) V = qbpGenerator z A V by
    simp only [qbpGenerator, qbpAverage, orbit hb hab hvb]]
  exact generator_support ha ea hh hv ev z

variable (D : GaussianLineData Λ k r J (Finset Site))
  (hpath : ∀ t, D.H t = ∑ X ∈ Λ.powerset, restoreTerm K s X t)
  (hi : Isolated K R) (inside : ∀ X ∈ D.seeds, IsFermSupportedOn R (D.V X))

include hpath hi inside in
theorem exact_local (z a b : ℝ) :
    IsFermSupportedOn R (timeOrderedExp (D.generator z) a b) ∧
      IsParityEven (timeOrderedExp (D.generator z) a b) := by
  have hv := isParityEven_sum D.seeds D.V D.seed_even
  have he (u : ℝ) : IsParityEven (D.generator z u) :=
    qbpGenerator_isParityEven z (D.herm u) (D.even u) hv
  refine ⟨timeOrderedExp_isFermSupportedOn (D.continuous_generator z) ?_ he a b,
    timeOrderedExp_isParityEven (D.continuous_generator z) he a b⟩
  intro u
  rw [GaussianLineData.generator, hpath]
  exact seed_support K s hi u z (Submodule.sum_mem _ inside) hv

include hpath hi inside in
theorem truncated_local (z : ℝ) (N : ℕ) (a b : ℝ) :
    IsFermSupportedOn R (timeOrderedExp (D.truncated z N) a b) := by
  refine timeOrderedExp_isFermSupportedOn (D.continuous_truncated z N) ?_ (D.truncated_even z N) a b
  intro u
  refine Submodule.sum_mem _ fun X hx => ?_
  have hs : IsFermSupportedOn R (qbpGenerator z (D.H u) (D.V X)) := by
    rw [hpath]; exact seed_support K s hi u z (inside X hx) (D.seed_even X hx)
  exact isFermSupportedOn_mono Finset.inter_subset_right (EvenExpectation.localized hs
    (qbpGenerator_isParityEven z (D.herm u) (D.even u) (D.seed_even X hx)) _)

/-- Only the action of the accumulated frame on R needs to agree
with a frame satisfying the global estimate on balls. -/
def Frame (R : Finset Site) (T T' : ClOp Λ k) (C ξ : ℝ) : Prop :=
  T' * T = 1 ∧ ∃ P P' : ClOp Λ k, P * P' = 1 ∧ P' * P = 1 ∧
    (∀ X, IsFermSupportedOn R X → IsParityEven X → T * X * T' = P * X * P') ∧
    (∀ c n X, IsFermSupportedOn (l1Ball Λ n c) X → IsParityEven X →
      ‖P * X * P'‖ ≤ C * Real.exp (ξ*n) * ‖X‖)

variable {C ξ lam : ℝ} {T T' : ClOp Λ k}

lemma frame_one (hc : 1 ≤ C) (hξ : 0 ≤ ξ) : Frame (k := k) (Λ := Λ) R 1 1 C ξ := by
  refine ⟨Matrix.one_mul _, 1, 1, Matrix.one_mul _, Matrix.one_mul _, fun _ _ _ => rfl, ?_⟩
  intro c n X _ _
  rw [Matrix.one_mul, Matrix.mul_one]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hc
    (Real.one_le_exp_iff.mpr (by positivity)))

lemma frame_near {P P' : ClOp Λ k} (ht : T' * T = 1) (htt : T * T' = 1)
    (hp : P * P' = 1) (hpp : P' * P = 1)
    (hcomm : T * P = P * T)
    (hfar : ∀ X, IsFermSupportedOn R X → IsParityEven X → T * X = X * T)
    (hbound : ∀ c n X, IsFermSupportedOn (l1Ball Λ n c) X → IsParityEven X →
      ‖P * X * P'‖ ≤ C * Real.exp (ξ*n) * ‖X‖) :
    Frame R (T*P) (P'*T') C ξ := by
  have h' : T * P' = P' * T := by
    calc
      _ = P' * (P * T) * P' := by rw [← Matrix.mul_assoc, hpp, Matrix.one_mul]
      _ = _ := by rw [← hcomm, Matrix.mul_assoc, Matrix.mul_assoc T, hp, Matrix.mul_one]
  refine ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc T', ht, Matrix.one_mul, hpp],
    P, P', hp, hpp, ?_, hbound⟩
  intro X hs he
  rw [hcomm, Matrix.mul_assoc P T X, hfar X hs he]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T, h', Matrix.mul_assoc P', htt, Matrix.mul_one]

include hpath hi inside in
theorem amplitude (hC : 0 ≤ C) (hξ : 0 ≤ ξ) (hlam : 0 ≤ lam) (N : ℕ)
    {U Ω Ω₀ : ClOp Λ k} (hu : IsUnitaryMat U) (hf : Frame R T T' C ξ)
    (hv : IsUnitaryMat (timeOrderedExp (D.generator 0) 0 1))
    (hΩ : Ω = timeOrderedExp (D.generator 0) 0 1 * Ω₀ *
      (timeOrderedExp (D.generator (1/2)) 0 1)ᴴ) :
    let U' := timeOrderedExp (D.truncated 0 N) 0 1
    let P := timeOrderedExp (D.truncated (1/2) N) 0 1
    CutAmplitude.hs (U * U' * Ω₀ * Pᴴ * Tᴴ - U * Ω * Tᴴ) ≤
      (Real.exp (D.truncCost 0 1 0 lam N + D.truncCost (1/2) C ξ lam N) - 1) *
        CutAmplitude.hs (U * Ω * Tᴴ) := by
  intro U' P
  obtain ⟨ht,Q,Q',hq,hq',heq,hb⟩ := hf
  have ht' : Tᴴ * T'ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, ht, Matrix.conjTranspose_one]
  let F' := timeOrderedExp (D.generator (1/2)) 1 0
  have hloc := exact_local K s D hpath hi inside (1/2) 1 0
  have hs := truncated_local K s D hpath hi inside (1/2) N 0 1
  have hratio := heq (P * F') (isFermSupportedOn_mul_cg hs hloc.1)
    (isParityEven_mul (D.truncated_evolution_even _ _ _ _) hloc.2)
  have hr := (D.gaussian_line_ratio (1/2) N hC hξ hlam hq hq' hb).1
  let W := timeOrderedExp (D.generator 0) 0 1
  have hw : Wᴴ = timeOrderedExp (D.generator 0) 1 0 := by
    calc Wᴴ = Wᴴ * (W * timeOrderedExp (D.generator 0) 1 0) := by
                rw [timeOrderedExp_mul_inv (D.continuous_generator 0) 0 1, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hv, Matrix.one_mul]
  refine CutAmplitude.parallel_cut_step hu ht' hv
    (timeOrderedExp_inv_mul (D.continuous_generator (1/2)) 0 1) hΩ ?_ ?_
  · rw [hw]; exact (D.gaussian_line_ratio_plain 0 N hlam).1
  · rw [← opNorm_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.conjTranspose_conjTranspose]
    rw [← Matrix.mul_assoc T, hratio]
    exact hr

/-- One old line acts with an exponential cost in the radius. -/
lemma old_line {α : Type*} (A : GaussianLineData Λ k r J α) (z : ℝ) (N : ℕ)
    (c : Site) (n : ℕ) (X : ClOp Λ k) (hs : IsFermSupportedOn (l1Ball Λ n c) X)
    (he : IsParityEven X) :
    let M := A.intervalCost z 0
    let W := A.intervalCost z (2*M)
    let F := A.truncated z N
    ‖timeOrderedExp F 0 1 * X * timeOrderedExp F 1 0‖ ≤
      Real.exp (2*M + 2*W) * Real.exp (2*M*n) * ‖X‖ := by
  intro M W F
  have hM := A.intervalCost_nonneg z 0
  have hb := (A.levelTerms c z (Finset.range (N+1))).line_conjugation_bound hM
    (A.interval_moment _ _ _ le_rfl)
    (A.interval_moment _ _ _ (mul_nonneg zero_le_two hM)) le_rfl zero_le_one le_rfl hs he
  rw [A.levelTerms_full, sub_zero, mul_one] at hb
  rw [← Real.exp_add, show 2*M + 2*W + 2*M*n = 2*((n : ℝ)+1)*M + 2*W by ring]
  exact hb

include hi in
theorem axis_step (v : Bool) (a : ℤ)
    (hs : ∀ X ∈ AxisCut.labels K v a, X ⊆ R)
    (hC : 0 ≤ C) (hξ : 0 ≤ ξ) (hlam : 0 ≤ lam) (N : ℕ)
    {U : ClOp Λ k} (hu : IsUnitaryMat U) (hf : Frame R T T' C ξ) :
    let A := AxisCut.data K v a
    let U' := timeOrderedExp (A.truncated 0 N) 0 1
    let P := timeOrderedExp (A.truncated (1/2) N) 0 1
    let Ω := fun X : ClOp Λ k => matExp ((-(1/2 : ℝ) : ℂ) • X)
    CutAmplitude.hs (U * U' * Ω (AxisCut.cut K v a).H * Pᴴ * Tᴴ - U * Ω K.H * Tᴴ) ≤
      (Real.exp (A.truncCost 0 1 0 lam N + A.truncCost (1/2) C ξ lam N) - 1) *
        CutAmplitude.hs (U * Ω K.H * Tᴴ) := by
  rw [AxisCut.cut_H]
  obtain ⟨hv, _, _, _, _, hΩ⟩ := wholeTermCut_thermal K (AxisCut.labels K v a)
    (AxisCut.sub K v a) (AxisCut.nonzero K v a) AxisCut.center (AxisCut.centered K v a)
    (AxisCut.lines r v a) (AxisCut.on_line K v a)
  exact amplitude K (AxisCut.labels K v a) (AxisCut.data K v a) (fun _ => rfl) hi
    (fun X hx => isFermSupportedOn_mono (hs X hx) (K.h_supp X)) hC hξ hlam N hu hf hv hΩ

end ActiveRegion

end PerturbedThermalTriviality
