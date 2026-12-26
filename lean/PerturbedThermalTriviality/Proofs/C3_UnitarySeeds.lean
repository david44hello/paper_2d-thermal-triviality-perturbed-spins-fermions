-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_IndexedEvolution

/-!
# The Hermitian generators of the unshifted cut rotations

Index a term by its seam and its seed. The associated support is
the clipped ball at the actual shell cutoff.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace IndexedEvolution

open Classical

variable {Λ : Finset Site} {k r : ℕ} {J : ℝ} {α γ : Type} [Fintype γ]
  (A : γ → GaussianLineData Λ k r J α)
  (hv : ∀ i, ∀ X ∈ (A i).seeds, ((A i).V X).IsHermitian)
  (N : ℕ)

noncomputable def term (i : γ) (X : α) (s : ℝ) :=
  carCondExp (qbpBall Λ ((A i).center X) r N) (qbpAverage 0 ((A i).H s) ((A i).V X))

lemma average_eq {H V : ClOp Λ k} :
    qbpAverage 0 H V = -Complex.I • qbpGenerator 0 H V := by
  rw [qbpGenerator,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

omit [Fintype γ] in
lemma term_props (i : γ) {X : α} (hx : X ∈ (A i).seeds) (s : ℝ) :
    IsParityEven (term A N i X s) ∧
    IsFermSupportedOn (qbpBall Λ ((A i).center X) r N) (term A N i X s) ∧
    (((A i).V X).IsHermitian → (term A N i X s).IsHermitian) ∧
    opNorm (term A N i X s) ≤ qbpMoment 0 0 * opNorm ((A i).V X) := by
  have he : IsParityEven (qbpAverage 0 ((A i).H s) ((A i).V X)) := by
    rw [average_eq]
    exact isParityEven_smul _ (qbpGenerator_isParityEven _ ((A i).herm s)
      ((A i).even s) ((A i).seed_even X hx))
  obtain ⟨_,he',hs,hh,hn,_⟩ := lemma_C_2_part2_carCondExp
    (qbpBall Λ ((A i).center X) r N) Λ Λ _ he
  refine ⟨he',hs,fun h => hh (qbpAverage_zero_isHermitian ((A i).herm s) h),hn.trans ?_⟩
  rw [average_eq,opNorm,norm_smul,norm_neg,Complex.norm_I,one_mul]
  exact qbpGenerator_norm ((A i).herm s) _ _

noncomputable def bundle (hv : ∀ i, ∀ X ∈ (A i).seeds, ((A i).V X).IsHermitian)
    (N : ℕ) : Family Λ k (Σ _i : γ, α) where
  labels := Finset.univ.sigma fun i => (A i).seeds
  region := fun p => qbpBall Λ ((A p.1).center p.2) r N
  gen := fun p => term A N p.1 p.2
  weight := fun p => qbpMoment 0 0 * opNorm ((A p.1).V p.2)
  sub := fun _ _ => Finset.filter_subset _ _
  cont := fun p _ =>
    (carCondExpCLM Λ k (qbpBall Λ ((A p.1).center p.2) r N)).continuous.comp
      (continuous_qbpAverage 0 (A p.1).cont (A p.1).herm ((A p.1).V p.2))
  herm := fun p hp s => (term_props A N p.1 (Finset.mem_sigma.mp hp).2 s).2.2.1
    (hv _ _ (Finset.mem_sigma.mp hp).2)
  even := fun p hp s => (term_props A N p.1 (Finset.mem_sigma.mp hp).2 s).1
  supp := fun p hp s => (term_props A N p.1 (Finset.mem_sigma.mp hp).2 s).2.1
  nonneg := fun _ _ => mul_nonneg (qbpMoment_nonneg _ _) (opNorm_nonneg _)
  bound := fun p hp s _ => (term_props A N p.1 (Finset.mem_sigma.mp hp).2 s).2.2.2

lemma bundle_sum (s : ℝ) :
    Complex.I • (∑ p ∈ (bundle A hv N).labels, (bundle A hv N).gen p s) =
      ∑ i, (A i).truncated 0 N s := by
  simp only [bundle,Finset.sum_sigma,Finset.smul_sum,term,← carCondExp_smul_complex,
    GaussianLineData.truncated,qbpGenerator]

lemma bundle_diam (p : Σ _i : γ, α) :
    l1Diam ((bundle A hv N).region p) ≤ 2 * VerticalSeam.radius r N := by
  apply l1Diam_le_iff.mpr
  intro x hx y hy
  let c := (A p.1).center p.2
  have h₁ : l1Dist c x ≤ VerticalSeam.radius r N := (Finset.mem_filter.mp hx).2
  have h₂ : l1Dist c y ≤ VerticalSeam.radius r N := (Finset.mem_filter.mp hy).2
  rw [l1Dist_symm c x] at h₁
  exact (l1Dist_triangle x c y).trans (by omega)

lemma bundle_total :
    ∑ p ∈ (bundle A hv N).labels, (bundle A hv N).weight p =
      qbpMoment 0 0 * ∑ i, (A i).totalStrength := by
  simp only [bundle,Finset.sum_sigma,GaussianLineData.totalStrength,Finset.mul_sum]

lemma bundle_site (R : γ → Finset Site)
    (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hr : ∀ i, ∀ a ∈ (A i).seeds, qbpBall Λ ((A i).center a) r N ⊆ R i)
    (hc : ∀ i, ∀ a ∈ (A i).seeds, (A i).center a ∈ Λ)
    (hj : ∀ i, (A i).strength = J) (hJ : 0 ≤ J) (x : Site) :
    let B := bundle A hv N
    ∑ p ∈ B.labels.filter (fun p => x ∈ B.region p), B.weight p ≤
      (((2*VerticalSeam.radius r N+1)^2 : ℕ):ℝ) * (qbpMoment 0 0 * J) := by
  intro B
  let I := B.labels.filter fun p => x ∈ B.region p
  let c := fun p : Σ _i : γ, α => (A p.1).center p.2
  let U := l1Ball Λ (VerticalSeam.radius r N) x
  have hi (p) (hp : p ∈ I) : p.2 ∈ (A p.1).seeds ∧ x ∈ R p.1 ∧ c p ∈ U := by
    obtain ⟨hl,hx⟩ := Finset.mem_filter.mp hp
    have ha : p.2 ∈ (A p.1).seeds := (Finset.mem_sigma.mp hl).2
    refine ⟨ha,hr _ _ ha hx,Finset.mem_filter.mpr ⟨hc _ _ ha,?_⟩⟩
    rw [l1Dist_symm]
    exact (Finset.mem_filter.mp hx).2
  have hw := mul_nonneg (qbpMoment_nonneg 0 0) hJ
  have hf (y : Site) : ∑ p ∈ I.filter (fun p => c p = y), B.weight p ≤ qbpMoment 0 0 * J := by
    rcases I.eq_empty_or_nonempty with he|⟨p,hp⟩
    · simpa [he] using hw
    let i := p.1
    let T := (A i).seeds.filter fun a => (A i).center a = y
    let g := fun a : α => (Sigma.mk i a : Σ _i : γ, α)
    have hs : I.filter (fun p => c p = y) ⊆ T.image g := by
      rintro ⟨j,a⟩ hh
      obtain ⟨hmem,hy⟩ := Finset.mem_filter.mp hh
      obtain ⟨ha,hx,_⟩ := hi _ hmem
      have hji : j = i := by
        by_contra hn
        exact Finset.disjoint_left.mp (hd j i hn) hx (hi p hp).2.1
      subst j
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hy⟩,rfl⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hs ?_).trans ?_
    · intro q hq _
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
      exact mul_nonneg (qbpMoment_nonneg _ _) (opNorm_nonneg _)
    · have hinj : Function.Injective g := by intro a b h; simpa [g] using h
      rw [Finset.sum_image hinj.injOn]
      change ∑ a ∈ T, qbpMoment 0 0 * opNorm ((A i).V a) ≤ _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (((A i).site y).trans_eq (hj i)) (qbpMoment_nonneg _ _)
  change ∑ p ∈ I, B.weight p ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := U) (fun p hp => (hi p hp).2.2)]
  refine (Finset.sum_le_sum (g := fun _ => qbpMoment 0 0 * J) (fun y _ => hf y)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_l1Ball_le Λ _ x) hw

end IndexedEvolution

end PerturbedThermalTriviality
