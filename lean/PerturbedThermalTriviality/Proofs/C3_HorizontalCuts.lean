-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_HorizontalFrame

/-!
# Horizontal approximation on every accepted word

Each active window removes its whole crossing terms. The comparison
includes the vertical branch frame on both sides. Its scalar mass
is restored only after the relative amplitude estimate.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered.Schedule

open Edge CutAmplitude StripCuts PhysicalCuts

variable {L H n w m k : ℕ} {J ℓ ε : ℝ} {P : Scale} (S : Schedule P J ℓ L H n w m)
  (h : Edge n w → Fin m) (K : LocalEvenFermHam (openSquare L) k P.r J)
  (s f : Finset (Label n w m))

noncomputable def rotation (I : Finset (Edge n w)) :=
  fermCircuitUnitary (S.blocks K) * S.rows h K 0 I

noncomputable def input (I : Finset (Edge n w)) :=
  S.rotation h K I * thermal (S.cutSystem h K I).H

noncomputable def amp (I : Finset (Edge n w)) :=
  S.input h K I * (S.right h K s f I)ᴴ

lemma rotation_unitary (I : Finset (Edge n w)) :
    IsUnitaryMat (S.rotation h K I) :=
  isUnitaryMat_mul (fermCircuitUnitary_isUnitary _) (S.rows_unitary h K I)

lemma rotation_add {I : Finset (Edge n w)} {e : Edge n w} (he : e ∉ I) :
    S.rotation h K (Insert.insert e I) = S.rotation h K I * S.rowFactor h K e 0 := by
  rw [rotation,S.add_row h K 0 he,← Matrix.mul_assoc]; rfl

lemma right_add {I : Finset (Edge n w)} {e : Edge n w} (he : e ∉ I) :
    S.right h K s f (Insert.insert e I) = S.right h K s f I * S.rowFactor h K e (1/2) := by
  rw [right,S.add_row h K _ he,← Matrix.mul_assoc]; rfl

lemma initial_amp : S.amp h K s f ∅ =
    S.outer K * (S.totalFrame K s f)ᴴ := by
  simp only [amp,input,rotation,right,S.cuts_start,rows,LegProduct.prod,
    Finset.toList_empty,List.foldr_nil,Matrix.mul_one]
  rfl

lemma cost_bound (e : Edge n w) (hε : 0 < ε) (hε' : ε < 1/2)
    (hlog : ℓ = Real.log (100 * ((openSquare L).card : ℝ) / ε))
    (hbig : P.horizontalStart J ≤ ℓ) :
    let A := S.rowData h K e
    let b := P.horizontalCost
    let N := ⌈P.cutoff*ℓ⌉₊
    A.truncCost 0 1 0 1 N + A.truncCost (1/2) b.C b.rate 1 N ≤ Real.exp (-ℓ) := by
  intro A b N
  have hc (X : Finset Site) (hx : X ∈ A.seeds) : A.center X ∈ openSquare L :=
    Finset.mem_powerset.mp (S.row_sub h K e hx) (S.row_center h K e X hx)
  have hN : 3*ℓ ≤ N := (mul_le_mul_of_nonneg_right S.depth
    (zero_le_one.trans S.scale)).trans (Nat.le_ceil _)
  exact (pair_bound A rfl hc (S.row_moment h K e) b.hc b.rate N).trans
    (scale_bound S.count.1 hε hε' hlog hbig hN)

lemma step (e : Edge n w) (hε : 0 < ε) (hε' : ε < 1/2)
    (hlog : ℓ = Real.log (100 * ((openSquare L).card : ℝ) / ε))
    (hbig : P.horizontalStart J ≤ ℓ) :
    let I := done n w (index e)
    hs (S.amp h K s f (Insert.insert e I) - S.amp h K s f I) ≤
      (Real.exp (Real.exp (-ℓ)) - 1) * hs (S.amp h K s f I) := by
  intro I
  have he : e ∉ I := fun hx => (lt_irrefl _) (Finset.mem_filter.mp hx).2
  have hb := S.row_step h K e (S.rotation_unitary h K I) (b := P.horizontalCost)
    (S.horizontal_frame h K s f e)
  have hc := S.cost_bound h K e hε hε' hlog hbig
  have ht := hb.trans (mul_le_mul_of_nonneg_right (sub_le_sub (Real.exp_le_exp.mpr hc) (le_refl 1)) (hs_nonneg _))
  rw [amp, input, S.rotation_add h K he, S.right_add h K s f he,
    Matrix.conjTranspose_mul, ← Matrix.mul_assoc _ _ (S.right h K s f I)ᴴ]
  exact ht

theorem horizontal_sum (hε : 0 < ε) (hε' : ε < 1/2)
    (hlog : ℓ = Real.log (100 * ((openSquare L).card : ℝ) / ε))
    (hbig : P.horizontalStart J ≤ ℓ) :
    hs (S.amp h K s f (windows n w) - S.amp h K s f ∅) ≤
      ε / 32 * hs (S.amp h K s f ∅) := by
  let X := fun t => S.amp h K s f (done n w t)
  have hh (t : ℕ) (_ : t < w*n) :
      hs (X (t+1) - X t) ≤ (Real.exp (Real.exp (-ℓ)) - 1) * hs (X t) := by
    unfold X
    by_cases ht : ∃ e ∈ windows n w, index e = t
    · obtain ⟨e,he,rfl⟩ := ht
      rw [Edge.insert he]
      exact S.step h K s f e hε hε' hlog hbig
    · rw [Edge.skip ht,sub_self,show hs (0 : ClOp (openSquare L) k) = 0 by simp [hs,vecNorm]]
      exact mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (Real.exp_pos _).le))
        (hs_nonneg _)
  have h₁ := amplitude_chain X (fun _ => Real.exp (-ℓ)) (w*n) (fun _ _ => (Real.exp_pos _).le) hh
  have h₂ := small_sum S.count.1 hε hε' hlog S.total_slots (fun _ => Real.exp (-ℓ))
    (fun _ _ => le_rfl)
  have hh' := h₁.trans (mul_le_mul_of_nonneg_right (h₂.trans (show ε/50 ≤ ε/32 by linarith)) (hs_nonneg _))
  unfold X at hh'
  rwa [Edge.last,Edge.first] at hh'

noncomputable def middle :=
  (S.rows h K (1/2) (windows n w))ᴴ * S.weight K s f * S.rows h K (1/2) (windows n w)

noncomputable def output :=
  congruence (S.input h K (windows n w)) (S.middle h K s f)

theorem horizontal (hε : 0 < ε) (hε' : ε < 1/2)
    (hlog : ℓ = Real.log (100 * ((openSquare L).card : ℝ) / ε))
    (hbig : P.horizontalStart J ≤ ℓ) :
    Accurate ε (congruence (S.outer K) (S.weight K s f))
      (S.output h K s f) := by
  have hh := S.horizontal_sum h K s f hε hε' hlog hbig
  rw [S.initial_amp] at hh
  refine weighted (S.scalar_nonneg K s f) (S.gram K s f)
    (U := S.right h K s f (windows n w)) ?_ hh
  simp only [middle,S.gram,right,Matrix.conjTranspose_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc]

/-- The remaining construction begins with the horizontal factors,
the vertical word and the thermal root after all grid cuts. -/
def Thin (ε p bound : ℝ) : Prop :=
  ∃ tiles : Finset Site, tiles.card ≤ (openSquare L).card ∧
    ∀ s f : Finset (Label n w m), Disjoint s f → s ∪ f = Finset.univ →
      ∀ h : Edge n w → Fin m,
        (∀ a ∈ windows n w, (a.1.castSucc,a.2,h a) ∈ s ∧ (a.1.succ,a.2,h a) ∈ s) →
        Thinning tiles p bound (fun _ => 8)
          (fun U => ¬ DefectTree.largeCluster tiles 4 (DefectTree.cutoff (openSquare L).card ε) U)
          (S.output h K s f)

theorem of_thin {p bound : ℝ} (hε : 0 < ε) (hε' : ε < 1/2)
    (hlog : ℓ = Real.log (100 * ((openSquare L).card : ℝ) / ε))
    (hbig : P.horizontalStart J ≤ ℓ) (ht : S.Thin K ε p bound) :
    S.Continuation K ε p bound := by
  obtain ⟨tiles,hcard,hf⟩ := ht
  refine ⟨tiles,hcard,?_⟩
  intro s f hs hu h hh
  exact ⟨_,S.horizontal h K s f hε hε' hlog hbig,hf s f hs hu h hh⟩

end Staggered.Schedule

open Staggered in
/-- Uniform open input for the thinning stages and the retained
resources after the two physical cut schedules. -/
def ThinningConstruction : Prop :=
  ∀ (k r : ℕ) (β J : ℝ), 1 ≤ k → ∀ (hβ : 0 < β) (hJ : 0 ≤ J),
    ∃ a₀ cMax qMax : ℝ, 0 < a₀ ∧ 0 < cMax ∧ 0 < qMax ∧
    ∀ a c₀ q : ℝ, a₀ ≤ a → 0 < c₀ → c₀ ≤ cMax →
      0 ≤ q → q ≤ qMax → q ≤ 1 / 307328 →
      ∀ hA : 0 < a,
      let P := physicalScale r (mul_nonneg hβ.le hJ) hA
      ∃ (e : ℕ) (C ℓ₀ : ℝ), 0 < C ∧
        ∀ (L : ℕ) (ε : ℝ) (sys : LocalEvenFermHam (openSquare L) k r J),
          0 < L → 0 < ε → ε < 1 / 2 → TileContactInput sys β a c₀ q ε P.degree →
          let ℓ := Real.log (100 * ((openSquare L).card : ℝ) / ε)
          max 32 ℓ₀ ≤ ℓ → 4 * ⌈ℓ ^ P.degree⌉₊ < L →
          ∀ {n w m : ℕ} (S : Schedule P (β*J) ℓ L ⌈ℓ ^ P.degree⌉₊ n w m),
            S.Thin (StripCuts.scaled sys hβ) ε (2 * max q (ℓ ^ 4)⁻¹) (C * ℓ ^ e)

open Staggered in
theorem horizontal_of_thinning (h : ThinningConstruction) : HorizontalConstruction := by
  intro k r β J hk hβ hJ
  obtain ⟨a₀,cMax,qMax,ha₀,hc,hq,h⟩ := h k r β J hk hβ hJ
  refine ⟨a₀,cMax,qMax,ha₀,hc,hq,?_⟩
  intro a c₀ q ha hc₀ hc' hq₀ hq' hqsmall hA P
  obtain ⟨e,C,ℓ₀,hC,hwork⟩ := h a c₀ q ha hc₀ hc' hq₀ hq' hqsmall hA
  refine ⟨e,C,max ℓ₀ (P.horizontalStart (β*J)),hC,?_⟩
  intro L ε sys hL hε hε' ht ℓ hℓ hbig n w m S
  have hstart : P.horizontalStart (β*J) ≤ ℓ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hℓ)
  have hs : max 32 ℓ₀ ≤ ℓ := (max_le_max le_rfl (le_max_left _ _)).trans hℓ
  exact S.of_thin (StripCuts.scaled sys hβ) hε hε' rfl hstart
    (hwork L ε sys hL hε hε' ht hs hbig S)

end PerturbedThermalTriviality
