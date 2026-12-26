-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_CoreCompression
public import PerturbedThermalTriviality.Proofs.C4_TileInstrument

/-!
# A parity-preserving gate on the doubled tile

Use a pure resource on the core itself. Compressing the lifted
operator against that resource reproduces the Gram of the stack.
The graded extension therefore acts on the actual doubled tile,
including the auxiliary modes of every collar site.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace ModeLift

open TileKraus LegProduct

variable {Λ B D : Finset Site} {k : ℕ} (hB : B ⊆ Λ) (hD : D ⊆ Λ)
  (hd : Disjoint B D) (ht : B ∪ D = Λ)

lemma normalized {X : ClOp D k} (hx : X.PosSemidef) (he : IsParityEven X)
    (hp : 0 < X.trace.re) :
    ∃ ρ : ClOp D k, IsDensityMat ρ ∧ IsParityEven ρ ∧ X = (X.trace.re : ℂ) • ρ := by
  have hn : (X.trace.re:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hc : (0:ℂ) ≤ (X.trace.re:ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact complex_ofReal_nonneg_b1 (inv_nonneg.mpr hp.le)
  refine ⟨_,⟨hx.smul hc,?_⟩,isParityEven_smul _ he,?_⟩
  · rw [Matrix.trace_smul,smul_eq_mul,← posSemidef_trace_eq_ofReal hx,
      inv_mul_cancel₀ (by rwa [posSemidef_trace_eq_ofReal hx])]
  · rw [smul_smul,mul_inv_cancel₀ hn,one_smul]

lemma purify {X : ClOp D k} (hx : X.PosSemidef) (he : IsParityEven X) :
    ∃ Q : ClOp D (k+k), IsDensityMat Q ∧ IsParityEven Q ∧ Q*Q = Q ∧
      X = (X.trace.re:ℂ) • fermPartialTraceAnc (anc := k) Q := by
  obtain ⟨ρ,hρ,hρe,hX⟩ : ∃ ρ : ClOp D k,
      IsDensityMat ρ ∧ IsParityEven ρ ∧ X = (X.trace.re:ℂ) • ρ := by
    rcases (posSemidef_trace_re_nonneg hx).eq_or_lt with h|h
    · obtain ⟨ρ,hd,he,_⟩ := normalized (Matrix.PosSemidef.one (n := FockBasis D k) (R := ℂ))
        isParityEven_one (posDef_trace_re_pos Matrix.PosDef.one)
      refine ⟨ρ,hd,he,?_⟩
      rw [← h,Complex.ofReal_zero,zero_smul]
      exact posSemidef_eq_zero_of_trace_re_eq_zero hx h.symm
    exact normalized hx he h
  obtain ⟨Q,hq,he',hi,ht⟩ := lemma_C_4_part3_even_purification ρ hρ hρe
  exact ⟨Q,hq,he',hi,by rw [ht];exact hX⟩

lemma extend_even {A G : ClOp Λ k} (ha : IsParityEven A) (hg : IsParityEven G)
    (he : Aᴴ * A = Gᴴ * G) :
    ∃ V, IsUnitaryMat V ∧ IsParityEven V ∧ V * A = G := by
  exact graded_gram_extension parityOp_isHermitian_local basisSign basisSign_star
    (by rw [← parity_diagonal];exact ha) (by rw [← parity_diagonal];exact hg) he

lemma gram_scale {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : 0 ≤ c)
    (Y : Matrix ι ι ℂ) :
    ((Real.sqrt c:ℂ) • Y)ᴴ * ((Real.sqrt c:ℂ) • Y) = (c:ℂ) • (Yᴴ * Y) := by
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.star_def,
    Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt hc]

include hd ht in
theorem core_gate {ω : ClOp D k} {F : ClOp Λ k} {A : ClOp B k}
    (hw : ω.PosSemidef) (hew : IsParityEven ω) (hf : IsParityEven F) (ha : IsParityEven A)
    (hg : Aᴴ*A = effect (BlockColumns.column hB hD) F ω)
    {Q : ClOp D (k+k)} (hq : IsDensityMat Q) (he : IsParityEven Q) (hp : Q*Q = Q)
    (hω : ω = (ω.trace.re:ℂ) • fermPartialTraceAnc (anc := k) Q) :
    ∃ V : ClOp Λ (k+k), IsUnitaryMat V ∧ IsParityEven V ∧
      V * (lift k (embedFerm hB A) * embedFerm hD Q) =
        (Real.sqrt ω.trace.re:ℂ) • (lift k F * embedFerm hD Q) := by
  let P := embedFerm hD Q
  let X := lift k (embedFerm hB A)
  have hP : P.IsHermitian := (embed_pos hD hq.1).isHermitian
  have hPP : P * P = P := by unfold P;rw [← embedFerm_mul,hp]
  have heP : IsParityEven P := embedFerm_isParityEven hD he
  have heX : IsParityEven X := lift_even _ (embedFerm_isParityEven hB ha)
  have hc : P * X = X * P := by
    unfold X
    rw [lift_embed]
    exact BlockColumns.even_commutes hB hd.symm (embedFerm_isFermSupportedOn hD Q) heP _
  refine extend_even (isParityEven_mul heX heP) (isParityEven_smul _
    (isParityEven_mul (lift_even _ hf) heP)) ?_
  rw [gram_scale (posSemidef_trace_re_nonneg hw),Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul,hP.eq]
  have hc' : P * Xᴴ = Xᴴ * P := by
    simpa only [Matrix.conjTranspose_mul,hP.eq] using (congrArg Matrix.conjTranspose hc.symm)
  have hh : P * Xᴴ * (X*P) = Xᴴ * X * P := by
    rw [hc',Matrix.mul_assoc,← Matrix.mul_assoc P,hc,Matrix.mul_assoc X,hPP,← Matrix.mul_assoc]
  rw [hh,Matrix.mul_assoc P,← Matrix.mul_assoc (lift k F)ᴴ,← Matrix.mul_assoc P,
    ← lift_adj k F,← lift_mul k Fᴴ F,compression hB hD hd ht hew hq he hp hω,
    ← BlockColumns.effect_as_trace hB hD hd ht F hew,← hg,embedFerm_mul,embedFerm_conjTranspose_ba,
    lift_mul,lift_adj]

lemma left_isometry {ι η : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
    {V : Matrix η ι ℂ} {U : Matrix η η ℂ} (hu : IsUnitaryMat U) (hv : Vᴴ * V = 1)
    (M G : Matrix ι ι ℂ) :
    (U * V * M * G)ᴴ * (U * V * M * G) = (M * G)ᴴ * (M * G) := by
  rw [Matrix.mul_assoc (U*V),Matrix.mul_assoc U,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc Vᴴ,hv,Matrix.one_mul]

include hd ht in
theorem clean_gate {j : ℕ} {arm : Fin j → Finset Site} {F : ClOp Λ k}
    {ω : ClOp D k} {η : ℝ} (hw : ω.PosSemidef) (hew : IsParityEven ω) (hf : IsParityEven F)
    (hclean : TileInstrument.Clean hB hD arm F ω η) :
    ∃ (G : Fin j → ClOp B k) (M : ClOp B k) (Q : ClOp D (k+k)) (V : ClOp Λ (k+k)),
      Local (fun i => B ∩ arm i) G ∧ M.IsHermitian ∧ IsParityEven M ∧ opNorm (M-1) ≤ η ∧
      IsDensityMat Q ∧ IsParityEven Q ∧ Q*Q = Q ∧
      ω = (ω.trace.re:ℂ) • fermPartialTraceAnc (anc := k) Q ∧
      IsUnitaryMat V ∧ IsParityEven V ∧
      V * (lift k (embedFerm hB (M * prod G (List.finRange j))) * embedFerm hD Q) =
        (Real.sqrt ω.trace.re:ℂ) • (lift k F * embedFerm hD Q) := by
  obtain ⟨g,M,U,_,hgl,hm,hem,hsmall,hu,_,hstack⟩ := hclean
  let G := fun i => CFC.sqrt (g i)
  let A := M * prod G (List.finRange j)
  have heA : IsParityEven A := isParityEven_mul hem (prod_local _ hgl _).2
  have hg : Aᴴ*A = effect (BlockColumns.column hB hD) F ω := by
    rw [← stack_gram _ _ hw,hstack,left_isometry hu (blankInclusion_isometry _)]
  obtain ⟨Q,hq,he,hp,hω⟩ := purify hw hew
  obtain ⟨V,hv,hev,hgate⟩ := core_gate hB hD hd ht hw hew hf heA hg hq he hp hω
  exact ⟨G,M,Q,V,hgl,hm.isHermitian,hem,hsmall,hq,he,hp,hω,hv,hev,hgate⟩

end ModeLift

end PerturbedThermalTriviality
