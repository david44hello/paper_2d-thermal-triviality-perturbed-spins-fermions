-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_RetainedLeaf

/-!
# Adding auxiliary modes to a physical operator

The physical modes occupy the first positions at every site. Conjugating
by the fermionic permutation sign identifies their ordered monomials with
the ordinary tensor product with identity in the separated basis.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace ModeLift

variable {Λ T : Finset Site} {k : ℕ} (a : ℕ)

noncomputable def tensor (X : ClOp Λ k) : ClOp Λ (k+a) :=
  fun i j => if splitFockAnc i = splitFockAnc j then X (splitFockSys i) (splitFockSys j) else 0

lemma tensor_mul (X Y : ClOp Λ k) : tensor a (X * Y) = tensor a X * tensor a Y := by
  ext i j
  rw [Matrix.mul_apply,← (fockAncEquiv Λ k a).symm.sum_comp,Fintype.sum_prod_type]
  have hh (σ : FockBasis Λ k) :
      ∑ τ : FockBasis Λ a, tensor a X i ((fockAncEquiv Λ k a).symm (σ,τ)) *
        tensor a Y ((fockAncEquiv Λ k a).symm (σ,τ)) j =
      if splitFockAnc i = splitFockAnc j then X (splitFockSys i) σ * Y σ (splitFockSys j)
      else 0 := by
    rw [Finset.sum_eq_single (splitFockAnc i)]
    · simp [tensor]
    · intro τ _ hn; simp [tensor,Ne.symm hn]
    · simp
  simp_rw [hh]
  by_cases he : splitFockAnc i = splitFockAnc j <;> simp [tensor,he,Matrix.mul_apply]

lemma swap_sq (Λ : Finset Site) (k : ℕ) :
    jwAncDecoupleMat Λ k a * jwAncDecoupleMat Λ k a = 1 := by
  ext i j
  simp only [jwAncDecoupleMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply,jwAncDecoupleSign_sq]

lemma swap_adj (Λ : Finset Site) (k : ℕ) : (jwAncDecoupleMat Λ k a)ᴴ = jwAncDecoupleMat Λ k a := by
  ext i j
  by_cases he : i = j
  · subst j; simp [jwAncDecoupleMat,jwAncDecoupleSign_conj]
  · simp [jwAncDecoupleMat,he,Ne.symm he]

noncomputable def lift : ClOp Λ k →ₗ[ℂ] ClOp Λ (k+a) where
  toFun X := jwAncDecoupleMat Λ k a * tensor a X * jwAncDecoupleMat Λ k a
  map_add' X Y := by
    have h : tensor a (X+Y) = tensor a X + tensor a Y := by
      ext i j; simp only [tensor,Matrix.add_apply]; split <;> simp
    rw [h,Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by
    have h : tensor a (c • X) = c • tensor a X := by
      ext i j; simp only [tensor,Matrix.smul_apply]; split <;> simp
    rw [h,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

lemma lift_mul (X Y : ClOp Λ k) : lift a (X * Y) = lift a X * lift a Y := by
  simp only [lift,LinearMap.coe_mk,AddHom.coe_mk,tensor_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (jwAncDecoupleMat _ _ _) (jwAncDecoupleMat _ _ _),
    swap_sq,Matrix.one_mul]

lemma lift_adj (X : ClOp Λ k) : lift a Xᴴ = (lift a X)ᴴ := by
  have he : tensor a Xᴴ = (tensor a X)ᴴ := by
    ext i j
    by_cases hi : splitFockAnc i = splitFockAnc j
    · simp [tensor,hi]
    · simp [tensor,hi,Ne.symm hi]
  simp only [lift,LinearMap.coe_mk,AddHom.coe_mk,he,Matrix.conjTranspose_mul,swap_adj,
    Matrix.mul_assoc]

lemma lift_basis (I : Finset (MajoranaIdx Λ k)) :
    lift a (majoranaMonomial I) = majoranaMonomial (liftAncModes (anc := a) I) := by
  have he : tensor a (majoranaMonomial I) = jwAncDecoupleMat Λ k a *
      majoranaMonomial (liftAncModes I) * jwAncDecoupleMat Λ k a :=
    Matrix.ext fun i j => (jwAncDecoupleMat_conj_monomial I i j).symm
  simp only [lift,LinearMap.coe_mk,AddHom.coe_mk,he,Matrix.mul_assoc,swap_sq,Matrix.mul_one]
  rw [← Matrix.mul_assoc,swap_sq,Matrix.one_mul]

lemma lift_one : lift a (1 : ClOp Λ k) = 1 := by
  simpa [majoranaMonomial,majoranaOrderedList,liftAncModes] using
    lift_basis a (∅ : Finset (MajoranaIdx Λ k))

lemma lift_unitary {X : ClOp Λ k} (hx : IsUnitaryMat X) : IsUnitaryMat (lift a X) := by
  rw [IsUnitaryMat,← lift_adj,← lift_mul,hx,lift_one]

lemma inj : Function.Injective (liftAncMode (Λ := Λ) (k₀ := k) (anc := a)) := by
  rintro ⟨⟨x,i⟩,b⟩ ⟨⟨y,j⟩,c⟩ he
  simp only [liftAncMode,Prod.mk.injEq] at he
  exact Prod.ext (Prod.ext he.1.1 (Fin.ext (congrArg (Fin.val (n := k+a)) he.1.2))) he.2

lemma lift_parity (X : ClOp Λ k) :
    lift a (parityOp * X * parityOp) = parityOp * lift a X * parityOp := by
  rw [clOp_monomial_expansion X]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,map_smul,map_sum,
    parityOp_conj_monomial,lift_basis,liftAncModes,Finset.card_image_of_injective _ (inj a)]

lemma lift_even {X : ClOp Λ k} (he : IsParityEven X) : IsParityEven (lift a X) := by
  have hh := lift_parity a X
  rw [he,Matrix.mul_assoc,parityOp_sq_local,Matrix.mul_one] at hh
  exact (show parityOp * lift a X = lift a X * parityOp by
    conv_rhs => rw [hh,Matrix.mul_assoc,parityOp_sq_local,Matrix.mul_one])

lemma lift_support {X : ClOp Λ k} (hx : IsFermSupportedOn T X) :
    IsFermSupportedOn T (lift a X) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro Y hy
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    rw [lift_basis]
    apply Submodule.subset_span
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_,Finset.mem_powerset.mpr (by
      intro b hb
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hI hi)).2⟩),rfl⟩)
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro X Y _ _ hX hY; rw [map_add]; exact Submodule.add_mem _ hX hY
  · intro c X _ hX; rw [map_smul]; exact Submodule.smul_mem _ _ hX

lemma lift_embed (ht : T ⊆ Λ) (X : ClOp T k) :
    lift a (embedFerm ht X) = embedFerm ht (lift a X) := by
  rw [clOp_monomial_expansion X]
  simp only [map_smul,map_sum,embedFerm_smul,embedFerm_sum,lift_basis,embedFerm_majoranaMonomial]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro I _
  rw [liftAncModes,liftModes,liftModes,liftAncModes,Finset.image_image,Finset.image_image]
  rfl

lemma lift_prod {α : Type*} (f : α → ClOp Λ k) (l : List α) :
    lift a (LegProduct.prod f l) = LegProduct.prod (fun i => lift a (f i)) l := by
  induction l with
  | nil => exact lift_one a
  | cons i l ih =>
    change lift a (f i * LegProduct.prod f l) = _
    rw [lift_mul,ih];rfl

lemma lift_positive {X : ClOp Λ k} (hx : X.PosSemidef) : (lift a X).PosSemidef := by
  have he : X = (CFC.sqrt X)ᴴ * CFC.sqrt X := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self _ hx.nonneg]
  rw [he,lift_mul,lift_adj]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma lift_filter {X : ClOp Λ k} (hx : X.IsHermitian) :
    (lift a X).IsHermitian ∧ opNorm (lift a X - 1) ≤ opNorm (X-1) := by
  have hh : (lift a X).IsHermitian := by rw [Matrix.IsHermitian,← lift_adj,hx.eq]
  refine ⟨hh,opNorm_le_of_hermitian_loewner (hh.sub Matrix.isHermitian_one) (opNorm_nonneg _) ?_ ?_⟩
  · have h := lift_positive a (show Matrix.PosSemidef _ from
      (hermitian_loewner_bounds (hx.sub Matrix.isHermitian_one)).1)
    rwa [map_sub,map_sub,map_smul,lift_one] at h
  · have h := lift_positive a (show Matrix.PosSemidef _ from
      (hermitian_loewner_bounds (hx.sub Matrix.isHermitian_one)).2)
    rwa [map_sub,map_sub,map_smul,lift_one] at h

noncomputable def layer (A : FermCircuitLayer Λ k) : FermCircuitLayer Λ (k+a) where
  diamBound := A.diamBound
  gates := A.gates.map fun g => (g.1,lift a g.2)
  hDisj := by rw [List.pairwise_map]; exact A.hDisj
  hSub := by
    intro g hg
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
    exact A.hSub e he
  hDiam := by
    intro g hg
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
    exact A.hDiam e he
  hSupp := by
    intro g hg
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
    exact lift_support a (A.hSupp e he)
  hEven := by
    intro g hg
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
    exact lift_even a (A.hEven e he)
  hUnit := by
    intro g hg
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
    exact lift_unitary a (A.hUnit e he)

lemma layer_eq (A : FermCircuitLayer Λ k) :
    (layer a A).unitary = lift a A.unitary := by
  simp only [FermCircuitLayer.unitary,layer,List.foldr_map]
  exact (lift_prod a Prod.snd A.gates).symm

theorem circuit (l : List (FermCircuitLayer Λ k)) :
    fermCircuitRange (l.map (layer a)) = fermCircuitRange l ∧
    fermCircuitUnitary (l.map (layer a)) = lift a (fermCircuitUnitary l) := by
  constructor
  · rw [fermCircuitRange,fermCircuitRange,List.map_map];rfl
  · simp only [fermCircuitUnitary,List.foldr_map,layer_eq]
    exact (lift_prod a FermCircuitLayer.unitary l).symm

end ModeLift

end PerturbedThermalTriviality
