-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_GradedKraus

/-!
# Transport between an anchored tile and a translated tile

Translations preserve lexicographic order. The induced change of basis
therefore preserves Jordan-Wigner signs without a parity correction.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

def translateSite (u x : Site) : Site := (u.1 + x.1, u.2 + x.2)

def shiftedSites (u : Site) (S : Finset Site) : Finset Site := S.image (translateSite u)

def shiftedRect (u : Site) (Lx Ly : ℕ) : Finset Site := shiftedSites u (openRect Lx Ly)

namespace TileShift

variable (u : Site) {S T : Finset Site} {k : ℕ}

lemma injective : Function.Injective (translateSite u) := by
  intro x y h
  have := congrArg Prod.fst h
  have h' := congrArg Prod.snd h
  exact Prod.ext (add_left_cancel this) (add_left_cancel h')

lemma dist (x y : Site) : l1Dist (translateSite u x) (translateSite u y) = l1Dist x y := by
  simp [translateSite, l1Dist]

lemma strict (x y : Site) : siteLt (translateSite u x) (translateSite u y) ↔ siteLt x y := by
  simp [translateSite, siteLt]

lemma mem (x : Site) : translateSite u x ∈ shiftedSites u S ↔ x ∈ S := by
  simp [shiftedSites, Finset.mem_image, (injective u).eq_iff]

lemma subset (h : S ⊆ T) : shiftedSites u S ⊆ shiftedSites u T :=
  Finset.image_mono (translateSite u) h

lemma card (S : Finset Site) : (shiftedSites u S).card = S.card :=
  Finset.card_image_of_injective _ (injective u)

noncomputable def sites (u : Site) (S : Finset Site) : ↥S ≃ ↥(shiftedSites u S) :=
  Equiv.ofBijective (fun x => ⟨translateSite u x.1, (mem u _).mpr x.2⟩)
    ⟨fun _ _ h => Subtype.ext (injective u (congrArg Subtype.val h)), by
      intro y
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp y.2
      exact ⟨⟨x, hx⟩, Subtype.ext he⟩⟩

noncomputable def pairs (u : Site) (S : Finset Site) (k : ℕ) :
    FermPairIdx S k ≃ FermPairIdx (shiftedSites u S) k :=
  (sites u S).prodCongr (Equiv.refl _)

noncomputable def modes (u : Site) (S : Finset Site) (k : ℕ) :
    MajoranaIdx S k ≃ MajoranaIdx (shiftedSites u S) k :=
  (pairs u S k).prodCongr (Equiv.refl _)

noncomputable def fock (u : Site) (S : Finset Site) (k : ℕ) :
    FockBasis S k ≃ FockBasis (shiftedSites u S) k :=
  Equiv.arrowCongr (pairs u S k) (Equiv.refl Bool)

lemma pair_order (p q : FermPairIdx S k) :
    fermPairLt (pairs u S k p) (pairs u S k q) ↔ fermPairLt p q := by
  change (siteLt (translateSite u p.1.1) (translateSite u q.1.1) ∨
    (sites u S p.1 = sites u S q.1 ∧ p.2 < q.2)) ↔ _
  rw [strict, (sites u S).injective.eq_iff]
  rfl

lemma fock_apply (σ : FockBasis S k) (p : FermPairIdx S k) :
    fock u S k σ (pairs u S k p) = σ p := by
  change σ ((pairs u S k).symm (pairs u S k p)) = _
  rw [Equiv.symm_apply_apply]

lemma update (σ : FockBasis S k) (p : FermPairIdx S k) (b : Bool) :
    fock u S k (Function.update σ p b) =
      Function.update (fock u S k σ) (pairs u S k p) b := by
  funext q
  obtain ⟨r, rfl⟩ := (pairs u S k).surjective q
  rw [fock_apply]
  by_cases h : r = p
  · subst r; simp
  · have hne : pairs u S k r ≠ pairs u S k p := fun he => h ((pairs u S k).injective he)
    rw [Function.update_of_ne h, Function.update_of_ne hne, fock_apply]

lemma jw (σ : FockBasis S k) (p : FermPairIdx S k) :
    jwSign (pairs u S k p) (fock u S k σ) = jwSign p σ := by
  unfold jwSign
  rw [Finset.prod_filter, Finset.prod_filter, ← (pairs u S k).prod_comp]
  apply Finset.prod_congr rfl; intro q _
  simp only [pair_order, fock_apply]

noncomputable def pull (u : Site) (S : Finset Site) (X : ClOp (shiftedSites u S) k) : ClOp S k :=
  X.submatrix (fock u S k) (fock u S k)

lemma pull_majorana (i : MajoranaIdx S k) :
    pull u S (majorana (modes u S k i)) = majorana i := by
  ext σ τ
  change (if fock u S k τ = Function.update (fock u S k σ) (pairs u S k i.1)
      (!(fock u S k σ (pairs u S k i.1))) then
      if i.2 = 0 then jwSign (pairs u S k i.1) (fock u S k σ)
      else jwSign (pairs u S k i.1) (fock u S k σ) *
        (if fock u S k σ (pairs u S k i.1) then Complex.I else -Complex.I)
    else 0) = majorana i σ τ
  simp only [fock_apply, ← update, (fock u S k).injective.eq_iff, jw, majorana]

lemma pull_parity : pull u S (parityOp (k₀ := k)) = parityOp := by
  ext σ τ
  change parityOp (fock u S k σ) (fock u S k τ) = _
  simp only [parityOp, (fock u S k).injective.eq_iff]
  rw [← (pairs u S k).prod_comp]
  simp only [fock_apply]

lemma pull_mul (X Y : ClOp (shiftedSites u S) k) :
    pull u S (X * Y) = pull u S X * pull u S Y := by
  ext σ τ
  simp only [pull, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← (fock u S k).sum_comp]

lemma pull_even {X : ClOp (shiftedSites u S) k} (h : IsParityEven X) :
    IsParityEven (pull u S X) := by
  have he := congrArg (pull u S) h
  rwa [pull_mul, pull_mul, pull_parity] at he

lemma pull_norm_le (X : ClOp (shiftedSites u S) k) :
    opNorm (pull u S X) ≤ opNorm X :=
  opNorm_submatrix_le X (fock u S k).toEmbedding

noncomputable def push (u : Site) (S : Finset Site) (X : ClOp S k) : ClOp (shiftedSites u S) k :=
  X.submatrix (fock u S k).symm (fock u S k).symm

lemma pull_push (X : ClOp S k) : pull u S (push u S X) = X := by
  ext a b
  simp only [pull, push, Matrix.submatrix_apply, Equiv.symm_apply_apply]

lemma push_pull (X : ClOp (shiftedSites u S) k) : push u S (pull u S X) = X := by
  ext a b
  simp only [pull, push, Matrix.submatrix_apply, Equiv.apply_symm_apply]

lemma pull_injective : Function.Injective (pull (k := k) u S) :=
  Function.LeftInverse.injective (push_pull u)

lemma pull_norm (X : ClOp (shiftedSites u S) k) : opNorm (pull u S X) = opNorm X := by
  apply le_antisymm (pull_norm_le u X)
  calc
    opNorm X = opNorm (push u S (pull u S X)) := by rw [push_pull]
    _ ≤ _ := opNorm_submatrix_le (pull u S X) (fock u S k).symm.toEmbedding

lemma pull_one : pull u S (1 : ClOp (shiftedSites u S) k) = 1 := by
  ext a b
  simp only [pull, Matrix.submatrix_apply, Matrix.one_apply, (fock u S k).injective.eq_iff]

lemma pull_smul (z : ℂ) (X : ClOp (shiftedSites u S) k) :
    pull u S (z • X) = z • pull u S X := rfl

lemma pull_sum {ι : Type*} (s : Finset ι) (X : ι → ClOp (shiftedSites u S) k) :
    pull u S (∑ i ∈ s, X i) = ∑ i ∈ s, pull u S (X i) := by
  ext a b
  simp only [pull, Matrix.submatrix_apply, Matrix.sum_apply]

lemma pull_trace (X : ClOp (shiftedSites u S) k) : (pull u S X).trace = X.trace :=
  (fock u S k).sum_comp (fun a => X a a)

lemma pull_adjoint (X : ClOp (shiftedSites u S) k) : pull u S Xᴴ = (pull u S X)ᴴ := rfl

lemma pull_le (X Y : ClOp (shiftedSites u S) k) :
    loewnerLe (pull u S X) (pull u S Y) ↔ loewnerLe X Y :=
  Matrix.posSemidef_submatrix_equiv (M := Y - X) (fock u S k)

lemma push_even {X : ClOp S k} (hX : IsParityEven X) : IsParityEven (push u S X) := by
  apply pull_injective u
  rwa [pull_mul, pull_mul, pull_parity, pull_push]

lemma pull_gibbs (β : ℝ) (X : ClOp (shiftedSites u S) k) :
    pull u S (gibbsUnnorm β X) = gibbsUnnorm β (pull u S X) := by
  let e := Matrix.reindexAlgEquiv ℂ ℂ (fock u S k).symm
  have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) e he ((-β : ℂ) • X)
    (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)

/-- Local CAR inclusions commute with the translation on all monomials. -/
lemma pull_embed (h : S ⊆ T) (X : ClOp (shiftedSites u S) k) :
    pull u T (embedFerm (subset u h) X) = embedFerm h (pull u S X) := by
  have word (l : List (MajoranaIdx (shiftedSites u S) k)) :
      pull u T (embedFerm (subset u h) (l.foldr (fun i A => majorana i * A) 1)) =
        embedFerm h (pull u S (l.foldr (fun i A => majorana i * A) 1)) := by
    induction l with
    | nil => rw [List.foldr_nil, embedFerm_one, pull_one, pull_one, embedFerm_one]
    | cons i l ih =>
      obtain ⟨j, rfl⟩ := (modes u S k).surjective i
      have he : liftMode (subset u h) (modes u S k j) = modes u T k (liftMode h j) := rfl
      rw [List.foldr_cons, embedFerm_mul, embedFerm_majorana, he, pull_mul, pull_majorana,
        ih, pull_mul, pull_majorana, embedFerm_mul, embedFerm_majorana]
  rw [clOp_monomial_expansion X]
  simp only [embedFerm_smul, embedFerm_sum, pull_smul, pull_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro I _
  exact congrArg (fun Y : ClOp T k => ((majoranaMonomial I)ᴴ * X).trace • Y)
    (word (majoranaOrderedList I))

lemma pull_supported (h : S ⊆ T) {X : ClOp (shiftedSites u T) k}
    (hX : IsFermSupportedOn (shiftedSites u S) X) :
    IsFermSupportedOn S (pull u T X) := by
  rw [← embedFerm_restrictFermOp_ba (subset u h) hX, pull_embed]
  exact embedFerm_isFermSupportedOn h _

lemma pull_partial_trace (h : S ⊆ T) (X : ClOp (shiftedSites u T) k) :
    pull u S (fermPartialTrace (subset u h) X) = fermPartialTrace h (pull u T X) := by
  have test (B : ClOp S k) :
      (Bᴴ * pull u S (fermPartialTrace (subset u h) X)).trace =
        (Bᴴ * fermPartialTrace h (pull u T X)).trace := by
    rw [← TileKraus.trace_dual, ← pull_push u B, ← pull_adjoint,
      ← pull_mul, pull_trace, ← TileKraus.trace_dual, ← pull_embed,
      ← pull_adjoint, ← pull_mul, pull_trace]
  rw [clOp_monomial_expansion (pull u S (fermPartialTrace (subset u h) X)),
    clOp_monomial_expansion (fermPartialTrace h (pull u T X))]
  simp only [test]

lemma ball (x : Site) (r : ℕ) :
    l1Ball (shiftedSites u S) r (translateSite u x) = shiftedSites u (l1Ball S r x) := by
  ext y
  constructor
  · intro hy
    obtain ⟨h, hd⟩ := Finset.mem_filter.mp hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
    rw [dist] at hd
    exact (mem u z).mpr (Finset.mem_filter.mpr ⟨hz, hd⟩)
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h, hd⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨(mem u z).mpr h, by rwa [dist]⟩

variable {r : ℕ} {J lam : ℝ}

/-- Changing the origin translates the range condition and each perturbation
ball. There is no change in strength, coupling or number of modes. -/
noncomputable def anchored (sys : QuadraticMajoranaHam (shiftedSites u T) k r J lam) :
    QuadraticMajoranaHam T k r J lam where
  hk₀ := sys.hk₀
  hJ := sys.hJ
  hlam := sys.hlam
  A₀ := sys.A₀.submatrix (modes u T k) (modes u T k)
  hSkew := by
    ext a b
    exact congrArg (fun M => M (modes u T k a) (modes u T k b)) sys.hSkew
  hRange := by
    intro a b h
    apply sys.hRange
    change r < l1Dist (translateSite u a.1.1.1) (translateSite u b.1.1.1)
    rwa [dist]
  hNorm := (opNorm_submatrix_le (sys.A₀.map Complex.ofReal) (modes u T k).toEmbedding).trans sys.hNorm
  V_hat := fun x => pull u T (sys.V_hat (sites u T x))
  hV_herm := fun x => (sys.hV_herm (sites u T x)).submatrix _
  hV_even := fun x => pull_even u (sys.hV_even _)
  hV_supp := by
    intro x
    apply pull_supported u (S := l1Ball T r x.val) (Finset.filter_subset _ _)
    rw [← ball]
    exact sys.hV_supp (sites u T x)
  hV_norm := fun x => (pull_norm_le u _).trans (sys.hV_norm _)

lemma pull_H (sys : QuadraticMajoranaHam (shiftedSites u T) k r J lam) :
    pull u T sys.H = (anchored u sys).H := by
  change pull u T sys.H0 + pull u T sys.V = (anchored u sys).H0 + (anchored u sys).V
  congr 1
  · unfold QuadraticMajoranaHam.H0
    rw [pull_smul, ← (modes u T k).sum_comp, pull_sum]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [← (modes u T k).sum_comp, pull_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [pull_smul, pull_mul, pull_majorana, pull_majorana]
    rfl
  · unfold QuadraticMajoranaHam.V
    rw [← (sites u T).sum_comp, pull_sum]
    apply Finset.sum_congr rfl; intro x _
    rfl

variable {p : ℕ} {Ki : Fin p → Finset Site}

lemma union_eq (Ki : Fin p → Finset Site) :
    Finset.univ.biUnion (fun i => shiftedSites u (Ki i)) =
      shiftedSites u (Finset.univ.biUnion Ki) := by
  ext x
  simp only [shiftedSites, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, y, hy, rfl⟩
    exact ⟨y, ⟨i, hi, hy⟩, rfl⟩
  · rintro ⟨y, ⟨i, hi, hy⟩, rfl⟩
    exact ⟨i, hi, y, hy, rfl⟩

lemma pull_product (hKi : ∀ i, Ki i ⊆ S) (σ : (i : Fin p) → ClOp (Ki i) k) :
    pull u S (prodFermContacts (fun i => subset u (hKi i)) (fun i => push u (Ki i) (σ i))) =
      prodFermContacts hKi σ := by
  unfold prodFermContacts
  induction List.finRange p with
  | nil => exact pull_one u
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons, pull_mul, pull_embed, pull_push, ih]

/-- Transfer the same two bounds to the physical marginal. The union
in the target may be presented as a union of shifted strips. -/
theorem translate_contacts {K : Finset Site}
    (hKi : ∀ i, Ki i ⊆ S) (hST : S ⊆ T)
    (hK : K = shiftedSites u S) (hIK : ∀ i, shiftedSites u (Ki i) ⊆ K)
    (hKT : K ⊆ shiftedSites u T)
    (sys : QuadraticMajoranaHam (shiftedSites u T) k r J lam) (β δ : ℝ)
    (hanchor : ∃ σ : (i : Fin p) → ClOp (Ki i) k,
      (∀ i, (σ i).PosDef ∧ IsParityEven (σ i)) ∧
      loewnerLe (((1 - δ : ℝ) : ℂ) • prodFermContacts hKi σ)
        (fermPartialTrace hST (gibbsUnnorm β (anchored u sys).H)) ∧
      loewnerLe (fermPartialTrace hST (gibbsUnnorm β (anchored u sys).H))
        (((1 + δ : ℝ) : ℂ) • prodFermContacts hKi σ)) :
    ∃ σ : (i : Fin p) → ClOp (shiftedSites u (Ki i)) k,
      (∀ i, (σ i).PosDef ∧ IsParityEven (σ i)) ∧
      loewnerLe (((1 - δ : ℝ) : ℂ) • prodFermContacts hIK σ)
        (fermPartialTrace hKT (gibbsUnnorm β sys.H)) ∧
      loewnerLe (fermPartialTrace hKT (gibbsUnnorm β sys.H))
        (((1 + δ : ℝ) : ℂ) • prodFermContacts hIK σ) := by
  subst K
  obtain ⟨σ, hs, hlo, hhi⟩ := hanchor
  refine ⟨fun i => push u (Ki i) (σ i), fun i =>
    ⟨(hs i).1.submatrix (fock u (Ki i) k).symm.injective, push_even u (hs i).2⟩, ?_, ?_⟩
  · apply (pull_le u (S := S) _ _).mp
    rw [pull_smul, pull_product u hKi, pull_partial_trace u hST, pull_gibbs, pull_H]
    exact hlo
  · apply (pull_le u (S := S) _ _).mp
    rw [pull_smul, pull_product u hKi, pull_partial_trace u hST, pull_gibbs, pull_H]
    exact hhi

end TileShift
end PerturbedThermalTriviality
