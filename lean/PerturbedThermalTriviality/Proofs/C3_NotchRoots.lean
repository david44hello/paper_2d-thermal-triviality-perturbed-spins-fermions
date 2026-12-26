-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_NotchEvolution

/-!
# Product of notch roots and the core root

Only the core receives the empty-set term. Every other surviving
term belongs to exactly one piece. Thus this factorization introduces
no new scalar.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace TileGeometry.Layout

open LegProduct StripCuts Classical

variable {Λ : Finset Site} {Lx Ly t g p k r : ℕ} {J H : ℝ}
  (P : Layout Lx Ly t g p H) (u : Site) (K : LocalEvenFermHam Λ k r J)

def patch (i : Fin p) := shiftedSites u (P.notch i)

lemma patch_sub (i : Fin p) : P.patch u i ⊆ P.arm u i :=
  TileShift.subset u Finset.subset_union_left

lemma patches (i j : Fin p) (hne : i ≠ j) : Disjoint (P.patch u i) (P.patch u j) :=
  Disjoint.mono (P.patch_sub u i) (P.patch_sub u j) (P.arm_disjoint u i j hne)

lemma patch_core (i : Fin p) : Disjoint (P.patch u i) (shiftedSites u P.core) :=
  Disjoint.mono_left (P.notch_collar u i) Finset.sdiff_disjoint

lemma in_core {x : Site} (hx : x ∈ shiftedRect u Lx Ly) (ha : ∀ i, x ∉ P.patch u i) :
    x ∈ shiftedSites u P.core := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  apply (TileShift.mem u y).mpr
  refine Finset.mem_sdiff.mpr ⟨hy,?_⟩
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
  exact ha i ((TileShift.mem u y).mpr hi)

noncomputable def baseHam :=
  ∑ X ∈ Λ.powerset \ P.crossings u K, K.h X

noncomputable def innerHam :=
  ∑ X ∈ Λ.powerset, if X ⊆ shiftedSites u P.core then K.h X else 0

noncomputable def part (i : Fin p) (X : Finset Site) :=
  if X.Nonempty ∧ X ⊆ P.patch u i then K.h X else 0

noncomputable def patchHam (i : Fin p) := ∑ X ∈ Λ.powerset, P.part u K i X

lemma separated_term {X : Finset Site} (hs : X ⊆ shiftedRect u Lx Ly) :
    (if X ∈ P.crossings u K then 0 else K.h X) =
      (∑ i, P.part u K i X) + (if X ⊆ shiftedSites u P.core then K.h X else 0) := by
  by_cases hz : K.h X = 0
  · simp [hz,part]
  by_cases hc : X ⊆ shiftedSites u P.core
  · have hn (i : Fin p) (x : Site) (hx : x ∈ X) : x ∉ P.patch u i :=
      Finset.disjoint_left.mp (P.patch_core u i).symm (hc hx)
    have he : X ∉ P.crossings u K := by
      intro h
      obtain ⟨i,⟨a,ha,hm⟩,_⟩ := (Finset.mem_filter.mp h).2.2
      exact hn i a ha hm
    have hp (i) : ¬ (X.Nonempty ∧ X ⊆ P.patch u i) := by
      rintro ⟨⟨a,ha⟩,hh⟩
      exact hn i a ha (hh ha)
    simp [he,hc,part,hp]
  rw [ite_eq_right hc,add_zero]
  obtain ⟨x,hx,hout⟩ := Finset.not_subset.mp hc
  obtain ⟨i,hi⟩ : ∃ i, x ∈ P.patch u i := by
    by_contra! hn
    exact hout (P.in_core u (hs hx) hn)
  have hne : X.Nonempty := ⟨x,hx⟩
  rw [Finset.sum_eq_single i]
  · by_cases hp : X ⊆ P.patch u i
    · have he : X ∉ P.crossings u K := by
        intro h
        obtain ⟨j,⟨a,ha,ha'⟩,b,hb,hb'⟩ := (Finset.mem_filter.mp h).2.2
        by_cases hij : i = j
        · subst j; exact hb' (hp hb)
        exact Finset.disjoint_left.mp (P.patches u i j hij) (hp ha) ha'
      simp [he,part,hne,hp]
    · obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp hp
      have he : X ∈ P.crossings u K := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hs,hz,i,⟨x,hx,hi⟩,y,hy,hy'⟩
      simp [he,part,hp]
  · intro j _ hji
    exact ite_eq_right fun h => Finset.disjoint_left.mp (P.patches u j i hji) (h.2 hx) hi
  · simp

lemma pieces (hs : ∀ X, K.h X ≠ 0 → X ⊆ shiftedRect u Lx Ly) :
    P.baseHam u K = (∑ i, P.patchHam u K i) + P.innerHam u K := by
  unfold baseHam patchHam innerHam
  rw [Finset.sum_comm (s := Finset.univ),← Finset.sum_add_distrib]
  have hd : Λ.powerset \ P.crossings u K = Λ.powerset.filter (fun X => X ∉ P.crossings u K) := by
    ext X; simp
  rw [hd,Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro X _
  rw [ite_not]
  by_cases hz : K.h X = 0
  · simp [hz,part]
  exact P.separated_term u K (hs X hz)

lemma patch_local : Local (P.patch u) (P.patchHam u K) := by
  intro i
  constructor
  · refine Submodule.sum_mem _ ?_
    intro X _
    unfold part
    split
    · rename_i h; exact isFermSupportedOn_mono h.2 (K.h_supp X)
    · exact Submodule.zero_mem _
  · refine isParityEven_sum _ _ ?_
    intro X _
    unfold part
    split
    · exact K.h_even X
    · simp [IsParityEven]

lemma inner_local : IsFermSupportedOn (shiftedSites u P.core) (P.innerHam u K) ∧
    IsParityEven (P.innerHam u K) := by
  unfold innerHam
  rw [← Finset.sum_filter]
  exact ⟨Submodule.sum_mem _ fun X hx => isFermSupportedOn_mono (Finset.mem_filter.mp hx).2
    (K.h_supp X),isParityEven_sum _ _ fun X _ => K.h_even X⟩

noncomputable def patchRoot (i : Fin p) := thermal (P.patchHam u K i)

lemma patch_root_local : Local (P.arm u) (P.patchRoot u K) := by
  intro i
  obtain ⟨hs,he⟩ := P.patch_local u K i
  exact ⟨ActiveRegion.exp_support (isFermSupportedOn_smul _ (isFermSupportedOn_mono
    (P.patch_sub u i) hs)) (isParityEven_smul _ he),
    commute_matExp_of_commute (isParityEven_smul _ he)⟩

lemma base_product (hs : ∀ X, K.h X ≠ 0 → X ⊆ shiftedRect u Lx Ly) :
    thermal (P.baseHam u K) =
      prod (P.patchRoot u K) (List.finRange p) * thermal (P.innerHam u K) := by
  have hi := P.inner_local u K
  have hc : (∑ i, P.patchHam u K i) * P.innerHam u K =
      P.innerHam u K * ∑ i, P.patchHam u K i := by
    rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => lemma_C_2_part1_disjoint_even_comm _ _ _ _
      (P.patch_core u i) (P.patch_local u K i).1 (P.patch_local u K i).2 hi.1 hi.2
  have hd := LegProduct.commute (P.patch_local u K) (P.patches u)
  let z : ℂ := (-(1/2 : ℝ) : ℂ)
  have hp : (Finset.univ : Finset (Fin p)).toList.Perm (List.finRange p) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr
    simp
  have hcomm (i j) : (z • P.patchHam u K i) * (z • P.patchHam u K j) =
      (z • P.patchHam u K j) * (z • P.patchHam u K i) := by
    simp only [Matrix.smul_mul,Matrix.mul_smul,hd i j]
  rw [P.pieces u K hs,thermal,smul_add,matExp_add_comm_b1
    (show z • (∑ i, P.patchHam u K i) * (z • P.innerHam u K) =
      z • P.innerHam u K * (z • ∑ i, P.patchHam u K i) by
        simp only [Matrix.smul_mul,Matrix.mul_smul,hc]),Finset.smul_sum,
    matExp_sum_comm_b1 _ _ (fun i _ j _ => hcomm i j)]
  have hc' := LegProduct.commute (P.patch_root_local u K) (P.arm_disjoint u)
  exact congrArg (fun A => A * thermal (P.innerHam u K))
    (foldr_mul_perm_b1 (P.patchRoot u K) hp (fun i _ j _ => hc' i j))

lemma inner_embed (ht : shiftedRect u Lx Ly ⊆ Λ) :
    P.innerHam u (K.withinTile (shiftedRect u Lx Ly)) =
      embedFerm ((P.core_sub u).trans ht) (K.HCore ((P.core_sub u).trans ht)) := by
  let hD := (P.core_sub u).trans ht
  rw [innerHam,← Finset.sum_filter,LocalEvenFermHam.HCore,embedFerm_sum]
  have he : Λ.powerset.filter (fun X => X ⊆ shiftedSites u P.core) =
      (shiftedSites u P.core).powerset := by
    ext X
    simp only [Finset.mem_filter,Finset.mem_powerset]
    exact ⟨And.right,fun h => ⟨h.trans hD,h⟩⟩
  rw [he]
  refine Finset.sum_congr rfl ?_
  intro X hx
  have hh := Finset.mem_powerset.mp hx
  rw [K.within_term,ite_eq_left (hh.trans (P.core_sub u)),
    embedFerm_restrictFermOp_ba hD (isFermSupportedOn_mono hh (K.h_supp X))]

noncomputable def transfer :=
  P.exactFlow u K (1/2) * prod (P.patchRoot u K) (List.finRange p)

/-- The inner thermal factor is already in the ambient algebra.
The transfer absorbs the entire collar root. -/
theorem root_split (hs : ∀ X, K.h X ≠ 0 → X ⊆ shiftedRect u Lx Ly) :
    IsUnitaryMat (P.exactFlow u K 0) ∧
      thermal K.H = P.transfer u K * thermal (P.innerHam u K) * (P.exactFlow u K 0)ᴴ := by
  obtain ⟨hu,_,_,_,he,_⟩ := wholeTermCut_thermal K (P.crossings u K) (P.ambient_sub u K)
    (P.crossing_active u K) AxisCut.center (P.crossing_center u K) (P.padded u r) (P.crossing_line u K)
  refine ⟨hu,?_⟩
  change thermal K.H = P.exactFlow u K (1/2) * thermal (P.baseHam u K) *
    (P.exactFlow u K 0)ᴴ at he
  rw [he,P.base_product u K hs,← Matrix.mul_assoc]
  rfl

end TileGeometry.Layout

end PerturbedThermalTriviality
