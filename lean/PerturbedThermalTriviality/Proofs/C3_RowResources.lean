-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_RowTrial

/-!
# Disjoint supports during the horizontal trials

After each attempted horizontal failure reserve its neighboring
vertical slots. Later tests whose incident sets overlap these slots
or a failed vertical pair can be skipped. The full original cuts on
skips will be applied after all horizontal trials.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

structure LocalWeight {Λ : Finset Site} {k : ℕ} (R : Finset Site) (X : ClOp Λ k) : Prop where
  pos : X.PosSemidef
  supp : IsFermSupportedOn R X
  even : IsParityEven X

namespace LocalWeight

variable {Λ R S : Finset Site} {k : ℕ} {X Y : ClOp Λ k}

lemma unit (R : Finset Site) : LocalWeight R (1 : ClOp Λ k) :=
  ⟨Matrix.PosSemidef.one,isFermSupportedOn_one _,isParityEven_one⟩

lemma scale {d : ℝ} (h : LocalWeight R X) (hd : 0 ≤ d) : LocalWeight R ((d:ℂ) • X) :=
  ⟨h.pos.smul (complex_ofReal_nonneg_b1 hd),isFermSupportedOn_smul _ h.supp,isParityEven_smul _ h.even⟩

lemma extend (h : LocalWeight R X) (hs : R ⊆ S) : LocalWeight S X :=
  ⟨h.pos,isFermSupportedOn_mono hs h.supp,h.even⟩

lemma commute (hx : LocalWeight R X) (hy : LocalWeight S Y) (hd : Disjoint R S) :
    X * Y = Y * X :=
  lemma_C_2_part1_disjoint_even_comm _ _ _ _ hd hx.supp hx.even hy.supp hy.even

lemma mul (hx : LocalWeight R X) (hy : LocalWeight S Y) (hd : Disjoint R S) :
    LocalWeight (R ∪ S) (X*Y) :=
  ⟨posSemidef_mul_comm_b1 hx.pos hy.pos (hx.commute hy hd),
    isFermSupportedOn_mul_cg (isFermSupportedOn_mono Finset.subset_union_left hx.supp)
      (isFermSupportedOn_mono Finset.subset_union_right hy.supp),
    isParityEven_mul hx.even hy.even⟩

lemma spectator (hx : LocalWeight R X) (hd : Disjoint S R) : Staggered.Schedule.Spectator S X :=
  ⟨hx.pos,fun _ hs he => lemma_C_2_part1_disjoint_even_comm _ _ _ _ hd hs he hx.supp hx.even⟩

open LegProduct in
lemma product {α : Type*} [DecidableEq α] {R : α → Finset Site} {f : α → ClOp Λ k}
    (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (hl : Local R f) (I : Finset α)
    (hp : ∀ i ∈ I, (f i).PosSemidef) : LocalWeight (I.biUnion R) (prod f I.toList) := by
  have h := prod_local R hl I.toList
  rw [Finset.toList_toFinset] at h
  exact ⟨posSemidef_foldr_mul_b1 _ _ (fun i hi => hp i (Finset.mem_toList.mp hi))
    (fun i _ j _ => LegProduct.commute hl hd i j),h.1,h.2⟩

end LocalWeight

namespace Staggered

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale}

noncomputable def used (F : Finset (Edge n w)) := F.biUnion neighbors

def Clean (D : Finset (PairIndex n w)) (F : Finset (Edge n w)) (e : Edge n w) :=
  Disjoint (neighbors e) D ∧ Disjoint (neighbors e) (used F)

lemma Clean.mono {D : Finset (PairIndex n w)} {F G : Finset (Edge n w)} {e : Edge n w}
    (h : Clean D G e) (hs : F ⊆ G) : Clean D F e :=
  ⟨h.1,Disjoint.mono_right (Finset.biUnion_subset_biUnion_of_subset_left neighbors hs) h.2⟩

lemma Clean.available {D : Finset (PairIndex n w)} {F : Finset (Edge n w)} {e : Edge n w}
    (h : Clean D F e) : neighbors e ⊆ (used F)ᶜ :=
  fun _ hx => Finset.mem_compl.mpr (Finset.disjoint_left.mp h.2 hx)

lemma blocked {D : Finset (PairIndex n w)} {F : Finset (Edge n w)} {e : Edge n w}
    (h : ¬ Clean D F e) :
    (∃ i ∈ D, i ∈ neighbors e) ∨ (∃ d ∈ F, ∃ i ∈ neighbors d, i ∈ neighbors e) := by
  by_cases hv : Disjoint (neighbors e) D
  · obtain ⟨i,hi,hi'⟩ := Finset.not_disjoint_iff.mp (show ¬ Disjoint (neighbors e) (used F) from
      fun ht => h ⟨hv,ht⟩)
    obtain ⟨d,hd,hd'⟩ := Finset.mem_biUnion.mp hi'
    exact Or.inr ⟨d,hd,i,hd',hi⟩
  · obtain ⟨i,hi,hi'⟩ := Finset.not_disjoint_iff.mp hv
    exact Or.inl ⟨i,hi',hi⟩

namespace Schedule

variable (S : Schedule P J ℓ L H n w m) (h : Edge n w → Fin m)
    (K : LocalEvenFermHam (openSquare L) k P.r J)

noncomputable def carried (A F : Finset (Edge n w)) :=
  A.biUnion (S.shortBelt h) ∪ F.biUnion (S.footprint h K)

lemma remote_pair {u : PairIndex n w} {e : Edge n w} (hu : u ∉ neighbors e) :
    Disjoint (S.footprint h K e) (S.region h K u) := by
  rw [footprint,Finset.disjoint_union_left,Finset.disjoint_biUnion_left]
  exact ⟨S.not_incident h K hu,fun v hv => S.region_disjoint h K v u
    (by rintro rfl;contradiction)⟩

lemma apart_rows {d e : Edge n w} (hne : d ≠ e) (hd : Disjoint (neighbors d) (neighbors e)) :
    Disjoint (S.footprint h K d) (S.footprint h K e) := by
  rw [footprint,Finset.disjoint_union_left,Finset.disjoint_biUnion_left]
  refine ⟨?_, fun u hu => (S.remote_pair h K (Finset.disjoint_left.mp hd hu)).symm⟩
  rw [footprint,Finset.disjoint_union_right,Finset.disjoint_biUnion_right]
  exact ⟨S.belts h d e hne,fun u hu => S.not_incident h K (Finset.disjoint_right.mp hd hu)⟩

lemma carried_free (b : Large P H ℓ) {A F : Finset (Edge n w)} (ha : A ⊆ windows n w)
    {u : PairIndex n w} (hu : u ∉ used F) : Disjoint (S.carried h K A F) (S.region h K u) := by
  rw [carried,Finset.disjoint_union_left,Finset.disjoint_biUnion_left,Finset.disjoint_biUnion_left]
  exact ⟨fun d hd => S.short_disjoint h K b (ha hd) u,
    fun d hd => S.remote_pair h K (fun hx => hu (Finset.mem_biUnion.mpr ⟨d,hd,hx⟩))⟩

lemma carried_next (b : Large P H ℓ) {A F : Finset (Edge n w)} (ha : A ⊆ windows n w)
    (hf : F ⊆ A) {e : Edge n w} (he : e ∉ A)
    (hd : Disjoint (neighbors e) (used F)) :
    Disjoint (S.footprint h K e) (S.carried h K A F) := by
  rw [carried,Finset.disjoint_union_right,Finset.disjoint_biUnion_right,Finset.disjoint_biUnion_right]
  constructor
  · intro d hh
    rw [footprint,Finset.disjoint_union_left,Finset.disjoint_biUnion_left]
    exact ⟨Disjoint.mono_right (S.short_sub h b d) (S.belts h e d (by rintro rfl;contradiction)),
      fun u _ => (S.short_disjoint h K b (ha hh) u).symm⟩
  · intro d hh
    exact S.apart_rows h K (fun heq => he (heq.symm ▸ hf hh)) (Disjoint.mono_right
      (fun _ hx => Finset.mem_biUnion.mpr ⟨d,hh,hx⟩) hd)

variable (s f : Finset (Label n w m)) (b : Large P H ℓ)

noncomputable def keepScalar (ℓ : ℝ) (e : Edge n w) :=
  (1-(ℓ^4)⁻¹)^(neighbors e).card

noncomputable def pass (e : Edge n w) :=
  ((1-(ℓ^4)⁻¹:ℝ):ℂ) • S.shortGram h K e

noncomputable def fail (e : Edge n w) :=
  (keepScalar ℓ e : ℂ) • S.residualPair h K s f b.lower e

lemma positive_scalar (b : Large P H ℓ) : 0 ≤ 1-(ℓ^4)⁻¹ :=
  sub_nonneg.mpr ((ThinScale.z_small b.lower).2.trans (by norm_num))

lemma pass_local (b : Large P H ℓ) (e : Edge n w) : LocalWeight (S.shortBelt h e) (S.pass h K e) := by
  obtain ⟨hs,he,_⟩ := S.short_props h K e
  exact LocalWeight.scale ⟨Matrix.posSemidef_conjTranspose_mul_self _,
    isFermSupportedOn_mul_cg (isFermSupportedOn_conjTranspose hs) hs,
    isParityEven_mul (isParityEven_conjTranspose he) he⟩ (positive_scalar b)

lemma fail_local (hs : Disjoint s f) (hh : Paired s h) {e : Edge n w} (he : e ∈ windows n w) :
    LocalWeight (S.footprint h K e) (S.fail h K s f b e) := by
  obtain ⟨hl,ev,hp⟩ := S.failure_local h K s f b hs hh he
  exact LocalWeight.scale ⟨hp,hl,ev⟩ (pow_nonneg (positive_scalar b) _)

/-- The factors on the attempted edges. Failure absorbs all its
incident slots. Success leaves them available. -/
inductive Carried (D : Finset (PairIndex n w)) :
    Finset (Edge n w) → Finset (Edge n w) → ClOp (openSquare L) k → Prop where
  | empty : Carried D ∅ ∅ 1
  | good {A F Z e} (old : Carried D A F Z) (he : e ∈ windows n w) (hne : e ∉ A)
      (hc : Clean D F e) : Carried D (insert e A) F (S.pass h K e * Z)
  | bad {A F Z e} (old : Carried D A F Z) (he : e ∈ windows n w) (hne : e ∉ A)
      (hc : Clean D F e) : Carried D (insert e A) (insert e F) (S.fail h K s f b e * Z)

lemma carried_props (hs : Disjoint s f) (hh : Paired s h)
    {D A F Z} (hZ : S.Carried h K s f b D A F Z) :
    A ⊆ windows n w ∧ F ⊆ A ∧ LocalWeight (S.carried h K A F) Z := by
  induction hZ with
  | empty => exact ⟨Finset.empty_subset _,Finset.empty_subset _,LocalWeight.unit _⟩
  | @good A F Z e old he hne hc ih =>
    obtain ⟨ha,hf,hz⟩ := ih
    have hsub : S.shortBelt h e ⊆ S.footprint h K e :=
      (S.short_sub h b e).trans Finset.subset_union_left
    have hd := Disjoint.mono_left hsub (S.carried_next h K b ha hf hne hc.2)
    refine ⟨Finset.insert_subset he ha,hf.trans (Finset.subset_insert _ _),
      ((S.pass_local h K b e).mul hz hd).extend ?_⟩
    rw [carried,carried,Finset.biUnion_insert,Finset.union_assoc]
  | @bad A F Z e old he hne hc ih =>
    obtain ⟨ha,hf,hz⟩ := ih
    have hd := S.carried_next h K b ha hf hne hc.2
    refine ⟨Finset.insert_subset he ha,Finset.insert_subset_insert e hf,
      ((S.fail_local h K s f b hs hh he).mul hz hd).extend ?_⟩
    simp only [carried,Finset.biUnion_insert]
    intro y hy
    simp only [Finset.mem_union] at hy ⊢
    tauto

end Schedule
end Staggered

end PerturbedThermalTriviality
