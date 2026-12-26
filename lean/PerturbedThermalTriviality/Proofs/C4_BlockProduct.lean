-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_ResourceTrace
public import PerturbedThermalTriviality.Proofs.C3_LocalProducts

/-!
# From the operation history to positive block factors

The partition may contain extra blocks reserved for core resources.
All other operations are assigned to blocks before the factors are
formed. At each step a block factor is supported on the intersection
of that block with the support used so far.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace BlockProduct

open LegProduct

variable {Λ : Finset Site} {k : ℕ} {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
lemma prod_id (l : List α) : prod (fun _ => (1 : ClOp Λ k)) l = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change 1 * prod (fun _ => (1 : ClOp Λ k)) l = 1
    rw [ih,Matrix.one_mul]

noncomputable def single (i : α) (X : ClOp Λ k) (j : α) := if j = i then X else 1

lemma prod_single (i : α) (X : ClOp Λ k) (l : List α) (hl : l.Nodup) (hi : i ∈ l) :
    prod (single i X) l = X := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hl
    change single i X j * prod (single i X) l = _
    by_cases he : j = i
    · subst j
      have hh : prod (single i X) l = prod (fun _ => 1) l := by
        refine foldr_mul_congr_b1 _ _ _ ?_
        intro j hj; exact ite_eq_right (by rintro rfl; contradiction)
      rw [hh,prod_id,Matrix.mul_one,single,ite_eq_left rfl]
    · rw [single,ite_eq_right he,Matrix.one_mul,ih hl ((List.mem_cons.mp hi).resolve_left (Ne.symm he))]

lemma adj_prod {S : α → Finset Site} (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    {f : α → ClOp Λ k} (hf : Local S f) (l : List α) (hn : l.Nodup) :
    (prod f l)ᴴ = prod (fun i => (f i)ᴴ) l := by
  induction l with
  | nil => exact Matrix.conjTranspose_one
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    obtain ⟨hs,he⟩ := prod_local _ hf l
    have hc := lemma_C_2_part1_disjoint_even_comm _ _ _ _ (first_disjoint S hd hi)
      (hf i).1 (hf i).2 hs he
    change (f i * prod f l)ᴴ = (f i)ᴴ * prod (fun i => (f i)ᴴ) l
    rw [hc,Matrix.conjTranspose_mul,ih hl]

lemma sandwich {S : α → Finset Site} (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    {f g : α → ClOp Λ k} (hf : Local S f) (hg : Local S g) (l : List α) (hn : l.Nodup) :
    prod f l * prod g l * (prod f l)ᴴ = prod (fun i => f i * g i * (f i)ᴴ) l := by
  rw [adj_prod hd hf l hn,prod_mul S hd hf hg l hn]
  exact prod_mul S hd (fun i => ⟨isFermSupportedOn_mul_cg (hf i).1 (hg i).1,
    isParityEven_mul (hf i).2 (hg i).2⟩) (fun i =>
    ⟨isFermSupportedOn_conjTranspose (hf i).1,isParityEven_conjTranspose (hf i).2⟩) l hn

lemma single_local {S : α → Finset Site} {i : α} {X : ClOp Λ k}
    (hs : IsFermSupportedOn (S i) X) (he : IsParityEven X) :
    Local S (single i X) := by
  intro j
  unfold single
  split
  · rename_i h; subst j; exact ⟨hs,he⟩
  · exact ⟨isFermSupportedOn_one _,isParityEven_one⟩

variable {m : ℕ} (S : Fin m → Finset Site) (active : Fin m → Prop)

def fits (R : Finset Site) := ∃ i, active i ∧ R ⊆ S i

def Factors (R : Finset Site) (X : ClOp Λ k) : Prop :=
  ∃ (d : ℂ) (f : Fin m → ClOp Λ k),
    (∀ i, LocalWeight (S i ∩ R) (f i)) ∧ (∀ i, ¬active i → f i = 1) ∧
      X = d • prod f (List.finRange m)

lemma factor_local {R : Finset Site} {f : Fin m → ClOp Λ k}
    (hf : ∀ i, LocalWeight (S i ∩ R) (f i)) : Local S f :=
  fun i => ⟨isFermSupportedOn_mono Finset.inter_subset_left (hf i).supp,(hf i).even⟩

theorem factor {R : Finset Site} {X : ClOp Λ k}
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (h : LocalProduct (fits S active) R X) : Factors S active R X := by
  induction h with
  | one =>
    exact ⟨1,fun _ => 1,fun _ => LocalWeight.unit _,fun _ _ => rfl,by rw [prod_id,one_smul]⟩
  | @atom R X hr hx =>
    obtain ⟨i,hi,hsub⟩ := hr
    refine ⟨1,single i X,?_,?_,by rw [one_smul,prod_single _ _ _ (List.nodup_finRange _)
      (List.mem_finRange _)]⟩
    · intro j
      unfold single
      split
      · rename_i he; subst j;exact hx.extend (Finset.subset_inter hsub (Finset.Subset.refl _))
      · exact LocalWeight.unit _
    · intro j hj; exact ite_eq_right (by rintro rfl;contradiction)
  | scale _ hc ih =>
    obtain ⟨d,f,hf,ha,rfl⟩ := ih
    exact ⟨_,f,hf,ha,smul_smul _ _ _⟩
  | @mul R T X Y _ _ hdis ih ih' =>
    obtain ⟨d,f,hf,ha,rfl⟩ := ih
    obtain ⟨e,g,hg,hb,rfl⟩ := ih'
    refine ⟨d*e,fun i => f i * g i,?_,fun i hn => by simp only [ha i hn,hb i hn,Matrix.one_mul],?_⟩
    · intro i
      rw [Finset.inter_union_distrib_left]
      exact (hf i).mul (hg i) (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdis)
    · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,prod_mul S hd (factor_local S hf)
        (factor_local S hg) _ (List.nodup_finRange _)]
  | @applyOp R T X _ ht V hs he ih =>
    obtain ⟨i,hi,hsub⟩ := ht
    obtain ⟨d,f,hf,ha,rfl⟩ := ih
    let g := single i V
    have hg : Local S g := single_local (isFermSupportedOn_mono hsub hs) he
    refine ⟨d,fun j => g j * f j * (g j)ᴴ,?_,?_,?_⟩
    · intro j
      have hv : IsFermSupportedOn (S j ∩ (T ∪ R)) (g j) := by
        unfold g single
        split
        · rename_i h;subst j
          exact isFermSupportedOn_mono (Finset.subset_inter hsub Finset.subset_union_left) hs
        · exact isFermSupportedOn_one _
      have hf' := (hf j).extend (Finset.inter_subset_inter (Finset.Subset.refl (S j))
        (show R ⊆ T ∪ R from Finset.subset_union_right))
      exact ⟨hf'.pos.mul_mul_conjTranspose_same _,
        isFermSupportedOn_mul_cg (isFermSupportedOn_mul_cg hv hf'.supp)
          (isFermSupportedOn_conjTranspose hv),
        isParityEven_mul (isParityEven_mul (hg j).2 hf'.even) (isParityEven_conjTranspose (hg j).2)⟩
    · intro j hj
      have h : g j = 1 := ite_eq_right (by rintro rfl;contradiction)
      simp only [h,ha j hj,Matrix.conjTranspose_one,Matrix.one_mul]
    · rw [← sandwich hd hg (factor_local S hf) _ (List.nodup_finRange _),
        show prod g (List.finRange m) = V from
          prod_single i V _ (List.nodup_finRange _) (List.mem_finRange _),
        Matrix.mul_smul,Matrix.smul_mul]

end BlockProduct

end PerturbedThermalTriviality
