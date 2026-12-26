-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_ResourceAssembly

/-!
# Separating the outcomes of the last instruments

First act on the failed tiles. On all other tiles the joint operation
is a single congruence on the original weight with the reduced core
states inserted. The reordering uses disjointness of the tiles.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace RetainedLeaf

open LegProduct

variable {Λ : Finset Site} {k : ℕ} {p : ℝ}

structure Failed (Λ : Finset Site) (k : ℕ) (p : ℝ) where
  tile : ContactTile Λ k p
  ω : ClOp tile.D k
  pos : ω.PosSemidef
  even : IsParityEven ω

noncomputable def failedRun (l : List (Failed Λ k p)) (X : ClOp Λ k) :=
  l.foldl (fun Y t => t.tile.act t.ω Y) X

noncomputable def cleanRun (l : List (CleanTile Λ k p)) (X : ClOp Λ k) :=
  l.foldr (fun t Y => t.tile.act t.ω Y) X

lemma commute_runs (l : List (CleanTile Λ k p)) (b : List (Failed Λ k p))
    {A : ContactTile Λ k p} {ω : ClOp A.D k} (he : IsParityEven ω)
    (hc : ∀ t ∈ l, Disjoint A.T t.tile.T) (hb : ∀ t ∈ b, Disjoint A.T t.tile.T)
    (X : ClOp Λ k) :
    cleanRun l (failedRun b (A.act ω X)) = A.act ω (cleanRun l (failedRun b X)) := by
  have hbad : failedRun b (A.act ω X) = A.act ω (failedRun b X) := by
    induction b generalizing X with
    | nil => rfl
    | cons t b ih =>
      change failedRun b (t.tile.act t.ω (A.act ω X)) = _
      rw [← A.commute t.tile (hb t List.mem_cons_self) he t.even,
        ih (fun i hi => hb _ (List.mem_cons_of_mem _ hi))]
      rfl
  rw [hbad]
  induction l with
  | nil => rfl
  | cons t l ih =>
    change t.tile.act t.ω (cleanRun l _) = A.act ω (t.tile.act t.ω (cleanRun l _))
    rw [ih (fun i hi => hc _ (List.mem_cons_of_mem _ hi)),
      A.commute t.tile (hc t List.mem_cons_self) he t.even]

structure Selected (l : List (ContactTile Λ k p)) (U : Finset Site)
    (c : List (CleanTile Λ k p)) (b : List (Failed Λ k p)) : Prop where
  good : ∀ t ∈ c, t.tile ∈ l
  bad : ∀ t ∈ b, t.tile ∈ l ∧ t.tile.x ∈ U
  hits : ∀ x ∈ U, ∃ t ∈ l, t.x = x
  cover : ∀ t ∈ l, t.x ∈ U ∨ ∃ i ∈ c, i.tile = t
  disj : c.Pairwise fun i j => ContactTile.Separate i.tile j.tile
  disj' : b.Pairwise fun i j => ContactTile.Separate i.tile j.tile
  outside : ∀ t ∈ c, t.tile.x ∉ U

theorem select {l : List (ContactTile Λ k p)} {X Y : ClOp Λ k} {U : Finset Site}
    (ho : ContactTile.Outcome l X U Y) (hl : l.Pairwise ContactTile.Separate) :
    ∃ c b, Selected l U c b ∧ Y = cleanRun c (failedRun b X) := by
  induction ho with
  | done R => exact ⟨[],[],⟨by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩,rfl⟩
  | @clean A l R U Y ω hw he hg _ ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hl
    obtain ⟨c,b,hc,rfl⟩ := ih hl
    obtain ⟨t,ht,ht'⟩ := CleanTile.make A hw he hg
    refine ⟨t::c,b,⟨?_,?_,?_,?_,?_,hc.disj',?_⟩,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · rw [ht];exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (hc.good _ hi)
    · exact fun i hi => ⟨List.mem_cons_of_mem _ (hc.bad i hi).1,(hc.bad i hi).2⟩
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := hc.hits _ hx
      exact ⟨_,List.mem_cons_of_mem _ hi,rfl⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact Or.inr ⟨_,List.mem_cons_self,ht⟩
      exact (hc.cover i hi).imp_right fun ⟨j,hj,hh⟩ => ⟨j,List.mem_cons_of_mem _ hj,hh⟩
    · exact List.pairwise_cons.mpr ⟨fun i hi => ht.symm ▸ ha _ (hc.good i hi),hc.disj⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · rw [ht]
        intro hx
        obtain ⟨j,hj,he'⟩ := hc.hits _ hx
        exact (ha j hj).1 he'.symm
      exact hc.outside i hi
    · change _ = t.tile.act t.ω (cleanRun c (failedRun b R))
      rw [ht']
      exact commute_runs c b he (fun i hi => (ha _ (hc.good i hi)).2)
        (fun i hi => (ha _ (hc.bad i hi).1).2) R
  | @bad A l R U Y ω hw he _ ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hl
    obtain ⟨c,b,hc,rfl⟩ := ih hl
    let t : Failed Λ k p := ⟨A,ω,hw,he⟩
    refine ⟨c,t::b,⟨fun i hi => List.mem_cons_of_mem _ (hc.good _ hi),?_,?_,?_,hc.disj,?_,?_⟩,rfl⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact ⟨List.mem_cons_self,Finset.mem_insert_self ..⟩
      exact ⟨List.mem_cons_of_mem _ (hc.bad i hi).1,Finset.mem_insert_of_mem (hc.bad i hi).2⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact ⟨A,List.mem_cons_self,rfl⟩
      obtain ⟨i,hi,rfl⟩ := hc.hits _ hx
      exact ⟨_,List.mem_cons_of_mem _ hi,rfl⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact Or.inl (Finset.mem_insert_self ..)
      exact (hc.cover _ hi).imp_left Finset.mem_insert_of_mem
    · exact List.pairwise_cons.mpr ⟨fun i hi => ha _ (hc.bad i hi).1,hc.disj'⟩
    · intro i hi hx
      exact (Finset.mem_insert.mp hx).elim
        (fun he => (ha i.tile (hc.good i hi)).1 he.symm) (hc.outside i hi)

lemma clean_product (l : List (CleanTile Λ k p))
    (hl : l.Pairwise fun i j => ContactTile.Separate i.tile j.tile) (X : ClOp Λ k) :
    cleanRun l X = prod CleanTile.target l * (X * prod CleanTile.core l) *
      (prod CleanTile.target l)ᴴ := by
  induction l with
  | nil => simp [cleanRun,prod]
  | cons t l ih =>
    obtain ⟨ht,hl⟩ := List.pairwise_cons.mp hl
    have hc : t.core * prod CleanTile.core l = prod CleanTile.core l * t.core :=
      foldr_mul_comm_left_b1 _ _ _ fun i hi => lemma_C_2_part1_disjoint_even_comm _ _ _ _
        (ht i hi).2 t.core_local.1 t.core_local.2 i.core_local.1 i.core_local.2
    have hd : (prod CleanTile.target l)ᴴ * t.core = t.core * (prod CleanTile.target l)ᴴ := by
      have h' : t.coreᴴ * prod CleanTile.target l = prod CleanTile.target l * t.coreᴴ :=
        foldr_mul_comm_left_b1 _ _ _ fun i hi => lemma_C_2_part1_disjoint_even_comm _ _ _ _
          (ht i hi).2 (isFermSupportedOn_conjTranspose t.core_local.1)
          (isParityEven_conjTranspose t.core_local.2) i.target_local.1 i.target_local.2
      simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using
        congrArg Matrix.conjTranspose h'
    change t.tile.act t.ω (cleanRun l X) = t.target * prod CleanTile.target l *
      (X * (t.core * prod CleanTile.core l)) * (t.target * prod CleanTile.target l)ᴴ
    rw [t.physical_action,ih hl,hc,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ t.core,hd]
    simp only [Matrix.mul_assoc]

end RetainedLeaf

end PerturbedThermalTriviality
