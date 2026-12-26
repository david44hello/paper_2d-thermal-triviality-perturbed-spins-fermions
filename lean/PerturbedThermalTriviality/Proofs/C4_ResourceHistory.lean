-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_SeparateOutcomes
public import PerturbedThermalTriviality.Proofs.C3_LeafReduction

/-!
# Support history after the failed instruments

A failed outcome inserts a positive core weight into the available
core. Equivalently it acts by a congruence with the embedded square
root. Hence a block containing the whole failed tile suffices.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace LocalProduct

open LegProduct RetainedLeaf

variable {Λ : Finset Site} {k : ℕ} {p : ℝ} {ok : Finset Site → Prop}

theorem panels {α : Type*} [DecidableEq α] {R : Finset Site} {X : ClOp Λ k}
    (hx : LocalProduct ok R X) {S : α → Finset Site} {V : α → ClOp Λ k}
    (hl : Local S V) (l : List α) (hs : ∀ i ∈ l, ok (S i)) :
    LocalProduct ok (l.toFinset.biUnion S ∪ R) (prod V l * X * (prod V l)ᴴ) := by
  induction l with
  | nil => simpa [prod] using hx
  | cons i l ih =>
    have h := (ih (fun j hj => hs j (List.mem_cons_of_mem _ hj))).applyOp
      (hs i List.mem_cons_self) (hl i).1 (hl i).2
    rw [List.toFinset_cons,Finset.biUnion_insert,Finset.union_assoc]
    change LocalProduct _ _ (V i * prod V l * X * (V i * prod V l)ᴴ)
    simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using h

lemma one_failure {R : Finset Site} {X : ClOp Λ k} (hx : LocalProduct ok R X)
    (A : Failed Λ k p) (ht : ok A.tile.T) (hr : A.tile.Ready X) :
    ∃ R', LocalProduct ok R' (A.tile.act A.ω X) := by
  let hD := A.tile.hD.trans A.tile.hT
  let W := CFC.sqrt A.ω
  let M := embedFerm hD W
  have hm : IsFermSupportedOn A.tile.T M :=
    isFermSupportedOn_mono A.tile.hD (embedFerm_isFermSupportedOn _ _)
  have em : IsParityEven M := embedFerm_isParityEven _ (parityOp_mul_cfc_sqrt A.pos A.even)
  have he : M * X * Mᴴ = X * embedFerm hD A.ω := by
    have hh : W.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A.ω)).isHermitian
    unfold M
    rw [← BlockColumns.even_commutes hD Finset.sdiff_disjoint hr hx.weight.even W,
      Matrix.mul_assoc,← embedFerm_conjTranspose_ba,hh.eq,← embedFerm_mul,
      show W * W = A.ω from CFC.sqrt_mul_sqrt_self _ A.pos.nonneg]
  have hy := (hx.applyOp ht hm em).applyOp ht A.tile.left_local.1 A.tile.left_local.2
  rw [he] at hy
  exact ⟨_,hy⟩

theorem failures (l : List (Failed Λ k p))
    (hl : l.Pairwise fun i j => ContactTile.Separate i.tile j.tile)
    (hs : ∀ i ∈ l, ok i.tile.T) {R : Finset Site} {X : ClOp Λ k}
    (hx : LocalProduct ok R X) (hr : ∀ i ∈ l, i.tile.Ready X) :
    ∃ R', LocalProduct ok R' (failedRun l X) := by
  induction l generalizing R X with
  | nil => exact ⟨R,hx⟩
  | cons i l ih =>
    obtain ⟨hd,hl⟩ := List.pairwise_cons.mp hl
    obtain ⟨R',h⟩ := hx.one_failure i (hs i List.mem_cons_self) (hr i List.mem_cons_self)
    exact ih hl (fun j hj => hs j (List.mem_cons_of_mem _ hj)) h (fun j hj =>
      j.tile.ready_after i.tile (hd j hj).2.symm (hr _ (List.mem_cons_of_mem _ hj)) _)

end LocalProduct

namespace Staggered.Schedule

open LegProduct RetainedLeaf Classical

variable {L H n w m k : ℕ} {J ℓ p δ q : ℝ} {P : Scale} (S : Schedule P J ℓ L H n w m)
  (h : Edge n w → Fin m) (K : LocalEvenFermHam (openSquare L) k P.r J)
  (s f : Finset (Label n w m)) (b : Large P H ℓ) (test : S.Tested K b q δ p)

structure Contains (C U : Finset Site) (ok : Finset Site → Prop) : Prop where
  vertical : ∀ i, ok (S.slimRegion h K b i)
  horizontal : ∀ e ∈ windows n w, ok (S.shortBelt h e)
  prior : ∀ R, S.clustered h C R → ok R
  marked : ∀ t ∉ unmarked n w C, ok (S.tile h t)
  failed : ∀ t : Cell n w, t.coord ∈ U → ok (S.tile h t)

lemma pair_history (hs : Disjoint s f) (hh : Paired s h) {C U ok X}
    (hc : S.Contains h K b C U ok) (hx : S.Supplied h K s f b C X) :
    ∃ R, LocalProduct ok R X := by
  obtain ⟨V,G,R,Z,hz,rfl⟩ := hx
  have hv : LocalProduct ok (S.slimSet h K b V) (S.vWeight h K s f b V) :=
    LocalProduct.product V (S.slim_separate h K b) fun i _ =>
      .atom (hc.vertical i) (S.thin_weight h K b hs hh i)
  have hg : LocalProduct ok (S.shortSet h G) (S.hWeight h K G) :=
    LocalProduct.product G (S.short_separate h b) fun e he =>
      .atom (hc.horizontal e (hz.rows he)) (S.shortGram_weight h K e)
  exact ⟨_,(hv.mul hg (S.v_h_disjoint h K b _ _ hz.rows)).mul (hz.rest.mono hc.prior) hz.separate⟩

theorem history (hs : Disjoint s f) (hh : Paired s h) {C U ok X}
    (hc : S.Contains h K b C U ok) (hx : S.Supplied h K s f b C X)
    (A : Finset (Cell n w)) {l : List (CleanTile (openSquare L) k p)} {bad}
    (hsel : Selected (S.instruments h K b test C) U l bad) :
    ∃ R, LocalProduct ok R (failedRun bad (S.beforeTest h K b A C X)) := by
  obtain ⟨R,hr⟩ := S.pair_history h K s f b hs hh hc hx
  have hm := hr.panels (S.panel_local h K b A) (Finset.univ \ unmarked n w C).toList
    (fun t ht => hc.marked t (Finset.mem_sdiff.mp (Finset.mem_toList.mp ht)).2)
  have hp : ∃ R', LocalProduct ok R' (S.beforeTest h K b A C X) := ⟨_,hm⟩
  obtain ⟨R',hp⟩ := hp
  have hready := (S.before_weight h K s f b (A := A) hs hh hx).2.2
  refine LocalProduct.failures bad hsel.disj' ?_ hp ?_
  · intro i hi
    obtain ⟨ht,hy⟩ := hsel.bad i hi
    obtain ⟨t,_,he⟩ := List.mem_map.mp ht
    rw [← he] at hy ⊢
    exact hc.failed t hy
  · intro i hi
    obtain ⟨t,ht,he⟩ := List.mem_map.mp (hsel.bad i hi).1
    rw [← he]
    exact hready t (Finset.mem_toList.mp ht)

end Staggered.Schedule

end PerturbedThermalTriviality
