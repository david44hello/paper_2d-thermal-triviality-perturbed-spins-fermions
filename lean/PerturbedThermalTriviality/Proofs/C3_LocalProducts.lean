-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_PairReach
public import PerturbedThermalTriviality.Proofs.C3_InteriorTrial

/-!
# Positive resources with a recorded history of their supports

Each operation contributing to an exceptional resource is confined
to a specified region. Disjoint products retain this information.
Congruences may join factors only inside their declared support.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

inductive LocalProduct {Λ : Finset Site} {k : ℕ} (ok : Finset Site → Prop) :
    Finset Site → ClOp Λ k → Prop where
  | one : LocalProduct ok ∅ 1
  | atom {R X} (hR : ok R) (hx : LocalWeight R X) : LocalProduct ok R X
  | scale {R X} (h : LocalProduct ok R X) {c : ℝ} (hc : 0 ≤ c) :
      LocalProduct ok R ((c:ℂ) • X)
  | mul {R T X Y} (h : LocalProduct ok R X) (h' : LocalProduct ok T Y)
      (hd : Disjoint R T) : LocalProduct ok (R ∪ T) (X * Y)
  | applyOp {R T X} (h : LocalProduct ok R X) (hT : ok T)
      {V : ClOp Λ k} (hs : IsFermSupportedOn T V) (he : IsParityEven V) :
      LocalProduct ok (T ∪ R) (V * X * Vᴴ)

namespace LocalProduct

variable {Λ R T : Finset Site} {k : ℕ} {ok ok' : Finset Site → Prop} {X : ClOp Λ k}

lemma weight (h : LocalProduct ok R X) : LocalWeight R X := by
  induction h with
  | one => exact LocalWeight.unit _
  | atom _ hx => exact hx
  | scale _ hc ih => exact ih.scale hc
  | mul _ _ hd ih ih' => exact ih.mul ih' hd
  | applyOp _ _ hs he ih =>
    exact ⟨ih.pos.mul_mul_conjTranspose_same _,isFermSupportedOn_mul_cg
      (isFermSupportedOn_mul_cg (isFermSupportedOn_mono Finset.subset_union_left hs)
        (isFermSupportedOn_mono Finset.subset_union_right ih.supp))
      (isFermSupportedOn_mono Finset.subset_union_left (isFermSupportedOn_conjTranspose hs)),
      isParityEven_mul (isParityEven_mul he ih.even) (isParityEven_conjTranspose he)⟩

lemma covered (h : LocalProduct ok R X) (ht : ∀ A, ok A → A ⊆ T) : R ⊆ T := by
  induction h with
  | one => exact Finset.empty_subset _
  | atom hr _ => exact ht _ hr
  | scale _ _ ih => exact ih
  | mul _ _ _ ih ih' => exact Finset.union_subset ih ih'
  | applyOp _ hR _ _ ih => exact Finset.union_subset (ht _ hR) ih

lemma mono (h : LocalProduct ok R X) (ho : ∀ A, ok A → ok' A) : LocalProduct ok' R X := by
  induction h with
  | one => exact .one
  | atom hr hx => exact .atom (ho _ hr) hx
  | scale _ hc ih => exact ih.scale hc
  | mul _ _ hd ih ih' => exact ih.mul ih' hd
  | applyOp _ hR hs he ih => exact ih.applyOp (ho _ hR) hs he

open LegProduct

lemma product {α : Type*} [DecidableEq α] {U : α → Finset Site} {f : α → ClOp Λ k}
    (I : Finset α) (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hf : ∀ i ∈ I, LocalProduct ok (U i) (f i)) :
    LocalProduct ok (I.biUnion U) (prod f I.toList) := by
  suffices ∀ l : List α, l.Nodup → (∀ i ∈ l, LocalProduct ok (U i) (f i)) →
      LocalProduct ok (l.toFinset.biUnion U) (prod f l) by
    simpa only [Finset.toList_toFinset] using this I.toList (Finset.nodup_toList _)
      (fun i hi => hf i (Finset.mem_toList.mp hi))
  intro l hl hh
  induction l with
  | nil => simp [prod]; exact .one
  | cons i l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons,Finset.biUnion_insert]
    exact (hh i List.mem_cons_self).mul (ih hl (fun _ h => hh _ (List.mem_cons_of_mem _ h)))
      (first_disjoint U hd hn)

end LocalProduct

namespace Staggered

def Near (C : Finset Site) (d : ℕ) (x : Site) := ∃ y ∈ C, linfDist x y ≤ d

lemma Near.mono {C D : Finset Site} {x : Site} {d : ℕ} (h : Near C d x) (hd : C ⊆ D) :
    Near D d x := by
  obtain ⟨y,hy,hh⟩ := h
  exact ⟨y,hd hy,hh⟩

lemma Near.step {C : Finset Site} {x y : Site} {d e : ℕ} (h : Near C d x)
    (hy : linfDist y x + d ≤ e) : Near C e y := by
  obtain ⟨z,hz,h⟩ := h
  exact ⟨z,hz,(linfDist_triangle_b1 y x z).trans (by omega)⟩

namespace Schedule

open Classical

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale} (S : Schedule P J ℓ L H n w m)
  (h : Edge n w → Fin m)

def clustered (C : Finset Site) (R : Finset Site) := ∃ y ∈ C, R ⊆ S.neighborhood h y 4

lemma clustered_mono {C D R : Finset Site} (hd : C ⊆ D) (hr : S.clustered h C R) :
    S.clustered h D R := by
  obtain ⟨y,hy,hs⟩ := hr
  exact ⟨y,hd hy,hs⟩

lemma clustered_of_near {C R : Finset Site} {c : Site} {d e : ℕ}
    (hr : R ⊆ S.neighborhood h c d) (hn : Near C e c) (hd : e + d ≤ 4) :
    S.clustered h C R := by
  obtain ⟨y,hy,hc⟩ := hn
  exact ⟨y,hy,hr.trans (S.neighborhood_mono h (by omega))⟩

lemma away_cluster {C R : Finset Site} {X : ClOp (openSquare L) k}
    (hr : LocalProduct (S.clustered h C) R X) {t : Cell n w} (ht : ¬Near C 6 t.coord) :
    Disjoint (S.neighborhood h t.coord 2) R := by
  let A := C.biUnion (fun y => S.neighborhood h y 4)
  have hs : R ⊆ A := hr.covered (by
    rintro _ ⟨y,hy,hsub⟩
    exact hsub.trans (Finset.subset_biUnion_of_mem (fun c => S.neighborhood h c 4) hy))
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨i,hi,hd⟩ := (S.mem_neighborhood h).mp hx
  obtain ⟨y,hc,hh⟩ := Finset.mem_biUnion.mp (hs hy)
  have hn := S.near_tile h hi hh
  rw [linfDist_symm_b1] at hd
  exact ht ⟨y,hc,(linfDist_triangle_b1 _ i.coord _).trans (by omega)⟩

end Schedule
end Staggered

end PerturbedThermalTriviality
