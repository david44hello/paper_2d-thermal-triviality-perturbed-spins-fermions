-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_IncidentFrames

/-!
# Horizontal windows and their active components

Process windows in row order, breaking ties by the column. Keep the
intersected balls in their own column. On the component above the
preceding cuts, only one earlier horizontal band can be relevant.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered

abbrev Edge (n w : ℕ) := Fin n × Fin w

namespace Edge

variable {n w : ℕ}

def index (e : Edge n w) := e.2.val * n + e.1.val

lemma lt {e d : Edge n w} (h : e.2.val < d.2.val) : index e < index d := by
  have hle := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at hle
  unfold index
  omega

lemma limit (e : Edge n w) : index e < w*n := by
  have hle := Nat.mul_le_mul_right n (Nat.succ_le_of_lt e.2.isLt)
  rw [Nat.succ_mul] at hle
  unfold index
  omega

lemma unique : Function.Injective (index (n := n) (w := w)) := by
  intro e d h
  have hy : e.2.val = d.2.val := by
    rcases lt_trichotomy e.2.val d.2.val with h'|h'|h'
    · exact False.elim ((lt h').ne h)
    · exact h'
    · exact False.elim ((lt h').ne h.symm)
  unfold index at h
  rw [hy] at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext hy)

lemma earlier {e d : Edge n w} (h : index e < index d) (hx : e.1 = d.1) :
    e.2.val < d.2.val := by
  rcases lt_trichotomy e.2.val d.2.val with h'|h'|h'
  · exact h'
  · exact False.elim (h.ne (congrArg index (Prod.ext hx (Fin.ext h'))))
  · exact False.elim (h.not_ge (lt h').le)

def done (n w t : ℕ) := (windows n w).filter fun e => index e < t

lemma first (n w : ℕ) : done n w 0 = ∅ := by simp [done]

lemma last (n w : ℕ) : done n w (w*n) = windows n w :=
  Finset.filter_true_of_mem fun e _ => limit e

lemma insert {e : Edge n w} (he : e ∈ windows n w) :
    done n w (index e+1) = Insert.insert e (done n w (index e)) := by
  ext d
  simp only [done, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hd,hlt⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with h|h
    · exact Or.inl (unique h)
    · exact Or.inr ⟨hd,h⟩
  · rintro (rfl|⟨hd,h⟩)
    · exact ⟨he,by omega⟩
    · exact ⟨hd,by omega⟩

lemma skip {t : ℕ} (h : ¬ ∃ e ∈ windows n w, index e = t) :
    done n w (t+1) = done n w t := by
  ext d
  simp only [done,Finset.mem_filter]
  exact ⟨fun ⟨hd,hh⟩ => ⟨hd,lt_of_le_of_ne (Nat.le_of_lt_succ hh)
    (fun he => h ⟨d,hd,he⟩)⟩,fun ⟨hd,hh⟩ => ⟨hd,by omega⟩⟩

end Edge

namespace Schedule

open Edge

variable {L H n w m : ℕ} {J ℓ : ℝ} {P : Scale} (S : Schedule P J ℓ L H n w m)
  (h : Edge n w → Fin m)

include S in
lemma total_slots : w*n ≤ (openSquare L).card := by
  have hl := S.grid.bins.1
  have hn := S.grid.strips
  have hh := S.grid.size
  have hw := (Nat.le_mul_of_pos_right (w+1) (show 0 < H/2 by omega)).trans hl
  have h : (Finset.Icc (1 : ℤ) (L : ℤ)).card = L := by rw [Int.card_Icc]; omega
  rw [openSquare,openRect,Finset.card_product,h]
  exact Nat.mul_le_mul (by omega) (by omega)

noncomputable def height (e : Edge n w) : ℤ := S.grid.cut ⌈P.a * Real.log ℓ⌉₊ (e.2,h e)

include S in
lemma fits : P.r + ⌈P.a * Real.log ℓ⌉₊ +
    2 * VerticalSeam.radius P.r ⌈P.cutoff*ℓ⌉₊ ≤ S.grid.gap := by
  have hh := P.fit S.scale
  rwa [S.width,← S.radius] at hh

lemma ordered {d e : Edge n w} (hd : index d < index e) (hx : d.1 = e.1) :
    S.height h d + 2 * ((P.r + VerticalSeam.radius P.r ⌈P.cutoff*ℓ⌉₊ : ℕ) : ℤ) <
      S.height h e := by
  have hb := S.fits
  have hgap := S.gap
  have ht := S.grid.ordered (b := ⌈P.a * Real.log ℓ⌉₊) (by omega)
    (a := (d.2,h d)) (a' := (e.2,h e)) (earlier hd hx)
  have hs := S.grid.space
  unfold height
  omega

noncomputable def belt (e : Edge n w) :=
  column L H n e.1 ∩ StripCuts.band (openSquare L) false (S.height h e)
    P.r ⌈P.cutoff*ℓ⌉₊

noncomputable def above (e : Edge n w) :=
  (column L H n e.1).filter fun y =>
    ∀ d ∈ done n w (index e), d.1 = e.1 → S.height h d < y.2

lemma above_sub (e : Edge n w) : S.above h e ⊆ column L H n e.1 := Finset.filter_subset _ _

lemma belt_sub (e : Edge n w) : S.belt h e ⊆ column L H n e.1 := Finset.inter_subset_left

lemma belts (d e : Edge n w) (hne : d ≠ e) : Disjoint (S.belt h d) (S.belt h e) := by
  by_cases hx : d.1 = e.1
  · refine Finset.disjoint_left.mpr fun y hy hz => ?_
    have h₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
    have h₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
    simp [AxisCut.coord] at h₁ h₂
    rcases lt_or_gt_of_ne (show index d ≠ index e from fun h => hne (Edge.unique h)) with hh|hh
    · have := S.ordered h hh hx; omega
    · have := S.ordered h hh hx.symm; omega
  · exact Disjoint.mono (S.belt_sub h d) (S.belt_sub h e) (column_disjoint S.strips hx)

lemma reaches {d e : Edge n w} (_hd : d ∈ done n w (index e))
    (ht : ¬ Disjoint (S.belt h d) (S.above h e)) :
    d.1 = e.1 ∧ ∀ j ∈ done n w (index e), j.1 = e.1 → index j ≤ index d := by
  have hx : d.1 = e.1 := by
    by_contra hn
    exact ht (Disjoint.mono (S.belt_sub h d) (S.above_sub h e) (column_disjoint S.strips hn))
  refine ⟨hx,fun j hj he => le_of_not_gt fun hlt => ?_⟩
  obtain ⟨y,hy,hz⟩ := Finset.not_disjoint_iff.mp ht
  have h₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
  simp [AxisCut.coord] at h₁
  have h₂ := (Finset.mem_filter.mp hz).2 j hj he
  have := S.ordered h hlt (hx.trans he.symm)
  omega

lemma one_belt {d d' e : Edge n w} (hd : d ∈ done n w (index e))
    (hd' : d' ∈ done n w (index e))
    (ht : ¬ Disjoint (S.belt h d) (S.above h e))
    (ht' : ¬ Disjoint (S.belt h d') (S.above h e)) : d = d' := by
  obtain ⟨hx,hm⟩ := S.reaches h hd ht
  obtain ⟨hx',hm'⟩ := S.reaches h hd' ht'
  exact Edge.unique (le_antisymm (hm' d hd hx) (hm d' hd' hx'))

open Classical AxisCut ActiveRegion

variable {k : ℕ} (K : LocalEvenFermHam (openSquare L) k P.r J)

noncomputable def stripsHam :=
  StripCuts.system K true (wall L H n) (n+1)

lemma column_isolated (i : Fin n) :
    Isolated (stripsHam (H := H) (n := n) K) (column L H n i) := by
  intro X hn
  have hsub := (stripsHam (H := H) (n := n) K).h_sub X hn
  have hno : ∀ j < n+1, ¬ crosses true (wall L H n j) X := by
    intro j hj hc
    exact hn (by rw [stripsHam, StripCuts.terms, ite_eq_left (show ∃ j < n+1,
      crosses true (wall L H n j) X from ⟨j,hj,hc⟩)])
  by_cases hd : Disjoint X (column L H n i)
  · exact Or.inr hd
  obtain ⟨y,hy,h⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp h
  refine Or.inl fun z hz => Finset.mem_filter.mpr ⟨hsub hz,?_,?_⟩
  · exact lt_of_not_ge fun h => hno i.val (by omega) ⟨⟨z,hz,h⟩,y,hy,h₁⟩
  · exact le_of_not_gt fun h => hno (i.val+1) (by omega) ⟨⟨y,hy,h₂⟩,z,hz,h⟩

def straddles (e : Edge n w) (X : Finset Site) : Prop :=
  X ⊆ column L H n e.1 ∧ crosses false (S.height h e) X

noncomputable def cutSystem (I : Finset (Edge n w)) :=
  restoredHam (stripsHam (H := H) (n := n) K)
    ((openSquare L).powerset.filter fun X => ∃ e ∈ I, S.straddles h e X)
    0 ⟨le_rfl,zero_le_one⟩

lemma cut_terms (I : Finset (Edge n w)) (X : Finset Site) :
    (S.cutSystem h K I).h X = if ∃ e ∈ I, S.straddles h e X then 0 else
      (stripsHam (H := H) (n := n) K).h X := by
  let Z := stripsHam (H := H) (n := n) K
  change restoreTerm Z _ X 0 = _
  by_cases hz : X ⊆ openSquare L
  · simp only [restoreTerm, Finset.mem_filter, Finset.mem_powerset, hz, true_and,
      Complex.ofReal_zero,zero_smul,Z]
  · have he : Z.h X = 0 := Classical.byContradiction fun hh => hz (Z.h_sub X hh)
    simp only [restoreTerm,Complex.ofReal_zero,zero_smul]
    change (if _ then 0 else Z.h X) = if _ then 0 else Z.h X
    simp [he]

lemma cuts_start :
    (S.cutSystem h K ∅).H = (stripsHam (H := H) (n := n) K).H := by
  simp [LocalEvenFermHam.H, S.cut_terms]

lemma old_column (I : Finset (Edge n w)) (i : Fin n) :
    Isolated (S.cutSystem h K I) (column L H n i) := by
  intro X hx
  apply column_isolated K i X
  intro he
  exact hx (by rw [S.cut_terms,he]; simp)

noncomputable def before (e : Edge n w) := S.cutSystem h K (done n w (index e))

lemma above_isolated (e : Edge n w) : Isolated (S.before h K e) (S.above h e) := by
  intro X hn
  by_cases hd : Disjoint X (S.above h e)
  · exact Or.inr hd
  obtain ⟨y,hy,hz⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨hcol, habove⟩ := Finset.mem_filter.mp hz
  have hsub := (S.old_column h K _ e.1 X hn).resolve_right
    (fun hc => Finset.disjoint_left.mp hc hy hcol)
  refine Or.inl fun z hz => Finset.mem_filter.mpr ⟨hsub hz,fun d hd hx => ?_⟩
  apply lt_of_not_ge
  intro hle
  have hcross : S.straddles h d X :=
    ⟨by rw [hx]; exact hsub, ⟨z,hz,hle⟩, y,hy,habove d hd hx⟩
  apply hn
  rw [before,S.cut_terms]
  exact ite_eq_left ⟨d,hd,hcross⟩

lemma new_inside (e : Edge n w) (X : Finset Site) (hn : (S.before h K e).h X ≠ 0)
    (hx : S.straddles h e X) : X ⊆ S.above h e := by
  refine (S.above_isolated h K e X hn).resolve_right ?_
  obtain ⟨y,hy,hgt⟩ := hx.2.2
  change S.height h e < y.2 at hgt
  refine fun hd => Finset.disjoint_left.mp hd hy
    (Finset.mem_filter.mpr ⟨hx.1 hy,fun d hd he => ?_⟩)
  have := S.ordered h (Finset.mem_filter.mp hd).2 he
  omega

end Schedule
end Staggered

end PerturbedThermalTriviality
