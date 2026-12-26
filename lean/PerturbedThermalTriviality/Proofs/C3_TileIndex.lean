-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_RowState

/-!
# The tiles indexed by their first slot

Every slot of a column belongs to one tile. The first slot after
an active window starts a new tile. At the free boundaries a tile
may consist of a single slot. The coarse labels must distinguish
these end tiles as well as all interior tiles.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered

variable {n w : ℕ}

def begins (i : Fin n) (q : Fin (w+1)) : Prop :=
  q.val = 0 ∨ (q.val-1) % 2 = i.val % 2

abbrev Cell (n w : ℕ) := {x : Fin n × Fin (w+1) // begins x.1 x.2}

namespace Cell

def col (t : Cell n w) := t.val.1
def low (t : Cell n w) := t.val.2

def high (t : Cell n w) : Fin (w+1) :=
  if t.low.val % 2 = t.col.val % 2 then t.low else
    ⟨min (t.low.val+1) w,by omega⟩

def coord (t : Cell n w) : Site := charge (n := n) (w := w) (t.col.castSucc,t.low)

lemma bottom (t : Cell n w) : t.low.val = 0 ∨ (t.low.val-1)%2 = t.col.val%2 := t.property

lemma top (t : Cell n w) :
    (t.high.val = w ∨ t.high.val%2 = t.col.val%2) ∧
    t.low.val ≤ t.high.val ∧ t.high.val ≤ t.low.val+1 := by
  unfold high
  split <;> (try simp only) <;> omega

lemma high_iff (t : Cell n w) (q : Fin (w+1)) :
    q.val ≤ t.high.val ↔
    q.val ≤ t.low.val ∨ (q.val = t.low.val+1 ∧ t.low.val%2 ≠ t.col.val%2) := by
  unfold high
  split <;> (try simp only) <;> omega

lemma ext {t t' : Cell n w} (hx : t.col = t'.col) (hy : t.low = t'.low) : t = t' :=
  Subtype.ext (Prod.ext hx hy)

lemma coord_mem (t : Cell n w) : t.coord ∈ sites n w :=
  Finset.mem_image.mpr ⟨(t.col.castSucc,t.low),Finset.mem_univ _,rfl⟩

lemma coord_injective : Function.Injective (coord (n := n) (w := w)) := by
  intro t t' he
  simp only [coord,charge,Prod.mk.injEq,Fin.val_castSucc,Nat.cast_inj] at he
  have := t.bottom
  have := t'.bottom
  exact ext (Fin.ext he.1) (Fin.ext (by omega))

open Classical in
noncomputable def owner (i : Fin n) (q : Fin (w+1)) : Cell n w :=
  if h : begins i q then ⟨(i,q),h⟩
  else ⟨(i,⟨q.val-1,by omega⟩),by
    unfold begins at *
    dsimp only
    omega⟩

lemma owner_col (i : Fin n) (q : Fin (w+1)) : (owner i q).col = i := by
  unfold owner; split <;> rfl

lemma owner_bounds (i : Fin n) (q : Fin (w+1)) :
    (owner i q).low.val ≤ q.val ∧ q.val ≤ (owner i q).high.val := by
  rw [high_iff, owner_col]
  unfold owner
  split
  · exact ⟨le_rfl, Or.inl le_rfl⟩
  · rename_i h
    unfold begins at h
    simp only [low]
    omega

lemma unique {t : Cell n w} {q : Fin (w+1)}
    (hlo : t.low.val ≤ q.val) (hhi : q.val ≤ t.high.val) : owner t.col q = t := by
  apply ext (owner_col _ _)
  apply Fin.ext
  have ht := t.bottom
  rw [high_iff] at hhi
  unfold owner
  split <;> rename_i h <;> unfold begins at h <;> simp only [low] <;> unfold low at * <;> omega

lemma separation {t t' : Cell n w} (hx : t.col = t'.col) (hy : t.low.val < t'.low.val) :
    t.high.val < t'.low.val := by
  by_contra! h
  have ht := unique hy.le h
  rw [hx,unique (t := t') le_rfl t'.top.2.1] at ht
  subst t'
  omega

lemma count (t : Cell n w) :
    ((Finset.univ : Finset (Fin (w+1))).filter fun q => owner t.col q = t).card ≤ 2 := by
  refine le_trans (Finset.card_le_card (t := Finset.Icc t.low t.high) ?_) ?_
  · intro q hq
    have h := owner_bounds t.col q
    rw [(Finset.mem_filter.mp hq).2] at h
    exact Finset.mem_Icc.mpr h
  · rw [Fin.card_Icc]
    have := t.top
    omega

noncomputable def below (e : Edge n w) := owner e.1 e.2.castSucc
noncomputable def above (e : Edge n w) := owner e.1 e.2.succ

lemma active (e : Edge n w) (he : e ∈ windows n w) :
    (below e).high = e.2.castSucc ∧ (above e).low = e.2.succ := by
  have hp : e.1.val % 2 = e.2.val % 2 := (Finset.mem_filter.mp he).2
  have ha : begins e.1 e.2.succ := Or.inr (by simp [hp])
  have h := owner_bounds e.1 e.2.castSucc
  have hh := (owner e.1 e.2.castSucc).top
  rw [owner_col] at hh
  have hl := (owner e.1 e.2.castSucc).high_iff e.2.succ
  rw [owner_col] at hl
  simp only [Fin.val_castSucc,Fin.val_succ] at h hl
  constructor
  · exact Fin.ext (by unfold below; rw [Fin.val_castSucc]; omega)
  · unfold above owner; rw [dite_eq_left ha]; rfl

end Cell
end Staggered

end PerturbedThermalTriviality
