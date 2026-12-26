-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_FullAssembly

/-!
# Shared trial heights on neighboring seams

Use a regular sequence of half-height windows. Alternating strips
use alternating windows. A pair is tested at the very same height
on the two incident seams of its strip.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered

variable {L H n w m : ℕ}

/-- n strips, w half-height windows, m opportunities per window.
The two exterior seams may carry empty generators. -/
abbrev Label (n w m : ℕ) := Fin (n+1) × Fin w × Fin m

def windows (n w : ℕ) : Finset (Fin n × Fin w) :=
  Finset.univ.filter fun a => a.1.val % 2 = a.2.val % 2

def pairAt (a : Fin n × Fin w) (t : Fin m) : Label n w m × Label n w m :=
  ((a.1.castSucc, a.2, t), (a.1.succ, a.2, t))

def tests (m : ℕ) (a : Fin n × Fin w) :=
  (List.finRange m).map (pairAt a)

lemma tests_length (a : Fin n × Fin w) : (tests m a).length = m := by simp [tests]

lemma mem_pairs {α : Type*} {v : α} {l : List (α × α)} :
    v ∈ GapTrial.pairs l ↔ ∃ q ∈ l, v = q.1 ∨ v = q.2 := by
  induction l with
  | nil => simp [GapTrial.pairs]
  | cons a l ih =>
    rcases a with ⟨i,j⟩
    simp only [GapTrial.pairs, List.mem_cons, ih]
    constructor
    · rintro (rfl | rfl | ⟨q, h, he⟩)
      · exact ⟨_, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨_, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨q, Or.inr h, he⟩
    · rintro ⟨q, rfl | hq, h⟩
      · exact h.elim Or.inl (fun he => Or.inr (Or.inl he))
      · exact Or.inr (Or.inr ⟨q,hq,h⟩)

lemma tests_unique (a : Fin n × Fin w) : (GapTrial.pairs (tests m a)).Nodup := by
  have aux (l : List (Fin m)) (hl : l.Nodup) :
      (GapTrial.pairs (l.map (pairAt a))).Nodup := by
    induction l with
    | nil => simp [GapTrial.pairs]
    | cons t l ih =>
      obtain ⟨ht, hl⟩ := List.nodup_cons.mp hl
      have fresh (i : Fin (n+1)) : (i,a.2,t) ∉ GapTrial.pairs (l.map (pairAt a)) := by
        intro h
        obtain ⟨q, hq, he⟩ := mem_pairs.mp h
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
        have he' : t = u := he.elim (fun h => congrArg (fun x => x.2.2) h)
          (fun h => congrArg (fun x => x.2.2) h)
        exact ht (he' ▸ hu)
      have hne : a.1.castSucc ≠ a.1.succ := by
        intro h
        have := congrArg Fin.val h
        simp at this
      simp only [List.map_cons, pairAt, GapTrial.pairs, List.nodup_cons]
      exact ⟨fun h => (List.mem_cons.mp h).elim (fun he => hne (congrArg Prod.fst he))
        (fresh _), fresh _, ih hl⟩
  exact aux _ (List.nodup_finRange m)

lemma choose_heights {s : Finset (Label n w m)} (hm : 0 < m)
    (hok : ∀ a ∈ windows n w, ∃ q ∈ tests m a, q.1 ∈ s ∧ q.2 ∈ s) :
    ∃ h : Fin n × Fin w → Fin m, ∀ a ∈ windows n w,
      (a.1.castSucc,a.2,h a) ∈ s ∧ (a.1.succ,a.2,h a) ∈ s := by
  have hall (a : Fin n × Fin w) : ∃ t : Fin m, a ∈ windows n w →
      (a.1.castSucc,a.2,t) ∈ s ∧ (a.1.succ,a.2,t) ∈ s := by
    by_cases ha : a ∈ windows n w
    · obtain ⟨q, hq, hh⟩ := hok a ha
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hq
      exact ⟨t, fun _ => hh⟩
    · exact ⟨⟨0,hm⟩, fun h => False.elim (ha h)⟩
  exact Classical.axiomOfChoice hall

/-- The arithmetic uses d = floor(H/2) and w = floor(L/d)-1. -/
structure Grid (L H n w m : ℕ) where
  size : 12 ≤ H
  large : 4 * H ≤ L
  strips : n + 1 ≤ L
  count : w + 1 = L / (H / 2)
  stride : ℕ
  gap : ℕ
  positive : 0 < m
  space : 4 * (gap + m * stride) ≤ H / 2
  spacing : 2 * gap < stride

namespace Grid

variable (G : Grid L H n w m)

def row (a : Fin w × Fin m) :=
  (a.1.val + 1) * (H / 2) + a.2.val * G.stride

include G in
lemma bins : (w+1)*(H/2) ≤ L ∧ L < (w+2)*(H/2) := by
  have hd : 0 < H / 2 := by have := G.size; omega
  rw [show w+2 = w+1+1 from rfl, G.count]
  exact ⟨Nat.div_mul_le_self _ _, Nat.lt_mul_div_succ _ hd |>.trans_eq (Nat.mul_comm _ _)⟩

include G in
lemma counts : (windows n w).card ≤ (openSquare L).card ∧
    Fintype.card (Label n w m) ≤ (openSquare L).card := by
  have hh : (openSquare L).card = L*L := by
    have h : (Finset.Icc (1 : ℤ) (L : ℤ)).card = L := by rw [Int.card_Icc]; omega
    rw [openSquare, openRect, Finset.card_product, h]
  have h₁ := G.bins.1
  have h₂ := G.space
  have h₃ : m ≤ m * G.stride := Nat.le_mul_of_pos_right _ (by have := G.spacing; omega)
  have hw : w*m ≤ L := (Nat.mul_le_mul (show w ≤ w+1 by omega)
    (show m ≤ H/2 by omega)).trans h₁
  have hw' := (Nat.le_mul_of_pos_right w G.positive).trans hw
  have hn := G.strips
  rw [hh]
  exact ⟨(Finset.card_filter_le _ _).trans (by
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using
      Nat.mul_le_mul (show n ≤ L by omega) hw'),
    by simpa only [Label, Fintype.card_prod, Fintype.card_fin] using Nat.mul_le_mul hn hw⟩

lemma window (a : Fin w × Fin m) :
    (a.1.val+1)*(H/2) ≤ G.row a ∧
    4 * (G.row a + G.gap) ≤ 4 * ((a.1.val+1)*(H/2)) + H/2 := by
  have h₁ := Nat.mul_le_mul_right G.stride a.2.isLt.le
  have := G.space
  unfold row; omega

lemma separated {a b : Fin w × Fin m} (hab : a ≠ b) :
    G.row a + G.gap < G.row b - G.gap ∨ G.row b + G.gap < G.row a - G.gap := by
  have ha := G.window a
  have hb := G.window b
  have hs := G.space
  have ht := G.spacing
  have hp : G.stride ≤ m * G.stride := Nat.le_mul_of_pos_left _ G.positive
  rcases lt_trichotomy a.1.val b.1.val with h | h | h
  · have hle := Nat.mul_le_mul_right (H/2) (show a.1.val + 1 + 1 ≤ b.1.val + 1 by omega)
    rw [Nat.add_mul, one_mul] at hle
    omega
  · have hneq : a.2.val ≠ b.2.val := fun he => hab (Prod.ext (Fin.ext h) (Fin.ext he))
    unfold row
    rw [h]
    rcases lt_or_gt_of_ne hneq with hlt | hlt
    · have hle := Nat.mul_le_mul_right G.stride (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at hle; omega
    · have hle := Nat.mul_le_mul_right G.stride (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at hle; omega
  · have hle := Nat.mul_le_mul_right (H/2) (show b.1.val + 1 + 1 ≤ a.1.val + 1 by omega)
    rw [Nat.add_mul, one_mul] at hle
    omega

def cut (b : ℕ) (a : Fin w × Fin m) := G.row a + b / 2

lemma cut_window {b : ℕ} (hb : b ≤ G.gap) (a : Fin w × Fin m) :
    (a.1.val+1)*(H/2) ≤ G.cut b a ∧
    4 * G.cut b a ≤ 4 * ((a.1.val+1)*(H/2)) + H/2 := by
  have := G.window a
  unfold cut; omega

lemma ordered {b : ℕ} (hb : b ≤ G.gap) {a a' : Fin w × Fin m} (h : a.1.val < a'.1.val) :
    G.cut b a < G.cut b a' ∧ H ≤ 3 * (G.cut b a' - G.cut b a) := by
  have h1 := G.cut_window hb a
  have h2 := G.cut_window hb a'
  have hH := G.size
  have hle := Nat.mul_le_mul_right (H/2) (show a.1.val + 1 + 1 ≤ a'.1.val + 1 by omega)
  rw [Nat.add_mul, one_mul] at hle
  omega

lemma edge_room {b : ℕ} (hb : b ≤ G.gap) (a : Fin w × Fin m) :
    H ≤ 3 * G.cut b a ∧ G.cut b a < L ∧ H ≤ 3 * (L - G.cut b a) := by
  have h1 := G.cut_window hb a
  have hl := Nat.mul_le_mul_right (H/2) (show a.1.val+1+1 ≤ w+1 by omega)
  rw [Nat.add_mul, one_mul] at hl
  have h2 := G.bins.1
  have h3 := Nat.le_mul_of_pos_left (H/2) (show 0 < a.1.val + 1 by omega)
  have hH := G.size
  omega

lemma first_height {b : ℕ} (hb : b ≤ G.gap) (a : Fin w × Fin m) (ha : a.1.val ≤ 1) :
    G.cut b a ≤ 3 * H := by
  have h := G.cut_window hb a
  have h2 := Nat.mul_le_mul_right (H/2) (show a.1.val+1 ≤ 2 by omega)
  omega

lemma last_height {b : ℕ} (hb : b ≤ G.gap) (a : Fin w × Fin m) (ha : w ≤ a.1.val+2) :
    L - G.cut b a ≤ 3 * H := by
  have h := G.cut_window hb a
  have hl := G.bins.2
  have hu := Nat.mul_le_mul_right (H/2) (show w+2 ≤ a.1.val+1+3 by omega)
  rw [Nat.add_mul (a.1.val+1) 3] at hu
  omega

lemma inner_height {b : ℕ} (hb : b ≤ G.gap) (a a' : Fin w × Fin m)
    (ha : a'.1.val = a.1.val+2) : G.cut b a' - G.cut b a ≤ 3 * H := by
  have h := G.cut_window hb a
  have h' := G.cut_window hb a'
  rw [show a'.1.val+1 = a.1.val+1+2 by omega, Nat.add_mul] at h'
  omega

/-- Consecutive cuts on one strip straddle the unique intermediate
window of its neighbor. The choice in each of the three windows is arbitrary. -/
lemma interlace {b : ℕ} (hb : b ≤ G.gap) (a c a' : Fin w × Fin m)
    (hac : c.1.val = a.1.val+1) (hca : a'.1.val = c.1.val+1) :
    G.cut b a < G.cut b c ∧ G.cut b c < G.cut b a' ∧
    H ≤ 3 * (G.cut b c - G.cut b a) ∧ H ≤ 3 * (G.cut b a' - G.cut b c) ∧
    G.cut b a' - G.cut b a ≤ 3 * H := by
  have h₁ := G.ordered hb (a := a) (a' := c) (by omega)
  have h₂ := G.ordered hb (a := c) (a' := a') (by omega)
  exact ⟨h₁.1, h₂.1, h₁.2, h₂.2, G.inner_height hb a a' (by omega)⟩

include G in
/-- For any rate meeting the numeric window bound, there are enough
trials at the common heights, with no repeated label in a paired list. -/
lemma schedule {p ℓ : ℝ} (h : ℓ ≤ p^2 * m) :
    (windows n w).card ≤ (openSquare L).card ∧
    Fintype.card (Label n w m) ≤ (openSquare L).card ∧
    ∀ i ∈ windows n w, (GapTrial.pairs (tests m i)).Nodup ∧ ℓ ≤ p^2 * (tests m i).length := by
  exact ⟨G.counts.1, G.counts.2, fun i _ => ⟨tests_unique i, by rwa [tests_length]⟩⟩

variable {k r : ℕ} {J rate ε p bound : ℝ} {α : Type}

open PhysicalCuts GapTrial

include G in
/-- It suffices to construct horizontal branches after choosing one
height per window successful on both incident seams. -/
theorem reduction (V : Fin (n+1) → VerticalSeam (openSquare L) k r J α (Fin w × Fin m))
    (tiles : Finset Site) (hcard : tiles.card ≤ (openSquare L).card)
    (hε : 0 < ε) (hε' : ε < 1/2)
    (hd : ∀ i j, i ≠ j → Disjoint (V i).zone (V j).zone)
    (hr : 0 ≤ rate) (hr' : rate ≤ 1) (hp : ∀ i, rate ≤ 1 / (32 * (V i).D ^ 4))
    (A Ω : ClOp (openSquare L) k) (hpos : 0 < (Ω * Ωᴴ).trace.re)
    (ha : CutAmplitude.hs (A * (root V)ᴴ - Ω) ≤ ε / 32 * CutAmplitude.hs Ω) :
    let ℓ := Real.log (100 * ((openSquare L).card : ℝ) / ε)
    let W := combine (fun i => (V i).weight ℓ) Finset.univ
    (∀ i, (V i).clearanceCost ℓ ≤ 3 * (V i).m) →
    ℓ ≤ rate ^ 2 * (m : ℝ) →
    (∀ s f : Finset (Label n w m), Disjoint s f → s ∪ f = Finset.univ →
      ∀ h : Fin n × Fin w → Fin m,
        (∀ a ∈ windows n w, (a.1.castSucc,a.2,h a) ∈ s ∧ (a.1.succ,a.2,h a) ∈ s) →
        ∃ Y, Accurate ε (congruence A (W s f)) Y ∧
          Thinning tiles p bound (fun _ => 8)
            (fun U => ¬ DefectTree.largeCluster tiles 4 (DefectTree.cutoff (openSquare L).card ε) U) Y) →
    TileResolution ((Ω*Ωᴴ).trace⁻¹ • (Ω*Ωᴴ)) ε p bound := by
  intro ℓ W hc hm hb
  have hL : 0 < L := by have := G.size; have := G.large; omega
  have hne : (openSquare L).Nonempty := by
    refine ⟨(1,1), ?_⟩
    simp only [openSquare, openRect, Finset.mem_product, Finset.mem_Icc]
    omega
  have hn : 0 < (openSquare L).card := Finset.card_pos.mpr hne
  have hn' : 1 ≤ ((openSquare L).card : ℝ) := by
    exact_mod_cast (show 1 ≤ (openSquare L).card from hn)
  have hℓ : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  obtain ⟨hw, ht, htests⟩ := G.schedule hm
  refine assemble V (windows n w) (tests m) tiles (fun i hi => (htests i hi).1)
    hn hε hε' hw ht hcard hd hr hr' hp A (Ω*Ωᴴ) hpos hc (fun i hi => (htests i hi).2)
    (initial_of_amplitudes V hℓ hc hd A Ω ha) ?_
  intro s f hsf hu hok
  obtain ⟨h, hh⟩ := choose_heights G.positive hok
  exact hb s f hsf hu h hh

end Grid
end Staggered

end PerturbedThermalTriviality
