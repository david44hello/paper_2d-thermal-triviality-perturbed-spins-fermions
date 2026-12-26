-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_ThinningScale

/-!
# Selected seams and intervals between shared heights

On each interior vertical boundary the two incident columns use
complementary windows. A segment is indexed by the number of selected
gaps below it. All its rows lie within two tile widths of a fixed
origin, including the first and last segments.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale}

abbrev Mark (w m : ℕ) := Fin w × Fin m

def chosen (a : Fin w → Fin m) : Finset (Mark w m) :=
  Finset.univ.image fun y => (y,a y)

def lower (a : Fin w → Fin m) (q : Fin (w+1)) :=
  (chosen a).filter fun i => i.1.val < q.val

def groups (a : Fin w → Fin m) := Finset.univ.image (lower a)

lemma mem_chosen (a : Fin w → Fin m) (y : Fin w) : (y,a y) ∈ chosen a :=
  Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩

lemma mem_lower (a : Fin w → Fin m) (q : Fin (w+1)) (y : Fin w) :
    (y,a y) ∈ lower a q ↔ y.val < q.val :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨mem_chosen _ _,h⟩⟩

lemma lower_injective (a : Fin w → Fin m) : Function.Injective (lower a) := by
  have aux {p q : Fin (w+1)} (h : p.val < q.val) : lower a p ≠ lower a q := by
    let y : Fin w := ⟨p.val,by omega⟩
    have hm := (mem_lower a q y).mpr h
    intro he
    rw [← he,mem_lower] at hm
    exact (lt_irrefl _) hm
  intro p q he
  rcases lt_trichotomy p.val q.val with h|h|h
  · exact False.elim (aux h he)
  · exact Fin.ext h
  · exact False.elim (aux h he.symm)

def chooseSide (h : Edge n w → Fin m) (i j : Fin n) (y : Fin w) :=
  if i.val % 2 = y.val % 2 then h (i,y) else h (j,y)

/-- Every interior seam has a selected success in every half-height window. -/
theorem selected_both {s : Finset (Label n w m)} (h : Edge n w → Fin m)
    (hh : ∀ e ∈ windows n w, (e.1.castSucc,e.2,h e) ∈ s ∧ (e.1.succ,e.2,h e) ∈ s)
    {i j : Fin n} (hj : i.val+1 = j.val) :
    chosen (chooseSide h i j) ⊆ GapTrial.slice s i.succ := by
  intro p hp
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hp
  rw [GapTrial.mem_slice,chooseSide]
  split
  · exact (hh (i,y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by assumption⟩)).2
  · have hj' : j.val % 2 = y.val % 2 := by omega
    rw [show i.succ = j.castSucc from Fin.ext hj]
    exact (hh (j,y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩)).1

namespace Grid

variable (G : Grid L H n w m)

lemma row_lt {a b : Mark w m} (h : a.1.val < b.1.val) :
    G.row a + G.gap < G.row b - G.gap := by
  have h1 := G.window a
  have h2 := G.window b
  have hle := Nat.mul_le_mul_right (H/2) (show a.1.val+1+1 ≤ b.1.val+1 by omega)
  rw [Nat.add_mul,one_mul] at hle
  have := G.space
  have hH := G.size
  omega

lemma row_inside (a : Mark w m) : 1 ≤ G.row a ∧ G.row a + G.gap ≤ L := by
  have h1 := G.window a
  have h2 := G.bins.1
  have h3 := Nat.le_mul_of_pos_left (H/2) (show 0 < a.1.val+1 by omega)
  have h4 := Nat.mul_le_mul_right (H/2) (show a.1.val+1+1 ≤ w+1 by omega)
  rw [Nat.add_mul,one_mul] at h4
  have := G.size
  omega

lemma row_inj : Function.Injective G.row := by
  intro a b h
  by_contra hne
  have := G.separated hne
  omega

end Grid

namespace Schedule

variable (S : Schedule P J ℓ L H n w m)
  (K : LocalEvenFermHam (openSquare L) k P.r J) (i : Fin (n+1))
  (a : Fin w → Fin m)

lemma profile_iff (y : Fin w) (z : ℤ) :
    (y,a y) ∈ (S.seam K i).profile (chosen a) z ↔
      (S.grid.row (y,a y) : ℤ) + (⌈P.a * Real.log ℓ⌉₊ : ℕ) ≤ z :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨mem_chosen _ _,h⟩⟩

lemma to_group (z : ℤ) : (S.seam K i).profile (chosen a) z ∈ groups a := by
  let U := (S.seam K i).profile (chosen a) z
  have hsub : U ⊆ chosen a := Finset.filter_subset _ _
  by_cases hn : U.Nonempty
  · obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image U (fun p => p.1.val) hn
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp (hsub hp)
    subst p
    let q : Fin (w+1) := ⟨y.val+1,by omega⟩
    refine Finset.mem_image.mpr ⟨q,Finset.mem_univ _,Finset.Subset.antisymm ?_ ?_⟩
    · intro p hp'
      obtain ⟨hp',hle⟩ := Finset.mem_filter.mp hp'
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hp'
      change b.val < y.val+1 at hle
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hle) with h|h
      · rwa [Fin.ext h]
      · have ht := S.grid.row_lt (a := (b,a b)) (b := (y,a y)) h
        rw [S.profile_iff]
        have hy := (S.profile_iff K i a y z).mp hp
        omega
    · intro p hp'
      exact Finset.mem_filter.mpr ⟨hsub hp', Nat.lt_succ_of_le (hmax p hp')⟩
  · refine Finset.mem_image.mpr ⟨0,Finset.mem_univ _,?_⟩
    have h0 := Finset.not_nonempty_iff_eq_empty.mp hn
    change lower a 0 = U
    simp [lower,h0]

def origin (H : ℕ) (q : Fin (w+1)) : ℤ := (q.val*(H/2) : ℕ)

lemma group_bounds {q : Fin (w+1)} {z : ℤ} (hz : 1 ≤ z) (hz' : z ≤ L)
    (hv : (S.seam K i).profile (chosen a) z = lower a q) :
    origin H q ≤ z ∧ z ≤ origin H q + 2*(H:ℤ) := by
  have hiff (y : Fin w) : (S.grid.row (y,a y) : ℤ) + (⌈P.a * Real.log ℓ⌉₊ : ℕ) ≤ z ↔
      y.val < q.val := by rw [← S.profile_iff K i a y z,hv,mem_lower]
  unfold origin
  constructor
  · by_cases h : q.val = 0
    · rw [h,zero_mul]; omega
    let y : Fin w := ⟨q.val-1,by omega⟩
    have hy : y.val + 1 = q.val := by dsimp [y]; omega
    have he := (hiff y).mpr (by omega)
    have h1 := (S.grid.window (y,a y)).1
    change (y.val+1)*(H/2) ≤ S.grid.row (y,a y) at h1
    rw [hy] at h1
    omega
  · by_cases h : q.val < w
    · let y : Fin w := ⟨q.val,h⟩
      have he := mt (hiff y).mp (lt_irrefl q.val)
      have h1 := (S.grid.window (y,a y)).2
      have hf := S.fits
      change 4 * (S.grid.row (y,a y) + S.grid.gap) ≤ 4 * ((q.val+1)*(H/2)) + H/2 at h1
      rw [Nat.add_mul,one_mul] at h1
      omega
    · have hu := S.grid.bins.2
      rw [Nat.add_mul] at hu
      rw [show q.val = w by omega]
      omega

lemma failure_count (f : Finset (Mark w m)) (q : Fin (w+1)) :
    ((S.seam K i).segmentFailures f (chosen a) (lower a q)).card ≤ 16*H := by
  let I := Finset.Icc (origin H q) (origin H q + 2*(H:ℤ))
  have hh : I.card ≤ 16*H := by
    have := S.grid.size
    unfold I
    rw [Int.card_Icc]; omega
  refine le_trans (Finset.card_le_card_of_injOn (fun p => (S.grid.row p : ℤ)) ?_ ?_) hh
  · intro p hp
    obtain ⟨h1,h2⟩ := S.grid.row_inside p
    exact Finset.mem_Icc.mpr (S.group_bounds K i a (z := S.grid.row p) (by omega) (by omega) (Finset.mem_filter.mp hp).2)
  · intro p _ q _ he
    apply S.grid.row_inj
    change (S.grid.row p : ℤ) = S.grid.row q at he
    exact_mod_cast he

lemma center_bounds (s : Finset (Mark w m)) (q : Fin (w+1)) (p : ℕ × Finset Site)
    (hp : p ∈ (S.seam K i).segmentLabels s (chosen a) (lower a q)) :
    l1Dist (wall L H n i.val,origin H q) ((S.seam K i).G.center p.2) ≤ 16*H := by
  let Z := StripCuts.system K true (wall L H n) i.val
  have ht := (S.seam K i).segment_sub s (chosen a) (lower a q) hp
  have hx : p.2 ∈ AxisCut.labels Z true (wall L H n i.val) := (Finset.mem_product.mp ht).2
  have hl := AxisCut.centered Z true (wall L H n i.val) p.2 hx
  have hc : (S.seam K i).G.center p.2 ∈ openSquare L :=
    Finset.mem_powerset.mp (AxisCut.sub Z true (wall L H n i.val) hx) hl
  have hb : (wall L H n i.val - ((S.seam K i).G.center p.2).1).natAbs ≤ P.r :=
    AxisCut.in_band _ _ _ hx hl
  simp only [openSquare,openRect,Finset.mem_product,Finset.mem_Icc] at hc
  have hh := S.group_bounds K i a hc.2.1 hc.2.2 (Finset.mem_filter.mp hp).2
  have hf := S.fits
  have hs := S.grid.space
  unfold l1Dist
  omega

lemma segment_product {s f : Finset (Mark w m)} (ht : chosen a ⊆ s) (hf : Disjoint s f) :
    let V := S.seam K i
    V.weight ℓ s f = (GapTrial.mass V.D (V.trialError ℓ) s f : ℂ) •
      LegProduct.prod (V.segmentWeight s f (chosen a)) (groups a).toList := by
  intro V
  exact V.weight_product _ (V.ratios (zero_le_one.trans S.scale) (S.bounds K i).1)
    ht (Disjoint.mono_left ht hf) (fun _ _ => S.to_group K i a _) (fun _ _ => S.to_group K i a _) _

include S in
lemma cutoff_le (hl : 32 ≤ ℓ) : ThinScale.shells ℓ ≤ ⌈P.cutoff*ℓ⌉₊ :=
  ThinScale.shells_le hl S.depth

theorem thin_order (s f : Finset (Mark w m)) (q : Fin (w+1))
    (hl : 32 ≤ ℓ) (hh : H = ⌈ℓ^P.degree⌉₊)
    (h₁ : ThinScale.start P.moment P.nonneg BallCost.start P.degree ≤ ℓ)
    (h₂ : ThinScale.start P.moment P.nonneg VerticalSeam.correctionCost P.degree ≤ ℓ) :
    let V := S.seam K i
    let X := V.segmentWeight s f (chosen a) (lower a q)
    let Y := (V.slim (S.cutoff_le hl)).segmentWeight s f (chosen a) (lower a q)
    let z := (ℓ^4)⁻¹
    loewnerLe (((1-z:ℝ):ℂ) • X) Y ∧ loewnerLe Y (((1+z:ℝ):ℂ) • X) := by
  intro V X Y z
  refine V.segment_order (S.cutoff_le hl) (zero_le_one.trans S.scale) (S.bounds K i).1
    _ _ (S.center_bounds K i a s q) (ThinScale.decay_nonneg P.degree) (ThinScale.z_small hl).2 ?_
  have hm : V.m ≤ 16*H := by
    have := S.grid.space
    change P.gap ℓ ≤ 16*H
    rw [← S.radius]
    omega
  have hc : V.moment = P.moment := (AxisCut.uniform_cost _ _ _ _).trans S.cost.symm
  have hh' : ∀ ξ, 0 ≤ V.moment ξ := V.moment_nonneg
  have ha : ThinScale.start V.moment hh' BallCost.start P.degree ≤ ℓ := by
    simpa only [ThinScale.start,ThinScale.factor,BallCost.step,hc] using h₁
  have hb : ThinScale.start V.moment hh' VerticalSeam.correctionCost P.degree ≤ ℓ := by
    simpa only [ThinScale.start,ThinScale.factor,BallCost.step,hc] using h₂
  exact ThinScale.segment V.moment hh' hl hh hm le_rfl (S.failure_count K i a f q) ha hb

end Schedule
end Staggered

end PerturbedThermalTriviality
