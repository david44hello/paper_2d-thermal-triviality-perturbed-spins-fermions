-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_TileHypothesis

/-!
# Boundary contacts from separated rectangular legs

We remove the depth-t enlargements of the legs and retain the next
t sites of the core as the test regions. The argument treats the ends
of a strip and a change of side in the same maximum metric.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace TileGeometry

variable {T A : Finset Site} {Lx Ly t g p : ℕ} {H : ℝ} {x y : Site}

lemma mem_enlarge : x ∈ tileEnlarge T t A ↔ x ∈ T ∧ ∃ a ∈ A, linfDist a x ≤ t := by
  simp only [tileEnlarge, Finset.mem_biUnion, linfBall, Finset.mem_filter]
  constructor
  · rintro ⟨a, ha, hx, he⟩
    exact ⟨hx, a, ha, he⟩
  · rintro ⟨hx, a, ha, he⟩
    exact ⟨a, ha, hx, he⟩

lemma double_enlarge (hx : x ∈ tileEnlarge T t (tileEnlarge T t A)) :
    ∃ a ∈ A, linfDist a x ≤ 2 * t := by
  obtain ⟨_, b, hb, hbx⟩ := mem_enlarge.mp hx
  obtain ⟨_, a, ha, hab⟩ := mem_enlarge.mp hb
  exact ⟨a, ha, (linfDist_triangle_b1 a b x).trans (by omega)⟩

/-- The first coordinate counts depth from the assigned side starting at one. -/
def point (Lx Ly : ℕ) (s : RectSide) (z : ℤ) (d : ℕ) : Site :=
  match s with
  | .left => (d, z)
  | .right => (Lx + 1 - (d : ℤ), z)
  | .bottom => (z, d)
  | .top => (z, Ly + 1 - (d : ℤ))

def length (Lx Ly : ℕ) (s : RectSide) : ℕ :=
  match s with
  | .left | .right => Ly
  | .bottom | .top => Lx

lemma point_in {s : RectSide} {z : ℤ} {d : ℕ}
    (hz : 1 ≤ z) (hz' : z ≤ length Lx Ly s)
    (hd : 1 ≤ d) (hx : d ≤ Lx) (hy : d ≤ Ly) :
    point Lx Ly s z d ∈ openRect Lx Ly := by
  cases s <;> simp only [length, point, openRect, Finset.mem_product,
    Finset.mem_Icc] at * <;> omega

lemma point_dist (Lx Ly : ℕ) (s : RectSide) (z : ℤ) (a b : ℕ) :
    linfDist (point Lx Ly s z a) (point Lx Ly s z b) = ((a : ℤ) - b).natAbs := by
  cases s <;> simp only [point, linfDist] <;> omega

lemma point_leg {s : RectSide} {lo hi : ℤ} (ht : 0 < t)
    (hlo : 1 ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ length Lx Ly s)
    (hx : t ≤ Lx) (hy : t ≤ Ly) :
    point Lx Ly s lo t ∈ tileLeg Lx Ly t s lo hi := by
  have hm := point_in hlo (hle.trans hhi) ht hx hy
  refine Finset.mem_filter.mpr ⟨?_, ht, ?_, ?_⟩
  · cases s <;> exact Finset.mem_filter.mpr ⟨hm, by simp only [point]; omega⟩
  · cases s <;> exact le_rfl
  · cases s <;> exact hle

lemma point_outside (s : RectSide) (lo hi : ℤ) (ht : 0 < t) :
    point Lx Ly s lo (2*t+1) ∉ tileEnlarge (openRect Lx Ly) t (tileLeg Lx Ly t s lo hi) := by
  intro h
  obtain ⟨_, a, ha, he⟩ := mem_enlarge.mp h
  cases s <;> simp only [tileLeg, sideCollar, Finset.mem_filter, point, linfDist] at ha he <;> omega

lemma near_leg {s : RectSide} {lo hi : ℤ} (hy : y ∈ openRect Lx Ly)
    (hx : x ∈ tileLeg Lx Ly t s lo hi) (he : linfDist x y ≤ 2*t) :
    y ∈ sideCollar Lx Ly (3*t) s ∧
    lo - 2 * (t : ℤ) ≤ sideLongCoord s y ∧ sideLongCoord s y ≤ hi + 2 * (t : ℤ) := by
  obtain ⟨hcol, ht, hl, hr⟩ := Finset.mem_filter.mp hx
  cases s <;> simp only [sideCollar, Finset.mem_filter, sideLongCoord, linfDist] at hcol hl hr he ⊢
    <;> refine ⟨⟨hy, ?_⟩, ?_, ?_⟩ <;> omega

/-- Local data before enlargement. The clearance is measured on the
input rectangles, so it includes both endpoint losses. -/
structure Layout (Lx Ly t g p : ℕ) (H : ℝ) where
  side : Fin p → RectSide
  lo : Fin p → ℤ
  hi : Fin p → ℤ
  positive : 0 < t
  width : 3*t ≤ g
  roomX : 2*t < Lx
  roomY : 2*t < Ly
  scale : 0 < H
  aspectX : (3 : ℝ)⁻¹ * H ≤ Lx ∧ (Lx : ℝ) ≤ 3 * H
  aspectY : (3 : ℝ)⁻¹ * H ≤ Ly ∧ (Ly : ℝ) ≤ 3 * H
  hp : 1 ≤ p
  hp' : p ≤ 6
  left : (Finset.univ.filter fun i => side i = .left).card ≤ 2
  right : (Finset.univ.filter fun i => side i = .right).card ≤ 2
  bottom : (Finset.univ.filter fun i => side i = .bottom).card ≤ 1
  top : (Finset.univ.filter fun i => side i = .top).card ≤ 1
  fits : ∀ i, 1 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ length Lx Ly (side i)
  clearance : ∀ i j, i ≠ j →
    ∀ a ∈ tileLeg Lx Ly t (side i) (lo i) (hi i),
    ∀ b ∈ tileLeg Lx Ly t (side j) (lo j) (hi j), g + 4*t ≤ linfDist a b
  ordered : ∀ i j, i ≠ j → side i = side j →
    hi i + (g : ℤ) + 4 * (t : ℤ) ≤ lo j ∨ hi j + (g : ℤ) + 4 * (t : ℤ) ≤ lo i

namespace Layout

variable (P : Layout Lx Ly t g p H)

def leg (i : Fin p) := tileLeg Lx Ly t (P.side i) (P.lo i) (P.hi i)
def notch (i : Fin p) := tileEnlarge (openRect Lx Ly) t (P.leg i)
def core := openRect Lx Ly \ Finset.univ.biUnion P.notch
def strip (i : Fin p) := P.core ∩ tileEnlarge (openRect Lx Ly) t (P.notch i)

lemma base (i : Fin p) : point Lx Ly (P.side i) (P.lo i) t ∈ P.leg i := by
  obtain ⟨ha, hb, hc⟩ := P.fits i
  exact point_leg P.positive ha hb hc (by have := P.roomX; omega) (by have := P.roomY; omega)

lemma apart {i j : Fin p} (hne : i ≠ j)
    (ha : ∃ a ∈ P.leg i, linfDist a x ≤ 2*t) (hb : ∃ b ∈ P.leg j, linfDist b y ≤ 2*t) :
    g ≤ linfDist x y := by
  obtain ⟨a, ha, hx⟩ := ha
  obtain ⟨b, hb, hy⟩ := hb
  have := P.clearance i j hne a ha b hb
  rw [linfDist_symm_b1] at hy
  have := linfDist_triangle_b1 a x b
  have := linfDist_triangle_b1 x y b
  omega

lemma near {i : Fin p} (hx : x ∈ P.notch i) : ∃ a ∈ P.leg i, linfDist a x ≤ 2*t := by
  obtain ⟨_, a, ha, hd⟩ := mem_enlarge.mp hx
  exact ⟨a, ha, by omega⟩

lemma disjoint (i j : Fin p) (hne : i ≠ j) : Disjoint (P.notch i) (P.notch j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have h := P.apart hne (P.near hx) (P.near hy)
  rw [linfDist_self_b1] at h
  have := P.positive
  have := P.width
  omega

lemma nonempty (i : Fin p) : (P.strip i).Nonempty := by
  let f := point Lx Ly (P.side i) (P.lo i)
  have ht := P.positive
  have hx := P.roomX
  have hy := P.roomY
  obtain ⟨ha, hb, hc⟩ := P.fits i
  have hy' : f (2*t) ∈ openRect Lx Ly := point_in ha (hb.trans hc) (by omega) (by omega) (by omega)
  have hyB : f (2*t) ∈ P.notch i :=
    mem_enlarge.mpr ⟨hy', f t, P.base i, by unfold f; rw [point_dist]; omega⟩
  have hz : f (2*t+1) ∈ openRect Lx Ly := point_in ha (hb.trans hc) (by omega) hx hy
  have hz' : f (2*t+1) ∈ tileEnlarge (openRect Lx Ly) t (P.notch i) :=
    mem_enlarge.mpr ⟨hz, f (2*t), hyB, by unfold f; rw [point_dist]; omega⟩
  refine ⟨_, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hz, ?_⟩, hz'⟩⟩
  intro h
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
  by_cases hij : i = j
  · subst j; exact point_outside _ _ _ ht hj
  · have he := P.apart hij (double_enlarge hz') (P.near hj)
    rw [linfDist_self_b1] at he
    have := P.width
    omega

lemma bounds {i : Fin p} (hx : x ∈ P.strip i) :
    x ∈ sideCollar Lx Ly (3*t) (P.side i) ∧
    P.lo i - 2 * (t : ℤ) ≤ sideLongCoord (P.side i) x ∧
    sideLongCoord (P.side i) x ≤ P.hi i + 2 * (t : ℤ) := by
  obtain ⟨hD, hB⟩ := Finset.mem_inter.mp hx
  obtain ⟨a, ha, he⟩ := double_enlarge hB
  exact near_leg (Finset.mem_sdiff.mp hD).1 ha he

/-- The enlarged contacts retain all side counts and the required
longitudinal gaps, even when two neighbors lie on one side. -/
def contacts : SideAnchoredContacts Lx Ly g H 1 3 where
  p := p
  hp_pos := P.hp
  hp_le := P.hp'
  K := P.strip
  side := P.side
  t_K := 3*t
  hLx := by have := P.roomX; omega
  hLy := by have := P.roomY; omega
  hg := by have := P.width; have := P.positive; omega
  hH := P.scale
  hCK := zero_lt_one
  hCasp := by norm_num
  htK := by rw [one_mul]; exact_mod_cast P.width
  hAspectX := P.aspectX
  hAspectY := P.aspectY
  hSub := fun _ _ hx => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).1
  hNonempty := P.nonempty
  hCollar := fun _ _ hx => (P.bounds hx).1
  hLeftCard := P.left
  hRightCard := P.right
  hBottomCard := P.bottom
  hTopCard := P.top
  hSep := fun _ _ hij x hx y hy =>
    (P.apart hij (double_enlarge (Finset.mem_inter.mp hx).2)
      (double_enlarge (Finset.mem_inter.mp hy).2)).trans (linfDist_le_l1Dist x y)
  hSameSide := by
    intro i j hij hs
    rcases P.ordered i j hij hs with h | h
    · left
      intro x hx y hy
      have hl := (P.bounds hx).2.2
      have hr := (P.bounds hy).2.1
      rw [← hs] at hr
      omega
    · right
      intro x hx y hy
      have hl := (P.bounds hx).2.1
      have hr := (P.bounds hy).2.2
      rw [← hs] at hr
      omega

lemma notched (u : Site) : IsNotchedCore P.contacts u t (shiftedSites u P.core) := by
  exact ⟨P.lo, P.hi, fun i => ⟨_, P.base i⟩, P.disjoint, fun _ => Finset.inter_subset_right, rfl⟩

lemma core_sub (u : Site) : shiftedSites u P.core ⊆ shiftedRect u Lx Ly :=
  TileShift.subset u Finset.sdiff_subset

lemma strips_sub (u : Site) (i : Fin p) : shiftedSites u (P.strip i) ⊆ shiftedSites u P.core :=
  TileShift.subset u Finset.inter_subset_left

lemma coverage {i : Fin p} (hx : x ∈ P.core) (hy : y ∈ P.notch i) (h : linfDist y x ≤ t) :
    x ∈ P.strip i :=
  Finset.mem_inter.mpr ⟨hx, mem_enlarge.mpr ⟨(Finset.mem_sdiff.mp hx).1, y, hy, h⟩⟩

/-- Use the tile test with the actual enlarged contacts. -/
theorem test {L k r d b : ℕ} {J β a c₀ q ε : ℝ}
    {sys : LocalEvenFermHam (openSquare L) k r J}
    (h : TileContactInput sys β a c₀ q ε d)
    (hb : b = ⌈a * Real.log (Real.log (100 * ((openSquare L).card : ℝ) / ε))⌉₊)
    (P : Layout Lx Ly (b / 100) ((b + 3) / 4) p
      (⌈Real.log (100 * ((openSquare L).card : ℝ) / ε) ^ d⌉₊ : ℝ))
    (u : Site) (hT : shiftedRect u Lx Ly ⊆ openSquare L) :
    SatisfiesFermContactLoewner (P.strips_sub u) q
      (c₀ * Real.log (100 * ((openSquare L).card : ℝ) / ε) ^ (-3 : ℤ))
      (gibbsUnnorm β (sys.HCore ((P.core_sub u).trans hT))) := by
  subst b
  exact h u Lx Ly P.contacts _ hT (P.core_sub u) (P.strips_sub u) (P.notched u)
    (show 3 * _ ≤ 4 * _ from Nat.mul_le_mul_right _ (by decide : 3 ≤ 4))

end Layout

/-- Vertical intervals stop short of each incident horizontal cut.
A free outer boundary imposes no such loss. -/
def trimmed (b Ly : ℕ) (s s' : RectSide) (lo hi : ℤ) : Prop :=
  match s, s' with
  | .left, .bottom | .right, .bottom => (b / 2 : ℕ) ≤ lo
  | .left, .top | .right, .top => hi + ((b / 2 : ℕ) : ℤ) ≤ Ly
  | _, _ => True

lemma half_gap_clearance {b : ℕ} (hb : 100 ≤ b) (hX : b ≤ Lx) (hY : b ≤ Ly)
    {s s' : RectSide} {l h l' h' : ℤ}
    (ha : trimmed b Ly s s' l h) (hb' : trimmed b Ly s' s l' h')
    (horder : s = s' → h + ((b / 2 : ℕ) : ℤ) ≤ l' ∨ h' + ((b / 2 : ℕ) : ℤ) ≤ l)
    (hx : x ∈ tileLeg Lx Ly (b / 100) s l h)
    (hy : y ∈ tileLeg Lx Ly (b / 100) s' l' h') :
    (b + 3) / 4 + 4 * (b / 100) ≤ linfDist x y := by
  obtain ⟨hx, _, hlx, hhx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy, _, hly, hhy⟩ := Finset.mem_filter.mp hy
  unfold linfDist
  cases s <;> cases s' <;>
    simp [sideCollar, sideLongCoord, trimmed] at hx hy hlx hhx hly hhy ha hb' horder <;> omega

/-- Integral half-gaps at seams give the full contact separation after
the two enlargements, including endpoints at adjacent sides. -/
def ofHalfGaps {b : ℕ} (hb : 100 ≤ b) (hX : b ≤ Lx) (hY : b ≤ Ly)
    (scale : 0 < H)
    (aspectX : (3 : ℝ)⁻¹ * H ≤ Lx ∧ (Lx : ℝ) ≤ 3 * H)
    (aspectY : (3 : ℝ)⁻¹ * H ≤ Ly ∧ (Ly : ℝ) ≤ 3 * H)
    (side : Fin p → RectSide) (lo hi : Fin p → ℤ)
    (hp : 1 ≤ p) (hp' : p ≤ 6)
    (left : (Finset.univ.filter fun i => side i = .left).card ≤ 2)
    (right : (Finset.univ.filter fun i => side i = .right).card ≤ 2)
    (bottom : (Finset.univ.filter fun i => side i = .bottom).card ≤ 1)
    (top : (Finset.univ.filter fun i => side i = .top).card ≤ 1)
    (fits : ∀ i, 1 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ length Lx Ly (side i))
    (ends : ∀ i j, i ≠ j → trimmed b Ly (side i) (side j) (lo i) (hi i))
    (order : ∀ i j, i ≠ j → side i = side j →
      hi i + ((b / 2 : ℕ) : ℤ) ≤ lo j ∨ hi j + ((b / 2 : ℕ) : ℤ) ≤ lo i) :
    Layout Lx Ly (b / 100) ((b + 3) / 4) p H where
  side := side
  lo := lo
  hi := hi
  positive := by omega
  width := by omega
  roomX := by omega
  roomY := by omega
  scale := scale
  aspectX := aspectX
  aspectY := aspectY
  hp := hp
  hp' := hp'
  left := left
  right := right
  bottom := bottom
  top := top
  fits := fits
  clearance := fun i j hij _ hx _ hy =>
    half_gap_clearance hb hX hY (ends i j hij) (ends j i hij.symm) (order i j hij) hx hy
  ordered := by
    intro i j hij hs
    have := order i j hij hs
    omega

end TileGeometry

end PerturbedThermalTriviality
