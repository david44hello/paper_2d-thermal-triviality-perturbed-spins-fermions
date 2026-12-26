-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Defs

/-!
# Corner neighborhood and pair count (`[GoI, Lemma 2.6]`)

Self-contained elementary proof of `[GoI, Lemma 2.6]` (eq. `(2.6)`) on finite two-dimensional
rectangles with side-anchored boundary contact strips `K₁, …, K_p`.
-/

@[expose] public section

namespace PerturbedThermalTriviality

private lemma card_Icc_int_le (a b : ℤ) (k : ℕ) (h : b - a ≤ (k : ℤ)) :
    (Finset.Icc a b).card ≤ k + 1 := by
  rw [Int.card_Icc]
  omega

private lemma card_rect_subset_le {S : Finset Site} (ax bx ay by_ : ℤ) (kx ky : ℕ)
    (hsub : ∀ x ∈ S, ax ≤ x.1 ∧ x.1 ≤ bx ∧ ay ≤ x.2 ∧ x.2 ≤ by_)
    (hx : bx - ax ≤ (kx : ℤ)) (hy : by_ - ay ≤ (ky : ℤ)) :
    S.card ≤ (kx + 1) * (ky + 1) := by
  have h1 : S ⊆ Finset.Icc ax bx ×ˢ Finset.Icc ay by_ := by
    intro x hxS
    rcases hsub x hxS with ⟨h1, h2, h3, h4⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_Icc.mpr ⟨h3, h4⟩⟩
  calc S.card
      ≤ (Finset.Icc ax bx ×ˢ Finset.Icc ay by_).card := Finset.card_le_card h1
    _ = (Finset.Icc ax bx).card * (Finset.Icc ay by_).card := Finset.card_product _ _
    _ ≤ (kx + 1) * (ky + 1) := Nat.mul_le_mul (card_Icc_int_le ax bx kx hx) (card_Icc_int_le ay by_ ky hy)

private lemma l1Dist_comm (x y : Site) : l1Dist x y = l1Dist y x := by
  unfold l1Dist
  omega

private lemma l1Dist_triangle (x y z : Site) : l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  unfold l1Dist
  have h1 : (x.1 - z.1).natAbs ≤ (x.1 - y.1).natAbs + (y.1 - z.1).natAbs := by
    have := Int.natAbs_add_le (x.1 - y.1) (y.1 - z.1)
    rwa [sub_add_sub_cancel] at this
  have h2 : (x.2 - z.2).natAbs ≤ (x.2 - y.2).natAbs + (y.2 - z.2).natAbs := by
    have := Int.natAbs_add_le (x.2 - y.2) (y.2 - z.2)
    rwa [sub_add_sub_cancel] at this
  omega

private lemma card_l1Sphere_le (x : Site) (s : ℕ) (hs : 1 ≤ s) :
    ((Finset.Icc (x.1 - s) (x.1 + s) ×ˢ Finset.Icc (x.2 - s) (x.2 + s)).filter
      fun y => l1Dist x y = s).card ≤ 4 * s + 2 := by
  -- Map each y on the sphere to (y.1 - x.1 ∈ [-s, s], sign of y.2 - x.2 ∈ Bool)
  let f : Site → ℤ × Bool := fun y => (y.1, decide (x.2 ≤ y.2))
  let S := (Finset.Icc (x.1 - s) (x.1 + s) ×ˢ Finset.Icc (x.2 - s) (x.2 + s)).filter
    fun y => l1Dist x y = s
  have hinj : Set.InjOn f (S : Set Site) := by
    intro y₁ hy₁ y₂ hy₂ hfeq
    simp only [Finset.mem_coe, S, Finset.mem_filter] at hy₁ hy₂
    simp only [f, Prod.mk.injEq, decide_eq_decide] at hfeq
    rcases hfeq with ⟨hx1, hsign⟩
    have hd1 : (x.1 - y₁.1).natAbs + (x.2 - y₁.2).natAbs = s := hy₁.2
    have hd2 : (x.1 - y₂.1).natAbs + (x.2 - y₂.2).natAbs = s := hy₂.2
    rw [hx1] at hd1
    have hnat : (x.2 - y₁.2).natAbs = (x.2 - y₂.2).natAbs := by omega
    have hy2eq : y₁.2 = y₂.2 := by
      by_cases h1 : x.2 ≤ y₁.2
      · have h2 : x.2 ≤ y₂.2 := hsign.mp h1
        omega
      · have h2 : ¬ x.2 ≤ y₂.2 := fun h => h1 (hsign.mpr h)
        omega
    exact Prod.ext hx1 hy2eq
  have himg : S.image f ⊆ Finset.Icc (x.1 - s) (x.1 + s) ×ˢ (Finset.univ : Finset Bool) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_product] at hy
    exact Finset.mem_product.mpr ⟨hy.1.1, Finset.mem_univ _⟩
  have hcard : S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
  rw [hcard]
  have hle := Finset.card_le_card himg
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Int.card_Icc] at hle
  omega

private lemma mem_openRect_iff {Lx Ly : ℕ} {x : Site} :
    x ∈ openRect Lx Ly ↔ (1 : ℤ) ≤ x.1 ∧ x.1 ≤ (Lx : ℤ) ∧ (1 : ℤ) ≤ x.2 ∧ x.2 ≤ (Ly : ℤ) := by
  simp [openRect, Finset.mem_product, Finset.mem_Icc, and_assoc]

private lemma mem_sideCollar_bounds {Lx Ly t : ℕ} {s : RectSide} {x : Site}
    (hx : x ∈ sideCollar Lx Ly t s) :
    x ∈ openRect Lx Ly ∧
    (s = RectSide.left → x.1 ≤ 1 + (t : ℤ)) ∧
    (s = RectSide.right → (Lx : ℤ) ≤ x.1 + (t : ℤ)) ∧
    (s = RectSide.bottom → x.2 ≤ 1 + (t : ℤ)) ∧
    (s = RectSide.top → (Ly : ℤ) ≤ x.2 + (t : ℤ)) := by
  cases s <;> simp only [sideCollar, Finset.mem_filter] at hx <;>
    refine ⟨hx.1, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h <;> exact hx.2

/-- Pairwise neighborhood bound for a single pair of distinct strips `(i, j)` at distance `r`:
counts all `x ∈ openRect Lx Ly` within `ℓ¹`-distance `r` of BOTH `K_i` and `K_j` (when `g ≤ 2 * r`). -/
private lemma pair_second_nearest_bound
    {Lx Ly g : ℕ} {H_side C_K C_asp : ℝ}
    (C : SideAnchoredContacts Lx Ly g H_side C_K C_asp)
    (i j : Fin C.p) (hij : i ≠ j) (r : ℕ) (hr : g ≤ 2 * r) :
    (((openRect Lx Ly).filter fun x =>
      (∃ y ∈ C.K i, l1Dist x y ≤ r) ∧ (∃ z ∈ C.K j, l1Dist x z ≤ r)).card : ℝ) ≤
      (4 * C_asp ^ 2 * (4 * C_K + 6) ^ 2) * (r : ℝ) ^ 2 := by
  set S := (openRect Lx Ly).filter fun x =>
    (∃ y ∈ C.K i, l1Dist x y ≤ r) ∧ (∃ z ∈ C.K j, l1Dist x z ≤ r)
  have hr_pos : 1 ≤ r := by
    have := C.hg
    omega
  have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
  have htK_r : (C.t_K : ℝ) ≤ 2 * C_K * (r : ℝ) := by
    have hg_r : (g : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hr
    nlinarith [C.htK, C.hCK]
  -- Helper: bound S.card ≤ (kx + 1)*(ky + 1) when kx, ky are linear in (t_K, r)
  have finish_box : ∀ (ax bx ay by_ : ℤ) (kx ky : ℕ),
      (∀ x ∈ S, ax ≤ x.1 ∧ x.1 ≤ bx ∧ ay ≤ x.2 ∧ x.2 ≤ by_) →
      bx - ax ≤ (kx : ℤ) → by_ - ay ≤ (ky : ℤ) →
      (kx : ℝ) + 1 ≤ 2 * C_asp * (4 * C_K + 6) * (r : ℝ) →
      (ky : ℝ) + 1 ≤ 2 * C_asp * (4 * C_K + 6) * (r : ℝ) →
      (S.card : ℝ) ≤ (4 * C_asp ^ 2 * (4 * C_K + 6) ^ 2) * (r : ℝ) ^ 2 := by
    intro ax bx ay by_ kx ky hsub hbx hby hkx hky
    have hc : S.card ≤ (kx + 1) * (ky + 1) := card_rect_subset_le ax bx ay by_ kx ky hsub hbx hby
    have hcr : (S.card : ℝ) ≤ ((kx : ℝ) + 1) * ((ky : ℝ) + 1) := by exact_mod_cast hc
    have hpos : 0 ≤ (kx : ℝ) + 1 := by positivity
    have hpos2 : 0 ≤ 2 * C_asp * (4 * C_K + 6) * (r : ℝ) := by
      have := C.hCasp; have := C.hCK; positivity
    calc (S.card : ℝ)
        ≤ ((kx : ℝ) + 1) * ((ky : ℝ) + 1) := hcr
      _ ≤ (2 * C_asp * (4 * C_K + 6) * (r : ℝ)) * (2 * C_asp * (4 * C_K + 6) * (r : ℝ)) :=
          mul_le_mul hkx hky (by positivity) hpos2
      _ = (4 * C_asp ^ 2 * (4 * C_K + 6) ^ 2) * (r : ℝ) ^ 2 := by ring
  -- Also if S is empty, done immediately
  by_cases hSne : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty, Nat.cast_zero]
    have := C.hCasp; have := C.hCK; positivity
  rcases hSne with ⟨x₀, hx₀⟩
  simp only [S, Finset.mem_filter] at hx₀
  rcases hx₀ with ⟨hx₀rect, ⟨y₀, hy₀, hxy₀⟩, ⟨z₀, hz₀, hxz₀⟩⟩
  have hCasp1 : (1 : ℝ) ≤ C_asp := C.hCasp
  have hCK0 : (0 : ℝ) < C_K := C.hCK
  -- Case split on (C.side i, C.side j)
  rcases hsi : C.side i with _ | _ | _ | _ <;> rcases hsj : C.side j with _ | _ | _ | _
  -- 1. (left, left): same side
  · have hsame := C.hSameSide i j hij (hsi.trans hsj.symm)
    rcases hsame with hord | hord
    · -- y.2 + g ≤ z.2 for all y ∈ K_i, z ∈ K_j
      have hmax : (C.K i).Nonempty := C.hNonempty i
      let M := ((C.K i).image Prod.snd).max' (hmax.image _)
      have hM_mem : ∃ yM ∈ C.K i, yM.2 = M := by
        have := Finset.max'_mem ((C.K i).image Prod.snd) (hmax.image _)
        rcases Finset.mem_image.mp this with ⟨yM, hyM, hEq⟩
        exact ⟨yM, hyM, hEq⟩
      rcases hM_mem with ⟨yM, hyM, hyM2⟩
      apply finish_box 1 (1 + C.t_K + r) (M - 3 * r) (M + r) (C.t_K + r) (4 * r)
      · intro x hx
        simp only [S, Finset.mem_filter] at hx
        rcases hx with ⟨hxrect, ⟨y, hy, hxy⟩, ⟨z, hz, hxz⟩⟩
        have hxB := mem_openRect_iff.mp hxrect
        have hyC := mem_sideCollar_bounds (C.hCollar i hy)
        have hy1 : y.1 ≤ 1 + (C.t_K : ℤ) := hyC.2.1 hsi
        have hy2_le : y.2 ≤ M := Finset.le_max' _ _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
        have hM_le_z : M + (g : ℤ) ≤ z.2 := by
          have := hord yM hyM z hz
          simpa [hsi, sideLongCoord, hyM2] using this
        have hxy' : (x.1 - y.1).natAbs + (x.2 - y.2).natAbs ≤ r := hxy
        have hxz' : (x.1 - z.1).natAbs + (x.2 - z.2).natAbs ≤ r := hxz
        refine ⟨hxB.1, ?_, ?_, ?_⟩ <;> omega
      · omega
      · omega
      · push_cast; nlinarith
      · push_cast; nlinarith
    · -- z.2 + g ≤ y.2 for all y ∈ K_i, z ∈ K_j
      have hmax : (C.K j).Nonempty := C.hNonempty j
      let M := ((C.K j).image Prod.snd).max' (hmax.image _)
      have hM_mem : ∃ zM ∈ C.K j, zM.2 = M := by
        have := Finset.max'_mem ((C.K j).image Prod.snd) (hmax.image _)
        rcases Finset.mem_image.mp this with ⟨zM, hzM, hEq⟩
        exact ⟨zM, hzM, hEq⟩
      rcases hM_mem with ⟨zM, hzM, hzM2⟩
      apply finish_box 1 (1 + C.t_K + r) (M - 3 * r) (M + r) (C.t_K + r) (4 * r)
      · intro x hx
        simp only [S, Finset.mem_filter] at hx
        rcases hx with ⟨hxrect, ⟨y, hy, hxy⟩, ⟨z, hz, hxz⟩⟩
        have hxB := mem_openRect_iff.mp hxrect
        have hyC := mem_sideCollar_bounds (C.hCollar i hy)
        have hy1 : y.1 ≤ 1 + (C.t_K : ℤ) := hyC.2.1 hsi
        have hz2_le : z.2 ≤ M := Finset.le_max' _ _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
        have hM_le_y : M + (g : ℤ) ≤ y.2 := by
          have := hord y hy zM hzM
          simpa [hsi, sideLongCoord, hzM2] using this
        have hxy' : (x.1 - y.1).natAbs + (x.2 - y.2).natAbs ≤ r := hxy
        have hxz' : (x.1 - z.1).natAbs + (x.2 - z.2).natAbs ≤ r := hxz
        refine ⟨hxB.1, ?_, ?_, ?_⟩ <;> omega
      · omega
      · omega
      · push_cast; nlinarith
      · push_cast; nlinarith
  -- 2. (left, right): opposite sides
  · have hy0C := mem_sideCollar_bounds (C.hCollar i hy₀)
    have hz0C := mem_sideCollar_bounds (C.hCollar j hz₀)
    have hy01 : y₀.1 ≤ 1 + (C.t_K : ℤ) := hy0C.2.1 hsi
    have hz01 : (Lx : ℤ) ≤ z₀.1 + (C.t_K : ℤ) := hz0C.2.2.1 hsj
    have hLx_le : Lx ≤ 1 + 2 * C.t_K + 2 * r := by
      have h1 : (x₀.1 - y₀.1).natAbs + (x₀.2 - y₀.2).natAbs ≤ r := hxy₀
      have h2 : (x₀.1 - z₀.1).natAbs + (x₀.2 - z₀.2).natAbs ≤ r := hxz₀
      omega
    have hLy_le : (Ly : ℝ) ≤ C_asp ^ 2 * (Lx : ℝ) := by
      have h1 : C_asp⁻¹ * H_side ≤ (Lx : ℝ) := C.hAspectX.1
      have h2 : (Ly : ℝ) ≤ C_asp * H_side := C.hAspectY.2
      have hpos : 0 < C_asp := by linarith
      have hH : H_side ≤ C_asp * (Lx : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul] at this
      nlinarith
    have hSrect : S.card ≤ Lx * Ly := by
      have hsub : S ⊆ openRect Lx Ly := Finset.filter_subset _ _
      calc S.card ≤ (openRect Lx Ly).card := Finset.card_le_card hsub
        _ = Lx * Ly := by
          simp [openRect, Finset.card_product, Int.card_Icc]
    have hSreal : (S.card : ℝ) ≤ (Lx : ℝ) * (Ly : ℝ) := by exact_mod_cast hSrect
    have hLxr : (Lx : ℝ) ≤ (4 * C_K + 3) * (r : ℝ) := by
      have : (Lx : ℝ) ≤ 1 + 2 * (C.t_K : ℝ) + 2 * (r : ℝ) := by exact_mod_cast hLx_le
      nlinarith
    have hLx0 : (0 : ℝ) ≤ (Lx : ℝ) := Nat.cast_nonneg Lx
    calc (S.card : ℝ)
        ≤ (Lx : ℝ) * (Ly : ℝ) := hSreal
      _ ≤ (Lx : ℝ) * (C_asp ^ 2 * (Lx : ℝ)) := mul_le_mul_of_nonneg_left hLy_le hLx0
      _ = C_asp ^ 2 * (Lx : ℝ) ^ 2 := by ring
      _ ≤ C_asp ^ 2 * ((4 * C_K + 3) * (r : ℝ)) ^ 2 := by
          gcongr
      _ ≤ (4 * C_asp ^ 2 * (4 * C_K + 6) ^ 2) * (r : ℝ) ^ 2 := by
          have hsq : (4 * C_K + 3) ^ 2 ≤ 4 * (4 * C_K + 6) ^ 2 := by nlinarith
          calc C_asp ^ 2 * ((4 * C_K + 3) * (r : ℝ)) ^ 2
              = (C_asp ^ 2 * (r : ℝ) ^ 2) * (4 * C_K + 3) ^ 2 := by ring
            _ ≤ (C_asp ^ 2 * (r : ℝ) ^ 2) * (4 * (4 * C_K + 6) ^ 2) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = (4 * C_asp ^ 2 * (4 * C_K + 6) ^ 2) * (r : ℝ) ^ 2 := by ring
  -- 3. (left, bottom): adjacent sides
  · apply finish_box 1 (1 + C.t_K + r) 1 (1 + C.t_K + r) (C.t_K + r) (C.t_K + r)
    · intro x hx
      simp only [S, Finset.mem_filter] at hx
      rcases hx with ⟨hxrect, ⟨y, hy, hxy⟩, ⟨z, hz, hxz⟩⟩
      have hxB := mem_openRect_iff.mp hxrect
      have hy1 : y.1 ≤ 1 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar i hy)).2.1 hsi
      have hz2 : z.2 ≤ 1 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar j hz)).2.2.2.1 hsj
      have hxy' : (x.1 - y.1).natAbs + (x.2 - y.2).natAbs ≤ r := hxy
      have hxz' : (x.1 - z.1).natAbs + (x.2 - z.2).natAbs ≤ r := hxz
      refine ⟨hxB.1, ?_, hxB.2.2.1, ?_⟩ <;> omega
    · omega
    · omega
    · push_cast; nlinarith
    · push_cast; nlinarith
  -- 4. (left, top): adjacent sides
  · apply finish_box 1 (1 + C.t_K + r) ((Ly : ℤ) - C.t_K - r) Ly (C.t_K + r) (C.t_K + r)
    · intro x hx
      simp only [S, Finset.mem_filter] at hx
      rcases hx with ⟨hxrect, ⟨y, hy, hxy⟩, ⟨z, hz, hxz⟩⟩
      have hxB := mem_openRect_iff.mp hxrect
      have hy1 : y.1 ≤ 1 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar i hy)).2.1 hsi
      have hz2 : (Ly : ℤ) ≤ z.2 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar j hz)).2.2.2.2 hsj
      have hxy' : (x.1 - y.1).natAbs + (x.2 - y.2).natAbs ≤ r := hxy
      have hxz' : (x.1 - z.1).natAbs + (x.2 - z.2).natAbs ≤ r := hxz
      refine ⟨hxB.1, ?_, ?_, hxB.2.2.2⟩ <;> omega
    · omega
    · omega
    · push_cast; nlinarith
    · push_cast; nlinarith
  -- 5. (right, left): opposite sides
  · have hy01 : (Lx : ℤ) ≤ y₀.1 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar i hy₀)).2.2.1 hsi
    have hz01 : z₀.1 ≤ 1 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar j hz₀)).2.1 hsj
    have hLx_le : Lx ≤ 1 + 2 * C.t_K + 2 * r := by
      have h1 : (x₀.1 - y₀.1).natAbs + (x₀.2 - y₀.2).natAbs ≤ r := hxy₀
      have h2 : (x₀.1 - z₀.1).natAbs + (x₀.2 - z₀.2).natAbs ≤ r := hxz₀
      omega
    have hLy_le : (Ly : ℝ) ≤ C_asp ^ 2 * (Lx : ℝ) := by
      have h1 : C_asp⁻¹ * H_side ≤ (Lx : ℝ) := C.hAspectX.1
      have h2 : (Ly : ℝ) ≤ C_asp * H_side := C.hAspectY.2
      have hpos : 0 < C_asp := by linarith
      have hH : H_side ≤ C_asp * (Lx : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul] at this
      nlinarith
    have hSrect : S.card ≤ Lx * Ly := by
      have hsub : S ⊆ openRect Lx Ly := Finset.filter_subset _ _
      calc S.card ≤ (openRect Lx Ly).card := Finset.card_le_card hsub
        _ = Lx * Ly := by simp [openRect, Finset.card_product, Int.card_Icc]
    have hSreal : (S.card : ℝ) ≤ (Lx : ℝ) * (Ly : ℝ) := by exact_mod_cast hSrect
    have hLxr : (Lx : ℝ) ≤ (4 * C_K + 3) * (r : ℝ) := by
      have : (Lx : ℝ) ≤ 1 + 2 * (C.t_K : ℝ) + 2 * (r : ℝ) := by exact_mod_cast hLx_le
      nlinarith
    have hLx0 : (0 : ℝ) ≤ (Lx : ℝ) := Nat.cast_nonneg Lx
    calc (S.card : ℝ)
        ≤ (Lx : ℝ) * (Ly : ℝ) := hSreal
      _ ≤ (Lx : ℝ) * (C_asp ^ 2 * (Lx : ℝ)) := mul_le_mul_of_nonneg_left hLy_le hLx0
      _ = C_asp ^ 2 * (Lx : ℝ) ^ 2 := by ring
      _ ≤ C_asp ^ 2 * ((4 * C_K + 3) * (r : ℝ)) ^ 2 := by gcongr
      _ ≤ (4 * C_asp ^ 2 * (4 * C_K + 6) ^ 2) * (r : ℝ) ^ 2 := by
          have hsq : (4 * C_K + 3) ^ 2 ≤ 4 * (4 * C_K + 6) ^ 2 := by nlinarith
          calc C_asp ^ 2 * ((4 * C_K + 3) * (r : ℝ)) ^ 2
              = (C_asp ^ 2 * (r : ℝ) ^ 2) * (4 * C_K + 3) ^ 2 := by ring
            _ ≤ (C_asp ^ 2 * (r : ℝ) ^ 2) * (4 * (4 * C_K + 6) ^ 2) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = (4 * C_asp ^ 2 * (4 * C_K + 6) ^ 2) * (r : ℝ) ^ 2 := by ring
  -- 6. (right, right): same side
  · have hsame := C.hSameSide i j hij (hsi.trans hsj.symm)
    rcases hsame with hord | hord
    · have hmax : (C.K i).Nonempty := C.hNonempty i
      let M := ((C.K i).image Prod.snd).max' (hmax.image _)
      have hM_mem : ∃ yM ∈ C.K i, yM.2 = M := by
        have := Finset.max'_mem ((C.K i).image Prod.snd) (hmax.image _)
        rcases Finset.mem_image.mp this with ⟨yM, hyM, hEq⟩
        exact ⟨yM, hyM, hEq⟩
      rcases hM_mem with ⟨yM, hyM, hyM2⟩
      apply finish_box ((Lx : ℤ) - C.t_K - r) Lx (M - 3 * r) (M + r) (C.t_K + r) (4 * r)
      · intro x hx
        simp only [S, Finset.mem_filter] at hx
        rcases hx with ⟨hxrect, ⟨y, hy, hxy⟩, ⟨z, hz, hxz⟩⟩
        have hxB := mem_openRect_iff.mp hxrect
        have hy1 : (Lx : ℤ) ≤ y.1 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar i hy)).2.2.1 hsi
        have hy2_le : y.2 ≤ M := Finset.le_max' _ _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
        have hM_le_z : M + (g : ℤ) ≤ z.2 := by
          have := hord yM hyM z hz
          simpa [hsi, sideLongCoord, hyM2] using this
        have hxy' : (x.1 - y.1).natAbs + (x.2 - y.2).natAbs ≤ r := hxy
        have hxz' : (x.1 - z.1).natAbs + (x.2 - z.2).natAbs ≤ r := hxz
        refine ⟨?_, hxB.2.1, ?_, ?_⟩ <;> omega
      · omega
      · omega
      · push_cast; nlinarith
      · push_cast; nlinarith
    · have hmax : (C.K j).Nonempty := C.hNonempty j
      let M := ((C.K j).image Prod.snd).max' (hmax.image _)
      have hM_mem : ∃ zM ∈ C.K j, zM.2 = M := by
        have := Finset.max'_mem ((C.K j).image Prod.snd) (hmax.image _)
        rcases Finset.mem_image.mp this with ⟨zM, hzM, hEq⟩
        exact ⟨zM, hzM, hEq⟩
      rcases hM_mem with ⟨zM, hzM, hzM2⟩
      apply finish_box ((Lx : ℤ) - C.t_K - r) Lx (M - 3 * r) (M + r) (C.t_K + r) (4 * r)
      · intro x hx
        simp only [S, Finset.mem_filter] at hx
        rcases hx with ⟨hxrect, ⟨y, hy, hxy⟩, ⟨z, hz, hxz⟩⟩
        have hxB := mem_openRect_iff.mp hxrect
        have hy1 : (Lx : ℤ) ≤ y.1 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar i hy)).2.2.1 hsi
        have hz2_le : z.2 ≤ M := Finset.le_max' _ _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
        have hM_le_y : M + (g : ℤ) ≤ y.2 := by
          have := hord y hy zM hzM
          simpa [hsi, sideLongCoord, hzM2] using this
        have hxy' : (x.1 - y.1).natAbs + (x.2 - y.2).natAbs ≤ r := hxy
        have hxz' : (x.1 - z.1).natAbs + (x.2 - z.2).natAbs ≤ r := hxz
        refine ⟨?_, hxB.2.1, ?_, ?_⟩ <;> omega
      · omega
      · omega
      · push_cast; nlinarith
      · push_cast; nlinarith
  -- 7. (right, bottom): adjacent sides
  · apply finish_box ((Lx : ℤ) - C.t_K - r) Lx 1 (1 + C.t_K + r) (C.t_K + r) (C.t_K + r)
    · intro x hx
      simp only [S, Finset.mem_filter] at hx
      rcases hx with ⟨hxrect, ⟨y, hy, hxy⟩, ⟨z, hz, hxz⟩⟩
      have hxB := mem_openRect_iff.mp hxrect
      have hy1 : (Lx : ℤ) ≤ y.1 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar i hy)).2.2.1 hsi
      have hz2 : z.2 ≤ 1 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar j hz)).2.2.2.1 hsj
      have hxy' : (x.1 - y.1).natAbs + (x.2 - y.2).natAbs ≤ r := hxy
      have hxz' : (x.1 - z.1).natAbs + (x.2 - z.2).natAbs ≤ r := hxz
      refine ⟨?_, hxB.2.1, hxB.2.2.1, ?_⟩ <;> omega
    · omega
    · omega
    · push_cast; nlinarith
    · push_cast; nlinarith
  -- 8. (right, top): adjacent sides
  · apply finish_box ((Lx : ℤ) - C.t_K - r) Lx ((Ly : ℤ) - C.t_K - r) Ly (C.t_K + r) (C.t_K + r)
    · intro x hx
      simp only [S, Finset.mem_filter] at hx
      rcases hx with ⟨hxrect, ⟨y, hy, hxy⟩, ⟨z, hz, hxz⟩⟩
      have hxB := mem_openRect_iff.mp hxrect
      have hy1 : (Lx : ℤ) ≤ y.1 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar i hy)).2.2.1 hsi
      have hz2 : (Ly : ℤ) ≤ z.2 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar j hz)).2.2.2.2 hsj
      have hxy' : (x.1 - y.1).natAbs + (x.2 - y.2).natAbs ≤ r := hxy
      have hxz' : (x.1 - z.1).natAbs + (x.2 - z.2).natAbs ≤ r := hxz
      refine ⟨?_, hxB.2.1, ?_, hxB.2.2.2⟩ <;> omega
    · omega
    · omega
    · push_cast; nlinarith
    · push_cast; nlinarith
  -- 9. (bottom, left): adjacent sides
  · apply finish_box 1 (1 + C.t_K + r) 1 (1 + C.t_K + r) (C.t_K + r) (C.t_K + r)
    · intro x hx
      simp only [S, Finset.mem_filter] at hx
      rcases hx with ⟨hxrect, ⟨y, hy, hxy⟩, ⟨z, hz, hxz⟩⟩
      have hxB := mem_openRect_iff.mp hxrect
      have hy2 : y.2 ≤ 1 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar i hy)).2.2.2.1 hsi
      have hz1 : z.1 ≤ 1 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar j hz)).2.1 hsj
      have hxy' : (x.1 - y.1).natAbs + (x.2 - y.2).natAbs ≤ r := hxy
      have hxz' : (x.1 - z.1).natAbs + (x.2 - z.2).natAbs ≤ r := hxz
      refine ⟨hxB.1, ?_, hxB.2.2.1, ?_⟩ <;> omega
    · omega
    · omega
    · push_cast; nlinarith
    · push_cast; nlinarith
  -- 10. (bottom, right): adjacent sides
  · apply finish_box ((Lx : ℤ) - C.t_K - r) Lx 1 (1 + C.t_K + r) (C.t_K + r) (C.t_K + r)
    · intro x hx
      simp only [S, Finset.mem_filter] at hx
      rcases hx with ⟨hxrect, ⟨y, hy, hxy⟩, ⟨z, hz, hxz⟩⟩
      have hxB := mem_openRect_iff.mp hxrect
      have hy2 : y.2 ≤ 1 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar i hy)).2.2.2.1 hsi
      have hz1 : (Lx : ℤ) ≤ z.1 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar j hz)).2.2.1 hsj
      have hxy' : (x.1 - y.1).natAbs + (x.2 - y.2).natAbs ≤ r := hxy
      have hxz' : (x.1 - z.1).natAbs + (x.2 - z.2).natAbs ≤ r := hxz
      refine ⟨?_, hxB.2.1, hxB.2.2.1, ?_⟩ <;> omega
    · omega
    · omega
    · push_cast; nlinarith
    · push_cast; nlinarith
  -- 11. (bottom, bottom): impossible since at most 1 strip on bottom
  · exfalso
    have hcard := C.hBottomCard
    have h2 : ({i, j} : Finset (Fin C.p)) ⊆ Finset.univ.filter (fun k => C.side k = RectSide.bottom) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hk with rfl | rfl <;> assumption
    have := Finset.card_le_card h2
    rw [Finset.card_pair hij] at this
    omega
  -- 12. (bottom, top): opposite sides
  · have hy02 : y₀.2 ≤ 1 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar i hy₀)).2.2.2.1 hsi
    have hz02 : (Ly : ℤ) ≤ z₀.2 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar j hz₀)).2.2.2.2 hsj
    have hLy_le : Ly ≤ 1 + 2 * C.t_K + 2 * r := by
      have h1 : (x₀.1 - y₀.1).natAbs + (x₀.2 - y₀.2).natAbs ≤ r := hxy₀
      have h2 : (x₀.1 - z₀.1).natAbs + (x₀.2 - z₀.2).natAbs ≤ r := hxz₀
      omega
    have hLx_le : (Lx : ℝ) ≤ C_asp ^ 2 * (Ly : ℝ) := by
      have h1 : C_asp⁻¹ * H_side ≤ (Ly : ℝ) := C.hAspectY.1
      have h2 : (Lx : ℝ) ≤ C_asp * H_side := C.hAspectX.2
      have hpos : 0 < C_asp := by linarith
      have hH : H_side ≤ C_asp * (Ly : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul] at this
      nlinarith
    have hSrect : S.card ≤ Lx * Ly := by
      have hsub : S ⊆ openRect Lx Ly := Finset.filter_subset _ _
      calc S.card ≤ (openRect Lx Ly).card := Finset.card_le_card hsub
        _ = Lx * Ly := by simp [openRect, Finset.card_product, Int.card_Icc]
    have hSreal : (S.card : ℝ) ≤ (Lx : ℝ) * (Ly : ℝ) := by exact_mod_cast hSrect
    have hLyr : (Ly : ℝ) ≤ (4 * C_K + 3) * (r : ℝ) := by
      have : (Ly : ℝ) ≤ 1 + 2 * (C.t_K : ℝ) + 2 * (r : ℝ) := by exact_mod_cast hLy_le
      nlinarith
    have hLy0 : (0 : ℝ) ≤ (Ly : ℝ) := Nat.cast_nonneg Ly
    calc (S.card : ℝ)
        ≤ (Lx : ℝ) * (Ly : ℝ) := hSreal
      _ ≤ (C_asp ^ 2 * (Ly : ℝ)) * (Ly : ℝ) := mul_le_mul_of_nonneg_right hLx_le hLy0
      _ = C_asp ^ 2 * (Ly : ℝ) ^ 2 := by ring
      _ ≤ C_asp ^ 2 * ((4 * C_K + 3) * (r : ℝ)) ^ 2 := by gcongr
      _ ≤ (4 * C_asp ^ 2 * (4 * C_K + 6) ^ 2) * (r : ℝ) ^ 2 := by
          have hsq : (4 * C_K + 3) ^ 2 ≤ 4 * (4 * C_K + 6) ^ 2 := by nlinarith
          calc C_asp ^ 2 * ((4 * C_K + 3) * (r : ℝ)) ^ 2
              = (C_asp ^ 2 * (r : ℝ) ^ 2) * (4 * C_K + 3) ^ 2 := by ring
            _ ≤ (C_asp ^ 2 * (r : ℝ) ^ 2) * (4 * (4 * C_K + 6) ^ 2) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = (4 * C_asp ^ 2 * (4 * C_K + 6) ^ 2) * (r : ℝ) ^ 2 := by ring
  -- 13. (top, left): adjacent sides
  · apply finish_box 1 (1 + C.t_K + r) ((Ly : ℤ) - C.t_K - r) Ly (C.t_K + r) (C.t_K + r)
    · intro x hx
      simp only [S, Finset.mem_filter] at hx
      rcases hx with ⟨hxrect, ⟨y, hy, hxy⟩, ⟨z, hz, hxz⟩⟩
      have hxB := mem_openRect_iff.mp hxrect
      have hy2 : (Ly : ℤ) ≤ y.2 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar i hy)).2.2.2.2 hsi
      have hz1 : z.1 ≤ 1 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar j hz)).2.1 hsj
      have hxy' : (x.1 - y.1).natAbs + (x.2 - y.2).natAbs ≤ r := hxy
      have hxz' : (x.1 - z.1).natAbs + (x.2 - z.2).natAbs ≤ r := hxz
      refine ⟨hxB.1, ?_, ?_, hxB.2.2.2⟩ <;> omega
    · omega
    · omega
    · push_cast; nlinarith
    · push_cast; nlinarith
  -- 14. (top, right): adjacent sides
  · apply finish_box ((Lx : ℤ) - C.t_K - r) Lx ((Ly : ℤ) - C.t_K - r) Ly (C.t_K + r) (C.t_K + r)
    · intro x hx
      simp only [S, Finset.mem_filter] at hx
      rcases hx with ⟨hxrect, ⟨y, hy, hxy⟩, ⟨z, hz, hxz⟩⟩
      have hxB := mem_openRect_iff.mp hxrect
      have hy2 : (Ly : ℤ) ≤ y.2 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar i hy)).2.2.2.2 hsi
      have hz1 : (Lx : ℤ) ≤ z.1 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar j hz)).2.2.1 hsj
      have hxy' : (x.1 - y.1).natAbs + (x.2 - y.2).natAbs ≤ r := hxy
      have hxz' : (x.1 - z.1).natAbs + (x.2 - z.2).natAbs ≤ r := hxz
      refine ⟨?_, hxB.2.1, ?_, hxB.2.2.2⟩ <;> omega
    · omega
    · omega
    · push_cast; nlinarith
    · push_cast; nlinarith
  -- 15. (top, bottom): opposite sides
  · have hy02 : (Ly : ℤ) ≤ y₀.2 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar i hy₀)).2.2.2.2 hsi
    have hz02 : z₀.2 ≤ 1 + (C.t_K : ℤ) := (mem_sideCollar_bounds (C.hCollar j hz₀)).2.2.2.1 hsj
    have hLy_le : Ly ≤ 1 + 2 * C.t_K + 2 * r := by
      have h1 : (x₀.1 - y₀.1).natAbs + (x₀.2 - y₀.2).natAbs ≤ r := hxy₀
      have h2 : (x₀.1 - z₀.1).natAbs + (x₀.2 - z₀.2).natAbs ≤ r := hxz₀
      omega
    have hLx_le : (Lx : ℝ) ≤ C_asp ^ 2 * (Ly : ℝ) := by
      have h1 : C_asp⁻¹ * H_side ≤ (Ly : ℝ) := C.hAspectY.1
      have h2 : (Lx : ℝ) ≤ C_asp * H_side := C.hAspectX.2
      have hpos : 0 < C_asp := by linarith
      have hH : H_side ≤ C_asp * (Ly : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul] at this
      nlinarith
    have hSrect : S.card ≤ Lx * Ly := by
      have hsub : S ⊆ openRect Lx Ly := Finset.filter_subset _ _
      calc S.card ≤ (openRect Lx Ly).card := Finset.card_le_card hsub
        _ = Lx * Ly := by simp [openRect, Finset.card_product, Int.card_Icc]
    have hSreal : (S.card : ℝ) ≤ (Lx : ℝ) * (Ly : ℝ) := by exact_mod_cast hSrect
    have hLyr : (Ly : ℝ) ≤ (4 * C_K + 3) * (r : ℝ) := by
      have : (Ly : ℝ) ≤ 1 + 2 * (C.t_K : ℝ) + 2 * (r : ℝ) := by exact_mod_cast hLy_le
      nlinarith
    have hLy0 : (0 : ℝ) ≤ (Ly : ℝ) := Nat.cast_nonneg Ly
    calc (S.card : ℝ)
        ≤ (Lx : ℝ) * (Ly : ℝ) := hSreal
      _ ≤ (C_asp ^ 2 * (Ly : ℝ)) * (Ly : ℝ) := mul_le_mul_of_nonneg_right hLx_le hLy0
      _ = C_asp ^ 2 * (Ly : ℝ) ^ 2 := by ring
      _ ≤ C_asp ^ 2 * ((4 * C_K + 3) * (r : ℝ)) ^ 2 := by gcongr
      _ ≤ (4 * C_asp ^ 2 * (4 * C_K + 6) ^ 2) * (r : ℝ) ^ 2 := by
          have hsq : (4 * C_K + 3) ^ 2 ≤ 4 * (4 * C_K + 6) ^ 2 := by nlinarith
          calc C_asp ^ 2 * ((4 * C_K + 3) * (r : ℝ)) ^ 2
              = (C_asp ^ 2 * (r : ℝ) ^ 2) * (4 * C_K + 3) ^ 2 := by ring
            _ ≤ (C_asp ^ 2 * (r : ℝ) ^ 2) * (4 * (4 * C_K + 6) ^ 2) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = (4 * C_asp ^ 2 * (4 * C_K + 6) ^ 2) * (r : ℝ) ^ 2 := by ring
  -- 16. (top, top): impossible since at most 1 strip on top
  · exfalso
    have hcard := C.hTopCard
    have h2 : ({i, j} : Finset (Fin C.p)) ⊆ Finset.univ.filter (fun k => C.side k = RectSide.top) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hk with rfl | rfl <;> assumption
    have := Finset.card_le_card h2
    rw [Finset.card_pair hij] at this
    omega

/-- Proof of `[GoI, Lemma 2.6]` (`goI_lemma_2_6_corner_count`). -/
theorem goI_lemma_2_6_corner_count_proof
    (C_K C_asp : ℝ) (hCK : 0 < C_K) (hCasp : 1 ≤ C_asp) :
    ∃ C_geom : ℝ, 0 < C_geom ∧
      ∀ (Lx Ly g : ℕ) (H_side : ℝ)
        (C : SideAnchoredContacts Lx Ly g H_side C_K C_asp),
        (∀ (i j : Fin C.p), i ≠ j → ∀ (s : ℕ), g ≤ s →
          (((C.K i).filter fun x => ∃ y ∈ C.K j, l1Dist x y ≤ s).card : ℝ) ≤
            C_geom * (s : ℝ) ^ 2) ∧
        (∀ (i j : Fin C.p), i ≠ j → ∀ (s : ℕ), g ≤ s →
          ((((C.K i) ×ˢ (C.K j)).filter fun xy => l1Dist xy.1 xy.2 = s).card : ℝ) ≤
            C_geom * (s : ℝ) ^ 3) ∧
        (∀ (r : ℕ), g ≤ 2 * r →
          (((openRect Lx Ly).filter fun x =>
              ∃ i j : Fin C.p, i ≠ j ∧
                (∃ y ∈ C.K i, l1Dist x y ≤ r) ∧
                (∃ z ∈ C.K j, l1Dist x z ≤ r)).card : ℝ) ≤
            C_geom * (r : ℝ) ^ 2) := by
  let B : ℝ := 4 * C_asp ^ 2 * (4 * C_K + 6) ^ 2
  refine ⟨36 * B, by positivity, ?_⟩
  intro Lx Ly g H_side C
  have hBpos : 0 < B := by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: |{x ∈ K_i : ∃ y ∈ K_j, l1Dist x y ≤ s}| ≤ 36 * B * s²
    intro i j hij s hs
    have hsub : ((C.K i).filter fun x => ∃ y ∈ C.K j, l1Dist x y ≤ s) ⊆
        (openRect Lx Ly).filter fun x =>
          (∃ y ∈ C.K i, l1Dist x y ≤ s) ∧ (∃ z ∈ C.K j, l1Dist x z ≤ s) := by
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      refine ⟨C.hSub i hx.1, ⟨x, hx.1, ?_⟩, hx.2⟩
      simp [l1Dist]
    have h1 : (((C.K i).filter fun x => ∃ y ∈ C.K j, l1Dist x y ≤ s).card : ℝ) ≤
        (((openRect Lx Ly).filter fun x =>
          (∃ y ∈ C.K i, l1Dist x y ≤ s) ∧ (∃ z ∈ C.K j, l1Dist x z ≤ s)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 := pair_second_nearest_bound C i j hij s (by omega)
    nlinarith [sq_nonneg (s : ℝ)]
  · -- Part 2: |{(x, y) ∈ K_i × K_j : l1Dist x y = s}| ≤ 36 * B * s³
    intro i j hij s hs
    have hs1 : 1 ≤ s := by have := C.hg; omega
    let X := (C.K i).filter fun x => ∃ y ∈ C.K j, l1Dist x y ≤ s
    let P := ((C.K i) ×ˢ (C.K j)).filter fun xy => l1Dist xy.1 xy.2 = s
    have hPsub : P ⊆ X.biUnion fun x =>
        ((Finset.Icc (x.1 - s) (x.1 + s) ×ˢ Finset.Icc (x.2 - s) (x.2 + s)).filter
          fun y => l1Dist x y = s).image fun y => (x, y) := by
      intro xy hxy
      simp only [P, Finset.mem_filter, Finset.mem_product] at hxy
      rcases hxy with ⟨⟨hx, hy⟩, hdist⟩
      refine Finset.mem_biUnion.mpr ⟨xy.1, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨hx, ⟨xy.2, hy, le_of_eq hdist⟩⟩
      · refine Finset.mem_image.mpr ⟨xy.2, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hd : (xy.1.1 - xy.2.1).natAbs + (xy.1.2 - xy.2.2).natAbs = s := hdist
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hdist⟩
    have hPcard : P.card ≤ X.card * (4 * s + 2) := by
      calc P.card
          ≤ (X.biUnion fun x =>
              ((Finset.Icc (x.1 - s) (x.1 + s) ×ˢ Finset.Icc (x.2 - s) (x.2 + s)).filter
                fun y => l1Dist x y = s).image fun y => (x, y)).card := Finset.card_le_card hPsub
        _ ≤ ∑ x ∈ X, (((Finset.Icc (x.1 - s) (x.1 + s) ×ˢ Finset.Icc (x.2 - s) (x.2 + s)).filter
              fun y => l1Dist x y = s).image fun y => (x, y)).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ X, (4 * s + 2) := by
            apply Finset.sum_le_sum
            intro x _
            exact le_trans Finset.card_image_le (card_l1Sphere_le x s hs1)
        _ = X.card * (4 * s + 2) := by simp
    have hXsub : X ⊆ (openRect Lx Ly).filter fun x =>
        (∃ y ∈ C.K i, l1Dist x y ≤ s) ∧ (∃ z ∈ C.K j, l1Dist x z ≤ s) := by
      intro x hx
      simp only [X, Finset.mem_filter] at hx ⊢
      exact ⟨C.hSub i hx.1, ⟨x, hx.1, by simp [l1Dist]⟩, hx.2⟩
    have hXle : (X.card : ℝ) ≤ B * (s : ℝ) ^ 2 := by
      have h1 : (X.card : ℝ) ≤ (((openRect Lx Ly).filter fun x =>
          (∃ y ∈ C.K i, l1Dist x y ≤ s) ∧ (∃ z ∈ C.K j, l1Dist x z ≤ s)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hXsub
      exact le_trans h1 (pair_second_nearest_bound C i j hij s (by omega))
    have hPr : (P.card : ℝ) ≤ (X.card : ℝ) * (4 * (s : ℝ) + 2) := by exact_mod_cast hPcard
    have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    calc (P.card : ℝ)
        ≤ (X.card : ℝ) * (4 * (s : ℝ) + 2) := hPr
      _ ≤ (B * (s : ℝ) ^ 2) * (6 * (s : ℝ)) := by
          apply mul_le_mul hXle (by linarith) (by positivity) (by positivity)
      _ = 6 * B * (s : ℝ) ^ 3 := by ring
      _ ≤ 36 * B * (s : ℝ) ^ 3 := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ s by positivity) 3]
  · -- Part 3: union over all pairs i ≠ j (at most p^2 ≤ 36 pairs)
    intro r hr
    let T := (openRect Lx Ly).filter fun x =>
      ∃ i j : Fin C.p, i ≠ j ∧
        (∃ y ∈ C.K i, l1Dist x y ≤ r) ∧ (∃ z ∈ C.K j, l1Dist x z ≤ r)
    let pairs := (Finset.univ : Finset (Fin C.p × Fin C.p)).filter fun ij => ij.1 ≠ ij.2
    have hTsub : T ⊆ pairs.biUnion fun ij =>
        (openRect Lx Ly).filter fun x =>
          (∃ y ∈ C.K ij.1, l1Dist x y ≤ r) ∧ (∃ z ∈ C.K ij.2, l1Dist x z ≤ r) := by
      intro x hx
      simp only [T, Finset.mem_filter] at hx
      rcases hx with ⟨hxR, i, j, hij, hy, hz⟩
      exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
        Finset.mem_filter.mpr ⟨hxR, hy, hz⟩⟩
    have hTcard : (T.card : ℝ) ≤ ∑ ij ∈ pairs,
        (((openRect Lx Ly).filter fun x =>
          (∃ y ∈ C.K ij.1, l1Dist x y ≤ r) ∧ (∃ z ∈ C.K ij.2, l1Dist x z ≤ r)).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hTsub) Finset.card_biUnion_le
    have hsum : ∑ ij ∈ pairs,
        (((openRect Lx Ly).filter fun x =>
          (∃ y ∈ C.K ij.1, l1Dist x y ≤ r) ∧ (∃ z ∈ C.K ij.2, l1Dist x z ≤ r)).card : ℝ) ≤
        (pairs.card : ℝ) * (B * (r : ℝ) ^ 2) := by
      calc ∑ ij ∈ pairs,
            (((openRect Lx Ly).filter fun x =>
              (∃ y ∈ C.K ij.1, l1Dist x y ≤ r) ∧ (∃ z ∈ C.K ij.2, l1Dist x z ≤ r)).card : ℝ)
          ≤ ∑ _ij ∈ pairs, (B * (r : ℝ) ^ 2) := by
            apply Finset.sum_le_sum
            intro ij hij
            exact pair_second_nearest_bound C ij.1 ij.2 (Finset.mem_filter.mp hij).2 r hr
        _ = (pairs.card : ℝ) * (B * (r : ℝ) ^ 2) := by simp
    have hpcard : (pairs.card : ℝ) ≤ 36 := by
      have hle : pairs.card ≤ C.p * C.p := by
        calc pairs.card ≤ (Finset.univ : Finset (Fin C.p × Fin C.p)).card := Finset.card_filter_le _ _
          _ = C.p * C.p := by simp
      have hp6 : C.p * C.p ≤ 36 := by have := C.hp_le; nlinarith
      exact_mod_cast le_trans hle hp6
    calc (T.card : ℝ)
        ≤ (pairs.card : ℝ) * (B * (r : ℝ) ^ 2) := le_trans hTcard hsum
      _ ≤ 36 * (B * (r : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hpcard (by positivity)
      _ = 36 * B * (r : ℝ) ^ 2 := by ring

end PerturbedThermalTriviality
