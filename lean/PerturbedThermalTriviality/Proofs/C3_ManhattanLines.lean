-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C5_BlockingAssembly

/-!
# Manhattan levels and interval moments for thermal cuts

Each axis-parallel line meets a level in at most two sites. A seed can
share its center with other seeds, so the relevant estimate is weighted.
All constants are independent of the length of a line and the shell cutoff.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-- A line is specified by the fixed coordinate and its value. -/
def onCutLine (line : Bool × ℤ) (x : Site) : Prop :=
  (if line.1 then x.1 else x.2) = line.2

lemma card_line_level_le (S : Finset Site) (c : Site) (line : Bool × ℤ) (n : ℕ)
    (hl : ∀ x ∈ S, onCutLine line x) (hn : ∀ x ∈ S, l1Dist c x = n) : S.card ≤ 2 := by
  let side := fun x : Site => if line.1 then decide (x.2 ≤ c.2) else decide (x.1 ≤ c.1)
  have hinj : Set.InjOn side (↑S) := by
    intro x hx y hy hxy
    have h1 := hl x hx
    have h2 := hl y hy
    have h3 := hn x hx
    have h4 := hn y hy
    unfold l1Dist at h3 h4
    cases hb : line.1 <;> simp only [side, hb, Bool.false_eq_true, ↓reduceIte,
      decide_eq_decide] at hxy <;> simp only [onCutLine, hb, Bool.false_eq_true, ↓reduceIte] at h1 h2
    all_goals exact Prod.ext (by omega) (by omega)
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_univ _).trans (by decide)

lemma card_lines_level_le (S : Finset Site) (c : Site) (lines : Finset (Bool × ℤ)) (n : ℕ)
    (hl : ∀ x ∈ S, ∃ l ∈ lines, onCutLine l x)
    (hn : ∀ x ∈ S, l1Dist c x = n) : S.card ≤ 2 * lines.card := by
  classical
  let T := fun l => S.filter (onCutLine l)
  have hs : S ⊆ lines.biUnion T := by
    intro x hx
    obtain ⟨l, hmem, he⟩ := hl x hx
    exact Finset.mem_biUnion.mpr ⟨l, hmem, Finset.mem_filter.mpr ⟨hx, he⟩⟩
  calc S.card ≤ (lines.biUnion T).card := Finset.card_le_card hs
    _ ≤ ∑ l ∈ lines, (T l).card := Finset.card_biUnion_le
    _ ≤ ∑ _l ∈ lines, 2 := Finset.sum_le_sum fun l _ =>
      card_line_level_le _ c l n (fun _ hx => (Finset.mem_filter.mp hx).2)
        (fun x hx => hn x (Finset.mem_filter.mp hx).1)
    _ = 2 * lines.card := by simp [mul_comm]

variable {α : Type*}

/-- Weight at one level for seeds centered on a finite family of lines. -/
lemma line_level_weight (s : Finset α) (center : α → Site) (w : α → ℝ)
    (lines : Finset (Bool × ℤ)) (hline : ∀ a ∈ s, ∃ l ∈ lines, onCutLine l (center a))
    {J : ℝ} (hJ : 0 ≤ J) (hw : ∀ a ∈ s, 0 ≤ w a)
    (hsite : ∀ x, ∑ a ∈ s.filter (fun a => center a = x), w a ≤ J)
    (c : Site) (n : ℕ) :
    ∑ a ∈ s.filter (fun a => l1Dist c (center a) = n), w a ≤ 2 * lines.card * J := by
  let t := s.filter (fun a => l1Dist c (center a) = n)
  have hcard : (t.image center).card ≤ 2 * lines.card := by
    apply card_lines_level_le _ c _ n
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact hline a (Finset.mem_filter.mp ha).1
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp ha).2
  change ∑ a ∈ t, w a ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (g := center) (t := t.image center)
    (fun _ h => Finset.mem_image_of_mem _ h)]
  calc
    _ ≤ ∑ _x ∈ t.image center, J := by
      refine Finset.sum_le_sum fun x _ => le_trans ?_ (hsite x)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1,
          (Finset.mem_filter.mp ha).2⟩)
        (fun a ha _ => hw a (Finset.mem_filter.mp ha).1)
    _ = ((t.image center).card : ℝ) * J := by simp
    _ ≤ 2 * lines.card * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hJ

/-- Distance levels covered by a radius R ball lie in this closed integer interval. -/
def shellLevels (c x : Site) (R : ℕ) :=
  Finset.Icc (l1Dist c x - R) (l1Dist c x + R)

lemma mem_shellLevels_of_ball {Λ : Finset Site} {c x y : Site} {R : ℕ}
    (h : y ∈ l1Ball Λ R x) : l1Dist c y ∈ shellLevels c x R := by
  have hxy := (Finset.mem_filter.mp h).2
  have h1 := l1Dist_triangle c x y
  have h2 := l1Dist_triangle c y x
  rw [l1Dist_symm y x] at h2
  rw [shellLevels, Finset.mem_Icc]; omega

lemma shellLevels_card_le (c x : Site) (R : ℕ) :
    (shellLevels c x R).card ≤ 2 * R + 1 := by
  rw [shellLevels, Nat.card_Icc]; omega

lemma level_band_weight (s : Finset α) (center : α → Site) (w : α → ℝ)
    (c : Site) {M : ℝ} (hM : 0 ≤ M) (hw : ∀ a ∈ s, 0 ≤ w a)
    (hlevel : ∀ n, ∑ a ∈ s.filter (fun a => l1Dist c (center a) = n), w a ≤ M)
    (y R : ℕ) :
    ∑ a ∈ s.filter (fun a => y ∈ shellLevels c (center a) R), w a ≤ (2 * (R : ℝ) + 1) * M := by
  let t := s.filter (fun a => y ∈ shellLevels c (center a) R)
  let I := Finset.Icc (y - R) (y + R)
  have hmap : ∀ a ∈ t, l1Dist c (center a) ∈ I := by
    intro a ha
    have hy := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).2
    rw [Finset.mem_Icc]; omega
  change ∑ a ∈ t, w a ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun a => l1Dist c (center a)) (t := I) hmap]
  calc
    _ ≤ ∑ _x ∈ I, M := by
      refine Finset.sum_le_sum fun x _ => le_trans ?_ (hlevel x)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1,
          (Finset.mem_filter.mp ha).2⟩)
        (fun a ha _ => hw a (Finset.mem_filter.mp ha).1)
    _ = (I.card : ℝ) * M := by simp
    _ ≤ _ := by
      have hcard : I.card ≤ 2 * R + 1 := by rw [Nat.card_Icc]; omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM

noncomputable def lineMomentRate (r : ℕ) (ξ : ℝ) :=
  ξ * (2 * ((r : ℝ) + 1)) + 2

noncomputable def lineMomentBound (r : ℕ) (ξ M C : ℝ) :=
  C * M * (2 * ((r : ℝ) + 1)) * Real.exp (ξ * (2 * ((r : ℝ) + 1))) *
    (1 - Real.exp (-1))⁻¹

private lemma lineWidth_decay (r j : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    let d : ℝ := 2 * ((r + j * (r + 1) : ℕ) : ℝ) + 1
    let b : ℝ := 2 * ((r : ℝ) + 1)
    d * Real.exp (ξ * d) * Real.exp (-lineMomentRate r ξ * j) ≤
      b * Real.exp (ξ * b) * Real.exp (-1) ^ j := by
  intro d b
  have hb : 0 ≤ b := by unfold b; positivity
  have h1 : d ≤ b * ((j : ℝ) + 1) := by
    unfold d b; push_cast; linarith
  have h2 : d ≤ b * Real.exp j :=
    h1.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hb)
  have h3 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 hξ)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 (Real.exp_pos _).le
    (mul_nonneg hb (Real.exp_pos _).le)) (Real.exp_pos _).le).trans_eq ?_
  change b * Real.exp j * Real.exp (ξ * (b * ((j : ℝ) + 1))) *
    Real.exp (-(ξ * b + 2) * j) = _
  rw [← Real.exp_natCast_mul, mul_assoc b, mul_assoc b, mul_assoc b,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

/-- A bound on center strength per level and an all-rate shell estimate give
an exponential interval moment uniform over all levels y and finite sets of radii. -/
theorem line_interval_moment (s : Finset α) (center : α → Site) (w : α → ℝ)
    (c : Site) {M C ξ : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hξ : 0 ≤ ξ)
    (hw : ∀ a ∈ s, 0 ≤ w a)
    (hlevel : ∀ n, ∑ a ∈ s.filter (fun a => l1Dist c (center a) = n), w a ≤ M)
    (r : ℕ) (weight : α → ℕ → ℝ)
    (hweight : ∀ a ∈ s, ∀ j, weight a j ≤
      C * w a * Real.exp (-lineMomentRate r ξ * (j : ℝ)))
    (y : ℕ) (js : Finset ℕ) :
    (∑ j ∈ js, ∑ a ∈ s.filter (fun a => y ∈ shellLevels c (center a) (r + j * (r + 1))),
      Real.exp (ξ * ((shellLevels c (center a) (r + j * (r + 1))).card : ℝ)) * weight a j) ≤
      lineMomentBound r ξ M C := by
  let b : ℝ := 2 * ((r : ℝ) + 1)
  let scale := C * M * b * Real.exp (ξ * b)
  have hscale : 0 ≤ scale := by unfold scale b; positivity
  have hgeom := hasSum_geometric_of_lt_one (Real.exp_pos (-1)).le
    (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))
  refine le_trans (b := ∑ j ∈ js, scale * Real.exp (-1) ^ j) ?_ ?_
  · apply Finset.sum_le_sum
    intro j _
    let R := r + j * (r + 1)
    let d : ℝ := 2 * (R : ℝ) + 1
    let t := s.filter (fun a => y ∈ shellLevels c (center a) R)
    let f := Real.exp (ξ * d) * C * Real.exp (-lineMomentRate r ξ * j)
    have hf : 0 ≤ f := by unfold f; positivity
    calc
      _ ≤ ∑ a ∈ t, f * w a := by
        apply Finset.sum_le_sum
        intro a ha
        have ha' := (Finset.mem_filter.mp ha).1
        have hc : ((shellLevels c (center a) R).card : ℝ) ≤ d := by
          unfold d; exact_mod_cast shellLevels_card_le c (center a) R
        have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc hξ)
        refine (mul_le_mul_of_nonneg_left (hweight a ha' j) (Real.exp_pos _).le).trans ?_
        refine (mul_le_mul_of_nonneg_right he
          (mul_nonneg (mul_nonneg hC (hw a ha')) (Real.exp_pos _).le)).trans_eq ?_
        unfold f; ring
      _ = f * ∑ a ∈ t, w a := (Finset.mul_sum _ _ _).symm
      _ ≤ f * (d * M) := mul_le_mul_of_nonneg_left
        (level_band_weight s center w c hM hw hlevel y R) hf
      _ = C * M * (d * Real.exp (ξ * d) * Real.exp (-lineMomentRate r ξ * j)) := by
        unfold f; ring
      _ ≤ C * M * (b * Real.exp (ξ * b) * Real.exp (-1) ^ j) :=
        mul_le_mul_of_nonneg_left (lineWidth_decay r j hξ) (mul_nonneg hC hM)
      _ = scale * Real.exp (-1) ^ j := by unfold scale; ring
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (hgeom.summable.sum_le_tsum js (fun j _ => pow_nonneg (Real.exp_pos _).le j)
        |>.trans_eq hgeom.tsum_eq) hscale

end PerturbedThermalTriviality
