-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_VerticalSeam

/-!
# Separation at selected successful gaps

Rows are grouped by the subset of selected gaps below them. Every live
generator interval stays in one group. The same holds for each local
compensation because its clearance box misses the selected gaps.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace VerticalSeam

variable {Λ : Finset Site} {k r : ℕ} {J : ℝ} {α β : Type*}
    (S : VerticalSeam Λ k r J α β)

def profile (s : Finset β) (z : ℤ) : Finset β :=
  s.filter fun i => (S.mark i).2 + S.b ≤ z

def zone : Finset Site :=
  S.labels.biUnion fun p => qbpBall Λ (S.G.center p.2) r p.1

open Classical in
noncomputable def piece (s v : Finset β) : Finset Site :=
  S.zone.filter fun x => (∀ i ∈ s, x.2 < (S.mark i).2 ∨ (S.mark i).2 + S.b ≤ x.2) ∧
    S.profile s x.2 = v

open Classical

lemma piece_disjoint (s : Finset β) {v w : Finset β} (hne : v ≠ w) :
    Disjoint (S.piece s v) (S.piece s w) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hne ((Finset.mem_filter.mp hx).2.2.symm.trans (Finset.mem_filter.mp hy).2.2)

lemma profile_mem (s : Finset β) (z : ℤ) : S.profile s z ∈ s.powerset :=
  Finset.mem_powerset.mpr (Finset.filter_subset _ _)

lemma interval {s : Finset β} {x : Site} {z : ℤ} {u : ℕ}
    (hx : x ∈ S.zone) (hz : (z - x.2).natAbs ≤ u)
    (h : ∀ i ∈ s, z + u < (S.mark i).2 ∨ (S.mark i).2 + S.b ≤ z - u) :
    x ∈ S.piece s (S.profile s z) := by
  refine Finset.mem_filter.mpr ⟨hx, fun i hi => ?_, ?_⟩
  · have := h i hi; omega
  · ext i
    simp only [profile, Finset.mem_filter]
    by_cases hi : i ∈ s
    · simp only [hi, true_and]
      have hp := S.positive
      rcases h i hi with hleft | hright <;> omega
    · simp [hi]

lemma live_interval {s t : Finset β} (hst : t ⊆ s) {p : ℕ × α} (hp : p ∈ S.live s) :
    qbpBall Λ (S.G.center p.2) r p.1 ⊆ S.piece t (S.profile t (S.G.center p.2).2) := by
  intro x hx
  have hz := (Finset.mem_filter.mp hx).2
  unfold l1Dist at hz
  apply S.interval (u := radius r p.1) (Finset.mem_biUnion.mpr ⟨p, S.live_sub s hp, hx⟩)
    (by unfold radius; omega)
  intro i hi
  have hh := (Finset.mem_filter.mp hp).2 i (hst hi)
  unfold hit at hh
  omega

lemma old_interval {t : Finset β} {i : β} (hi : i ∉ t) {x : Site}
    (hx : x ∈ S.zone) (hb : x ∈ l1Ball Λ S.m (S.mark i)) :
    x ∈ S.piece t (S.profile t (S.mark i).2) := by
  have hz := (Finset.mem_filter.mp hb).2
  unfold l1Dist at hz
  apply S.interval (u := S.m) hx (by omega)
  intro j hj
  have hsep := S.apart i j (by rintro rfl; contradiction)
  have hfit := S.fits
  omega

lemma by_piece {s t : Finset β} (hst : t ⊆ s) :
    ∃ P : Finset β → ClOp Λ k,
      (∀ v ∈ t.powerset, IsFermSupportedOn (S.piece t v) (P v) ∧ IsParityEven (P v)) ∧
      S.propagator s = t.powerset.toList.foldr (fun v acc => P v * acc) 1 := by
  let ix := fun p : ℕ × α => S.profile t (S.G.center p.2).2
  let L := S.levels (0,0)
  let group := fun v => (S.live s).filter fun p => ix p = v
  let F := fun v u => ∑ p ∈ group v, L.term p u
  have hg (v : Finset β) : group v ⊆ L.labels := (Finset.filter_subset _ _).trans (S.live_sub s)
  have hcont (v : Finset β) : Continuous (F v) := (L.keep _ (hg v)).full_continuous
  have he (v : Finset β) (u : ℝ) : IsParityEven (F v u) :=
    isParityEven_sum _ _ fun p hp => L.even p (hg v hp) u
  have hs (v : Finset β) (u : ℝ) : IsFermSupportedOn (S.piece t v) (F v u) := by
    refine Submodule.sum_mem _ fun p hp => ?_
    have hloc := S.live_interval hst (Finset.mem_filter.mp hp).1
    have hv : ix p = v := (Finset.mem_filter.mp hp).2
    rw [← hv]
    exact isFermSupportedOn_mono hloc (L.supp p (hg v hp) u)
  have hsum : S.generator s = fun u => (t.powerset.toList.map (fun v => F v u)).sum := by
    funext u
    have hh : (t.powerset.toList.map (fun v => F v u)).sum = ∑ v ∈ t.powerset, F v u := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [hh]
    exact (Finset.sum_fiberwise_of_maps_to (s := S.live s) (t := t.powerset) (g := ix)
      (fun _ _ => S.profile_mem t _) (fun p => L.term p u)).symm
  refine ⟨fun v => timeOrderedExp (F v) 0 1, fun v _ =>
    ⟨timeOrderedExp_isFermSupportedOn (hcont v) (hs v) (he v) 0 1,
     timeOrderedExp_isParityEven (hcont v) (he v) 0 1⟩, ?_⟩
  rw [propagator, hsum]
  exact timeOrderedExp_list_sum_of_commute _ (Finset.nodup_toList _) F (fun v _ => hcont v)
    (fun v _ w _ hvw u u' => lemma_C_2_part1_disjoint_even_comm _ _ _ _
      (S.piece_disjoint t hvw) (hs v u) (he v u) (hs w u') (he w u')) 0 1

variable [DecidableEq β]

lemma ratio_piece {t : Finset β} {i : β} (hi : i ∉ t) :
    IsFermSupportedOn (S.piece t (S.profile t (S.mark i).2)) (S.ratio i) ∧
    IsParityEven (S.ratio i) := by
  let L := S.after ∅ i
  let X := S.deletion i
  let U := S.piece t (S.profile t (S.mark i).2)
  have hloc (p : ℕ × α) (hp : p ∈ S.labels) (hd : (S.levels (S.mark i)).hi p ≤ S.m) :
      qbpBall Λ (S.G.center p.2) r p.1 ⊆ U := by
    intro x hx
    have h := (S.levels (S.mark i)).band p hp x hx
    exact S.old_interval hi (Finset.mem_biUnion.mpr ⟨p, hp, hx⟩)
      (Finset.mem_filter.mpr ⟨h.1, (Finset.mem_Icc.mp h.2).2.trans hd⟩)
  have hs (u : ℝ) : IsFermSupportedOn U (L.inside S.m u) := by
    refine Submodule.sum_mem _ fun p hp => ?_
    obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
    exact isFermSupportedOn_mono (hloc p (S.live_sub _ hp) hd) (L.supp _ hp u)
  have hx (u : ℝ) : IsFermSupportedOn U (X u) := by
    refine Submodule.sum_mem _ fun p hp => ?_
    exact isFermSupportedOn_mono (hloc p (S.removed_sub _ hp) ((S.levels_high hp).trans S.fits))
      ((S.levels (S.mark i)).supp _ (S.removed_sub _ hp) u)
  have h1 := timeOrderedExp_isFermSupportedOn (L.inside_continuous S.m) hs (L.inside_even S.m)
  have h2 := timeOrderedExp_isParityEven (L.inside_continuous S.m) (L.inside_even S.m)
  have he (u : ℝ) : IsParityEven (GapTrial.response (L.inside S.m) X u) :=
    isParityEven_mul (isParityEven_mul (h2 u 1) (S.deletion_even i u)) (h2 1 u)
  have hc := GapTrial.response_cont (L.inside_continuous S.m) (S.deletion_cont i)
  exact ⟨timeOrderedExp_isFermSupportedOn hc (fun u =>
    isFermSupportedOn_mul_cg (isFermSupportedOn_mul_cg (h1 u 1) (hx u)) (h1 1 u)) he 1 0,
    timeOrderedExp_isParityEven hc he 1 0⟩

private lemma fold_update (t : Finset β)
    (U : Finset β → ClOp Λ k) (hu : ∀ v ∈ t.powerset,
      IsFermSupportedOn (S.piece t v) (U v) ∧ IsParityEven (U v))
    (Z : ClOp Λ k) (v : Finset β) (hz : IsFermSupportedOn (S.piece t v) Z)
    (he : IsParityEven Z) (l : List (Finset β)) (hl : l.Nodup)
    (hs : ∀ w ∈ l, w ∈ t.powerset) (hv : v ∈ l) :
    Z * l.foldr (fun w acc => U w * acc) 1 =
      l.foldr (fun w acc => (if w = v then Z * U w else U w) * acc) 1 := by
  induction l with
  | nil => simp at hv
  | cons w l ih =>
    obtain ⟨hw, hl⟩ := List.nodup_cons.mp hl
    rw [List.foldr_cons, List.foldr_cons]
    by_cases hwv : w = v
    · subst w
      simp only [ite_true, Matrix.mul_assoc]
      congr 2
      refine foldr_mul_congr_b1 U (fun w => if w = v then Z * U w else U w) l ?_
      intro i hi
      have hne : i ≠ v := by rintro rfl; contradiction
      simp [hne]
    · have hcomm := lemma_C_2_part1_disjoint_even_comm _ _ _ _
        (S.piece_disjoint t (Ne.symm hwv)) hz he (hu w (hs w List.mem_cons_self)).1
          (hu w (hs w List.mem_cons_self)).2
      have hv' := (List.mem_cons.mp hv).resolve_left (Ne.symm hwv)
      simp only [hwv, ↓reduceIte]
      rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc,
        ih hl (fun i hi => hs i (List.mem_cons_of_mem w hi)) hv']

/-- Compensation at a failed trial belongs to the same segment as the
failed gap. No assumption on the relative order of the trials is used. -/
theorem frame_segments {μ : ℝ} (hμ : 3 ≤ μ) (hE : S.frameError μ ≤ 1)
    {s f t : Finset β} (ht : t ⊆ s) (hf : Disjoint s f) :
    ∃ U : Finset β → ClOp Λ k,
      (∀ v ∈ t.powerset, IsFermSupportedOn (S.piece t v) (U v) ∧ IsParityEven (U v)) ∧
      GapTrial.frame S.D S.ratio S.propagator s f =
        t.powerset.toList.foldr (fun v acc => U v * acc) 1 := by
  have hD : 1 ≤ S.D := Real.one_le_exp_iff.mpr (add_nonneg S.responseCost_nonneg zero_le_one)
  have aux (l : List β) (h : ∀ i ∈ l, i ∉ t) :
      ∃ U : Finset β → ClOp Λ k,
        (∀ v ∈ t.powerset, IsFermSupportedOn (S.piece t v) (U v) ∧ IsParityEven (U v)) ∧
        l.foldr (fun i acc => GapTrial.compensation S.D (S.ratio i) * acc) 1 * S.propagator s =
          t.powerset.toList.foldr (fun v acc => U v * acc) 1 := by
    induction l with
    | nil =>
      rw [List.foldr_nil, Matrix.one_mul]
      exact S.by_piece ht
    | cons i l ih =>
      obtain ⟨U, hu, heq⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      let v := S.profile t (S.mark i).2
      let Z := GapTrial.compensation S.D (S.ratio i)
      obtain ⟨hs, he⟩ := S.ratio_piece (h i List.mem_cons_self)
      have hb : opNorm (S.ratio i) ≤ S.D := (S.local_deletion ∅ i hμ hE).conditioned.1
      have hZ : IsFermSupportedOn (S.piece t v) Z := GapTrial.compensation_supported hD hb hs he
      have hZe : IsParityEven Z := GapTrial.compensation_even hD hb he
      refine ⟨fun w => if w = v then Z * U w else U w, ?_, ?_⟩
      · intro w hw
        by_cases heq : w = v
        · subst w
          simp only [ite_true]
          exact ⟨isFermSupportedOn_mul_cg hZ (hu v hw).1, isParityEven_mul hZe (hu v hw).2⟩
        · simpa only [heq, ↓reduceIte] using hu w hw
      · rw [List.foldr_cons, Matrix.mul_assoc, heq]
        exact S.fold_update t U hu Z v hZ hZe _ (Finset.nodup_toList _) (fun _ => Finset.mem_toList.mp)
          (Finset.mem_toList.mpr (S.profile_mem t _))
  exact aux f.toList (fun _ hi hit => Finset.disjoint_left.mp hf (ht hit) (Finset.mem_toList.mp hi))

omit [DecidableEq β] in
private lemma gram_fold {t : Finset β} {U : Finset β → ClOp Λ k}
    (hu : ∀ v ∈ t.powerset, IsFermSupportedOn (S.piece t v) (U v) ∧ IsParityEven (U v))
    (l : List (Finset β)) (hl : l.Nodup) (hs : ∀ v ∈ l, v ∈ t.powerset) :
    let F := l.foldr (fun v acc => U v * acc) 1
    Fᴴ * F = l.foldr (fun v acc => ((U v)ᴴ * U v) * acc) 1 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    obtain ⟨hv, hl⟩ := List.nodup_cons.mp hl
    have hs' : ∀ w ∈ l, w ∈ t.powerset := fun _ h => hs _ (List.mem_cons_of_mem _ h)
    let G := (U v)ᴴ * U v
    let F := l.foldr (fun w acc => U w * acc) 1
    obtain ⟨hul, hue⟩ := hu v (hs _ List.mem_cons_self)
    have hgl := isFermSupportedOn_mul_cg (isFermSupportedOn_conjTranspose hul) hul
    have hge := isParityEven_mul (isParityEven_conjTranspose hue) hue
    have hcomm : G * F = F * G := foldr_mul_comm_left_b1 U l G fun w hw =>
      lemma_C_2_part1_disjoint_even_comm _ _ _ _
        (S.piece_disjoint t (by rintro rfl; contradiction))
        hgl hge (hu w (hs' w hw)).1 (hu w (hs' w hw)).2
    have hg : Gᴴ = G := by simp [G]
    have hcomm' : Fᴴ * G = G * Fᴴ := by
      simpa only [Matrix.conjTranspose_mul, hg] using congrArg Matrix.conjTranspose hcomm
    change (U v * F)ᴴ * (U v * F) = G * _
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U v)ᴴ, ← Matrix.mul_assoc,
      hcomm', Matrix.mul_assoc]
    exact congrArg (G * ·) (ih hl hs')

/-- Each selected success separates independent positive even factors.
The scalar multiplying their product is the unnormalized branch factor. -/
theorem word_segments {μ : ℝ} (hμ : 3 ≤ μ) (hE : S.frameError μ ≤ 1) (Δ : ℝ)
    {s f t : Finset β} (ht : t ⊆ s) (hf : Disjoint s f) :
    ∃ W : Finset β → ClOp Λ k,
      (∀ v ∈ t.powerset, (W v).PosSemidef ∧
        IsFermSupportedOn (S.piece t v) (W v) ∧ IsParityEven (W v)) ∧
      GapTrial.word S.D Δ S.ratio S.propagator s f = (GapTrial.mass S.D Δ s f : ℂ) •
        t.powerset.toList.foldr (fun v acc => W v * acc) 1 := by
  obtain ⟨U, hu, heq⟩ := S.frame_segments hμ hE ht hf
  refine ⟨fun v => (U v)ᴴ * U v, ?_, ?_⟩
  · intro v hv
    obtain ⟨hs, he⟩ := hu v hv
    exact ⟨Matrix.posSemidef_conjTranspose_mul_self _, isFermSupportedOn_mul_cg
      (isFermSupportedOn_conjTranspose hs) hs, isParityEven_mul (isParityEven_conjTranspose he) he⟩
  · rw [GapTrial.word, heq]
    exact congrArg ((GapTrial.mass S.D Δ s f : ℂ) • ·)
      (S.gram_fold hu _ (Finset.nodup_toList _) (fun _ => Finset.mem_toList.mp))

omit [DecidableEq β] in
noncomputable def clearanceCost (ℓ : ℝ) :=
  let M := S.moment 0
  let W₀ := S.moment (2*M)
  let V := S.moment (2*M+3)
  let W := S.moment (2*M+(2*M+3))
  ℓ + Real.log 1024 + 2 * (S.responseCost + 1) + (2*M+3) * S.reach +
    2 * ((S.reach : ℝ)+1) * M + 2*W + 2*M + 2*W₀ + S.deletedMass 0 + V

omit [DecidableEq β] in
lemma clearance {ℓ : ℝ} (hc : S.clearanceCost ℓ ≤ 3 * S.m) :
    512 * S.D ^ 2 * S.frameError 3 ≤ Real.exp (-ℓ) := by
  let M := S.moment 0
  let W₀ := S.moment (2*M)
  let V := S.moment (2*M+3)
  let W := S.moment (2*M+(2*M+3))
  let y := (2*M+3) * S.reach + 2 * ((S.reach : ℝ)+1) * M + 2*W + 2*M + 2*W₀ - 3*S.m
  have hv : 0 ≤ V := S.moment_nonneg _
  have hm := S.moment_nonneg 0
  have hd : 0 ≤ S.deletedMass 0 := mul_nonneg (by positivity) hm
  have hs (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc
    _ = 1024 * Real.exp (2*(S.responseCost+1)) * Real.exp y * S.deletedMass 0 * V := by
      change 512 * Real.exp (S.responseCost + 1) ^ 2 *
        (2 * Real.exp y * S.deletedMass 0 * V) = _
      rw [two_mul (S.responseCost+1), Real.exp_add (S.responseCost+1) (S.responseCost+1)]; ring
    _ ≤ Real.exp (Real.log 1024) * Real.exp (2*(S.responseCost+1)) * Real.exp y *
        Real.exp (S.deletedMass 0) * Real.exp V := by
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 1024)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hs _) (by positivity)) (hs _) hv (by positivity)
    _ ≤ _ := by
      simp only [← Real.exp_add, Real.exp_le_exp]
      change ℓ + Real.log 1024 + 2 * (S.responseCost + 1) + (2*M+3) * S.reach +
        2 * ((S.reach : ℝ)+1) * M + 2*W + 2*M + 2*W₀ + S.deletedMass 0 + V ≤ 3*S.m at hc
      unfold y
      linarith only [hc]

omit [DecidableEq β] in
noncomputable def trialError (ℓ : ℝ) := Real.exp (-ℓ) / (32 * S.D)

/-- A linear clearance condition gives both a binary family and exact
factorization on the chosen segments. At log(100 n/ε) the loss per
trial is at most ε/(800 n). -/
theorem seam_split {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hc : S.clearanceCost ℓ ≤ 3 * S.m) :
    let X := GapTrial.word S.D (S.trialError ℓ) S.ratio S.propagator
    GapTrial.Family X (1 / (32 * S.D ^ 4)) (4 * S.trialError ℓ) ∧
    4 * S.trialError ℓ ≤ Real.exp (-ℓ) / 8 ∧
    X ∅ ∅ = (timeOrderedExp (S.G.truncated S.z S.N) 0 1)ᴴ * timeOrderedExp (S.G.truncated S.z S.N) 0 1 ∧
    ∀ (s f t : Finset β), t ⊆ s → Disjoint s f →
      ∃ W : Finset β → ClOp Λ k,
        (∀ v ∈ t.powerset, (W v).PosSemidef ∧
          IsFermSupportedOn (S.piece t v) (W v) ∧ IsParityEven (W v)) ∧
        X s f = (GapTrial.mass S.D (S.trialError ℓ) s f : ℂ) •
          t.powerset.toList.foldr (fun v acc => W v * acc) 1 := by
  have hD : 1 ≤ S.D := Real.one_le_exp_iff.mpr (add_nonneg S.responseCost_nonneg zero_le_one)
  have hD' : 0 < S.D := zero_lt_one.trans_le hD
  have hexp : Real.exp (-ℓ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hE : S.frameError 3 ≤ 1 :=
    le_trans (le_mul_of_one_le_left (S.frameError_nonneg 3) (by nlinarith : 1 ≤ 512 * S.D ^ 2))
      ((S.clearance hc).trans hexp)
  have hloss : 16 * (S.D * S.frameError 3) ≤ S.trialError ℓ := by
    rw [trialError, le_div_iff₀ (by positivity)]
    nlinarith only [S.clearance hc]
  have hsmall : S.trialError ℓ ≤ 1 / (2*S.D) := by
    unfold trialError
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨S.gap_family (μ := 3) le_rfl hE hloss hsmall, ?_, ?_,
    fun s f t ht hf => S.word_segments le_rfl hE _ ht hf⟩
  · rw [trialError, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.exp_pos (-ℓ)]
  · simp [GapTrial.word, GapTrial.frame, GapTrial.factors, GapTrial.mass, propagator, S.original]

end VerticalSeam

end PerturbedThermalTriviality
