-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_RotationBlocks

/-!
# Interfaces of enlarged legs

Within a tile the maximum-metric enlargement of a leg is a rectangle.
A term crossing one of its four sides has its center in the interaction
band about that side. Extra lines give all tiles the same moment cost.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace TileGeometry.Layout

open AxisCut

variable {Lx Ly t g p : ℕ} {H : ℝ} (P : Layout Lx Ly t g p H) (u : Site)

def lowerCorner (i : Fin p) : Site :=
  match P.side i with
  | .left => (1,P.lo i)
  | .right => (Lx+1-(t:ℤ),P.lo i)
  | .bottom => (P.lo i,1)
  | .top => (P.lo i,Ly+1-(t:ℤ))

def upperCorner (i : Fin p) : Site :=
  match P.side i with
  | .left => (t,P.hi i)
  | .right => (Lx,P.hi i)
  | .bottom => (P.hi i,t)
  | .top => (P.hi i,Ly)

lemma leg_box (i : Fin p) (x : Site) :
    x ∈ P.leg i ↔ (P.lowerCorner i).1 ≤ x.1 ∧ x.1 ≤ (P.upperCorner i).1 ∧
      (P.lowerCorner i).2 ≤ x.2 ∧ x.2 ≤ (P.upperCorner i).2 := by
  have ht := P.positive
  have hx := P.roomX
  have hy := P.roomY
  have hf := P.fits i
  cases he : P.side i <;>
    simp only [leg,tileLeg,lowerCorner,upperCorner,he,sideCollar,sideLongCoord,length,
      openRect,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at hf ⊢ <;> omega

def lowerFace (i : Fin p) : Site :=
  (u.1 + (P.lowerCorner i).1 - t - 1,u.2 + (P.lowerCorner i).2 - t - 1)

def upperFace (i : Fin p) : Site :=
  (u.1 + (P.upperCorner i).1 + t,u.2 + (P.upperCorner i).2 + t)

lemma notch_box (i : Fin p) {x : Site} (hx : x ∈ shiftedRect u Lx Ly) :
    x ∈ shiftedSites u (P.notch i) ↔
      (P.lowerFace u i).1 < x.1 ∧ x.1 ≤ (P.upperFace u i).1 ∧
      (P.lowerFace u i).2 < x.2 ∧ x.2 ≤ (P.upperFace u i).2 := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  rw [TileShift.mem,notch,mem_enlarge]
  simp only [translateSite,lowerFace,upperFace]
  constructor
  · rintro ⟨_,a,ha,hd⟩
    rw [P.leg_box] at ha
    unfold linfDist at hd
    omega
  · intro h
    have := (P.leg_box i _).mp (P.base i)
    refine ⟨hz, (max (P.lowerCorner i).1 (z.1 - t),max (P.lowerCorner i).2 (z.2 - t)),?_,?_⟩
    · rw [P.leg_box]; dsimp only; omega
    · simp only [linfDist]; omega

def faces (i : Fin p) : Finset (Bool × ℤ) :=
  {(true,(P.lowerFace u i).1), (true,(P.upperFace u i).1),
   (false,(P.lowerFace u i).2), (false,(P.upperFace u i).2)}

lemma faces_card (i : Fin p) : (P.faces u i).card ≤ 4 := by
  unfold faces
  apply le_trans (Finset.card_insert_le _ _)
  apply Nat.succ_le_succ
  apply le_trans (Finset.card_insert_le _ _)
  apply Nat.succ_le_succ
  apply le_trans (Finset.card_insert_le _ _)
  simp

def interface (i : Fin p) (X : Finset Site) :=
  (∃ x ∈ X, x ∈ shiftedSites u (P.notch i)) ∧ ∃ y ∈ X, y ∉ shiftedSites u (P.notch i)

lemma face_cross {i : Fin p} {X : Finset Site}
    (hx : X ⊆ shiftedRect u Lx Ly) (hc : P.interface u i X) :
    ∃ l ∈ P.faces u i, crosses l.1 l.2 X := by
  obtain ⟨⟨x,hx',h₁⟩,y,hy',h₂⟩ := hc
  rw [P.notch_box u i (hx hx')] at h₁
  rw [P.notch_box u i (hx hy')] at h₂
  by_cases ha : y.1 ≤ (P.lowerFace u i).1
  · exact ⟨_,Finset.mem_insert_self ..,⟨y,hy',ha⟩,x,hx',h₁.1⟩
  by_cases hb : (P.upperFace u i).1 < y.1
  · exact ⟨(true,(P.upperFace u i).1),by simp [faces],⟨x,hx',h₁.2.1⟩,y,hy',hb⟩
  by_cases hc : y.2 ≤ (P.lowerFace u i).2
  · exact ⟨(false,(P.lowerFace u i).2),by simp [faces],⟨y,hy',hc⟩,x,hx',h₁.2.2.1⟩
  exact ⟨(false,(P.upperFace u i).2),by simp [faces],⟨x,hx',h₁.2.2.2⟩,y,hy',
    show (P.upperFace u i).2 < y.2 by omega⟩

def bandLines (r : ℕ) : Finset (Bool × ℤ) :=
  Finset.univ.biUnion fun i => (P.faces u i).biUnion fun l => AxisCut.lines r l.1 l.2

lemma lines_card (r : ℕ) : (P.bandLines u r).card ≤ 24*(2*r+1) := by
  have h (i : Fin p) : ((P.faces u i).biUnion fun l => AxisCut.lines r l.1 l.2).card ≤
      4*(2*r+1) := by
    refine Finset.card_biUnion_le.trans ?_
    simp only [card_lines,Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (P.faces_card u i)
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by have := P.hp'; omega)

noncomputable def padded (r : ℕ) :=
  (Infinite.exists_superset_card_eq _ _ (P.lines_card u r)).choose

lemma pad_spec (r : ℕ) :
    P.bandLines u r ⊆ P.padded u r ∧ (P.padded u r).card = 24*(2*r+1) :=
  (Infinite.exists_superset_card_eq _ _ (P.lines_card u r)).choose_spec

variable {Λ : Finset Site} {k r N : ℕ} {J : ℝ} (K : LocalEvenFermHam Λ k r J)

open Classical
noncomputable def crossings :=
  (shiftedRect u Lx Ly).powerset.filter fun X => K.h X ≠ 0 ∧ ∃ i, P.interface u i X

lemma crossing_sub : P.crossings u K ⊆ (shiftedRect u Lx Ly).powerset :=
  Finset.filter_subset _ _

lemma crossing_active (X) (hx : X ∈ P.crossings u K) : K.h X ≠ 0 :=
  (Finset.mem_filter.mp hx).2.1

lemma crossing_center (X) (hx : X ∈ P.crossings u K) : center X ∈ X := by
  obtain ⟨_,⟨a,ha,_⟩,_⟩ := (Finset.mem_filter.mp hx).2.2
  have hn : X.Nonempty := ⟨a,ha⟩
  simpa only [center,hn,↓reduceDIte] using hn.choose_spec

lemma crossing_line (X) (hx : X ∈ P.crossings u K) :
    ∃ l ∈ P.padded u r, onCutLine l (center X) := by
  obtain ⟨hs,hz,i,hi⟩ := Finset.mem_filter.mp hx
  obtain ⟨l,hl,hh⟩ := P.face_cross u (Finset.mem_powerset.mp hs) hi
  obtain ⟨l',hl',hc⟩ := AxisCut.on_line K l.1 l.2 X (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (K.h_sub X hz),hz,hh⟩)
  exact ⟨l',(P.pad_spec u r).1 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨l,hl,hl'⟩⟩),hc⟩

lemma ambient_sub : P.crossings u K ⊆ Λ.powerset :=
  fun X hx => Finset.mem_powerset.mpr (K.h_sub X (P.crossing_active u K X hx))

noncomputable def path :=
  wholeTermCut K (P.crossings u K) (P.ambient_sub u K) (P.crossing_active u K)
    center (P.crossing_center u K) (P.padded u r) (P.crossing_line u K)

noncomputable def moments (r : ℕ) (J z ξ : ℝ) :=
  lineMomentBound r ξ (2 * ((24*(2*r+1) : ℕ) : ℝ) * J)
    (qbpShellCost r J z (lineMomentRate r ξ))

lemma path_cost (z : ℝ) : (P.path u K).intervalCost z = moments r J z := by
  funext ξ
  change lineMomentBound r ξ (2 * ((P.padded u r).card : ℝ) * J)
    (qbpShellCost r J z (lineMomentRate r ξ)) = _
  rw [(P.pad_spec u r).2]
  rfl

lemma moments_nonneg (r : ℕ) {J : ℝ} (hJ : 0 ≤ J) (z ξ : ℝ) : 0 ≤ moments r J z ξ := by
  have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hC : 0 ≤ qbpShellCost r J z (lineMomentRate r ξ) :=
    add_nonneg (qbpMoment_nonneg z 0) (mul_nonneg (by norm_num) (qbpMoment_nonneg _ _))
  have ht := sub_nonneg.mpr he.le
  unfold moments lineMomentBound
  positivity

lemma seed_dist {H' : ℕ} (hH : H = H') (X) (hx : X ∈ (P.path u K).seeds) :
    l1Dist u ((P.path u K).center X) ≤ 6*H' := by
  have h₁ : Lx ≤ 3*H' := by have := P.aspectX.2; rw [hH] at this; exact_mod_cast this
  have h₂ : Ly ≤ 3*H' := by have := P.aspectY.2; rw [hH] at this; exact_mod_cast this
  have hc : (P.path u K).center X ∈ shiftedRect u Lx Ly :=
    Finset.mem_powerset.mp (P.crossing_sub u K hx) (P.crossing_center u K X hx)
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hc
  rw [← he]
  simp only [openRect,Finset.mem_product,Finset.mem_Icc] at hy
  simp only [l1Dist,translateSite]
  omega

lemma site_near {X : Finset Site} (hx : X ∈ P.crossings u K)
    (hf : r + VerticalSeam.radius r N ≤ t) {y : Site}
    (hy : y ∈ qbpBall (shiftedRect u Lx Ly) (center X) r N) {x : Site} (hx' : x ∈ X) :
    linfDist x y ≤ t := by
  have hd := (l1Dist_le_l1Diam hx' (P.crossing_center u K X hx)).trans
    (K.h_diam X (P.crossing_active u K X hx))
  exact (linfDist_le_l1Dist x y).trans ((l1Dist_triangle x (center X) y).trans
    ((Nat.add_le_add hd (Finset.mem_filter.mp hy).2).trans hf))

lemma notch_near {i : Fin p} {x y : Site} (hx : x ∈ shiftedSites u (P.notch i))
    (hy : y ∈ shiftedRect u Lx Ly) (hd : linfDist x y ≤ t) : y ∈ P.arm u i := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  simp only [translateSite,linfDist,add_sub_add_left_eq_sub] at hd
  exact P.complete_arm u i ((TileShift.mem u b).mpr (mem_enlarge.mpr ⟨hb,a,ha,hd⟩))

lemma seed_arm (hf : r + VerticalSeam.radius r N ≤ t) {X : Finset Site}
    (hx : X ∈ P.crossings u K) {i : Fin p} (hi : P.interface u i X) :
    qbpBall (shiftedRect u Lx Ly) (center X) r N ⊆ P.arm u i := by
  obtain ⟨x,hx',hh⟩ := hi.1
  exact fun _ hy => P.notch_near u hh (Finset.mem_filter.mp hy).1 (P.site_near u K hx hf hy hx')

def inputs := Finset.univ.biUnion fun i => shiftedSites u (P.leg i)

lemma seed_free (hf : r + VerticalSeam.radius r N ≤ t) {X : Finset Site}
    (hx : X ∈ P.crossings u K) :
    Disjoint (qbpBall (shiftedRect u Lx Ly) (center X) r N) (P.inputs u) := by
  refine Finset.disjoint_left.mpr ?_
  intro y hy hin
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hin
  obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hx).2.2
  have hnotch : y ∈ shiftedSites u (P.notch i) := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    refine (TileShift.mem u a).mpr (mem_enlarge.mpr ⟨?_,a,ha,by simp [linfDist]⟩)
    exact (TileShift.mem u _).mp (Finset.mem_filter.mp hy).1
  have he : j = i := by
    by_contra hne
    exact Finset.disjoint_left.mp (P.arm_disjoint u j i hne)
      (P.seed_arm u K hf hx hj hy) (TileShift.subset u Finset.subset_union_left hnotch)
  subst j
  obtain ⟨x,hx',ho⟩ := hj.2
  have hd := P.site_near u K hx hf hy hx'
  rw [linfDist_symm_b1] at hd
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
  have ht := Finset.mem_powerset.mp (P.crossing_sub u K hx) hx'
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ht
  simp only [translateSite,linfDist,add_sub_add_left_eq_sub] at hd
  exact ho ((TileShift.mem u b).mpr (mem_enlarge.mpr ⟨hb,a,ha,hd⟩))

end TileGeometry.Layout

end PerturbedThermalTriviality
