-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_PairTrials

/-!
# Selecting the common gap at each interior seam

Interior seams have one selected height in every half-height window.
The exterior seams have no crossing terms. Their weights are scalars,
so their division into groups uses no success assumption.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace VerticalSeam

open Classical GapTrial LegProduct

variable {Λ : Finset Site} {k r : ℕ} {J : ℝ} {α β : Type*} [DecidableEq β]
  (S : VerticalSeam Λ k r J α β) {s f t : Finset β}

def Aligned (s f t : Finset β) : Prop := (t ⊆ s ∧ Disjoint t f) ∨ S.G.seeds = ∅

omit [DecidableEq β] in
lemma Aligned.slim {S : VerticalSeam Λ k r J α β} (h : S.Aligned s f t)
    {j : ℕ} (hj : j ≤ S.N) : (S.slim hj).Aligned s f t := h

omit [DecidableEq β] in
lemma empty_zone (h : S.G.seeds = ∅) : S.zone = ∅ := by simp [zone,labels,h]

lemma empty_segments (h : S.G.seeds = ∅) (s t v : Finset β) : S.segmentLabels s t v = ∅ := by
  simp [segmentLabels,live,labels,h]

lemma aligned_flow (h : t ⊆ s ∨ S.G.seeds = ∅) :
    Local (S.piece t) (fun v => S.G.flow S.z (S.segmentLabels s t v)) := by
  rcases h with ht|h₀
  · exact S.segment_flow_local ht
  · intro v
    refine S.G.flow_local S.z (S.segment_sub s t v) ?_
    rw [S.empty_segments h₀]
    simp

lemma aligned_factors (hr : LocalRatios S.D S.box S.ratio) (h : Disjoint t f ∨ S.G.seeds = ∅) :
    Local (S.piece t) (fun v => factors S.D S.ratio (S.segmentFailures f t v)) := by
  rcases h with hf|h₀
  · exact S.segment_factors_local hr hf
  · intro v
    have he : S.piece t v = S.zone := by simp [piece,S.empty_zone h₀]
    rw [he]
    exact S.failures_local hr _

lemma aligned_local (hr : LocalRatios S.D S.box S.ratio) (h : S.Aligned s f t) :
    Local (S.piece t) (S.segment s f t) := by
  intro v
  obtain ⟨h₁,e₁⟩ := S.aligned_flow (s := s) (t := t) (h.imp And.left id) v
  obtain ⟨h₂,e₂⟩ := S.aligned_factors hr (f := f) (t := t) (h.imp And.right id) v
  exact ⟨isFermSupportedOn_mul_cg h₂ h₁,isParityEven_mul e₂ e₁⟩

lemma aligned_weights (hr : LocalRatios S.D S.box S.ratio) (h : S.Aligned s f t) :
    Local (S.piece t) (S.segmentWeight s f t) := by
  intro v
  obtain ⟨hs,he⟩ := S.aligned_local hr h v
  exact ⟨isFermSupportedOn_mul_cg (isFermSupportedOn_conjTranspose hs) hs,
    isParityEven_mul (isParityEven_conjTranspose he) he⟩

lemma aligned_product (I : Finset (Finset β)) (hr : LocalRatios S.D S.box S.ratio)
    (h : S.Aligned s f t) (hi : ∀ z, S.profile t z ∈ I) :
    S.branch s f = prod (S.segment s f t) I.toList := by
  rcases h with ⟨ht,hf⟩|h₀
  · exact S.branch_product I hr ht hf (fun _ _ => hi _) (fun _ _ => hi _)
  · have he : S.propagator s =
        prod (fun v => S.G.flow S.z (S.segmentLabels s t v)) I.toList := by
      have hflow := S.prod_segments_flow I (s := t) (Finset.Subset.refl t) (fun _ _ => hi _)
      have hgen (s : Finset β) : S.generator s = fun _ => 0 := by
        funext u; simp [generator,live,labels,h₀]
      simpa only [propagator,hgen,S.empty_segments h₀] using hflow
    rw [branch,frame,S.prod_segments_factors I hr (t := t) (fun _ _ => hi _),he,
      prod_mul _ (fun _ _ => S.piece_disjoint t) (S.aligned_factors hr (Or.inr h₀))
        (S.aligned_flow (Or.inr h₀)) _ (Finset.nodup_toList _)]
    rfl

end VerticalSeam

namespace Staggered

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale}

def adjacent (i : Fin (n+1)) (x : Fin n) : Prop := i = x.castSucc ∨ i = x.succ

def present (i : Fin (n+1)) (y : Fin w) (x : Fin n) :=
  (x,y) ∈ windows n w ∧ adjacent i x

lemma unique_side {i : Fin (n+1)} {y : Fin w} {x x' : Fin n}
    (h : present i y x) (h' : present i y x') : x = x' := by
  have h₁ : x.val % 2 = y.val % 2 := (Finset.mem_filter.mp h.1).2
  have h₂ : x'.val % 2 = y.val % 2 := (Finset.mem_filter.mp h'.1).2
  apply Fin.ext
  rcases h.2 with h|h <;> rcases h'.2 with h'|h' <;>
    have hh := congrArg Fin.val h <;> have hh' := congrArg Fin.val h' <;>
    simp only [Fin.val_castSucc,Fin.val_succ] at hh hh' <;> omega

lemma has_side (i : Fin (n+1)) (h₁ : 0 < i.val) (h₂ : i.val < n) (y : Fin w) :
    ∃ x : Fin n, present i y x := by
  by_cases hh : i.val % 2 = y.val % 2
  · exact ⟨⟨i.val,h₂⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,Or.inl (Fin.ext rfl)⟩
  · let x : Fin n := ⟨i.val-1,by omega⟩
    have hx : x.val+1 = i.val := by dsimp [x]; omega
    have hy : x.val % 2 = y.val % 2 := by omega
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,Or.inr (Fin.ext hx.symm)⟩

namespace Schedule

open Classical

variable (S : Schedule P J ℓ L H n w m) (h : Edge n w → Fin m)
  (K : LocalEvenFermHam (openSquare L) k P.r J)

noncomputable def heights (i : Fin (n+1)) (y : Fin w) : Fin m :=
  if hp : ∃ x, present i y x then h (hp.choose,y) else ⟨0,S.grid.positive⟩

lemma heights_eq {i : Fin (n+1)} {y : Fin w} {x : Fin n} (hp : present i y x) :
    S.heights h i y = h (x,y) := by
  have he : ∃ x, present i y x := ⟨_,hp⟩
  simp only [heights,he,↓reduceDIte,unique_side he.choose_spec hp]

include S in
lemma n_large : 4 ≤ n := by
  rw [S.strips,Nat.le_div_iff_mul_le (by have := S.grid.size; omega : 0 < H)]
  exact S.grid.large

lemma exterior (i : Fin (n+1)) (hi : i.val = 0 ∨ i.val = n) :
    (S.seam K i).G.seeds = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro X hx
  let Z := StripCuts.system K true (wall L H n) i.val
  change X ∈ AxisCut.labels Z true (wall L H n i.val) at hx
  have hs := Finset.mem_powerset.mp (AxisCut.sub _ _ _ hx)
  obtain ⟨⟨y,hy,h₁⟩,z,hz,h₂⟩ := (Finset.mem_filter.mp hx).2.2
  have h₃ := hs hy
  have h₄ := hs hz
  simp only [openSquare,openRect,Finset.mem_product,Finset.mem_Icc] at h₃ h₄
  have := S.n_large
  rcases hi with h|h <;> simp [AxisCut.coord,wall,h] at h₁ h₂ <;> omega

def Paired (s : Finset (Label n w m)) (h : Edge n w → Fin m) :=
  ∀ e ∈ windows n w, (e.1.castSucc,e.2,h e) ∈ s ∧ (e.1.succ,e.2,h e) ∈ s

lemma aligned (i : Fin (n+1)) {s f : Finset (Label n w m)}
    (hs : Disjoint s f) (hh : Paired s h) :
    (S.seam K i).Aligned (GapTrial.slice s i) (GapTrial.slice f i) (chosen (S.heights h i)) := by
  by_cases hi : i.val = 0 ∨ i.val = n
  · exact Or.inr (S.exterior K i hi)
  have hsub : chosen (S.heights h i) ⊆ GapTrial.slice s i := by
    intro p hp
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨x,hx⟩ := has_side i (by omega) (by omega) y
    rw [S.heights_eq h hx,GapTrial.mem_slice]
    rcases hx.2 with rfl|rfl
    · exact (hh (x,y) hx.1).1
    · exact (hh (x,y) hx.1).2
  exact Or.inl ⟨hsub, Disjoint.mono_left hsub (GapTrial.slice_disjoint hs i)⟩

end Schedule
end Staggered

end PerturbedThermalTriviality
