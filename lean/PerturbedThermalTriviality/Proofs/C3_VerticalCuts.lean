-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_RotationBlocks

/-!
# Vertical cuts on the staggered grid

The first and last boundaries sit outside the square. The final
strip takes the unused columns. Every boundary receives the same
trial labels and the actual Gaussian line at that step in the cut
order.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered

variable {L H n w m k : ℕ} {J ℓ : ℝ}

/-- Boundaries 0 through n, including the two exterior lines. -/
def wall (L H n i : ℕ) : ℤ := if i < n then (i*H : ℕ) else L

lemma wall_width (hH : 0 < H) (hn : n = L/H) {i : ℕ} (hi : i < n) :
    wall L H n i + H ≤ wall L H n (i+1) ∧
      wall L H n (i+1) ≤ wall L H n i + 2 * (H : ℤ) := by
  have hlo : n*H ≤ L := by rw [hn]; exact Nat.div_mul_le_self _ _
  have hhi : L < (n+1)*H := by
    rw [hn]; exact (Nat.lt_mul_div_succ _ hH).trans_eq (Nat.mul_comm _ _)
  rw [wall, ite_eq_left_iff.mpr (by tauto), wall, Nat.succ_mul]
  split
  · omega
  · rw [show n = i+1 by omega, Nat.succ_mul] at hlo
    rw [show n = i+1 by omega, Nat.succ_mul, Nat.succ_mul] at hhi
    omega

lemma wall_separated (hn : n = L/H) {i j : ℕ} (hi : i < j) (hj : j ≤ n) :
    wall L H n i + H ≤ wall L H n j := by
  have hle := Nat.mul_le_mul_right H (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at hle
  have hmax : j*H ≤ L := by
    refine (Nat.mul_le_mul_right H hj).trans ?_
    rw [hn]; exact Nat.div_mul_le_self _ _
  simp only [wall, show i < n by omega, ↓reduceIte]
  split <;> omega

def column (L H n : ℕ) (i : Fin n) : Finset Site :=
  (openSquare L).filter fun y => wall L H n i.val < y.1 ∧ y.1 ≤ wall L H n (i.val+1)

lemma column_disjoint (hn : n = L/H) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (column L H n i) (column L H n j) := by
  have aux {i j : Fin n} (hlt : i < j) : wall L H n (i.val+1) ≤ wall L H n j.val := by
    rcases Nat.eq_or_lt_of_le (show i.val+1 ≤ j.val from hlt) with h|h
    · rw [h]
    · have := wall_separated hn h j.isLt.le
      omega
  refine Finset.disjoint_left.mpr fun y hi hj => ?_
  have := (Finset.mem_filter.mp hi).2
  have := (Finset.mem_filter.mp hj).2
  rcases lt_or_gt_of_ne hij with h|h <;> have := aux h <;> omega

lemma column_cover (hH : 0 < H) (hn' : 0 < n)
    {y : Site} (hy : y ∈ openSquare L) : ∃ i : Fin n, y ∈ column L H n i := by
  have hy' := hy
  simp only [openSquare, openRect, Finset.mem_product, Finset.mem_Icc] at hy'
  let u := y.1.toNat - 1
  let i := min (u/H) (n-1)
  have hi : i < n := by unfold i; omega
  refine ⟨⟨i,hi⟩, Finset.mem_filter.mpr ⟨hy, ?_, ?_⟩⟩
  · have hle : i*H ≤ u := (Nat.mul_le_mul_right H (min_le_left _ _)).trans
      (Nat.div_mul_le_self u H)
    change wall L H n i < y.1
    rw [wall, ite_eq_left_iff.mpr (by tauto)]
    unfold u at hle; omega
  · change y.1 ≤ wall L H n (i+1)
    rw [wall]
    split
    · have he : i = u/H := by unfold i at *; omega
      have hu := (Nat.lt_mul_div_succ u hH).trans_eq (Nat.mul_comm _ _)
      rw [← he] at hu
      unfold u at hu; omega
    · omega

structure Schedule (P : Scale) (J ℓ : ℝ) (L H n w m : ℕ) where
  grid : Grid L H n w m
  strips : n = L/H
  radius : grid.gap = P.gap ℓ
  trials : ℓ ≤ lowerRate P.slope P.a ℓ P.width ^ 2 * (m : ℝ)
  width : P.width = P.r
  cost : P.moment = AxisCut.costs P.r J (1/2)
  depth : 3 ≤ P.cutoff
  scale : 1 ≤ ℓ
  gap : 0 < ⌈P.a * Real.log ℓ⌉₊
  large : StripCuts.threshold P.r J ≤ ℓ

namespace Schedule

variable {P : Scale} (S : Schedule P J ℓ L H n w m)
  (K : LocalEvenFermHam (openSquare L) k P.r J)

include S in
lemma spaced : StripCuts.Spaced (wall L H n) P.r ⌈P.cutoff*ℓ⌉₊ (n+1) := by
  intro i j hi hj
  have hh := wall_separated S.strips hi (by omega)
  have hg := P.fit S.scale
  rw [S.width, ← S.radius] at hg
  have := S.grid.space
  have := S.grid.size
  omega

noncomputable def seam (i : Fin (n+1)) :=
  P.seam S.scale S.gap S.grid S.radius (1/2) (wall L H n i.val)
    (StripCuts.line K true (wall L H n) i.val)
    (fun X hx => by rw [S.width]; exact AxisCut.vertical_width _ _ X hx)

lemma bounds (i : Fin (n+1)) :
    (S.seam K i).clearanceCost ℓ ≤ 3 * (S.seam K i).m ∧
      lowerRate P.slope P.a ℓ P.width ≤ 1 / (32 * (S.seam K i).D ^ 4) := by
  refine P.verify S.scale _ rfl rfl rfl rfl ?_
  rw [S.cost]
  exact AxisCut.uniform_cost _ _ _ _

lemma inside (i : Fin (n+1)) : (S.seam K i).zone ⊆
    StripCuts.band (openSquare L) true (wall L H n i.val) P.r ⌈P.cutoff*ℓ⌉₊ := by
  intro y hy
  obtain ⟨p,hp,hy⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨hj,hX⟩ := Finset.mem_product.mp hp
  exact StripCuts.ball_in_band K true (wall L H n) _ (j := i.val) hX
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hy

lemma separate (i j : Fin (n+1)) (hne : i ≠ j) :
    Disjoint (S.seam K i).zone (S.seam K j).zone := by
  refine Disjoint.mono (S.inside K i) (S.inside K j) ?_
  rcases lt_or_gt_of_ne hne with h|h
  · exact StripCuts.disjoint _ _ S.spaced _ _ h j.isLt
  · exact (StripCuts.disjoint _ _ S.spaced _ _ h i.isLt).symm

lemma product : PhysicalCuts.root (S.seam K) =
    StripCuts.forward K true (wall L H n) ⌈P.cutoff*ℓ⌉₊ (1/2) (n+1) :=
  StripCuts.by_univ K true _ _ S.spaced (1/2)

include S in
lemma count : 0 < (openSquare L).card ∧ n+1 ≤ (openSquare L).card := by
  have h : (Finset.Icc (1 : ℤ) (L : ℤ)).card = L := by rw [Int.card_Icc]; omega
  rw [openSquare, openRect, Finset.card_product, h]
  have hn := S.grid.strips
  have : L ≤ L*L := Nat.le_mul_of_pos_right _ (by omega)
  omega

noncomputable def blocks :=
  (StripCuts.blocks_exist K true _ _ S.spaced S.count.1 S.count.2 S.scale).choose

lemma blocks_range {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2)
    (hlog : ℓ = Real.log (100 * ((openSquare L).card : ℝ) / ε)) :
    fermCircuitRange (S.blocks K) = StripCuts.rotationRange P.r ⌈P.cutoff*ℓ⌉₊ ℓ J := by
  have h : fermCircuitRange (S.blocks K) =
      StripCuts.rotationRange P.r ⌈P.cutoff*ℓ⌉₊ (StripCuts.blockScale (openSquare L) ℓ) J :=
    (StripCuts.blocks_exist K true _ _ S.spaced S.count.1 S.count.2 S.scale).choose_spec.1
  rw [StripCuts.blockScale,max_eq_left (StripCuts.volume_scale S.count.1 he he' hlog).1] at h
  exact h

noncomputable def outer := fermCircuitUnitary (S.blocks K) *
  StripCuts.thermal (StripCuts.system K true (wall L H n) (n+1)).H

lemma accurate {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2)
    (hlog : ℓ = Real.log (100 * ((openSquare L).card : ℝ) / ε)) :
    CutAmplitude.hs (S.outer K *
      (PhysicalCuts.root (S.seam K))ᴴ - StripCuts.thermal K.H) ≤
      ε / 32 * CutAmplitude.hs (StripCuts.thermal K.H) := by
  rw [S.product K]
  exact StripCuts.blocked_approximation K true _ _ S.spaced S.count.1 he he' hlog S.count.2 S.large
    ((mul_le_mul_of_nonneg_right S.depth (zero_le_one.trans S.scale)).trans (Nat.le_ceil _))
    (StripCuts.blocks_exist K true _ _ S.spaced S.count.1 S.count.2 S.scale).choose_spec.2

open PhysicalCuts GapTrial

/-- Remaining work after vertical cuts and paired window selection. -/
def Continuation (ε p bound : ℝ) : Prop :=
  let A := S.outer K
  let W := combine (fun i => (S.seam K i).weight ℓ) Finset.univ
  ∃ tiles : Finset Site, tiles.card ≤ (openSquare L).card ∧
    ∀ s f : Finset (Label n w m), Disjoint s f → s ∪ f = Finset.univ →
      ∀ h : Fin n × Fin w → Fin m,
        (∀ a ∈ windows n w, (a.1.castSucc,a.2,h a) ∈ s ∧ (a.1.succ,a.2,h a) ∈ s) →
        ∃ Y, Accurate ε (congruence A (W s f)) Y ∧
          Thinning tiles p bound (fun _ => 8)
            (fun U => ¬ DefectTree.largeCluster tiles 4 (DefectTree.cutoff (openSquare L).card ε) U) Y

/-- Once every accepted vertical word has its horizontal continuation,
the grid supplies all the initial data for the positive trial tree. -/
theorem reduction {β ε p bound J₀ : ℝ}
    (sys : LocalEvenFermHam (openSquare L) k P.r J₀)
    (hβ : 0 < β) (hS : Schedule P (β*J₀) ℓ L H n w m)
    (he : 0 < ε) (he' : ε < 1/2)
    (hlog : ℓ = Real.log (100 * ((openSquare L).card : ℝ) / ε))
    (hc : hS.Continuation (StripCuts.scaled sys hβ) ε p bound) :
    TileResolution (gibbsState β sys.H) ε p bound := by
  subst ℓ
  let Z := StripCuts.scaled sys hβ
  obtain ⟨tiles,ht,hb⟩ := hc
  obtain ⟨hinit,hpos⟩ := StripCuts.initial sys hβ
  obtain ⟨hp,hp'⟩ := lowerRate_bounds P.width P.a
    (Real.log (100 * ((openSquare L).card : ℝ) / ε)) P.slope_nonneg
  rw [gibbsState, ← hinit]
  exact hS.grid.reduction (hS.seam Z) tiles ht he he' (hS.separate Z) hp.le hp'
    (fun i => (hS.bounds Z i).2) _ _ hpos (hS.accurate Z he he' rfl)
    (fun i => (hS.bounds Z i).1) hS.trials hb

end Schedule
namespace Scale

variable (P : Scale)

noncomputable def degree := ratePower P.slope P.a + 3

noncomputable def start (J : ℝ) :=
  max (StripCuts.threshold P.r J) (max 12
    (8 * ((P.clearanceRate+1) + (rateConstant P.slope P.width + 1) *
      (2*(P.clearanceRate+1)+1))))

theorem schedule (hw : P.width = P.r) (hc : P.moment = AxisCut.costs P.r J (1/2))
    (hd : 3 ≤ P.cutoff) (ha : 0 < P.a) (hℓ : P.start J ≤ ℓ)
    (hL : 4 * ⌈ℓ^P.degree⌉₊ < L) :
    ∃ n w m, Nonempty (Schedule P J ℓ L ⌈ℓ^P.degree⌉₊ n w m) := by
  obtain ⟨hM,h12,hbig⟩ := (show StripCuts.threshold P.r J ≤ ℓ ∧ 12 ≤ ℓ ∧
      8 * ((P.clearanceRate+1) + (rateConstant P.slope P.width + 1) *
        (2*(P.clearanceRate+1)+1)) ≤ ℓ from by simpa only [start, max_le_iff] using hℓ)
  let H := ⌈ℓ^P.degree⌉₊
  have hl : 1 < ℓ := by linarith
  have hH : 12 ≤ H := by
    have hpow := le_self_pow₀ hl.le (show P.degree ≠ 0 by unfold degree; omega)
    exact_mod_cast h12.trans (hpow.trans (Nat.le_ceil _))
  have hn : L/H + 1 ≤ L := by
    have h := Nat.div_mul_le_self L H
    have h' := Nat.mul_le_mul_left (L/H) hH
    change 4*H < L at hL
    omega
  obtain ⟨G,hg,_,hm⟩ := P.grid hl.le hbig hn hL.le
  exact ⟨_, _, _, ⟨⟨G,rfl,hg,hm,hw,hc,hd,hl.le,
    Nat.ceil_pos.mpr (mul_pos ha (Real.log_pos hl)),hM⟩⟩⟩

end Scale

noncomputable def physicalScale (r : ℕ) {J a : ℝ} (hJ : 0 ≤ J) (ha : 0 < a) : Scale where
  r := r
  width := r
  a := a
  hA := ha.le
  cutoff := 3
  hC := by norm_num
  moment := AxisCut.costs r J (1/2)
  nonneg := StripCuts.costs_nonneg r hJ (1/2)

theorem physical_schedule (r : ℕ) {a : ℝ} (hJ : 0 ≤ J) (ha : 0 < a) :
    let P := physicalScale r hJ ha
    P.start J ≤ ℓ → 4 * ⌈ℓ^P.degree⌉₊ < L →
    ∃ n w m, Nonempty (Schedule P J ℓ L ⌈ℓ^P.degree⌉₊ n w m) :=
  (physicalScale r hJ ha).schedule rfl rfl le_rfl ha

end Staggered

open Staggered in
/-- Remaining input of the paper. For each word accepted on the actual
vertical seams, construct the horizontal approximation and the subsequent
thinning, instruments and local resource realizations. -/
def HorizontalConstruction : Prop :=
  ∀ (k r : ℕ) (β J : ℝ), 1 ≤ k → ∀ (hβ : 0 < β) (hJ : 0 ≤ J),
    ∃ a₀ cMax qMax : ℝ, 0 < a₀ ∧ 0 < cMax ∧ 0 < qMax ∧
    ∀ a c₀ q : ℝ, a₀ ≤ a → 0 < c₀ → c₀ ≤ cMax →
      0 ≤ q → q ≤ qMax → q ≤ 1 / 307328 →
      ∀ hA : 0 < a,
      let P := physicalScale r (mul_nonneg hβ.le hJ) hA
      ∃ (e : ℕ) (C ℓ₀ : ℝ), 0 < C ∧
        ∀ (L : ℕ) (ε : ℝ) (sys : LocalEvenFermHam (openSquare L) k r J),
          0 < L → 0 < ε → ε < 1 / 2 → TileContactInput sys β a c₀ q ε P.degree →
          let ℓ := Real.log (100 * ((openSquare L).card : ℝ) / ε)
          max 32 ℓ₀ ≤ ℓ → 4 * ⌈ℓ ^ P.degree⌉₊ < L →
          ∀ {n w m : ℕ} (S : Schedule P (β*J) ℓ L ⌈ℓ ^ P.degree⌉₊ n w m),
            S.Continuation (StripCuts.scaled sys hβ) ε (2 * max q (ℓ ^ 4)⁻¹) (C * ℓ ^ e)

open Staggered in
/-- Vertical cuts, including the exterior seams, are constructed here.
The remaining input only concerns continuations for accepted words. -/
theorem large_of_horizontal (h : HorizontalConstruction) : LargeTileConstruction := by
  intro k r β J hk hβ hJ
  obtain ⟨a₀,cMax,qMax,ha₀,hc,hq,h⟩ := h k r β J hk hβ hJ
  refine ⟨a₀,cMax,qMax,ha₀,hc,hq,?_⟩
  intro a c₀ q ha hc₀ hc' hq₀ hq' hqsmall
  have hA := ha₀.trans_le ha
  let P := physicalScale r (mul_nonneg hβ.le hJ) hA
  obtain ⟨e,C,ℓ₀,hC,hwork⟩ := h a c₀ q ha hc₀ hc' hq₀ hq' hqsmall hA
  have hd : 0 < P.degree := Nat.succ_pos _
  refine ⟨P.degree,e,C,max ℓ₀ (P.start (β*J)),hd,hC,?_⟩
  intro L ε sys hL hε hε' ht ℓ hℓ hbig
  have hstart : P.start (β*J) ≤ ℓ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hℓ)
  obtain ⟨n,w,m,⟨S⟩⟩ := P.schedule (J := β*J) (L := L) rfl rfl le_rfl hA hstart hbig
  have hs : max 32 ℓ₀ ≤ ℓ := (max_le_max le_rfl (le_max_left _ _)).trans hℓ
  have hh := hwork L ε sys hL hε hε' ht hs hbig S
  exact Schedule.reduction (P := P) (p := 2 * max q (ℓ ^ 4)⁻¹) (bound := C * ℓ ^ e)
    sys hβ S hε hε' rfl hh

end PerturbedThermalTriviality
