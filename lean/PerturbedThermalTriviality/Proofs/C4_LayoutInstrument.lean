-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_TileInstrument
public import PerturbedThermalTriviality.Proofs.C3_NotchGeometry

/-!
# The instrument at a translated notched core

Apply the contact hypothesis to the whole-term Gibbs operator on the
core. The input block is the union of the enlarged legs. The contact
used by each arm consists of its next t rows or columns inside the core.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace TileGeometry.Layout

variable {Lx Ly t g j : ℕ} {H : ℝ} (P : Layout Lx Ly t g j H)

def collar (u : Site) := shiftedRect u Lx Ly \ shiftedSites u P.core

def arm (u : Site) (i : Fin j) := shiftedSites u (P.notch i ∪ P.strip i)

lemma collar_sub (u : Site) : P.collar u ⊆ shiftedRect u Lx Ly := Finset.sdiff_subset

lemma partition (u : Site) : P.collar u ∪ shiftedSites u P.core = shiftedRect u Lx Ly :=
  Finset.sdiff_union_of_subset (P.core_sub u)

lemma notch_collar (u : Site) (i : Fin j) : shiftedSites u (P.notch i) ⊆ P.collar u := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have hm := (mem_enlarge.mp hy).1
  refine Finset.mem_sdiff.mpr ⟨(TileShift.mem u _).mpr hm, ?_⟩
  intro h
  exact (Finset.mem_sdiff.mp ((TileShift.mem u _).mp h)).2
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hy⟩)

lemma arm_sub (u : Site) (i : Fin j) :
    P.arm u i ⊆ P.collar u ∪ shiftedSites u (P.strip i) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  rcases Finset.mem_union.mp hy with hy | hy
  · exact Finset.mem_union_left _ (P.notch_collar u i ((TileShift.mem u y).mpr hy))
  · exact Finset.mem_union_right _ ((TileShift.mem u y).mpr hy)

lemma leg_eq (u : Site) (i : Fin j) :
    P.collar u ∩ P.arm u i = shiftedSites u (P.notch i) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hc, ha⟩ := Finset.mem_inter.mp hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    rcases Finset.mem_union.mp hy with hy | hy
    · exact (TileShift.mem u _).mpr hy
    · exact False.elim ((Finset.mem_sdiff.mp hc).2
        (P.strips_sub u i ((TileShift.mem u _).mpr hy)))
  · exact fun hx => Finset.mem_inter.mpr ⟨P.notch_collar u i hx,
      TileShift.subset u Finset.subset_union_left hx⟩

lemma arm_disjoint (u : Site) (i l : Fin j) (hil : i ≠ l) :
    Disjoint (P.arm u i) (P.arm u l) := by
  have near' (i : Fin j) (y : Site) (hy : y ∈ P.notch i ∪ P.strip i) :
      ∃ a ∈ P.leg i, linfDist a y ≤ 2*t := by
    rcases Finset.mem_union.mp hy with h | h
    · exact P.near h
    · exact double_enlarge (Finset.mem_inter.mp h).2
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  have h := P.apart hil (near' _ _ hz) (near' _ _ ((TileShift.mem u _).mp hy))
  rw [linfDist_self_b1] at h
  have := P.positive
  have := P.width
  omega

lemma complete_arm (u : Site) (i : Fin j) :
    shiftedSites u (tileEnlarge (openRect Lx Ly) t (P.notch i)) ⊆ P.arm u i := by
  apply TileShift.subset
  intro x hx
  have hsub := (mem_enlarge.mp hx).1
  by_cases h : x ∈ Finset.univ.biUnion P.notch
  · obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp h
    by_cases he : i = l
    · subst l; exact Finset.mem_union_left _ hl
    have hh := P.apart he (double_enlarge hx) (P.near hl)
    rw [linfDist_self_b1] at hh
    have := P.positive
    have := P.width
    omega
  exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hsub, h⟩, hx⟩)

open TrialAssembly TileInstrument LegProduct

theorem core_trial {L k r d b : ℕ} {J β a c₀ q ε : ℝ}
    {sys : LocalEvenFermHam (openSquare L) k r J}
    (h : TileContactInput sys β a c₀ q ε d)
    (hε : 0 < ε) (hε' : ε < 1/2) (hL : 0 < L) (hq : 0 ≤ q) (hc₀ : 0 < c₀)
    (hb : b = ⌈a * Real.log (Real.log (100 * ((openSquare L).card : ℝ) / ε))⌉₊)
    (P : Layout Lx Ly (b / 100) ((b + 3) / 4) j (⌈Real.log (100 * ((openSquare L).card : ℝ) / ε) ^ d⌉₊ : ℝ))
    (u : Site) (hT : shiftedRect u Lx Ly ⊆ openSquare L)
    {tiles : Finset Site} {cap : Site → ℕ} {E : Finset Site → Prop} {bound : ℝ}
    (x : Site) (hc : 1 ≤ cap x) {R : ClOp (openSquare L) k} (hr : R.PosSemidef)
    (hs : IsFermSupportedOn (openSquare L \ shiftedSites u P.core) R) (he : IsParityEven R)
    (F : Fin j → ClOp (shiftedRect u Lx Ly) k) (hf : Local (P.arm u) F)
    {Z : ClOp (shiftedRect u Lx Ly) k} (hz : IsParityEven Z) (herr : opNorm Z ≤ 1 / 9)
    (out : ClOp (openSquare L) k →ₗ[ℂ] ClOp (openSquare L) k)
    (htrace : ∀ Y, (out Y).trace = Y.trace) :
    let ℓ := Real.log (100 * ((openSquare L).card : ℝ) / ε)
    let p := 2 * max q (ℓ ^ 4)⁻¹
    let η := c₀ * ℓ ^ (-3 : ℤ) + 6 * opNorm Z
    let Q := (1+Z) * prod F (List.finRange j)
    let applyCore := fun ω => out (applyTile hT (P.core_sub u) Q R ω)
    η < 1 →
    (∀ ω, Matrix.PosSemidef ω → IsParityEven ω →
      Realizes tiles (spend x cap) (fun U => E (insert x U)) p bound (applyCore ω)) →
    (∀ ω, Matrix.PosSemidef ω → IsParityEven ω →
      Clean (P.collar_sub u) (P.core_sub u) (P.arm u) Q ω η →
      Realizes tiles (spend x cap) E p bound (applyCore ω)) →
    Realizes tiles cap E p bound (applyCore (gibbsUnnorm β (sys.HCore ((P.core_sub u).trans hT)))) := by
  intro ℓ p η Q applyCore hη hbad hgood
  have hne : (openSquare L).Nonempty := by
    refine ⟨(1,1), ?_⟩
    simp only [openSquare, openRect, Finset.mem_product, Finset.mem_Icc]
    omega
  have hn : (1 : ℝ) ≤ (openSquare L).card := by exact_mod_cast Finset.one_le_card.mpr hne
  have hℓ : 0 < ℓ := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
  have hd : 0 ≤ c₀ * ℓ ^ (-3 : ℤ) := by positivity
  have hp : 2 * q ≤ p := mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two
  exact charge_tile hT (P.collar_sub u) (P.core_sub u) Finset.sdiff_disjoint (P.partition u)
    P.hp (P.arm_disjoint u) (fun _ => TileShift.subset u Finset.subset_union_right)
    (P.arm_sub u) (P.strips_sub u) x hc hr hs he hq hd hp (test h hb P u hT)
    F hf hz herr hη out htrace hbad hgood

end TileGeometry.Layout

end PerturbedThermalTriviality
