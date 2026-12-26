-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.B1_Common
public import PerturbedThermalTriviality.Proofs.B1_GridGeom
public import PerturbedThermalTriviality.Proofs.B1_CircuitSynth

/-!
# Cell-wise `[BV05]` Word Triviality for Theorem B1, Part (a)

Proves `b1_partA_bv05_word_triviality`, factoring a 2-cell-supported commuting operator word
on a deformed Hastings grid into direct-sum sectors via `bv05_multi_commuting_algebras` and
synthesizing each sector with `b1_factorized_sector_triviality`.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-! ## 2. Cell-wise `[BV05]` decomposition and circuit triviality of a 2-cell-factorized word -/

set_option maxHeartbeats 1600000 in
/-- Given a King's-graph partition `cell : Fin q × Fin q → Finset Site` of `Λ`,
commuting `PosSemidef` edge operators `E_op e` supported on `cell e.1 ∪ cell e.2`
and cell operators `S_op c` supported on `cell c`, and a positive scalar `c_w > 0`,
the normalized word `((W_word.trace)⁻¹ • W_word)` (whenever `0 < W_word.trace.re`)
is `(43 * L_grid, 0)`-trivial via cell-wise `bv05_multi_commuting_algebras` +
`b1_factorized_sector_triviality`. -/
theorem b1_partA_bv05_word_triviality
    (hBV : BravyiVyalyi2005Structure)
    {Λ : Finset Site} {d q L_grid : ℕ} (hd : 0 < d)
    (cell : (Fin q × Fin q) → Finset Site)
    (hCellSub : ∀ c, cell c ⊆ Λ)
    (hCellNe : ∀ c, (cell c).Nonempty)
    (hCellDisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (cell c₁) (cell c₂))
    (hCellCover : Finset.univ.biUnion cell = Λ)
    (hCellDiam : ∀ c, linfDiam (cell c) ≤ 3 * L_grid)
    (hAdjDist : ∀ c₁ c₂, ((c₁.1.1 : ℤ) - c₂.1.1).natAbs ≤ 1 →
      ((c₁.2.1 : ℤ) - c₂.2.1).natAbs ≤ 1 →
      ∀ x ∈ cell c₁, ∀ y ∈ cell c₂, linfDist x y ≤ 5 * L_grid)
    (edges : Finset ((Fin q × Fin q) × (Fin q × Fin q)))
    (hEdgesKing : ∀ e ∈ edges, IsKingEdge e)
    (E_op : {e // e ∈ edges} → SpinOp Λ d)
    (hE_pos : ∀ e, (E_op e).PosSemidef)
    (hE_supp : ∀ e, SpinSupportedOn (cell e.1.1 ∪ cell e.1.2) (E_op e))
    (S_op : (Fin q × Fin q) → SpinOp Λ d)
    (hS_pos : ∀ c, (S_op c).PosSemidef)
    (hS_supp : ∀ c, SpinSupportedOn (cell c) (S_op c))
    (hEE_comm : ∀ e₁ e₂, E_op e₁ * E_op e₂ = E_op e₂ * E_op e₁)
    (hES_comm : ∀ e c, E_op e * S_op c = S_op c * E_op e)
    (c_w : ℝ) (hcw : 0 < c_w) :
    let W_word : SpinOp Λ d :=
      (c_w : ℂ) •
        (((Finset.univ : Finset {e // e ∈ edges}).toList.foldr (fun e acc => E_op e * acc) 1) *
         ((Finset.univ : Finset (Fin q × Fin q)).toList.foldr (fun c acc => S_op c * acc) 1))
    0 < W_word.trace.re →
    IsSpinThermallyTrivial Λ d ((43 * L_grid : ℕ) : ℝ) 0 ((W_word.trace)⁻¹ • W_word) := by
  classical
  dsimp only
  intro htr_pos
  have hedge_ne : ∀ e ∈ edges, e.1 ≠ e.2 := by
    intro e he hEq
    rcases (hEdgesKing e he).1 with h | ⟨_, h⟩ <;> simp [hEq] at h
  -- Step 1: On each cell `c`, index incident edges and define commuting `*`-subalgebras `𝒜 c j`.
  let Inc : (Fin q × Fin q) → Type := fun c => {e // e ∈ edges ∧ (e.1 = c ∨ e.2 = c)}
  let deg : (Fin q × Fin q) → ℕ := fun c => Fintype.card (Inc c)
  let incEquiv : (c : Fin q × Fin q) → Fin (deg c) ≃ Inc c := fun c => (Fintype.equivFin (Inc c)).symm
  let otherEnd : (c : Fin q × Fin q) → Inc c → (Fin q × Fin q) := fun c e =>
    if e.1.1 = c then e.1.2 else e.1.1
  have hother_ne : ∀ c (e : Inc c), otherEnd c e ≠ c := by
    intro c ⟨e, he, hor⟩
    simp only [otherEnd]
    rcases hor with rfl | rfl
    · simp only [↓reduceIte]; exact (hedge_ne e he).symm
    · have hne := hedge_ne e he
      simp only [hne, ↓reduceIte]; exact hne
  have hcell_union_eq : ∀ c (e : Inc c),
      cell c ∪ cell (otherEnd c e) = cell e.1.1 ∪ cell e.1.2 := by
    intro c ⟨e, he, hor⟩
    simp only [otherEnd]
    rcases hor with rfl | rfl
    · simp
    · rw [if_neg (hedge_ne e he), Finset.union_comm]
  have hunion_sub : ∀ c (e : Inc c), cell c ∪ cell (otherEnd c e) ⊆ Λ := fun c e =>
    Finset.union_subset (hCellSub c) (hCellSub (otherEnd c e))
  -- Split `SpinBasis (cell c ∪ cell (otherEnd c e)) d ≃ SpinBasis (cell c) d × SpinBasis (cell (otherEnd c e)) d`.
  let mergePair : (c : Fin q × Fin q) → (e : Inc c) →
      SpinBasis (cell c) d → SpinBasis (cell (otherEnd c e)) d →
      SpinBasis (cell c ∪ cell (otherEnd c e)) d := fun c e s₁ s₂ x =>
    if hx : (x : Site) ∈ cell c then s₁ ⟨x.1, hx⟩
    else s₂ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
  -- Matrix-unit coefficients of `E_op` on `cell c` indexed by basis pairs of `cell (otherEnd c e)`.
  let E_loc : (c : Fin q × Fin q) → (e : Inc c) → SpinOp (cell c ∪ cell (otherEnd c e)) d :=
    fun c e => restrictSpinOp (D := cell c ∪ cell (otherEnd c e)) hd (E_op ⟨e.1, e.2.1⟩)
  let coeffE : (c : Fin q × Fin q) → (e : Inc c) →
      SpinBasis (cell (otherEnd c e)) d → SpinBasis (cell (otherEnd c e)) d → SpinOp (cell c) d :=
    fun c e ξ₁ ξ₂ s₁ s₂ => E_loc c e (mergePair c e s₁ ξ₁) (mergePair c e s₂ ξ₂)
  have hcoeffE_herm : ∀ c (e : Inc c) ξ₁ ξ₂, (coeffE c e ξ₁ ξ₂)ᴴ = coeffE c e ξ₂ ξ₁ := by
    intro c e ξ₁ ξ₂; ext s₁ s₂
    simp only [Matrix.conjTranspose_apply, coeffE, E_loc]
    exact congrFun (congrFun (restrictSpinOp_isHermitian hd (hE_pos ⟨e.1, e.2.1⟩).isHermitian).eq
      (mergePair c e s₁ ξ₂)) (mergePair c e s₂ ξ₁)
  let 𝒜 : (c : Fin q × Fin q) → Fin (deg c) → StarSubalgebra ℂ (SpinOp (cell c) d) :=
    fun c j =>
      StarAlgebra.adjoin ℂ (Set.range fun p : SpinBasis (cell (otherEnd c (incEquiv c j))) d ×
        SpinBasis (cell (otherEnd c (incEquiv c j))) d => coeffE c (incEquiv c j) p.1 p.2)
  -- Helper: show `coeffE c e₁ ξ₁ ξ₂` commutes with `coeffE c e₂ ζ₁ ζ₂` for `e₁ ≠ e₂` (so `otherEnd` cells are disjoint)!
  have hother_ne_of_edge_ne : ∀ c (e₁ e₂ : Inc c), e₁ ≠ e₂ → otherEnd c e₁ ≠ otherEnd c e₂ := by
    intro c ⟨a, ha, hora⟩ ⟨b, hb, horb⟩ hne heq
    apply hne; apply Subtype.ext
    have hna := hedge_ne a ha
    have hnb := hedge_ne b hb
    rcases hora with ha1 | ha2 <;> rcases horb with hb1 | hb2
    · simp only [otherEnd, ha1, hb1, ↓reduceIte] at heq
      exact Prod.ext (ha1.trans hb1.symm) heq
    · have hnb' : b.1 ≠ c := by rw [← hb2]; exact hnb
      simp only [otherEnd, ha1, hnb', ↓reduceIte] at heq
      have h1 := (hEdgesKing a ha).1
      have h2 := (hEdgesKing b hb).1
      rw [ha1, ← hb2] at h1; rw [← heq] at h2
      rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ <;> omega
    · have hna' : a.1 ≠ c := by rw [← ha2]; exact hna
      simp only [otherEnd, hna', hb1, ↓reduceIte] at heq
      have h1 := (hEdgesKing a ha).1
      have h2 := (hEdgesKing b hb).1
      rw [hb1, ← ha2] at h2; rw [heq] at h1
      rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ <;> omega
    · have hna' : a.1 ≠ c := by rw [← ha2]; exact hna
      have hnb' : b.1 ≠ c := by rw [← hb2]; exact hnb
      simp only [otherEnd, hna', hnb', ↓reduceIte] at heq
      exact Prod.ext heq (ha2.trans hb2.symm)
  -- Commutativity of generators of distinct incident edges at cell `c`:
  have hgen_comm : ∀ c (e₁ e₂ : Inc c), e₁ ≠ e₂ →
      ∀ ξ₁ ξ₂ ζ₁ ζ₂, coeffE c e₁ ξ₁ ξ₂ * coeffE c e₂ ζ₁ ζ₂ = coeffE c e₂ ζ₁ ζ₂ * coeffE c e₁ ξ₁ ξ₂ := by
    intro c e₁ e₂ hne ξ₁ ξ₂ ζ₁ ζ₂
    have ho1 := hother_ne c e₁
    have ho2 := hother_ne c e₂
    have ho12 := hother_ne_of_edge_ne c e₁ e₂ hne
    ext s₁ s₂
    -- Construct global configurations `g₁, g₂ : SpinBasis Λ d` agreeing with `s₁/s₂` on `cell c`,
    -- `ξ₁/ξ₂` on `cell (otherEnd c e₁)`, `ζ₁/ζ₂` on `cell (otherEnd c e₂)`, and `0` elsewhere!
    let mkG : SpinBasis (cell c) d → SpinBasis (cell (otherEnd c e₁)) d →
        SpinBasis (cell (otherEnd c e₂)) d → SpinBasis Λ d := fun s ξ ζ x =>
      if h0 : (x : Site) ∈ cell c then s ⟨x.1, h0⟩
      else if h1 : (x : Site) ∈ cell (otherEnd c e₁) then ξ ⟨x.1, h1⟩
      else if h2 : (x : Site) ∈ cell (otherEnd c e₂) then ζ ⟨x.1, h2⟩
      else ⟨0, hd⟩
    have hEq := congrFun (congrFun (hEE_comm ⟨e₁.1, e₁.2.1⟩ ⟨e₂.1, e₂.2.1⟩) (mkG s₁ ξ₁ ζ₁)) (mkG s₂ ξ₂ ζ₂)
    simp only [Matrix.mul_apply] at hEq ⊢
    -- Both sides collapse to sums over `γ = mkG s ξ₂ ζ₁` (LHS) and `γ = mkG s ξ₁ ζ₂` (RHS)!
    have hsupp1 : SpinSupportedOn (cell c ∪ cell (otherEnd c e₁)) (E_op ⟨e₁.1, e₁.2.1⟩) := by
      rw [hcell_union_eq c e₁]; exact hE_supp ⟨e₁.1, e₁.2.1⟩
    have hsupp2 : SpinSupportedOn (cell c ∪ cell (otherEnd c e₂)) (E_op ⟨e₂.1, e₂.2.1⟩) := by
      rw [hcell_union_eq c e₂]; exact hE_supp ⟨e₂.1, e₂.2.1⟩
    have hL : ∑ γ : SpinBasis Λ d, E_op ⟨e₁.1, e₁.2.1⟩ (mkG s₁ ξ₁ ζ₁) γ * E_op ⟨e₂.1, e₂.2.1⟩ γ (mkG s₂ ξ₂ ζ₂) =
        ∑ s : SpinBasis (cell c) d, coeffE c e₁ ξ₁ ξ₂ s₁ s * coeffE c e₂ ζ₁ ζ₂ s s₂ := by
      have hinj : Function.Injective (fun s => mkG s ξ₂ ζ₁) := fun a b h => funext fun ⟨x, hx⟩ => by
        have := congrFun h ⟨x, hCellSub c hx⟩; simpa [mkG, hx] using this
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun s => mkG s ξ₂ ζ₁))]
      · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        apply Finset.sum_congr rfl; intro s _
        congr 1
        · rw [← embedSpinOp_restrictSpinOp hd (hunion_sub c e₁) hsupp1]
          have hOut : ∀ x : Λ, (x : Site) ∉ cell c ∪ cell (otherEnd c e₁) → mkG s₁ ξ₁ ζ₁ x = mkG s ξ₂ ζ₁ x := by
            intro x hx; rw [Finset.mem_union] at hx; push Not at hx
            simp [mkG, hx.1, hx.2]
          have hr1 : restrictSpin (hunion_sub c e₁) (mkG s₁ ξ₁ ζ₁) = mergePair c e₁ s₁ ξ₁ := by
            funext ⟨x, hx⟩; by_cases hc : x ∈ cell c
            · simp [restrictSpin, mkG, mergePair, hc]
            · have h1 : x ∈ cell (otherEnd c e₁) := (Finset.mem_union.mp hx).resolve_left hc
              simp [restrictSpin, mkG, mergePair, hc, h1]
          have hr2 : restrictSpin (hunion_sub c e₁) (mkG s ξ₂ ζ₁) = mergePair c e₁ s ξ₂ := by
            funext ⟨x, hx⟩; by_cases hc : x ∈ cell c
            · simp [restrictSpin, mkG, mergePair, hc]
            · have h1 : x ∈ cell (otherEnd c e₁) := (Finset.mem_union.mp hx).resolve_left hc
              simp [restrictSpin, mkG, mergePair, hc, h1]
          simp only [embedSpinOp]; rw [if_pos hOut, hr1, hr2]
        · rw [← embedSpinOp_restrictSpinOp hd (hunion_sub c e₂) hsupp2]
          have hOut : ∀ x : Λ, (x : Site) ∉ cell c ∪ cell (otherEnd c e₂) → mkG s ξ₂ ζ₁ x = mkG s₂ ξ₂ ζ₂ x := by
            intro x hx; rw [Finset.mem_union] at hx; push Not at hx
            simp [mkG, hx.1, hx.2]
          have hr1 : restrictSpin (hunion_sub c e₂) (mkG s ξ₂ ζ₁) = mergePair c e₂ s ζ₁ := by
            funext ⟨x, hx⟩; by_cases hc : x ∈ cell c
            · simp [restrictSpin, mkG, mergePair, hc]
            · have h2 : x ∈ cell (otherEnd c e₂) := (Finset.mem_union.mp hx).resolve_left hc
              have hn1 : x ∉ cell (otherEnd c e₁) := Finset.disjoint_right.mp (hCellDisj _ _ ho12) h2
              simp [restrictSpin, mkG, mergePair, hc, hn1, h2]
          have hr2 : restrictSpin (hunion_sub c e₂) (mkG s₂ ξ₂ ζ₂) = mergePair c e₂ s₂ ζ₂ := by
            funext ⟨x, hx⟩; by_cases hc : x ∈ cell c
            · simp [restrictSpin, mkG, mergePair, hc]
            · have h2 : x ∈ cell (otherEnd c e₂) := (Finset.mem_union.mp hx).resolve_left hc
              have hn1 : x ∉ cell (otherEnd c e₁) := Finset.disjoint_right.mp (hCellDisj _ _ ho12) h2
              simp [restrictSpin, mkG, mergePair, hc, hn1, h2]
          simp only [embedSpinOp]; rw [if_pos hOut, hr1, hr2]
      · intro γ _ hnot
        by_cases h1 : ∀ x : Λ, (x : Site) ∉ cell c ∪ cell (otherEnd c e₁) → mkG s₁ ξ₁ ζ₁ x = γ x
        · by_cases h2 : ∀ x : Λ, (x : Site) ∉ cell c ∪ cell (otherEnd c e₂) → γ x = mkG s₂ ξ₂ ζ₂ x
          · exfalso; apply hnot
            refine Finset.mem_image.mpr ⟨restrictSpin (hCellSub c) γ, Finset.mem_univ _, ?_⟩
            funext x
            by_cases hc : (x : Site) ∈ cell c
            · simp [mkG, restrictSpin, hc]
            · by_cases hx1 : (x : Site) ∈ cell (otherEnd c e₁)
              · have hxn2 : (x : Site) ∉ cell c ∪ cell (otherEnd c e₂) := by
                  rw [Finset.mem_union]; push Not
                  exact ⟨hc, Finset.disjoint_left.mp (hCellDisj _ _ ho12) hx1⟩
                have := h2 x hxn2
                simp [mkG, hc, hx1] at this ⊢; exact this.symm
              · have hxn1 : (x : Site) ∉ cell c ∪ cell (otherEnd c e₁) := by
                  rw [Finset.mem_union]; push Not; exact ⟨hc, hx1⟩
                have := h1 x hxn1
                simp [mkG, hc, hx1] at this ⊢; exact this
          · push Not at h2; obtain ⟨x, hx, hne'⟩ := h2
            rw [hsupp2.1 γ (mkG s₂ ξ₂ ζ₂) ⟨x, hx, hne'⟩, mul_zero]
        · push Not at h1; obtain ⟨x, hx, hne'⟩ := h1
          rw [hsupp1.1 (mkG s₁ ξ₁ ζ₁) γ ⟨x, hx, hne'⟩, zero_mul]
    have hR : ∑ γ : SpinBasis Λ d, E_op ⟨e₂.1, e₂.2.1⟩ (mkG s₁ ξ₁ ζ₁) γ * E_op ⟨e₁.1, e₁.2.1⟩ γ (mkG s₂ ξ₂ ζ₂) =
        ∑ s : SpinBasis (cell c) d, coeffE c e₂ ζ₁ ζ₂ s₁ s * coeffE c e₁ ξ₁ ξ₂ s s₂ := by
      have hinj : Function.Injective (fun s => mkG s ξ₁ ζ₂) := fun a b h => funext fun ⟨x, hx⟩ => by
        have := congrFun h ⟨x, hCellSub c hx⟩; simpa [mkG, hx] using this
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun s => mkG s ξ₁ ζ₂))]
      · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        apply Finset.sum_congr rfl; intro s _
        congr 1
        · rw [← embedSpinOp_restrictSpinOp hd (hunion_sub c e₂) hsupp2]
          have hOut : ∀ x : Λ, (x : Site) ∉ cell c ∪ cell (otherEnd c e₂) → mkG s₁ ξ₁ ζ₁ x = mkG s ξ₁ ζ₂ x := by
            intro x hx; rw [Finset.mem_union] at hx; push Not at hx
            simp [mkG, hx.1, hx.2]
          have hr1 : restrictSpin (hunion_sub c e₂) (mkG s₁ ξ₁ ζ₁) = mergePair c e₂ s₁ ζ₁ := by
            funext ⟨x, hx⟩; by_cases hc : x ∈ cell c
            · simp [restrictSpin, mkG, mergePair, hc]
            · have h2 : x ∈ cell (otherEnd c e₂) := (Finset.mem_union.mp hx).resolve_left hc
              have hn1 : x ∉ cell (otherEnd c e₁) := Finset.disjoint_right.mp (hCellDisj _ _ ho12) h2
              simp [restrictSpin, mkG, mergePair, hc, hn1, h2]
          have hr2 : restrictSpin (hunion_sub c e₂) (mkG s ξ₁ ζ₂) = mergePair c e₂ s ζ₂ := by
            funext ⟨x, hx⟩; by_cases hc : x ∈ cell c
            · simp [restrictSpin, mkG, mergePair, hc]
            · have h2 : x ∈ cell (otherEnd c e₂) := (Finset.mem_union.mp hx).resolve_left hc
              have hn1 : x ∉ cell (otherEnd c e₁) := Finset.disjoint_right.mp (hCellDisj _ _ ho12) h2
              simp [restrictSpin, mkG, mergePair, hc, hn1, h2]
          simp only [embedSpinOp]; rw [if_pos hOut, hr1, hr2]
        · rw [← embedSpinOp_restrictSpinOp hd (hunion_sub c e₁) hsupp1]
          have hOut : ∀ x : Λ, (x : Site) ∉ cell c ∪ cell (otherEnd c e₁) → mkG s ξ₁ ζ₂ x = mkG s₂ ξ₂ ζ₂ x := by
            intro x hx; rw [Finset.mem_union] at hx; push Not at hx
            simp [mkG, hx.1, hx.2]
          have hr1 : restrictSpin (hunion_sub c e₁) (mkG s ξ₁ ζ₂) = mergePair c e₁ s ξ₁ := by
            funext ⟨x, hx⟩; by_cases hc : x ∈ cell c
            · simp [restrictSpin, mkG, mergePair, hc]
            · have h1 : x ∈ cell (otherEnd c e₁) := (Finset.mem_union.mp hx).resolve_left hc
              simp [restrictSpin, mkG, mergePair, hc, h1]
          have hr2 : restrictSpin (hunion_sub c e₁) (mkG s₂ ξ₂ ζ₂) = mergePair c e₁ s₂ ξ₂ := by
            funext ⟨x, hx⟩; by_cases hc : x ∈ cell c
            · simp [restrictSpin, mkG, mergePair, hc]
            · have h1 : x ∈ cell (otherEnd c e₁) := (Finset.mem_union.mp hx).resolve_left hc
              simp [restrictSpin, mkG, mergePair, hc, h1]
          simp only [embedSpinOp]; rw [if_pos hOut, hr1, hr2]
      · intro γ _ hnot
        by_cases h1 : ∀ x : Λ, (x : Site) ∉ cell c ∪ cell (otherEnd c e₂) → mkG s₁ ξ₁ ζ₁ x = γ x
        · by_cases h2 : ∀ x : Λ, (x : Site) ∉ cell c ∪ cell (otherEnd c e₁) → γ x = mkG s₂ ξ₂ ζ₂ x
          · exfalso; apply hnot
            refine Finset.mem_image.mpr ⟨restrictSpin (hCellSub c) γ, Finset.mem_univ _, ?_⟩
            funext x
            by_cases hc : (x : Site) ∈ cell c
            · simp [mkG, restrictSpin, hc]
            · by_cases hx1 : (x : Site) ∈ cell (otherEnd c e₁)
              · have hxn2 : (x : Site) ∉ cell c ∪ cell (otherEnd c e₂) := by
                  rw [Finset.mem_union]; push Not
                  exact ⟨hc, Finset.disjoint_left.mp (hCellDisj _ _ ho12) hx1⟩
                have := h1 x hxn2
                simp [mkG, hc, hx1] at this ⊢; exact this
              · have hxn1 : (x : Site) ∉ cell c ∪ cell (otherEnd c e₁) := by
                  rw [Finset.mem_union]; push Not; exact ⟨hc, hx1⟩
                have := h2 x hxn1
                simp [mkG, hc, hx1] at this ⊢; exact this.symm
          · push Not at h2; obtain ⟨x, hx, hne'⟩ := h2
            rw [hsupp1.1 γ (mkG s₂ ξ₂ ζ₂) ⟨x, hx, hne'⟩, mul_zero]
        · push Not at h1; obtain ⟨x, hx, hne'⟩ := h1
          rw [hsupp2.1 (mkG s₁ ξ₁ ζ₁) γ ⟨x, hx, hne'⟩, zero_mul]
    rw [← hL, hEq, hR]
  -- Helper: if every generator of `StarAlgebra.adjoin ℂ G` commutes with `Y` (and `G` is star-closed),
  -- then every `X ∈ StarAlgebra.adjoin ℂ G` commutes with `Y`!
  have hadjoin_comm : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : Set (Matrix ι ι ℂ))
      (Y : Matrix ι ι ℂ), (∀ A ∈ G, A * Y = Y * A ∧ Aᴴ * Y = Y * Aᴴ) →
      ∀ X ∈ StarAlgebra.adjoin ℂ G, X * Y = Y * X := by
    intro ι _ _ G Y hGY
    let CSub : StarSubalgebra ℂ (Matrix ι ι ℂ) :=
      { carrier := {X | X * Y = Y * X ∧ Xᴴ * Y = Y * Xᴴ}
        mul_mem' := by
          rintro X₁ X₂ ⟨h1, h1'⟩ ⟨h2, h2'⟩
          exact ⟨by rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc],
            by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, h1', ← Matrix.mul_assoc, h2', Matrix.mul_assoc]⟩
        one_mem' := ⟨by simp, by simp⟩
        add_mem' := by
          rintro X₁ X₂ ⟨h1, h1'⟩ ⟨h2, h2'⟩
          exact ⟨by rw [Matrix.add_mul, Matrix.mul_add, h1, h2],
            by rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, h1', h2']⟩
        zero_mem' := ⟨by simp, by simp⟩
        algebraMap_mem' := fun a => ⟨by simp [Algebra.algebraMap_eq_smul_one],
          by simp [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul]⟩
        star_mem' := by
          rintro X ⟨h1, h1'⟩
          change Xᴴ * Y = Y * Xᴴ ∧ Xᴴᴴ * Y = Y * Xᴴᴴ
          rw [Matrix.conjTranspose_conjTranspose]
          exact ⟨h1', h1⟩ }
    have hle : StarAlgebra.adjoin ℂ G ≤ CSub := StarAlgebra.adjoin_le hGY
    exact fun X hX => (hle hX).1
  have h𝒜_comm : ∀ c (j₁ j₂ : Fin (deg c)), j₁ ≠ j₂ →
      ∀ A ∈ 𝒜 c j₁, ∀ B ∈ 𝒜 c j₂, A * B = B * A := by
    intro c j₁ j₂ hne A hA B hB
    have he_ne : incEquiv c j₁ ≠ incEquiv c j₂ := fun h => hne ((incEquiv c).injective h)
    have hgen_B : ∀ ξ₁ ξ₂, coeffE c (incEquiv c j₁) ξ₁ ξ₂ * B = B * coeffE c (incEquiv c j₁) ξ₁ ξ₂ := by
      intro ξ₁ ξ₂
      symm
      apply hadjoin_comm _ (coeffE c (incEquiv c j₁) ξ₁ ξ₂) _ B hB
      rintro _ ⟨⟨ζ₁, ζ₂⟩, rfl⟩
      exact ⟨(hgen_comm c _ _ he_ne ξ₁ ξ₂ ζ₁ ζ₂).symm,
        by rw [hcoeffE_herm]; exact (hgen_comm c _ _ he_ne ξ₁ ξ₂ ζ₂ ζ₁).symm⟩
    apply hadjoin_comm _ B _ A hA
    rintro _ ⟨⟨ξ₁, ξ₂⟩, rfl⟩
    exact ⟨hgen_B ξ₁ ξ₂, by rw [hcoeffE_herm]; exact hgen_B ξ₂ ξ₁⟩
  -- Also `S_loc c := restrictSpinOp hd (S_op c)` commutes with ALL `𝒜 c j`!
  let S_loc : (c : Fin q × Fin q) → SpinOp (cell c) d := fun c => restrictSpinOp (D := cell c) hd (S_op c)
  have hS_comm_𝒜 : ∀ c (j : Fin (deg c)) A, A ∈ 𝒜 c j → A * S_loc c = S_loc c * A := by
    intro c j A hA
    apply hadjoin_comm _ (S_loc c) _ A hA
    rintro _ ⟨⟨ξ₁, ξ₂⟩, rfl⟩
    have hcomm1 : ∀ ζ₁ ζ₂, coeffE c (incEquiv c j) ζ₁ ζ₂ * S_loc c = S_loc c * coeffE c (incEquiv c j) ζ₁ ζ₂ := by
      intro ζ₁ ζ₂
      let e := incEquiv c j
      have ho := hother_ne c e
      have hsuppE : SpinSupportedOn (cell c ∪ cell (otherEnd c e)) (E_op ⟨e.1, e.2.1⟩) := by
        rw [hcell_union_eq c e]; exact hE_supp ⟨e.1, e.2.1⟩
      ext s₁ s₂
      let mkG : SpinBasis (cell c) d → SpinBasis (cell (otherEnd c e)) d → SpinBasis Λ d := fun s ζ x =>
        if h0 : (x : Site) ∈ cell c then s ⟨x.1, h0⟩
        else if h1 : (x : Site) ∈ cell (otherEnd c e) then ζ ⟨x.1, h1⟩
        else ⟨0, hd⟩
      have hEq := congrFun (congrFun (hES_comm ⟨e.1, e.2.1⟩ c) (mkG s₁ ζ₁)) (mkG s₂ ζ₂)
      simp only [Matrix.mul_apply] at hEq ⊢
      have hL : ∑ γ : SpinBasis Λ d, E_op ⟨e.1, e.2.1⟩ (mkG s₁ ζ₁) γ * S_op c γ (mkG s₂ ζ₂) =
          ∑ s : SpinBasis (cell c) d, coeffE c e ζ₁ ζ₂ s₁ s * S_loc c s s₂ := by
        have hinj : Function.Injective (fun s => mkG s ζ₂) := fun a b h => funext fun ⟨x, hx⟩ => by
          have := congrFun h ⟨x, hCellSub c hx⟩; simpa [mkG, hx] using this
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun s => mkG s ζ₂))]
        · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          apply Finset.sum_congr rfl; intro s _
          congr 1
          · rw [← embedSpinOp_restrictSpinOp hd (hunion_sub c e) hsuppE]
            have hOut : ∀ x : Λ, (x : Site) ∉ cell c ∪ cell (otherEnd c e) → mkG s₁ ζ₁ x = mkG s ζ₂ x := by
              intro x hx; rw [Finset.mem_union] at hx; push Not at hx; simp [mkG, hx.1, hx.2]
            have hr1 : restrictSpin (hunion_sub c e) (mkG s₁ ζ₁) = mergePair c e s₁ ζ₁ := by
              funext ⟨x, hx⟩; by_cases hc : x ∈ cell c
              · simp [restrictSpin, mkG, mergePair, hc]
              · have h1 : x ∈ cell (otherEnd c e) := (Finset.mem_union.mp hx).resolve_left hc
                simp [restrictSpin, mkG, mergePair, hc, h1]
            have hr2 : restrictSpin (hunion_sub c e) (mkG s ζ₂) = mergePair c e s ζ₂ := by
              funext ⟨x, hx⟩; by_cases hc : x ∈ cell c
              · simp [restrictSpin, mkG, mergePair, hc]
              · have h1 : x ∈ cell (otherEnd c e) := (Finset.mem_union.mp hx).resolve_left hc
                simp [restrictSpin, mkG, mergePair, hc, h1]
            simp only [embedSpinOp]; rw [if_pos hOut, hr1, hr2]
          · rw [← embedSpinOp_restrictSpinOp hd (hCellSub c) (hS_supp c)]
            have hOut : ∀ x : Λ, (x : Site) ∉ cell c → mkG s ζ₂ x = mkG s₂ ζ₂ x := by
              intro x hx; simp [mkG, hx]
            have hr1 : restrictSpin (hCellSub c) (mkG s ζ₂) = s := funext fun ⟨x, hx⟩ => by simp [restrictSpin, mkG, hx]
            have hr2 : restrictSpin (hCellSub c) (mkG s₂ ζ₂) = s₂ := funext fun ⟨x, hx⟩ => by simp [restrictSpin, mkG, hx]
            simp only [embedSpinOp]; rw [if_pos hOut, hr1, hr2]
        · intro γ _ hnot
          by_cases hOut : ∀ x : Λ, (x : Site) ∉ cell c → γ x = mkG s₂ ζ₂ x
          · exfalso; apply hnot
            refine Finset.mem_image.mpr ⟨restrictSpin (hCellSub c) γ, Finset.mem_univ _, ?_⟩
            funext x; by_cases hc : (x : Site) ∈ cell c
            · simp [mkG, restrictSpin, hc]
            · have h1 := hOut x hc
              simp only [mkG, hc, ↓reduceDIte] at h1 ⊢
              exact h1.symm
          · push Not at hOut; obtain ⟨x, hx, hne'⟩ := hOut
            rw [(hS_supp c).1 γ (mkG s₂ ζ₂) ⟨x, hx, hne'⟩, mul_zero]
      have hR : ∑ γ : SpinBasis Λ d, S_op c (mkG s₁ ζ₁) γ * E_op ⟨e.1, e.2.1⟩ γ (mkG s₂ ζ₂) =
          ∑ s : SpinBasis (cell c) d, S_loc c s₁ s * coeffE c e ζ₁ ζ₂ s s₂ := by
        have hinj : Function.Injective (fun s => mkG s ζ₁) := fun a b h => funext fun ⟨x, hx⟩ => by
          have := congrFun h ⟨x, hCellSub c hx⟩; simpa [mkG, hx] using this
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun s => mkG s ζ₁))]
        · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          apply Finset.sum_congr rfl; intro s _
          congr 1
          · rw [← embedSpinOp_restrictSpinOp hd (hCellSub c) (hS_supp c)]
            have hOut : ∀ x : Λ, (x : Site) ∉ cell c → mkG s₁ ζ₁ x = mkG s ζ₁ x := by
              intro x hx; simp [mkG, hx]
            have hr1 : restrictSpin (hCellSub c) (mkG s₁ ζ₁) = s₁ := funext fun ⟨x, hx⟩ => by simp [restrictSpin, mkG, hx]
            have hr2 : restrictSpin (hCellSub c) (mkG s ζ₁) = s := funext fun ⟨x, hx⟩ => by simp [restrictSpin, mkG, hx]
            simp only [embedSpinOp]; rw [if_pos hOut, hr1, hr2]
          · rw [← embedSpinOp_restrictSpinOp hd (hunion_sub c e) hsuppE]
            have hOut : ∀ x : Λ, (x : Site) ∉ cell c ∪ cell (otherEnd c e) → mkG s ζ₁ x = mkG s₂ ζ₂ x := by
              intro x hx; rw [Finset.mem_union] at hx; push Not at hx; simp [mkG, hx.1, hx.2]
            have hr1 : restrictSpin (hunion_sub c e) (mkG s ζ₁) = mergePair c e s ζ₁ := by
              funext ⟨x, hx⟩; by_cases hc : x ∈ cell c
              · simp [restrictSpin, mkG, mergePair, hc]
              · have h1 : x ∈ cell (otherEnd c e) := (Finset.mem_union.mp hx).resolve_left hc
                simp [restrictSpin, mkG, mergePair, hc, h1]
            have hr2 : restrictSpin (hunion_sub c e) (mkG s₂ ζ₂) = mergePair c e s₂ ζ₂ := by
              funext ⟨x, hx⟩; by_cases hc : x ∈ cell c
              · simp [restrictSpin, mkG, mergePair, hc]
              · have h1 : x ∈ cell (otherEnd c e) := (Finset.mem_union.mp hx).resolve_left hc
                simp [restrictSpin, mkG, mergePair, hc, h1]
            simp only [embedSpinOp]; rw [if_pos hOut, hr1, hr2]
        · intro γ _ hnot
          by_cases hOut : ∀ x : Λ, (x : Site) ∉ cell c → mkG s₁ ζ₁ x = γ x
          · exfalso; apply hnot
            refine Finset.mem_image.mpr ⟨restrictSpin (hCellSub c) γ, Finset.mem_univ _, ?_⟩
            funext x; by_cases hc : (x : Site) ∈ cell c
            · simp [mkG, restrictSpin, hc]
            · have h1 := hOut x hc
              simp only [mkG, hc, ↓reduceDIte] at h1 ⊢
              exact h1
          · push Not at hOut; obtain ⟨x, hx, hne'⟩ := hOut
            rw [(hS_supp c).1 (mkG s₁ ζ₁) γ ⟨x, hx, hne'⟩, zero_mul]
      rw [← hL, hEq, hR]
    exact ⟨hcomm1 ξ₁ ξ₂, by rw [hcoeffE_herm]; exact hcomm1 ξ₂ ξ₁⟩
  -- Step 2: Apply `bv05_multi_commuting_algebras` on EVERY cell `c`!
  have hBV_cell : ∀ c : Fin q × Fin q,
      ∃ (Kc : ℕ) (nc : Fin Kc → Fin (deg c) → ℕ) (mc : Fin Kc → ℕ)
        (ec : SpinBasis (cell c) d ≃ Σ α : Fin Kc, ((j : Fin (deg c)) → Fin (nc α j)) × Fin (mc α))
        (Uc : SpinOp (cell c) d),
        IsUnitaryMat Uc ∧
        (∀ (j : Fin (deg c)) (A : SpinOp (cell c) d), A ∈ 𝒜 c j →
          ∃ M : (α : Fin Kc) → Matrix (Fin (nc α j)) (Fin (nc α j)) ℂ,
            ∀ (α β : Fin Kc) (f₁ : (k : Fin (deg c)) → Fin (nc α k)) (g₁ : Fin (mc α))
              (f₂ : (k : Fin (deg c)) → Fin (nc β k)) (g₂ : Fin (mc β)),
              (Uc * A * Ucᴴ) (ec.symm ⟨α, (f₁, g₁)⟩) (ec.symm ⟨β, (f₂, g₂)⟩) =
                if h : α = β then
                  if (∀ k : Fin (deg c), k ≠ j → f₁ k = h ▸ f₂ k) ∧ g₁ = h ▸ g₂ then
                    M α (f₁ j) (h ▸ f₂ j)
                  else 0
                else 0) ∧
        (∀ B : SpinOp (cell c) d, (∀ (j : Fin (deg c)) (A : SpinOp (cell c) d), A ∈ 𝒜 c j → A * B = B * A) →
          ∃ N : (α : Fin Kc) → Matrix (Fin (mc α)) (Fin (mc α)) ℂ,
            ∀ (α β : Fin Kc) (f₁ : (k : Fin (deg c)) → Fin (nc α k)) (g₁ : Fin (mc α))
              (f₂ : (k : Fin (deg c)) → Fin (nc β k)) (g₂ : Fin (mc β)),
              (Uc * B * Ucᴴ) (ec.symm ⟨α, (f₁, g₁)⟩) (ec.symm ⟨β, (f₂, g₂)⟩) =
                if h : α = β then
                  if f₁ = h ▸ f₂ then N α g₁ (h ▸ g₂) else 0
                else 0) :=
    fun c => bv05_multi_commuting_algebras hBV (deg c) (SpinBasis (cell c) d) (𝒜 c) (h𝒜_comm c)
  choose Kc nc mc ec Uc hUc_unit hUc_A hUc_B using hBV_cell
  have hUc_UU' : ∀ c, Uc c * (Uc c)ᴴ = 1 := fun c => isUnitaryMat_mul_conjTranspose (hUc_unit c)
  -- Step 3: Global unitary `U_glob := ∏_c embedSpinOp (hCellSub c) (Uc c)` and sector projectors `P_α`!
  let U_glob : SpinOp Λ d :=
    (Finset.univ : Finset (Fin q × Fin q)).toList.foldr
      (fun c acc => embedSpinOp (hCellSub c) (Uc c) * acc) 1
  have hUglob_unit : IsUnitaryMat U_glob := by
    suffices hgen : ∀ l : List (Fin q × Fin q),
        IsUnitaryMat (l.foldr (fun c acc => embedSpinOp (hCellSub c) (Uc c) * acc) 1) from
      hgen _
    intro l; induction l with
    | nil => simp [IsUnitaryMat]
    | cons c cs ih =>
      simp only [List.foldr_cons, IsUnitaryMat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (embedSpinOp (hCellSub c) (Uc c))ᴴ,
        embedSpinOp_isUnitary (hCellSub c) (hUc_unit c), Matrix.one_mul]
      exact ih
  have hUglob_UU' : U_glob * U_globᴴ = 1 := isUnitaryMat_mul_conjTranspose hUglob_unit
  -- Sector tuple `α : (c : Fin q × Fin q) → Fin (Kc c)`.
  let Alpha := (c : Fin q × Fin q) → Fin (Kc c)
  -- For each cell `c`, `S_loc c` conjugates under `Uc c` to `⨁_{α_c} I ⊗ NS c α_c`.
  have hNS_ex : ∀ c,
      ∃ NS : (α : Fin (Kc c)) → Matrix (Fin (mc c α)) (Fin (mc c α)) ℂ,
        ∀ (α β : Fin (Kc c)) (f₁ : (k : Fin (deg c)) → Fin (nc c α k)) (g₁ : Fin (mc c α))
          (f₂ : (k : Fin (deg c)) → Fin (nc c β k)) (g₂ : Fin (mc c β)),
          (Uc c * S_loc c * (Uc c)ᴴ) ((ec c).symm ⟨α, (f₁, g₁)⟩) ((ec c).symm ⟨β, (f₂, g₂)⟩) =
            if h : α = β then if f₁ = h ▸ f₂ then NS α g₁ (h ▸ g₂) else 0 else 0 :=
    fun c => hUc_B c (S_loc c) (hS_comm_𝒜 c)
  choose NS hNS using hNS_ex
  -- For each edge `e = (c₁, c₂) ∈ edges`, `(Uc c₁ ⊗ Uc c₂) * E_op e * (Uc c₁ ⊗ Uc c₂)ᴴ` is block-diagonal
  -- in `(α₁, α₂)` and acts ONLY on the `e`-slot of `c₁` and `e`-slot of `c₂`!
  let j₁Of : (e : {e // e ∈ edges}) → Fin (deg e.1.1) := fun e => (incEquiv e.1.1).symm ⟨e.1, e.2, Or.inl rfl⟩
  let j₂Of : (e : {e // e ∈ edges}) → Fin (deg e.1.2) := fun e => (incEquiv e.1.2).symm ⟨e.1, e.2, Or.inr rfl⟩
  -- Extract the edge matrix `ME e α₁ α₂` on `Fin (nc e.1.1 α₁ (j₁Of e)) × Fin (nc e.1.2 α₂ (j₂Of e))`!
  have hME_ex : ∀ (e : {e // e ∈ edges}) (α₁ : Fin (Kc e.1.1)) (α₂ : Fin (Kc e.1.2)),
      ∃ ME : Matrix (Fin (nc e.1.1 α₁ (j₁Of e)) × Fin (nc e.1.2 α₂ (j₂Of e)))
                    (Fin (nc e.1.1 α₁ (j₁Of e)) × Fin (nc e.1.2 α₂ (j₂Of e))) ℂ,
        ∀ (f₁₁ : (k : Fin (deg e.1.1)) → Fin (nc e.1.1 α₁ k)) (g₁₁ : Fin (mc e.1.1 α₁))
          (f₁₂ : (k : Fin (deg e.1.2)) → Fin (nc e.1.2 α₂ k)) (g₁₂ : Fin (mc e.1.2 α₂))
          (f₂₁ : (k : Fin (deg e.1.1)) → Fin (nc e.1.1 α₁ k)) (g₂₁ : Fin (mc e.1.1 α₁))
          (f₂₂ : (k : Fin (deg e.1.2)) → Fin (nc e.1.2 α₂ k)) (g₂₂ : Fin (mc e.1.2 α₂)),
          (let UE := embedSpinOp (Finset.subset_union_left : cell e.1.1 ⊆ cell e.1.1 ∪ cell e.1.2) (Uc e.1.1) *
                     embedSpinOp (Finset.subset_union_right : cell e.1.2 ⊆ cell e.1.1 ∪ cell e.1.2) (Uc e.1.2)
           let s₁ : SpinBasis (cell e.1.1 ∪ cell e.1.2) d := fun x =>
             if hx : (x : Site) ∈ cell e.1.1 then (ec e.1.1).symm ⟨α₁, (f₁₁, g₁₁)⟩ ⟨x.1, hx⟩
             else (ec e.1.2).symm ⟨α₂, (f₁₂, g₁₂)⟩ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
           let s₂ : SpinBasis (cell e.1.1 ∪ cell e.1.2) d := fun x =>
             if hx : (x : Site) ∈ cell e.1.1 then (ec e.1.1).symm ⟨α₁, (f₂₁, g₂₁)⟩ ⟨x.1, hx⟩
             else (ec e.1.2).symm ⟨α₂, (f₂₂, g₂₂)⟩ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
           (UE * restrictSpinOp (D := cell e.1.1 ∪ cell e.1.2) hd (E_op e) * UEᴴ) s₁ s₂) =
            if (∀ k ≠ j₁Of e, f₁₁ k = f₂₁ k) ∧ g₁₁ = g₂₁ ∧
               (∀ k ≠ j₂Of e, f₁₂ k = f₂₂ k) ∧ g₁₂ = g₂₂ then
              ME (f₁₁ (j₁Of e), f₁₂ (j₂Of e)) (f₂₁ (j₁Of e), f₂₂ (j₂Of e))
            else 0 := by
    intro e α₁ α₂
    -- Expand `UE * E_loc * UEᴴ` in two steps: first conjugate by `Uc e.1.1` (using `hUc_A e.1.1 (j₁Of e)`),
    -- then conjugate by `Uc e.1.2` (using `hUc_A e.1.2 (j₂Of e)`)!
    have hne12 : e.1.1 ≠ e.1.2 := hedge_ne e.1 e.2
    have hdisj12 : Disjoint (cell e.1.1) (cell e.1.2) := hCellDisj _ _ hne12
    -- Step A: For any `ξ₁, ξ₂ : SpinBasis (cell e.1.2) d`, `coeffE e.1.1 ⟨e.1, e.2, Or.inl rfl⟩ ξ₁ ξ₂ ∈ 𝒜 e.1.1 (j₁Of e)`.
    let e_inc1 : Inc e.1.1 := ⟨e.1, e.2, Or.inl rfl⟩
    let e_inc2 : Inc e.1.2 := ⟨e.1, e.2, Or.inr rfl⟩
    have h1_mem : ∀ ξ₁ ξ₂ : SpinBasis (cell e.1.2) d,
        coeffE e.1.1 e_inc1 (cast (by simp [otherEnd, e_inc1]) ξ₁) (cast (by simp [otherEnd, e_inc1]) ξ₂) ∈ 𝒜 e.1.1 (j₁Of e) := by
      intro ξ₁ ξ₂
      have heq : incEquiv e.1.1 (j₁Of e) = e_inc1 := (incEquiv e.1.1).apply_symm_apply e_inc1
      simp only [𝒜]
      apply StarAlgebra.subset_adjoin
      rw [heq]
      exact ⟨(cast (by simp [otherEnd, e_inc1]) ξ₁, cast (by simp [otherEnd, e_inc1]) ξ₂), rfl⟩
    -- Even cleaner: check if `nc e.1.1 α₁ (j₁Of e)` and `nc e.1.2 α₂ (j₂Of e)` and other slots are nonempty!
    -- For ANY `(f₁₁, g₁₁, f₁₂, g₁₂)` and `(f₂₁, g₂₁, f₂₂, g₂₂)`:
    -- Look at `(UE * E_loc * UEᴴ) s₁ s₂`:
    -- Fix `a₁ = f₁₁ (j₁Of e)`, `a₂ = f₂₁ (j₁Of e)` and `b₁ = f₁₂ (j₂Of e)`, `b₂ = f₂₂ (j₂Of e)`:
    -- Because `(Uc e.1.1 * coeffE₁ ξ₁ ξ₂ * (Uc e.1.1)ᴴ)` is `M₁(ξ₁, ξ₂) (a₁, a₂) * δ_{rest₁}`,
    -- summing over `ξ₁, ξ₂` weighted by `Uc e.1.2` and `(Uc e.1.2)ᴴ` gives:
    -- `δ_{rest₁} * (Uc e.1.2 * (∑ ... coeffE₂ ...) * (Uc e.1.2)ᴴ)`,
    -- and every matrix-unit coefficient of `Uc e.1.1 * E_loc * (Uc e.1.1)ᴴ` on `cell e.1.2` lies in `𝒜 e.1.2 (j₂Of e)`
    -- (as a linear combination of `coeffE e.1.2 e_inc2`), hence equals `ME (a₁, b₁) (a₂, b₂) * δ_{rest₂}`!!
    -- Let's write this directly using `M₁` from `hUc_A e.1.1` and `M₂` from `hUc_A e.1.2`!
    have hM1_ex : ∀ ξ₁ ξ₂ : SpinBasis (cell e.1.2) d,
        ∃ M₁ : Matrix (Fin (nc e.1.1 α₁ (j₁Of e))) (Fin (nc e.1.1 α₁ (j₁Of e))) ℂ,
          ∀ (f₁₁ : (k : Fin (deg e.1.1)) → Fin (nc e.1.1 α₁ k)) (g₁₁ : Fin (mc e.1.1 α₁))
            (f₂₁ : (k : Fin (deg e.1.1)) → Fin (nc e.1.1 α₁ k)) (g₂₁ : Fin (mc e.1.1 α₁)),
            (Uc e.1.1 * coeffE e.1.1 e_inc1 (cast (by simp [otherEnd, e_inc1]) ξ₁)
              (cast (by simp [otherEnd, e_inc1]) ξ₂) * (Uc e.1.1)ᴴ)
              ((ec e.1.1).symm ⟨α₁, (f₁₁, g₁₁)⟩) ((ec e.1.1).symm ⟨α₁, (f₂₁, g₂₁)⟩) =
              if (∀ k ≠ j₁Of e, f₁₁ k = f₂₁ k) ∧ g₁₁ = g₂₁ then
                M₁ (f₁₁ (j₁Of e)) (f₂₁ (j₁Of e))
              else 0 := by
      intro ξ₁ ξ₂
      obtain ⟨M, hM⟩ := hUc_A e.1.1 (j₁Of e) _ (h1_mem ξ₁ ξ₂)
      refine ⟨M α₁, fun f₁₁ g₁₁ f₂₁ g₂₁ => ?_⟩
      simpa using hM α₁ α₁ f₁₁ g₁₁ f₂₁ g₂₁
    choose M₁ hM₁ using hM1_ex
    -- Now for any fixed `a₁, a₂ : Fin (nc e.1.1 α₁ (j₁Of e))`, the matrix `ξ₁ ξ₂ ↦ M₁ ξ₁ ξ₂ a₁ a₂` on `cell e.1.2`
    -- lies in `𝒜 e.1.2 (j₂Of e)`!
    -- Why? If all other slots `k ≠ j₁Of e` and `mc e.1.1 α₁` are nonempty, fix `(f₀, g₀)` with `f₀ (j₁Of e) = a₁`,
    -- `f₀' (j₁Of e) = a₂` (agreeing elsewhere), then `M₁ ξ₁ ξ₂ a₁ a₂ = ∑ s₁ s₂, Uc₁ u₁ s₁ * E_loc(s₁, ξ₁; s₂, ξ₂) * star (Uc₁ u₂ s₂)`
    -- = `∑ s₁ s₂, (Uc₁ u₁ s₁ * star (Uc₁ u₂ s₂)) • coeffE₂ s₁ s₂` ∈ `𝒜 e.1.2 (j₂Of e)`!!
    by_cases hne_rest1 : Nonempty ((k : {k : Fin (deg e.1.1) // k ≠ j₁Of e}) → Fin (nc e.1.1 α₁ k.1)) ∧
        Nonempty (Fin (mc e.1.1 α₁))
    · obtain ⟨⟨f_rest0⟩, ⟨g_rest0⟩⟩ := hne_rest1
      let mkF1 : Fin (nc e.1.1 α₁ (j₁Of e)) → ((k : Fin (deg e.1.1)) → Fin (nc e.1.1 α₁ k)) :=
        fun a k => if h : k = j₁Of e then h ▸ a else f_rest0 ⟨k, h⟩
      have hM1_in_𝒜2 : ∀ a₁ a₂ : Fin (nc e.1.1 α₁ (j₁Of e)),
          (Matrix.of fun ξ₁ ξ₂ : SpinBasis (cell e.1.2) d => M₁ ξ₁ ξ₂ a₁ a₂) ∈ 𝒜 e.1.2 (j₂Of e) := by
        intro a₁ a₂
        let u₁ := (ec e.1.1).symm ⟨α₁, (mkF1 a₁, g_rest0)⟩
        let u₂ := (ec e.1.1).symm ⟨α₁, (mkF1 a₂, g_rest0)⟩
        have hlin : (Matrix.of fun ξ₁ ξ₂ : SpinBasis (cell e.1.2) d => M₁ ξ₁ ξ₂ a₁ a₂) =
            ∑ s₁ : SpinBasis (cell e.1.1) d, ∑ s₂ : SpinBasis (cell e.1.1) d,
              (Uc e.1.1 u₁ s₁ * star (Uc e.1.1 u₂ s₂)) •
                coeffE e.1.2 e_inc2 (cast (by simp [otherEnd, e_inc2, hne12]) s₁)
                  (cast (by simp [otherEnd, e_inc2, hne12]) s₂) := by
          ext ξ₁ ξ₂
          have h1 := hM₁ ξ₁ ξ₂ (mkF1 a₁) g_rest0 (mkF1 a₂) g_rest0
          have hcond : (∀ k ≠ j₁Of e, mkF1 a₁ k = mkF1 a₂ k) ∧ g_rest0 = g_rest0 :=
            ⟨fun k hk => by simp [mkF1, hk], rfl⟩
          rw [if_pos hcond] at h1
          simp only [mkF1, ↓reduceDIte] at h1
          simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← h1]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, u₁, u₂]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro s₁ _
          apply Finset.sum_congr rfl; intro s₂ _
          have hcast_basis : ∀ {S₁ S₂ : Finset Site} (hS : S₁ = S₂) (f : SpinBasis S₁ d) (x : Site)
              (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂),
              cast (congrArg (fun S => SpinBasis S d) hS) f ⟨x, hx₂⟩ = f ⟨x, hx₁⟩ := by
            rintro S₁ _ rfl f x hx₁ hx₂; rfl
          have hpair_eq : coeffE e.1.1 e_inc1 (cast (by simp [otherEnd, e_inc1]) ξ₁)
              (cast (by simp [otherEnd, e_inc1]) ξ₂) s₁ s₂ =
              coeffE e.1.2 e_inc2 (cast (by simp [otherEnd, e_inc2, hne12]) s₁)
                (cast (by simp [otherEnd, e_inc2, hne12]) s₂) ξ₁ ξ₂ := by
            simp only [coeffE, E_loc, restrictSpinOp]
            congr 1 <;> (
              funext x
              by_cases hxc : (x : Site) ∈ cell e.1.1 ∪ cell e.1.2
              · have hx1 : (x : Site) ∈ cell e.1.1 ∪ cell (otherEnd e.1.1 e_inc1) := by
                  rwa [hcell_union_eq e.1.1 e_inc1]
                have hx2 : (x : Site) ∈ cell e.1.2 ∪ cell (otherEnd e.1.2 e_inc2) := by
                  rwa [hcell_union_eq e.1.2 e_inc2]
                simp only [mergeSpin, hx1, hx2, ↓reduceDIte, mergePair]
                by_cases hc1 : (x : Site) ∈ cell e.1.1
                · have hnc2 : (x : Site) ∉ cell e.1.2 := Finset.disjoint_left.mp hdisj12 hc1
                  simp only [hc1, hnc2, ↓reduceDIte]
                  exact (hcast_basis (by simp [otherEnd, e_inc2, hne12]) _ x.1 hc1 _).symm
                · have hc2 : (x : Site) ∈ cell e.1.2 := (Finset.mem_union.mp hxc).resolve_left hc1
                  simp only [hc1, hc2, ↓reduceDIte]
                  exact hcast_basis (by simp [otherEnd, e_inc1]) _ x.1 hc2 _
              · have hnx1 : (x : Site) ∉ cell e.1.1 ∪ cell (otherEnd e.1.1 e_inc1) := by
                  rwa [hcell_union_eq e.1.1 e_inc1]
                have hnx2 : (x : Site) ∉ cell e.1.2 ∪ cell (otherEnd e.1.2 e_inc2) := by
                  rwa [hcell_union_eq e.1.2 e_inc2]
                simp [mergeSpin, hnx1, hnx2])
          rw [hpair_eq]; ring
        rw [hlin]
        apply sum_mem; intro s₁ _
        apply sum_mem; intro s₂ _
        apply SMulMemClass.smul_mem
        have heq : incEquiv e.1.2 (j₂Of e) = e_inc2 := (incEquiv e.1.2).apply_symm_apply e_inc2
        simp only [𝒜]
        apply StarAlgebra.subset_adjoin ℂ _
        rw [heq]
        exact ⟨(cast (by simp [otherEnd, e_inc2, hne12]) s₁, cast (by simp [otherEnd, e_inc2, hne12]) s₂), rfl⟩
      have hM2_ex : ∀ a₁ a₂ : Fin (nc e.1.1 α₁ (j₁Of e)),
          ∃ M₂ : Matrix (Fin (nc e.1.2 α₂ (j₂Of e))) (Fin (nc e.1.2 α₂ (j₂Of e))) ℂ,
            ∀ (f₁₂ : (k : Fin (deg e.1.2)) → Fin (nc e.1.2 α₂ k)) (g₁₂ : Fin (mc e.1.2 α₂))
              (f₂₂ : (k : Fin (deg e.1.2)) → Fin (nc e.1.2 α₂ k)) (g₂₂ : Fin (mc e.1.2 α₂)),
              (Uc e.1.2 * (Matrix.of fun ξ₁ ξ₂ => M₁ ξ₁ ξ₂ a₁ a₂) * (Uc e.1.2)ᴴ)
                ((ec e.1.2).symm ⟨α₂, (f₁₂, g₁₂)⟩) ((ec e.1.2).symm ⟨α₂, (f₂₂, g₂₂)⟩) =
                if (∀ k ≠ j₂Of e, f₁₂ k = f₂₂ k) ∧ g₁₂ = g₂₂ then
                  M₂ (f₁₂ (j₂Of e)) (f₂₂ (j₂Of e))
                else 0 := by
        intro a₁ a₂
        obtain ⟨M, hM⟩ := hUc_A e.1.2 (j₂Of e) _ (hM1_in_𝒜2 a₁ a₂)
        refine ⟨M α₂, fun f₁₂ g₁₂ f₂₂ g₂₂ => ?_⟩
        simpa using hM α₂ α₂ f₁₂ g₁₂ f₂₂ g₂₂
      choose M₂ hM₂ using hM2_ex
      refine ⟨Matrix.of fun p₁ p₂ => M₂ p₁.1 p₂.1 p₁.2 p₂.2, ?_⟩
      intro f₁₁ g₁₁ f₁₂ g₁₂ f₂₁ g₂₁ f₂₂ g₂₂
      dsimp only
      -- Evaluate `(UE * E_loc * UEᴴ) s₁ s₂` directly by splitting `cell e.1.1 ∪ cell e.1.2`!
      let eU : SpinBasis (cell e.1.1 ∪ cell e.1.2) d ≃ SpinBasis (cell e.1.1) d × SpinBasis (cell e.1.2) d :=
        { toFun := fun s => (restrictSpin Finset.subset_union_left s, restrictSpin Finset.subset_union_right s)
          invFun := fun p x => if hx : (x : Site) ∈ cell e.1.1 then p.1 ⟨x.1, hx⟩
            else p.2 ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
          left_inv := fun s => funext fun ⟨x, hx⟩ => by
            by_cases hc : x ∈ cell e.1.1 <;> simp [restrictSpin, hc]
          right_inv := fun ⟨a, b'⟩ => Prod.ext
            (funext fun ⟨x, hx⟩ => by simp [restrictSpin, hx])
            (funext fun ⟨x, hx⟩ => by
              have hnc : x ∉ cell e.1.1 := Finset.disjoint_right.mp hdisj12 hx
              simp [restrictSpin, hnc]) }
      let UE := embedSpinOp (Finset.subset_union_left : cell e.1.1 ⊆ cell e.1.1 ∪ cell e.1.2) (Uc e.1.1) *
                embedSpinOp (Finset.subset_union_right : cell e.1.2 ⊆ cell e.1.1 ∪ cell e.1.2) (Uc e.1.2)
      have hUE_apply : ∀ a b : SpinBasis (cell e.1.1 ∪ cell e.1.2) d,
          UE a b = Uc e.1.1 (eU a).1 (eU b).1 * Uc e.1.2 (eU a).2 (eU b).2 := by
        intro a b
        simp only [UE, Matrix.mul_apply]
        let m₀ := eU.symm ((eU b).1, (eU a).2)
        rw [Finset.sum_eq_single m₀]
        · have h1 : ∀ x : ↥(cell e.1.1 ∪ cell e.1.2), (x : Site) ∉ cell e.1.1 → a x = m₀ x := by
            intro ⟨x, hx⟩ hnc; simp [m₀, eU, restrictSpin, hnc]
          have h2 : ∀ x : ↥(cell e.1.1 ∪ cell e.1.2), (x : Site) ∉ cell e.1.2 → m₀ x = b x := by
            intro ⟨x, hx⟩ hnc2
            have hc1 : x ∈ cell e.1.1 := (Finset.mem_union.mp hx).resolve_right hnc2
            simp [m₀, eU, restrictSpin, hc1]
          have hr1 : restrictSpin Finset.subset_union_left m₀ = (eU b).1 := by
            funext ⟨x, hx⟩; simp [m₀, eU, restrictSpin, hx]
          have hr2 : restrictSpin Finset.subset_union_right m₀ = (eU a).2 := by
            funext ⟨x, hx⟩; have hnc : x ∉ cell e.1.1 := Finset.disjoint_right.mp hdisj12 hx
            simp [m₀, eU, restrictSpin, hnc]
          simp only [embedSpinOp]; rw [if_pos h1, if_pos h2, hr1, hr2]; rfl
        · intro γ _ hne
          have hex : ∃ x : ↥(cell e.1.1 ∪ cell e.1.2), γ x ≠ m₀ x := by
            by_contra h; push Not at h; exact hne (funext h)
          obtain ⟨⟨x, hx⟩, hxe⟩ := hex
          by_cases hc1 : x ∈ cell e.1.1
          · have hnc2 : x ∉ cell e.1.2 := Finset.disjoint_left.mp hdisj12 hc1
            have hnot : ¬ ∀ y : ↥(cell e.1.1 ∪ cell e.1.2), (y : Site) ∉ cell e.1.2 → γ y = b y := by
              intro hall; exact hxe ((hall ⟨x, hx⟩ hnc2).trans (by simp [m₀, eU, restrictSpin, hc1]))
            simp only [embedSpinOp]; rw [if_neg hnot, mul_zero]
          · have hnot : ¬ ∀ y : ↥(cell e.1.1 ∪ cell e.1.2), (y : Site) ∉ cell e.1.1 → a y = γ y := by
              intro hall; exact hxe ((hall ⟨x, hx⟩ hc1).symm.trans (by simp [m₀, eU, restrictSpin, hc1]))
            simp only [embedSpinOp]; rw [if_neg hnot, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      -- Expand `(UE * E_loc * UEᴴ) s₁ s₂` as double sum over `(x₁, ξ₁)` and `(x₂, ξ₂)`:
      let u₁ := (ec e.1.1).symm ⟨α₁, (f₁₁, g₁₁)⟩
      let v₁ := (ec e.1.2).symm ⟨α₂, (f₁₂, g₁₂)⟩
      let u₂ := (ec e.1.1).symm ⟨α₁, (f₂₁, g₂₁)⟩
      let v₂ := (ec e.1.2).symm ⟨α₂, (f₂₂, g₂₂)⟩
      have hcalc : (UE * restrictSpinOp (D := cell e.1.1 ∪ cell e.1.2) hd (E_op e) * UEᴴ)
          (eU.symm (u₁, v₁)) (eU.symm (u₂, v₂)) =
          ∑ ξ₁ : SpinBasis (cell e.1.2) d, ∑ ξ₂ : SpinBasis (cell e.1.2) d,
            Uc e.1.2 v₁ ξ₁ *
              ((Uc e.1.1 * coeffE e.1.1 e_inc1 (cast (by simp [otherEnd, e_inc1]) ξ₁)
                (cast (by simp [otherEnd, e_inc1]) ξ₂) * (Uc e.1.1)ᴴ) u₁ u₂) *
              star (Uc e.1.2 v₂ ξ₂) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hUE_apply, Equiv.apply_symm_apply]
        rw [← Equiv.sum_comp eU.symm, Fintype.sum_prod_type]
        simp_rw [← Equiv.sum_comp eU.symm, Fintype.sum_prod_type]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        -- Reorder sums cleanly: `ξ₁, ξ₂, x₁, x₂`
        have hcast_basis : ∀ {S₁ S₂ : Finset Site} (hS : S₁ = S₂) (f : SpinBasis S₁ d) (x : Site)
            (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂),
            cast (congrArg (fun S => SpinBasis S d) hS) f ⟨x, hx₂⟩ = f ⟨x, hx₁⟩ := by
          rintro S₁ _ rfl f x hx₁ hx₂; rfl
        have hstep : ∀ (x₁ x₂ : SpinBasis (cell e.1.1) d) (ξ₁ ξ₂ : SpinBasis (cell e.1.2) d),
            restrictSpinOp (D := cell e.1.1 ∪ cell e.1.2) hd (E_op e) (eU.symm (x₁, ξ₁)) (eU.symm (x₂, ξ₂)) =
              coeffE e.1.1 e_inc1 (cast (by simp [otherEnd, e_inc1]) ξ₁) (cast (by simp [otherEnd, e_inc1]) ξ₂) x₁ x₂ := by
          intro x₁ x₂ ξ₁ ξ₂
          simp only [coeffE, E_loc, restrictSpinOp]
          congr 1 <;> (
            funext x
            by_cases hxc : (x : Site) ∈ cell e.1.1 ∪ cell e.1.2
            · have hx1 : (x : Site) ∈ cell e.1.1 ∪ cell (otherEnd e.1.1 e_inc1) := by
                rwa [hcell_union_eq e.1.1 e_inc1]
              simp only [mergeSpin, hxc, hx1, ↓reduceDIte, eU, Equiv.coe_fn_symm_mk, mergePair]
              by_cases hc1 : (x : Site) ∈ cell e.1.1
              · simp [hc1]
              · have hc2 : (x : Site) ∈ cell e.1.2 := (Finset.mem_union.mp hxc).resolve_left hc1
                simp only [hc1, ↓reduceDIte]
                exact (hcast_basis (by simp [otherEnd, e_inc1]) _ x.1 hc2 _).symm
            · have hnx1 : (x : Site) ∉ cell e.1.1 ∪ cell (otherEnd e.1.1 e_inc1) := by
                rwa [hcell_union_eq e.1.1 e_inc1]
              simp [mergeSpin, hxc, hnx1])
        -- Collapse the 4-fold sum identically
        conv_lhs =>
          arg 2; ext x₂; arg 2; ext ξ₂; arg 2; ext x₁; arg 2; ext ξ₁
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hstep x₁ x₂ ξ₁ ξ₂]
        conv_rhs =>
          arg 2; ext ξ₁; arg 2; ext ξ₂
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
        -- Swap sums on LHS: `x₂, ξ₂, x₁, ξ₁` -> `ξ₁, ξ₂, x₁, x₂`
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext ξ₂; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext ξ₂; arg 2; ext x₁; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext x₁; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro ξ₁ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro ξ₂ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x₁ _
        apply Finset.sum_congr rfl; intro x₂ _
        rw [star_mul']; ring
      change (UE * restrictSpinOp (D := cell e.1.1 ∪ cell e.1.2) hd (E_op e) * UEᴴ)
          (eU.symm (u₁, v₁)) (eU.symm (u₂, v₂)) = _
      rw [hcalc]
      rw [Finset.sum_congr rfl fun ξ₁ _ => Finset.sum_congr rfl fun ξ₂ _ => by
        rw [hM₁ ξ₁ ξ₂ f₁₁ g₁₁ f₂₁ g₂₁]]
      by_cases hc1 : (∀ k ≠ j₁Of e, f₁₁ k = f₂₁ k) ∧ g₁₁ = g₂₁
      · rw [Finset.sum_congr rfl fun ξ₁ _ => Finset.sum_congr rfl fun ξ₂ _ => by
          rw [if_pos hc1]]
        have hM2_eq := hM₂ (f₁₁ (j₁Of e)) (f₂₁ (j₁Of e)) f₁₂ g₁₂ f₂₂ g₂₂
        have hsum2 : ∑ ξ₁ : SpinBasis (cell e.1.2) d, ∑ ξ₂ : SpinBasis (cell e.1.2) d,
            Uc e.1.2 v₁ ξ₁ * M₁ ξ₁ ξ₂ (f₁₁ (j₁Of e)) (f₂₁ (j₁Of e)) * star (Uc e.1.2 v₂ ξ₂) =
            (Uc e.1.2 * (Matrix.of fun ξ₁ ξ₂ => M₁ ξ₁ ξ₂ (f₁₁ (j₁Of e)) (f₂₁ (j₁Of e))) * (Uc e.1.2)ᴴ) v₁ v₂ := by
          rw [Finset.sum_comm]
          rw [Matrix.mul_apply]
          apply Finset.sum_congr rfl; intro ξ₂ _
          rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
          rfl
        rw [hsum2, hM2_eq]
        by_cases hc2 : (∀ k ≠ j₂Of e, f₁₂ k = f₂₂ k) ∧ g₁₂ = g₂₂
        · rw [if_pos hc2, if_pos ⟨hc1.1, hc1.2, hc2.1, hc2.2⟩]; rfl
        · rw [if_neg hc2, if_neg (fun h => hc2 ⟨h.2.2.1, h.2.2.2⟩)]
      · rw [Finset.sum_congr rfl fun ξ₁ _ => Finset.sum_congr rfl fun ξ₂ _ => by
          rw [if_neg hc1, mul_zero, zero_mul]]
        simp only [Finset.sum_const_zero]
        rw [if_neg (fun h => hc1 ⟨h.1, h.2.1⟩)]
    · -- Vacuous: no `(f₁₁, g₁₁)` exists in the first place!
      refine ⟨0, fun f₁₁ g₁₁ _ _ _ _ _ _ => False.elim (hne_rest1 ⟨⟨fun k => f₁₁ k.1⟩, ⟨g₁₁⟩⟩)⟩
  choose ME hME using hME_ex
  -- Also `U_glob * E_op e * U_globᴴ` and `U_glob * S_op c * U_globᴴ` are block-diagonal in ALL sectors `α : Alpha`!
  -- Define sector projectors `P_tot α` via `diagProj c (α c)` on each cell `c`!
  let diagProj : (c : Fin q × Fin q) → Fin (Kc c) → SpinOp (cell c) d := fun c αc =>
    Matrix.diagonal fun s => if (ec c s).1 = αc then (1 : ℂ) else 0
  let projC : (c : Fin q × Fin q) → Fin (Kc c) → SpinOp (cell c) d := fun c αc =>
    (Uc c)ᴴ * diagProj c αc * Uc c
  let P_tot : Alpha → SpinOp Λ d := fun α =>
    (Finset.univ : Finset (Fin q × Fin q)).toList.foldr
      (fun c acc => embedSpinOp (hCellSub c) (projC c (α c)) * acc) 1
  -- Show `U_glob * P_tot α * U_globᴴ = Matrix.diagonal (fun s => if ∀ c, (ec c (restrict s)).1 = α c then 1 else 0)`!
  have hUPU_diag : ∀ α : Alpha,
      U_glob * P_tot α * U_globᴴ =
        Matrix.diagonal fun s : SpinBasis Λ d =>
          if ∀ c : Fin q × Fin q, (ec c (restrictSpin (hCellSub c) s)).1 = α c then (1 : ℂ) else 0 := by
    intro α
    have hconj : U_glob * P_tot α * U_globᴴ =
        (Finset.univ : Finset (Fin q × Fin q)).toList.foldr
          (fun c acc => embedSpinOp (hCellSub c) (diagProj c (α c)) * acc) 1 := by
      suffices hgen : ∀ l : List (Fin q × Fin q), l.Nodup →
          (l.foldr (fun c acc => embedSpinOp (hCellSub c) (Uc c) * acc) 1) *
          (l.foldr (fun c acc => embedSpinOp (hCellSub c) (projC c (α c)) * acc) 1) *
          (l.foldr (fun c acc => embedSpinOp (hCellSub c) (Uc c) * acc) 1)ᴴ =
          l.foldr (fun c acc => embedSpinOp (hCellSub c) (diagProj c (α c)) * acc) 1 from
        hgen _ (Finset.nodup_toList _)
      intro l; induction l with
      | nil => intro _; simp
      | cons c cs ih =>
        intro hnod
        obtain ⟨hc_not, hcs_nod⟩ := List.nodup_cons.mp hnod
        let Us := cs.foldr (fun c' acc => embedSpinOp (hCellSub c') (Uc c') * acc) 1
        let Ps := cs.foldr (fun c' acc => embedSpinOp (hCellSub c') (projC c' (α c')) * acc) 1
        have hdisj_c : ∀ c' ∈ cs, Disjoint (cell c) (cell c') := fun c' hc' =>
          hCellDisj c c' fun h => hc_not (h ▸ hc')
        have hcP : embedSpinOp (hCellSub c) (projC c (α c)) * Us = Us * embedSpinOp (hCellSub c) (projC c (α c)) :=
          foldr_mul_comm_left_b1 _ cs _ fun c' hc' =>
            spinSupportedOn_comm_b1 (embedSpinOp_supported _ _) (embedSpinOp_supported _ _) (hdisj_c c' hc')
        have hcU : embedSpinOp (hCellSub c) (Uc c) * Us = Us * embedSpinOp (hCellSub c) (Uc c) :=
          foldr_mul_comm_left_b1 _ cs _ fun c' hc' =>
            spinSupportedOn_comm_b1 (embedSpinOp_supported _ _) (embedSpinOp_supported _ _) (hdisj_c c' hc')
        have hcUU' : embedSpinOp (hCellSub c) (Uc c)ᴴ * Usᴴ = Usᴴ * embedSpinOp (hCellSub c) (Uc c)ᴴ := by
          have := congrArg Matrix.conjTranspose hcU
          simpa [Matrix.conjTranspose_mul, embedSpinOp_conjTranspose] using this.symm
        have hcP' : embedSpinOp (hCellSub c) (Uc c)ᴴ * Ps = Ps * embedSpinOp (hCellSub c) (Uc c)ᴴ :=
          foldr_mul_comm_left_b1 _ cs _ fun c' hc' =>
            spinSupportedOn_comm_b1 (embedSpinOp_supported _ _) (embedSpinOp_supported _ _) (hdisj_c c' hc')
        have hcUs : Us * embedSpinOp (hCellSub c) (Uc c)ᴴ = embedSpinOp (hCellSub c) (Uc c)ᴴ * Us :=
          (foldr_mul_comm_left_b1 _ cs _ fun c' hc' =>
            spinSupportedOn_comm_b1 (embedSpinOp_supported _ _) (embedSpinOp_supported _ _) (hdisj_c c' hc')).symm
        have hconj_c : embedSpinOp (hCellSub c) (Uc c) * embedSpinOp (hCellSub c) (projC c (α c)) *
            (embedSpinOp (hCellSub c) (Uc c))ᴴ = embedSpinOp (hCellSub c) (diagProj c (α c)) := by
          rw [embedSpinOp_conjTranspose, ← embedSpinOp_mul, ← embedSpinOp_mul]
          congr 1; simp only [projC, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (Uc c) (Uc c)ᴴ, hUc_UU' c, Matrix.one_mul, Matrix.mul_one]
        simp only [List.foldr_cons]
        change (embedSpinOp (hCellSub c) (Uc c) * Us) * (embedSpinOp (hCellSub c) (projC c (α c)) * Ps) *
            (embedSpinOp (hCellSub c) (Uc c) * Us)ᴴ = _
        rw [Matrix.conjTranspose_mul, embedSpinOp_conjTranspose]
        calc (embedSpinOp (hCellSub c) (Uc c) * Us) * (embedSpinOp (hCellSub c) (projC c (α c)) * Ps) *
                (Usᴴ * embedSpinOp (hCellSub c) (Uc c)ᴴ)
            = embedSpinOp (hCellSub c) (Uc c) * (Us * embedSpinOp (hCellSub c) (projC c (α c))) *
                Ps * (Usᴴ * embedSpinOp (hCellSub c) (Uc c)ᴴ) := by simp only [Matrix.mul_assoc]
          _ = embedSpinOp (hCellSub c) (Uc c) * (embedSpinOp (hCellSub c) (projC c (α c)) * Us) *
                Ps * (embedSpinOp (hCellSub c) (Uc c)ᴴ * Usᴴ) := by rw [← hcP, ← hcUU']
          _ = embedSpinOp (hCellSub c) (Uc c) * embedSpinOp (hCellSub c) (projC c (α c)) *
                Us * (Ps * embedSpinOp (hCellSub c) (Uc c)ᴴ) * Usᴴ := by simp only [Matrix.mul_assoc]
          _ = embedSpinOp (hCellSub c) (Uc c) * embedSpinOp (hCellSub c) (projC c (α c)) *
                (Us * embedSpinOp (hCellSub c) (Uc c)ᴴ) * Ps * Usᴴ := by rw [← hcP']; simp only [Matrix.mul_assoc]
          _ = (embedSpinOp (hCellSub c) (Uc c) * embedSpinOp (hCellSub c) (projC c (α c)) *
                embedSpinOp (hCellSub c) (Uc c)ᴴ) * (Us * Ps * Usᴴ) := by rw [hcUs]; simp only [Matrix.mul_assoc]
          _ = embedSpinOp (hCellSub c) (diagProj c (α c)) * _ := by
                rw [← embedSpinOp_conjTranspose, hconj_c, ih hcs_nod]
    rw [hconj]
    -- Compute diagonal entries using `prodSpinContacts_apply_of_partition`!
    let eC : (Fin q × Fin q) ≃ Fin (Fintype.card (Fin q × Fin q)) := Fintype.equivFin _
    have hperm : (Finset.univ : Finset (Fin q × Fin q)).toList.Perm
        ((List.finRange (Fintype.card (Fin q × Fin q))).map eC.symm) :=
      (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
        ((List.nodup_finRange _).map eC.symm.injective)).mpr fun c => by
          simp only [Finset.mem_toList, Finset.mem_univ, List.mem_map, List.mem_finRange, true_and, true_iff]
          exact ⟨eC c, eC.symm_apply_apply c⟩
    rw [foldr_mul_perm_b1 (fun c => embedSpinOp (hCellSub c) (diagProj c (α c))) hperm
      (fun c₁ _ c₂ _ => by
        by_cases h12 : c₁ = c₂
        · subst h12; rfl
        · exact spinSupportedOn_comm_b1 (embedSpinOp_supported _ _) (embedSpinOp_supported _ _) (hCellDisj c₁ c₂ h12))]
    rw [List.foldr_map]
    ext s t
    have hpart := prodSpinContacts_apply_of_partition
      (K := Λ) (Ki := fun i => cell (eC.symm i)) (fun i => hCellSub (eC.symm i))
      (by rw [← hCellCover]; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun ⟨c, hc⟩ => ⟨eC c, by simpa using hc⟩, fun ⟨i, hi⟩ => ⟨eC.symm i, hi⟩⟩)
      (fun i j hij => hCellDisj _ _ fun h => hij (eC.symm.injective h))
      (fun i => diagProj (eC.symm i) (α (eC.symm i))) s t
    rw [prodSpinContacts] at hpart
    rw [hpart, ← Equiv.prod_comp eC]
    have haux_d : ∀ c₁ c₂, c₁ = c₂ →
        diagProj c₁ (α c₁) (restrictSpin (hCellSub c₁) s) (restrictSpin (hCellSub c₁) t) =
          diagProj c₂ (α c₂) (restrictSpin (hCellSub c₂) s) (restrictSpin (hCellSub c₂) t) := by
      rintro c₁ _ rfl; rfl
    have hprod_d : (∏ c, diagProj (eC.symm (eC c)) (α (eC.symm (eC c)))
        (restrictSpin (hCellSub (eC.symm (eC c))) s) (restrictSpin (hCellSub (eC.symm (eC c))) t)) =
        ∏ c, diagProj c (α c) (restrictSpin (hCellSub c) s) (restrictSpin (hCellSub c) t) :=
      Finset.prod_congr rfl fun c _ => haux_d _ _ (eC.symm_apply_apply c)
    rw [hprod_d]
    simp only [diagProj, Matrix.diagonal_apply]
    by_cases hst : s = t
    · subst hst
      simp only [↓reduceIte]
      by_cases hall : ∀ c : Fin q × Fin q, (ec c (restrictSpin (hCellSub c) s)).1 = α c
      · rw [if_pos hall]
        exact Finset.prod_eq_one fun c _ => by rw [if_pos (hall c)]
      · rw [if_neg hall]; push Not at hall
        obtain ⟨c, hc⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ c) (by rw [if_neg hc])
    · rw [if_neg hst]
      have hex : ∃ c : Fin q × Fin q, restrictSpin (hCellSub c) s ≠ restrictSpin (hCellSub c) t := by
        by_contra hall; push Not at hall; apply hst; funext x
        have hx : (x : Site) ∈ Finset.univ.biUnion cell := hCellCover.symm ▸ x.2
        obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.mp hx
        exact congrFun (hall c) ⟨x.1, hxc⟩
      obtain ⟨c, hc⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ c) (by rw [if_neg hc])
  -- Step 4: Set `W_word` and show `U_glob * W_word * U_globᴴ` commutes with `U_glob * P_tot α * U_globᴴ`
  -- AND splits into `∑ α, ω_α` where each `U_glob * ω_α * U_globᴴ` is the exact tensor product of `ME e` and `NS c`!
  let W_word : SpinOp Λ d :=
    (c_w : ℂ) •
      (((Finset.univ : Finset {e // e ∈ edges}).toList.foldr (fun e acc => E_op e * acc) 1) *
       ((Finset.univ : Finset (Fin q × Fin q)).toList.foldr (fun c acc => S_op c * acc) 1))
  let D_α : Alpha → SpinOp Λ d := fun α =>
    Matrix.diagonal fun s : SpinBasis Λ d =>
      if ∀ c : Fin q × Fin q, (ec c (restrictSpin (hCellSub c) s)).1 = α c then (1 : ℂ) else 0
  have hD_sum : ∑ α : Alpha, D_α α = 1 := by
    ext s t
    simp only [Matrix.sum_apply, D_α, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hst : s = t
    · subst hst; simp only [↓reduceIte]
      rw [Finset.sum_eq_single (fun c => (ec c (restrictSpin (hCellSub c) s)).1)]
      · simp
      · intro α _ hne
        have hnot : ¬ ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = α c := fun h => hne (funext h).symm
        rw [if_neg hnot]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp [hst]
  -- Compute `U_glob * W_word * U_globᴴ` entrywise!
  -- First note: `U_glob * S_op c * U_globᴴ = embedSpinOp (hCellSub c) (Uc c * S_loc c * (Uc c)ᴴ)`!
  have hU_S : ∀ c, U_glob * S_op c * U_globᴴ = embedSpinOp (hCellSub c) (Uc c * S_loc c * (Uc c)ᴴ) := by
    intro c
    let others := (Finset.univ : Finset (Fin q × Fin q)).toList.erase c
    have hperm : (Finset.univ : Finset (Fin q × Fin q)).toList.Perm (c :: others) :=
      List.perm_cons_erase (Finset.mem_toList.mpr (Finset.mem_univ c))
    have hU_fac : U_glob = embedSpinOp (hCellSub c) (Uc c) *
        others.foldr (fun c' acc => embedSpinOp (hCellSub c') (Uc c') * acc) 1 := by
      simp only [U_glob]
      rw [foldr_mul_perm_b1 (fun c' => embedSpinOp (hCellSub c') (Uc c')) hperm]
      · rfl
      · intro c₁ _ c₂ _
        by_cases h12 : c₁ = c₂
        · subst h12; rfl
        · exact spinSupportedOn_comm_b1 (embedSpinOp_supported _ _) (embedSpinOp_supported _ _) (hCellDisj c₁ c₂ h12)
    let V := others.foldr (fun c' acc => embedSpinOp (hCellSub c') (Uc c') * acc) 1
    have hV_unit : V * Vᴴ = 1 := by
      apply isUnitaryMat_mul_conjTranspose
      suffices hgen : ∀ l : List (Fin q × Fin q),
          IsUnitaryMat (l.foldr (fun c' acc => embedSpinOp (hCellSub c') (Uc c') * acc) 1) from hgen others
      intro l; induction l with
      | nil => simp [IsUnitaryMat]
      | cons c' cs ih =>
        simp only [List.foldr_cons, IsUnitaryMat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (embedSpinOp (hCellSub c') (Uc c'))ᴴ,
          embedSpinOp_isUnitary (hCellSub c') (hUc_unit c'), Matrix.one_mul]
        exact ih
    have hV_comm : V * S_op c = S_op c * V :=
      (foldr_mul_comm_left_b1 _ others (S_op c) fun c' hc' => by
        have hnod := hperm.nodup_iff.mp (Finset.nodup_toList _)
        have hne : c' ≠ c := fun h => (List.nodup_cons.mp hnod).1 (h ▸ hc')
        exact (spinSupportedOn_comm_b1 (embedSpinOp_supported _ _) (hS_supp c) (hCellDisj c' c hne)).symm).symm
    rw [hU_fac]
    change embedSpinOp (hCellSub c) (Uc c) * V * S_op c * (embedSpinOp (hCellSub c) (Uc c) * V)ᴴ = _
    calc embedSpinOp (hCellSub c) (Uc c) * V * S_op c * (embedSpinOp (hCellSub c) (Uc c) * V)ᴴ
        = embedSpinOp (hCellSub c) (Uc c) * (V * S_op c) * (Vᴴ * (embedSpinOp (hCellSub c) (Uc c))ᴴ) := by
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc (embedSpinOp (hCellSub c) (Uc c)) V]
      _ = embedSpinOp (hCellSub c) (Uc c) * (S_op c * V) * (Vᴴ * (embedSpinOp (hCellSub c) (Uc c))ᴴ) := by
            rw [hV_comm]
      _ = embedSpinOp (hCellSub c) (Uc c) * S_op c * (V * Vᴴ) * (embedSpinOp (hCellSub c) (Uc c))ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = embedSpinOp (hCellSub c) (Uc c) * S_op c * (embedSpinOp (hCellSub c) (Uc c))ᴴ := by
            rw [hV_unit, Matrix.mul_one]
      _ = embedSpinOp (hCellSub c) (Uc c * S_loc c * (Uc c)ᴴ) := by
            rw [← embedSpinOp_restrictSpinOp hd (hCellSub c) (hS_supp c), embedSpinOp_conjTranspose,
              ← embedSpinOp_mul, ← embedSpinOp_mul]
  -- Similarly, `U_glob * E_op e * U_globᴴ` equals `embedSpinOp (cell e.1 ∪ cell e.2)` of `(Uc e.1 ⊗ Uc e.2) * E_loc * (Uc e.1 ⊗ Uc e.2)ᴴ`!
  have hU_E : ∀ e : {e // e ∈ edges},
      let UE := embedSpinOp (Finset.subset_union_left : cell e.1.1 ⊆ cell e.1.1 ∪ cell e.1.2) (Uc e.1.1) *
                embedSpinOp (Finset.subset_union_right : cell e.1.2 ⊆ cell e.1.1 ∪ cell e.1.2) (Uc e.1.2)
      U_glob * E_op e * U_globᴴ =
        embedSpinOp (Finset.union_subset (hCellSub e.1.1) (hCellSub e.1.2))
          (UE * restrictSpinOp (D := cell e.1.1 ∪ cell e.1.2) hd (E_op e) * UEᴴ) := by
    intro e
    dsimp only
    have hne12 : e.1.1 ≠ e.1.2 := hedge_ne e.1 e.2
    let l1 := (Finset.univ : Finset (Fin q × Fin q)).toList.erase e.1.1
    let others := l1.erase e.1.2
    have hmem2 : e.1.2 ∈ l1 := (List.mem_erase_of_ne hne12.symm).mpr (Finset.mem_toList.mpr (Finset.mem_univ _))
    have hperm : (Finset.univ : Finset (Fin q × Fin q)).toList.Perm (e.1.1 :: e.1.2 :: others) :=
      (List.perm_cons_erase (Finset.mem_toList.mpr (Finset.mem_univ _))).trans
        (List.Perm.cons e.1.1 (List.perm_cons_erase hmem2))
    have hU_fac : U_glob =
        (embedSpinOp (hCellSub e.1.1) (Uc e.1.1) * embedSpinOp (hCellSub e.1.2) (Uc e.1.2)) *
        others.foldr (fun c' acc => embedSpinOp (hCellSub c') (Uc c') * acc) 1 := by
      simp only [U_glob]
      rw [foldr_mul_perm_b1 (fun c' => embedSpinOp (hCellSub c') (Uc c')) hperm]
      · simp [Matrix.mul_assoc]
      · intro c₁ _ c₂ _
        by_cases h12 : c₁ = c₂
        · subst h12; rfl
        · exact spinSupportedOn_comm_b1 (embedSpinOp_supported _ _) (embedSpinOp_supported _ _) (hCellDisj c₁ c₂ h12)
    let V := others.foldr (fun c' acc => embedSpinOp (hCellSub c') (Uc c') * acc) 1
    have hV_unit : V * Vᴴ = 1 := by
      apply isUnitaryMat_mul_conjTranspose
      suffices hgen : ∀ l : List (Fin q × Fin q),
          IsUnitaryMat (l.foldr (fun c' acc => embedSpinOp (hCellSub c') (Uc c') * acc) 1) from hgen others
      intro l; induction l with
      | nil => simp [IsUnitaryMat]
      | cons c' cs ih =>
        simp only [List.foldr_cons, IsUnitaryMat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (embedSpinOp (hCellSub c') (Uc c'))ᴴ,
          embedSpinOp_isUnitary (hCellSub c') (hUc_unit c'), Matrix.one_mul]
        exact ih
    have hV_comm : V * E_op e = E_op e * V :=
      (foldr_mul_comm_left_b1 _ others (E_op e) fun c' hc' => by
        have hnod := hperm.nodup_iff.mp (Finset.nodup_toList _)
        have hne1 : c' ≠ e.1.1 := fun h => (List.nodup_cons.mp hnod).1 (List.mem_cons_of_mem _ (h ▸ hc'))
        have hne2 : c' ≠ e.1.2 := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnod).2).1 (h ▸ hc')
        have hdisj : Disjoint (cell c') (cell e.1.1 ∪ cell e.1.2) :=
          Finset.disjoint_union_right.mpr ⟨hCellDisj c' e.1.1 hne1, hCellDisj c' e.1.2 hne2⟩
        exact (spinSupportedOn_comm_b1 (embedSpinOp_supported _ _) (hE_supp e) hdisj).symm).symm
    have hemb_comp : ∀ (S T : Finset Site) (hST : S ⊆ T) (hTΛ : T ⊆ Λ) (M : SpinOp S d),
        embedSpinOp (Finset.Subset.trans hST hTΛ) M = embedSpinOp hTΛ (embedSpinOp hST M) := by
      intro S T hST hTΛ M; ext s t; simp only [embedSpinOp]
      by_cases h1 : ∀ x : Λ, (x : Site) ∉ S → s x = t x
      · have hT : ∀ x : Λ, (x : Site) ∉ T → s x = t x := fun x hx => h1 x fun h => hx (hST h)
        have hTS : ∀ x : T, (x : Site) ∉ S → restrictSpin hTΛ s x = restrictSpin hTΛ t x :=
          fun x hx => h1 ⟨x.1, hTΛ x.2⟩ hx
        rw [if_pos h1, if_pos hT, if_pos hTS]; rfl
      · rw [if_neg h1]
        by_cases hT : ∀ x : Λ, (x : Site) ∉ T → s x = t x
        · rw [if_pos hT]
          have hTS : ¬ ∀ x : T, (x : Site) ∉ S → restrictSpin hTΛ s x = restrictSpin hTΛ t x := by
            intro hall; apply h1; intro x hxNS
            by_cases hxT : (x : Site) ∈ T
            · exact hall ⟨x.1, hxT⟩ hxNS
            · exact hT x hxT
          rw [if_neg hTS]
        · rw [if_neg hT]
    let hUsub := Finset.union_subset (hCellSub e.1.1) (hCellSub e.1.2)
    have hU12_eq : embedSpinOp (hCellSub e.1.1) (Uc e.1.1) * embedSpinOp (hCellSub e.1.2) (Uc e.1.2) =
        embedSpinOp hUsub
          (embedSpinOp (Finset.subset_union_left : cell e.1.1 ⊆ cell e.1.1 ∪ cell e.1.2) (Uc e.1.1) *
           embedSpinOp (Finset.subset_union_right : cell e.1.2 ⊆ cell e.1.1 ∪ cell e.1.2) (Uc e.1.2)) := by
      rw [embedSpinOp_mul, ← hemb_comp _ _ Finset.subset_union_left hUsub,
        ← hemb_comp _ _ Finset.subset_union_right hUsub]
    rw [hU_fac]
    let W12 := embedSpinOp (hCellSub e.1.1) (Uc e.1.1) * embedSpinOp (hCellSub e.1.2) (Uc e.1.2)
    change W12 * V * E_op e * (W12 * V)ᴴ = _
    calc W12 * V * E_op e * (W12 * V)ᴴ
        = W12 * (V * E_op e) * (Vᴴ * W12ᴴ) := by
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc W12 V]
      _ = W12 * (E_op e * V) * (Vᴴ * W12ᴴ) := by rw [hV_comm]
      _ = W12 * E_op e * (V * Vᴴ) * W12ᴴ := by simp only [Matrix.mul_assoc]
      _ = W12 * E_op e * W12ᴴ := by rw [hV_unit, Matrix.mul_one]
      _ = _ := by
            dsimp only [W12]
            rw [hU12_eq]
            conv_lhs => rw [← embedSpinOp_restrictSpinOp hd hUsub (hE_supp e)]
            rw [embedSpinOp_conjTranspose, ← embedSpinOp_mul, ← embedSpinOp_mul]
  -- Now prove `U_glob * W_word * U_globᴴ` is block-diagonal across `Alpha`, with each `α`-block equal to
  -- `c_w • (∏_e ME e (α e.1) (α e.2)) ⊗ (∏_c NS c (α c))`!
  have hUWU_entry : ∀ s t : SpinBasis Λ d,
      (U_glob * W_word * U_globᴴ) s t =
        if hα : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) t)).1 then
          let f₁ : (c : Fin q × Fin q) → (k : Fin (deg c)) → Fin (nc c (ec c (restrictSpin (hCellSub c) s)).1 k) :=
            fun c => (ec c (restrictSpin (hCellSub c) s)).2.1
          let g₁ : (c : Fin q × Fin q) → Fin (mc c (ec c (restrictSpin (hCellSub c) s)).1) :=
            fun c => (ec c (restrictSpin (hCellSub c) s)).2.2
          let f₂ : (c : Fin q × Fin q) → (k : Fin (deg c)) → Fin (nc c (ec c (restrictSpin (hCellSub c) s)).1 k) :=
            fun c => (hα c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.1
          let g₂ : (c : Fin q × Fin q) → Fin (mc c (ec c (restrictSpin (hCellSub c) s)).1) :=
            fun c => (hα c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.2
          (c_w : ℂ) *
            (∏ e : {e // e ∈ edges},
              ME e (ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).1 (ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).1
                (f₁ e.1.1 (j₁Of e), f₁ e.1.2 (j₂Of e))
                (f₂ e.1.1 (j₁Of e), f₂ e.1.2 (j₂Of e))) *
            (∏ c : Fin q × Fin q, NS c (ec c (restrictSpin (hCellSub c) s)).1 (g₁ c) (g₂ c))
        else 0 := by
    -- Compute `U_glob * W_word * U_globᴴ = c_w • (∏_e (U_glob E_op e U_globᴴ)) * (∏_c (U_glob S_op c U_globᴴ))`!
    have hUWU_fac : U_glob * W_word * U_globᴴ =
        (c_w : ℂ) •
          (((Finset.univ : Finset {e // e ∈ edges}).toList.foldr (fun e acc => (U_glob * E_op e * U_globᴴ) * acc) 1) *
           ((Finset.univ : Finset (Fin q × Fin q)).toList.foldr (fun c acc => (U_glob * S_op c * U_globᴴ) * acc) 1)) := by
      have hfold : ∀ {β : Type} (f : β → SpinOp Λ d) (l : List β),
          U_glob * (l.foldr (fun x acc => f x * acc) 1) * U_globᴴ =
            l.foldr (fun x acc => (U_glob * f x * U_globᴴ) * acc) 1 := by
        intro β f l; induction l with
        | nil => simp [hUglob_UU']
        | cons x xs ih =>
          simp only [List.foldr_cons, ← ih]
          calc U_glob * (f x * xs.foldr (fun y acc => f y * acc) 1) * U_globᴴ
              = U_glob * f x * (U_globᴴ * U_glob) * xs.foldr (fun y acc => f y * acc) 1 * U_globᴴ := by
                  rw [hUglob_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (U_glob * f x * U_globᴴ) * (U_glob * xs.foldr (fun y acc => f y * acc) 1 * U_globᴴ) := by
                  simp only [Matrix.mul_assoc]
      simp only [W_word, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      let Ep := (Finset.univ : Finset {e // e ∈ edges}).toList.foldr (fun e acc => E_op e * acc) 1
      let Sp := (Finset.univ : Finset (Fin q × Fin q)).toList.foldr (fun c acc => S_op c * acc) 1
      rw [← hfold E_op, ← hfold S_op]
      change U_glob * (Ep * Sp) * U_globᴴ = (U_glob * Ep * U_globᴴ) * (U_glob * Sp * U_globᴴ)
      calc U_glob * (Ep * Sp) * U_globᴴ
          = U_glob * Ep * (U_globᴴ * U_glob) * Sp * U_globᴴ := by rw [hUglob_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (U_glob * Ep * U_globᴴ) * (U_glob * Sp * U_globᴴ) := by simp only [Matrix.mul_assoc]
    -- Step 1: Entry of `∏_c (U_glob * S_op c * U_globᴴ)` at `s, t`!
    have hS_prod : ∀ s t : SpinBasis Λ d,
        ((Finset.univ : Finset (Fin q × Fin q)).toList.foldr (fun c acc => (U_glob * S_op c * U_globᴴ) * acc) 1) s t =
          if h : ∃ hα : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) t)).1,
              ∀ c, (ec c (restrictSpin (hCellSub c) s)).2.1 =
                (hα c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.1 then
            ∏ c : Fin q × Fin q,
              NS c (ec c (restrictSpin (hCellSub c) s)).1
                (ec c (restrictSpin (hCellSub c) s)).2.2
                ((h.choose c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.2)
          else 0 := by
      intro s t
      simp_rw [hU_S]
      let eC : (Fin q × Fin q) ≃ Fin (Fintype.card (Fin q × Fin q)) := Fintype.equivFin _
      have hperm : (Finset.univ : Finset (Fin q × Fin q)).toList.Perm
          ((List.finRange (Fintype.card (Fin q × Fin q))).map eC.symm) :=
        (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
          ((List.nodup_finRange _).map eC.symm.injective)).mpr fun c => by
            simp only [Finset.mem_toList, Finset.mem_univ, List.mem_map, List.mem_finRange, true_and, true_iff]
            exact ⟨eC c, eC.symm_apply_apply c⟩
      rw [foldr_mul_perm_b1 (fun c => embedSpinOp (hCellSub c) (Uc c * S_loc c * (Uc c)ᴴ)) hperm
        (fun c₁ _ c₂ _ => by
          by_cases h12 : c₁ = c₂
          · subst h12; rfl
          · exact spinSupportedOn_comm_b1 (embedSpinOp_supported _ _) (embedSpinOp_supported _ _) (hCellDisj c₁ c₂ h12))]
      rw [List.foldr_map]
      have hpart := prodSpinContacts_apply_of_partition
        (K := Λ) (Ki := fun i => cell (eC.symm i)) (fun i => hCellSub (eC.symm i))
        (by rw [← hCellCover]; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨fun ⟨c, hc⟩ => ⟨eC c, by simpa using hc⟩, fun ⟨i, hi⟩ => ⟨eC.symm i, hi⟩⟩)
        (fun i j hij => hCellDisj _ _ fun h => hij (eC.symm.injective h))
        (fun i => Uc (eC.symm i) * S_loc (eC.symm i) * (Uc (eC.symm i))ᴴ) s t
      rw [prodSpinContacts] at hpart
      rw [hpart, ← Equiv.prod_comp eC]
      have haux_s : ∀ c₁ c₂, c₁ = c₂ →
          (Uc c₁ * S_loc c₁ * (Uc c₁)ᴴ) (restrictSpin (hCellSub c₁) s) (restrictSpin (hCellSub c₁) t) =
            (Uc c₂ * S_loc c₂ * (Uc c₂)ᴴ) (restrictSpin (hCellSub c₂) s) (restrictSpin (hCellSub c₂) t) := by
        rintro c₁ _ rfl; rfl
      have hprod_s : (∏ c, (Uc (eC.symm (eC c)) * S_loc (eC.symm (eC c)) * (Uc (eC.symm (eC c)))ᴴ)
          (restrictSpin (hCellSub (eC.symm (eC c))) s) (restrictSpin (hCellSub (eC.symm (eC c))) t)) =
          ∏ c, (Uc c * S_loc c * (Uc c)ᴴ) (restrictSpin (hCellSub c) s) (restrictSpin (hCellSub c) t) :=
        Finset.prod_congr rfl fun c _ => haux_s _ _ (eC.symm_apply_apply c)
      rw [hprod_s]
      have hS_each : ∀ c,
          (Uc c * S_loc c * (Uc c)ᴴ) (restrictSpin (hCellSub c) s) (restrictSpin (hCellSub c) t) =
            if hα : (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) t)).1 then
              if (ec c (restrictSpin (hCellSub c) s)).2.1 = hα.symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.1 then
                NS c (ec c (restrictSpin (hCellSub c) s)).1
                  (ec c (restrictSpin (hCellSub c) s)).2.2
                  (hα.symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.2)
              else 0
            else 0 := by
        intro c
        have hs := ((ec c).symm_apply_apply (restrictSpin (hCellSub c) s)).symm
        have ht := ((ec c).symm_apply_apply (restrictSpin (hCellSub c) t)).symm
        conv_lhs => rw [hs, ht]
        have hns := hNS c (ec c (restrictSpin (hCellSub c) s)).1 (ec c (restrictSpin (hCellSub c) t)).1
          (ec c (restrictSpin (hCellSub c) s)).2.1 (ec c (restrictSpin (hCellSub c) s)).2.2
          (ec c (restrictSpin (hCellSub c) t)).2.1 (ec c (restrictSpin (hCellSub c) t)).2.2
        simpa only [Prod.mk.eta, Sigma.eta] using hns
      simp_rw [hS_each]
      by_cases hall : ∃ hα : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) t)).1,
          ∀ c, (ec c (restrictSpin (hCellSub c) s)).2.1 = (hα c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.1
      · rw [dif_pos hall]
        obtain ⟨hα, hf⟩ := hall
        apply Finset.prod_congr rfl; intro c _
        rw [dif_pos (hα c), if_pos (hf c)]
      · rw [dif_neg hall]
        by_cases hα : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) t)).1
        · have hex : ∃ c, (ec c (restrictSpin (hCellSub c) s)).2.1 ≠ (hα c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.1 := by
            by_contra h; push Not at h; exact hall ⟨hα, h⟩
          obtain ⟨c, hc⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ c) (by rw [dif_pos (hα c), if_neg hc])
        · push Not at hα; obtain ⟨c, hc⟩ := hα
          exact Finset.prod_eq_zero (Finset.mem_univ c) (by rw [dif_neg hc])
    -- Step 2: Entry of `∏_{e ∈ l} (U_glob * E_op e * U_globᴴ)` at `s, t` (by induction on nodup `l : List {e // e ∈ edges}`)!
    have hE_single : ∀ (e : {e // e ∈ edges}) (s t : SpinBasis Λ d),
        (U_glob * E_op e * U_globᴴ) s t =
          if h : ∃ hα : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) t)).1,
                 (∀ c, c ≠ e.1.1 → c ≠ e.1.2 → restrictSpin (hCellSub c) s = restrictSpin (hCellSub c) t) ∧
                 (∀ k ≠ j₁Of e, (ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).2.1 k =
                   ((hα e.1.1).symm ▸ (ec e.1.1 (restrictSpin (hCellSub e.1.1) t)).2.1) k) ∧
                 ((ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).2.2 =
                   (hα e.1.1).symm ▸ (ec e.1.1 (restrictSpin (hCellSub e.1.1) t)).2.2) ∧
                 (∀ k ≠ j₂Of e, (ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).2.1 k =
                   ((hα e.1.2).symm ▸ (ec e.1.2 (restrictSpin (hCellSub e.1.2) t)).2.1) k) ∧
                 ((ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).2.2 =
                   (hα e.1.2).symm ▸ (ec e.1.2 (restrictSpin (hCellSub e.1.2) t)).2.2) then
            ME e (ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).1 (ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).1
              ((ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).2.1 (j₁Of e),
               (ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).2.1 (j₂Of e))
              (((h.choose e.1.1).symm ▸ (ec e.1.1 (restrictSpin (hCellSub e.1.1) t)).2.1) (j₁Of e),
               ((h.choose e.1.2).symm ▸ (ec e.1.2 (restrictSpin (hCellSub e.1.2) t)).2.1) (j₂Of e))
          else 0 := by
      -- Direct consequence of `hU_E e`, `hME e`, and block-diagonality of `Uc c * coeffE * Uc cᴴ`!
      intro e s t
      rw [hU_E e]
      simp only [embedSpinOp]
      have hOut_iff : (∀ x : Λ, (x : Site) ∉ cell e.1.1 ∪ cell e.1.2 → s x = t x) ↔
          (∀ c, c ≠ e.1.1 → c ≠ e.1.2 → restrictSpin (hCellSub c) s = restrictSpin (hCellSub c) t) := by
        constructor
        · intro h c h1 h2; funext ⟨x, hxc⟩
          apply h ⟨x, hCellSub c hxc⟩
          rw [Finset.mem_union]; push Not
          exact ⟨Finset.disjoint_left.mp (hCellDisj c e.1.1 h1) hxc,
            Finset.disjoint_left.mp (hCellDisj c e.1.2 h2) hxc⟩
        · intro h x hx
          have hcov : (x : Site) ∈ Finset.univ.biUnion cell := hCellCover.symm ▸ x.2
          obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.mp hcov
          rw [Finset.mem_union] at hx; push Not at hx
          have h1 : c ≠ e.1.1 := fun heq => hx.1 (heq ▸ hxc)
          have h2 : c ≠ e.1.2 := fun heq => hx.2 (heq ▸ hxc)
          exact congrFun (h c h1 h2) ⟨x.1, hxc⟩
      -- Also check off-sector entries vanish because `Uc c` block-diagonalizes `𝒜 c (jOf e)`!
      by_cases hOut : ∀ x : Λ, (x : Site) ∉ cell e.1.1 ∪ cell e.1.2 → s x = t x
      · rw [if_pos hOut]
        have hOutC := hOut_iff.mp hOut
        by_cases hsec : (ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).1 = (ec e.1.1 (restrictSpin (hCellSub e.1.1) t)).1 ∧
            (ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).1 = (ec e.1.2 (restrictSpin (hCellSub e.1.2) t)).1
        · have hall_sec : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) t)).1 := by
            intro c
            by_cases h1 : c = e.1.1
            · subst h1; exact hsec.1
            · by_cases h2 : c = e.1.2
              · subst h2; exact hsec.2
              · rw [hOutC c h1 h2]
          -- Apply `hME e`!
          have hme := hME e (ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).1
            (ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).1
            (ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).2.1
            (ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).2.2
            (ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).2.1
            (ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).2.2
            (hsec.1.symm ▸ (ec e.1.1 (restrictSpin (hCellSub e.1.1) t)).2.1)
            (hsec.1.symm ▸ (ec e.1.1 (restrictSpin (hCellSub e.1.1) t)).2.2)
            (hsec.2.symm ▸ (ec e.1.2 (restrictSpin (hCellSub e.1.2) t)).2.1)
            (hsec.2.symm ▸ (ec e.1.2 (restrictSpin (hCellSub e.1.2) t)).2.2)
          -- Match `restrictSpin` with `s₁, s₂` in `hme`:
          have hs1_eq : restrictSpin (Finset.union_subset (hCellSub e.1.1) (hCellSub e.1.2)) s =
              fun (x : ↥(cell e.1.1 ∪ cell e.1.2)) => if hx : (x : Site) ∈ cell e.1.1 then
                (ec e.1.1).symm ⟨(ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).1,
                  ((ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).2.1, (ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).2.2)⟩ ⟨x.1, hx⟩
                else (ec e.1.2).symm ⟨(ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).1,
                  ((ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).2.1, (ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).2.2)⟩
                  ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩ := by
            funext ⟨x, hx⟩; by_cases hc1 : x ∈ cell e.1.1
            · simp only [restrictSpin, hc1, ↓reduceDIte, Prod.mk.eta, Sigma.eta, Equiv.symm_apply_apply]
            · simp only [restrictSpin, hc1, ↓reduceDIte, Prod.mk.eta, Sigma.eta, Equiv.symm_apply_apply]
          have haux_sig : ∀ (c : Fin q × Fin q) (αs : Fin (Kc c))
              (x : Σ α : Fin (Kc c), ((k : Fin (deg c)) → Fin (nc c α k)) × Fin (mc c α))
              (h : αs = x.1),
              (⟨αs, (h.symm ▸ x.2.1, h.symm ▸ x.2.2)⟩ :
                Σ α : Fin (Kc c), ((k : Fin (deg c)) → Fin (nc c α k)) × Fin (mc c α)) = x := by
            rintro c αs ⟨β, f, g⟩ h; dsimp only at h; subst h; rfl
          have hs2_eq : restrictSpin (Finset.union_subset (hCellSub e.1.1) (hCellSub e.1.2)) t =
              fun (x : ↥(cell e.1.1 ∪ cell e.1.2)) => if hx : (x : Site) ∈ cell e.1.1 then
                (ec e.1.1).symm ⟨(ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).1,
                  (hsec.1.symm ▸ (ec e.1.1 (restrictSpin (hCellSub e.1.1) t)).2.1,
                   hsec.1.symm ▸ (ec e.1.1 (restrictSpin (hCellSub e.1.1) t)).2.2)⟩ ⟨x.1, hx⟩
                else (ec e.1.2).symm ⟨(ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).1,
                  (hsec.2.symm ▸ (ec e.1.2 (restrictSpin (hCellSub e.1.2) t)).2.1,
                   hsec.2.symm ▸ (ec e.1.2 (restrictSpin (hCellSub e.1.2) t)).2.2)⟩
                  ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩ := by
            have he1 := haux_sig e.1.1 _ _ hsec.1
            have he2 := haux_sig e.1.2 _ _ hsec.2
            funext ⟨x, hx⟩; by_cases hc1 : x ∈ cell e.1.1
            · simp only [restrictSpin, hc1, ↓reduceDIte, he1, Equiv.symm_apply_apply]
            · simp only [restrictSpin, hc1, ↓reduceDIte, he2, Equiv.symm_apply_apply]
          rw [hs1_eq, hs2_eq]
          dsimp only at hme
          rw [hme]
          by_cases hcond : (∀ k ≠ j₁Of e, (ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).2.1 k =
                (hsec.1.symm ▸ (ec e.1.1 (restrictSpin (hCellSub e.1.1) t)).2.1) k) ∧
              (ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).2.2 = hsec.1.symm ▸ (ec e.1.1 (restrictSpin (hCellSub e.1.1) t)).2.2 ∧
              (∀ k ≠ j₂Of e, (ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).2.1 k =
                (hsec.2.symm ▸ (ec e.1.2 (restrictSpin (hCellSub e.1.2) t)).2.1) k) ∧
              (ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).2.2 = hsec.2.symm ▸ (ec e.1.2 (restrictSpin (hCellSub e.1.2) t)).2.2
          · rw [if_pos hcond, dif_pos ⟨hall_sec, hOutC, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2⟩]
          · rw [if_neg hcond, dif_neg (by rintro ⟨_, _, a1, a2, a3, a4⟩; exact hcond ⟨a1, a2, a3, a4⟩)]
        · -- `¬ hsec`: either `e.1.1` or `e.1.2` changes sector, so the entry is `0`!
          rw [dif_neg (by rintro ⟨hα, _⟩; exact hsec ⟨hα e.1.1, hα e.1.2⟩)]
          -- Prove the off-sector entry of `UE * E_loc * UEᴴ` is 0 using `hUc_A`!
          have hne12 := hedge_ne e.1 e.2
          have hdisj12 := hCellDisj _ _ hne12
          let eU : SpinBasis (cell e.1.1 ∪ cell e.1.2) d ≃ SpinBasis (cell e.1.1) d × SpinBasis (cell e.1.2) d :=
            { toFun := fun s => (restrictSpin Finset.subset_union_left s, restrictSpin Finset.subset_union_right s)
              invFun := fun p x => if hx : (x : Site) ∈ cell e.1.1 then p.1 ⟨x.1, hx⟩
                else p.2 ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
              left_inv := fun s => funext fun ⟨x, hx⟩ => by by_cases hc : x ∈ cell e.1.1 <;> simp [restrictSpin, hc]
              right_inv := fun ⟨a, b'⟩ => Prod.ext
                (funext fun ⟨x, hx⟩ => by simp [restrictSpin, hx])
                (funext fun ⟨x, hx⟩ => by have hnc : x ∉ cell e.1.1 := Finset.disjoint_right.mp hdisj12 hx; simp [restrictSpin, hnc]) }
          let UE := embedSpinOp (Finset.subset_union_left : cell e.1.1 ⊆ cell e.1.1 ∪ cell e.1.2) (Uc e.1.1) *
                    embedSpinOp (Finset.subset_union_right : cell e.1.2 ⊆ cell e.1.1 ∪ cell e.1.2) (Uc e.1.2)
          have hUE_apply : ∀ a b : SpinBasis (cell e.1.1 ∪ cell e.1.2) d,
              UE a b = Uc e.1.1 (eU a).1 (eU b).1 * Uc e.1.2 (eU a).2 (eU b).2 := by
            intro a b; simp only [UE, Matrix.mul_apply]
            let m₀ := eU.symm ((eU b).1, (eU a).2)
            rw [Finset.sum_eq_single m₀]
            · have h1 : ∀ x : ↥(cell e.1.1 ∪ cell e.1.2), (x : Site) ∉ cell e.1.1 → a x = m₀ x := fun ⟨x, hx⟩ hnc => by
                simp [m₀, eU, restrictSpin, hnc]
              have h2 : ∀ x : ↥(cell e.1.1 ∪ cell e.1.2), (x : Site) ∉ cell e.1.2 → m₀ x = b x := fun ⟨x, hx⟩ hnc2 => by
                have hc1 : x ∈ cell e.1.1 := (Finset.mem_union.mp hx).resolve_right hnc2
                simp [m₀, eU, restrictSpin, hc1]
              have hr1 : restrictSpin Finset.subset_union_left m₀ = (eU b).1 := funext fun ⟨x, hx⟩ => by simp [m₀, eU, restrictSpin, hx]
              have hr2 : restrictSpin Finset.subset_union_right m₀ = (eU a).2 := funext fun ⟨x, hx⟩ => by
                have hnc : x ∉ cell e.1.1 := Finset.disjoint_right.mp hdisj12 hx; simp [m₀, eU, restrictSpin, hnc]
              simp only [embedSpinOp]; rw [if_pos h1, if_pos h2, hr1, hr2]; rfl
            · intro γ _ hne
              have hex : ∃ x : ↥(cell e.1.1 ∪ cell e.1.2), γ x ≠ m₀ x := by
                by_contra h; push Not at h; exact hne (funext h)
              obtain ⟨⟨x, hx⟩, hxe⟩ := hex
              by_cases hc1 : x ∈ cell e.1.1
              · have hnc2 : x ∉ cell e.1.2 := Finset.disjoint_left.mp hdisj12 hc1
                have hnot : ¬ ∀ y : ↥(cell e.1.1 ∪ cell e.1.2), (y : Site) ∉ cell e.1.2 → γ y = b y := fun hall =>
                  hxe ((hall ⟨x, hx⟩ hnc2).trans (by simp [m₀, eU, restrictSpin, hc1]))
                simp only [embedSpinOp]; rw [if_neg hnot, mul_zero]
              · have hnot : ¬ ∀ y : ↥(cell e.1.1 ∪ cell e.1.2), (y : Site) ∉ cell e.1.1 → a y = γ y := fun hall =>
                  hxe ((hall ⟨x, hx⟩ hc1).symm.trans (by simp [m₀, eU, restrictSpin, hc1]))
                simp only [embedSpinOp]; rw [if_neg hnot, zero_mul]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          have hUE_expand :
              (UE * restrictSpinOp (D := cell e.1.1 ∪ cell e.1.2) hd (E_op e) * UEᴴ)
                (restrictSpin (Finset.union_subset (hCellSub e.1.1) (hCellSub e.1.2)) s)
                (restrictSpin (Finset.union_subset (hCellSub e.1.1) (hCellSub e.1.2)) t) =
              ∑ x₂ : SpinBasis (cell e.1.1) d, ∑ ξ₂ : SpinBasis (cell e.1.2) d,
                ∑ x₁ : SpinBasis (cell e.1.1) d, ∑ ξ₁ : SpinBasis (cell e.1.2) d,
                  Uc e.1.1 (restrictSpin (hCellSub e.1.1) s) x₁ *
                  Uc e.1.2 (restrictSpin (hCellSub e.1.2) s) ξ₁ *
                  restrictSpinOp (D := cell e.1.1 ∪ cell e.1.2) hd (E_op e) (eU.symm (x₁, ξ₁)) (eU.symm (x₂, ξ₂)) *
                  (star (Uc e.1.1 (restrictSpin (hCellSub e.1.1) t) x₂) *
                   star (Uc e.1.2 (restrictSpin (hCellSub e.1.2) t) ξ₂)) := by
            rw [Matrix.mul_apply, ← Equiv.sum_comp eU.symm, Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro x₂ _
            apply Finset.sum_congr rfl; intro ξ₂ _
            rw [Matrix.mul_apply, ← Equiv.sum_comp eU.symm, Fintype.sum_prod_type, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro x₁ _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro ξ₁ _
            rw [Matrix.conjTranspose_apply, hUE_apply, hUE_apply, star_mul']
            have h1 : eU (eU.symm (x₁, ξ₁)) = (x₁, ξ₁) := eU.apply_symm_apply _
            have h2 : eU (eU.symm (x₂, ξ₂)) = (x₂, ξ₂) := eU.apply_symm_apply _
            have hr1 : eU (restrictSpin (Finset.union_subset (hCellSub e.1.1) (hCellSub e.1.2)) s) =
                (restrictSpin (hCellSub e.1.1) s, restrictSpin (hCellSub e.1.2) s) := rfl
            have hr2 : eU (restrictSpin (Finset.union_subset (hCellSub e.1.1) (hCellSub e.1.2)) t) =
                (restrictSpin (hCellSub e.1.1) t, restrictSpin (hCellSub e.1.2) t) := rfl
            rw [h1, h2, hr1, hr2]
          by_cases h1 : (ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).1 = (ec e.1.1 (restrictSpin (hCellSub e.1.1) t)).1
          · have h2 : (ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).1 ≠ (ec e.1.2 (restrictSpin (hCellSub e.1.2) t)).1 :=
              fun h2 => hsec ⟨h1, h2⟩
            -- Expand with `Uc e.1.2 * coeffE e.1.2 * (Uc e.1.2)ᴴ = 0` since `α₂(s) ≠ α₂(t)`!
            let e_inc2 : Inc e.1.2 := ⟨e.1, e.2, Or.inr rfl⟩
            change (UE * restrictSpinOp (D := cell e.1.1 ∪ cell e.1.2) hd (E_op e) * UEᴴ) _ _ = 0
            rw [hUE_expand]
            -- Group inner sum over `(ξ₁, ξ₂)` for each `(x₁, x₂)`!
            have hgroup : ∀ (x₁ x₂ : SpinBasis (cell e.1.1) d),
                ∑ ξ₁ : SpinBasis (cell e.1.2) d, ∑ ξ₂ : SpinBasis (cell e.1.2) d,
                  Uc e.1.2 (restrictSpin (hCellSub e.1.2) s) ξ₁ *
                    restrictSpinOp (D := cell e.1.1 ∪ cell e.1.2) hd (E_op e) (eU.symm (x₁, ξ₁)) (eU.symm (x₂, ξ₂)) *
                    star (Uc e.1.2 (restrictSpin (hCellSub e.1.2) t) ξ₂) = 0 := by
              intro x₁ x₂
              have hmem : coeffE e.1.2 e_inc2 (cast (by simp [otherEnd, e_inc2, hne12]) x₁)
                  (cast (by simp [otherEnd, e_inc2, hne12]) x₂) ∈ 𝒜 e.1.2 (j₂Of e) := by
                have heq : incEquiv e.1.2 (j₂Of e) = e_inc2 := (incEquiv e.1.2).apply_symm_apply e_inc2
                simp only [𝒜]; apply StarAlgebra.subset_adjoin ℂ _; rw [heq]; exact ⟨(_, _), rfl⟩
              obtain ⟨M, hM⟩ := hUc_A e.1.2 (j₂Of e) _ hmem
              have h0 := hM _ _ (ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).2.1
                (ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).2.2
                (ec e.1.2 (restrictSpin (hCellSub e.1.2) t)).2.1
                (ec e.1.2 (restrictSpin (hCellSub e.1.2) t)).2.2
              simp only [Prod.mk.eta, Sigma.eta, Equiv.symm_apply_apply, dif_neg h2] at h0
              rw [← h0]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro ξ₁ _
              apply Finset.sum_congr rfl; intro ξ₂ _
              congr 2
              have hcast_basis : ∀ {S₁ S₂ : Finset Site} (hS : S₁ = S₂) (f : SpinBasis S₁ d) (x : Site)
                  (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂),
                  cast (congrArg (fun S => SpinBasis S d) hS) f ⟨x, hx₂⟩ = f ⟨x, hx₁⟩ := by
                rintro S₁ _ rfl f x hx₁ hx₂; rfl
              simp only [coeffE, E_loc, restrictSpinOp]
              congr 1 <;> (
                funext x; by_cases hxc : (x : Site) ∈ cell e.1.1 ∪ cell e.1.2
                · have hx2 : (x : Site) ∈ cell e.1.2 ∪ cell (otherEnd e.1.2 e_inc2) := by rwa [hcell_union_eq e.1.2 e_inc2]
                  simp only [mergeSpin, hxc, hx2, ↓reduceDIte, eU, Equiv.coe_fn_symm_mk, mergePair]
                  by_cases hc1 : (x : Site) ∈ cell e.1.1
                  · have hnc2 : (x : Site) ∉ cell e.1.2 := Finset.disjoint_left.mp hdisj12 hc1
                    simp only [hc1, hnc2, ↓reduceDIte]
                    exact (hcast_basis (by simp [otherEnd, e_inc2, hne12]) _ x.1 hc1 _).symm
                  · have hc2 : (x : Site) ∈ cell e.1.2 := (Finset.mem_union.mp hxc).resolve_left hc1
                    simp [hc1, hc2]
                · have hnx2 : (x : Site) ∉ cell e.1.2 ∪ cell (otherEnd e.1.2 e_inc2) := by rwa [hcell_union_eq e.1.2 e_inc2]
                  simp [mergeSpin, hxc, hnx2])
            calc _ = ∑ x₂, ∑ x₁, Uc e.1.1 (restrictSpin (hCellSub e.1.1) s) x₁ *
                    star (Uc e.1.1 (restrictSpin (hCellSub e.1.1) t) x₂) *
                    (∑ ξ₁, ∑ ξ₂, Uc e.1.2 (restrictSpin (hCellSub e.1.2) s) ξ₁ *
                      restrictSpinOp (D := cell e.1.1 ∪ cell e.1.2) hd (E_op e) (eU.symm (x₁, ξ₁)) (eU.symm (x₂, ξ₂)) *
                      star (Uc e.1.2 (restrictSpin (hCellSub e.1.2) t) ξ₂)) := by
                    apply Finset.sum_congr rfl; intro x₂ _
                    rw [Finset.sum_comm]
                    apply Finset.sum_congr rfl; intro x₁ _
                    rw [Finset.sum_comm, Finset.mul_sum]
                    apply Finset.sum_congr rfl; intro ξ₁ _
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl; intro ξ₂ _
                    ring
              _ = 0 := by
                    rw [Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₁ _ => by rw [hgroup x₁ x₂, mul_zero]]
                    simp only [Finset.sum_const_zero]
          · -- `h1 : α₁(s) ≠ α₁(t)` — symmetric argument with `Uc e.1.1 * coeffE e.1.1 * (Uc e.1.1)ᴴ = 0`!
            let e_inc1 : Inc e.1.1 := ⟨e.1, e.2, Or.inl rfl⟩
            change (UE * restrictSpinOp (D := cell e.1.1 ∪ cell e.1.2) hd (E_op e) * UEᴴ) _ _ = 0
            rw [hUE_expand]
            have hgroup : ∀ (ξ₁ ξ₂ : SpinBasis (cell e.1.2) d),
                ∑ x₁ : SpinBasis (cell e.1.1) d, ∑ x₂ : SpinBasis (cell e.1.1) d,
                  Uc e.1.1 (restrictSpin (hCellSub e.1.1) s) x₁ *
                    restrictSpinOp (D := cell e.1.1 ∪ cell e.1.2) hd (E_op e) (eU.symm (x₁, ξ₁)) (eU.symm (x₂, ξ₂)) *
                    star (Uc e.1.1 (restrictSpin (hCellSub e.1.1) t) x₂) = 0 := by
              intro ξ₁ ξ₂
              have hmem : coeffE e.1.1 e_inc1 (cast (by simp [otherEnd, e_inc1]) ξ₁)
                  (cast (by simp [otherEnd, e_inc1]) ξ₂) ∈ 𝒜 e.1.1 (j₁Of e) := by
                have heq : incEquiv e.1.1 (j₁Of e) = e_inc1 := (incEquiv e.1.1).apply_symm_apply e_inc1
                simp only [𝒜]; apply StarAlgebra.subset_adjoin ℂ _; rw [heq]; exact ⟨(_, _), rfl⟩
              obtain ⟨M, hM⟩ := hUc_A e.1.1 (j₁Of e) _ hmem
              have h0 := hM _ _ (ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).2.1
                (ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).2.2
                (ec e.1.1 (restrictSpin (hCellSub e.1.1) t)).2.1
                (ec e.1.1 (restrictSpin (hCellSub e.1.1) t)).2.2
              simp only [Prod.mk.eta, Sigma.eta, Equiv.symm_apply_apply, dif_neg h1] at h0
              rw [← h0]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro x₁ _
              apply Finset.sum_congr rfl; intro x₂ _
              congr 2
              have hcast_basis : ∀ {S₁ S₂ : Finset Site} (hS : S₁ = S₂) (f : SpinBasis S₁ d) (x : Site)
                  (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂),
                  cast (congrArg (fun S => SpinBasis S d) hS) f ⟨x, hx₂⟩ = f ⟨x, hx₁⟩ := by
                rintro S₁ _ rfl f x hx₁ hx₂; rfl
              simp only [coeffE, E_loc, restrictSpinOp]
              congr 1 <;> (
                funext x; by_cases hxc : (x : Site) ∈ cell e.1.1 ∪ cell e.1.2
                · have hx1 : (x : Site) ∈ cell e.1.1 ∪ cell (otherEnd e.1.1 e_inc1) := by rwa [hcell_union_eq e.1.1 e_inc1]
                  simp only [mergeSpin, hxc, hx1, ↓reduceDIte, eU, Equiv.coe_fn_symm_mk, mergePair]
                  by_cases hc1 : (x : Site) ∈ cell e.1.1
                  · simp [hc1]
                  · have hc2 : (x : Site) ∈ cell e.1.2 := (Finset.mem_union.mp hxc).resolve_left hc1
                    simp only [hc1, ↓reduceDIte]
                    exact (hcast_basis (by simp [otherEnd, e_inc1]) _ x.1 hc2 _).symm
                · have hnx1 : (x : Site) ∉ cell e.1.1 ∪ cell (otherEnd e.1.1 e_inc1) := by rwa [hcell_union_eq e.1.1 e_inc1]
                  simp [mergeSpin, hxc, hnx1])
            calc _ = ∑ ξ₂, ∑ ξ₁, Uc e.1.2 (restrictSpin (hCellSub e.1.2) s) ξ₁ *
                    star (Uc e.1.2 (restrictSpin (hCellSub e.1.2) t) ξ₂) *
                    (∑ x₁, ∑ x₂, Uc e.1.1 (restrictSpin (hCellSub e.1.1) s) x₁ *
                      restrictSpinOp (D := cell e.1.1 ∪ cell e.1.2) hd (E_op e) (eU.symm (x₁, ξ₁)) (eU.symm (x₂, ξ₂)) *
                      star (Uc e.1.1 (restrictSpin (hCellSub e.1.1) t) x₂)) := by
                    rw [Finset.sum_comm]
                    apply Finset.sum_congr rfl; intro ξ₂ _
                    rw [Finset.sum_congr rfl fun x₂ _ => Finset.sum_comm]
                    rw [Finset.sum_comm]
                    apply Finset.sum_congr rfl; intro ξ₁ _
                    rw [Finset.sum_comm, Finset.mul_sum]
                    apply Finset.sum_congr rfl; intro x₁ _
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl; intro x₂ _
                    ring
              _ = 0 := by
                    rw [Finset.sum_congr rfl fun ξ₂ _ => Finset.sum_congr rfl fun ξ₁ _ => by rw [hgroup ξ₁ ξ₂, mul_zero]]
                    simp only [Finset.sum_const_zero]
      · rw [if_neg hOut, dif_neg (by rintro ⟨_, h2, _⟩; exact hOut (hOut_iff.mpr h2))]
    -- Step 3: Induction over nodup `l : List {e // e ∈ edges}` for `∏_{e ∈ l} (U_glob E_op e U_globᴴ)`!
    have haux_choose : ∀ (c₁ c₂ : Fin q × Fin q) (hc : c₁ = c₂)
        (f : (c : Fin q × Fin q) → SpinBasis (cell c) d)
        (x : Site) (hx1 : x ∈ cell c₁) (hx2 : x ∈ cell c₂),
        f c₁ ⟨x, hx1⟩ = f c₂ ⟨x, hx2⟩ := by rintro c₁ _ rfl f x hx1 hx2; rfl
    have hE_prod : ∀ (l : List {e // e ∈ edges}), l.Nodup → ∀ (s t : SpinBasis Λ d),
        (l.foldr (fun e acc => (U_glob * E_op e * U_globᴴ) * acc) 1) s t =
          if h : ∃ hα : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) t)).1,
                 (∀ c, (ec c (restrictSpin (hCellSub c) s)).2.2 =
                   (hα c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.2) ∧
                 (∀ c (j : Fin (deg c)), (⟨(incEquiv c j).1, (incEquiv c j).2.1⟩ : {e // e ∈ edges}) ∉ l →
                   (ec c (restrictSpin (hCellSub c) s)).2.1 j =
                     ((hα c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.1) j) then
            (l.map fun e =>
              ME e (ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).1 (ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).1
                ((ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).2.1 (j₁Of e),
                 (ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).2.1 (j₂Of e))
                (((h.choose e.1.1).symm ▸ (ec e.1.1 (restrictSpin (hCellSub e.1.1) t)).2.1) (j₁Of e),
                 ((h.choose e.1.2).symm ▸ (ec e.1.2 (restrictSpin (hCellSub e.1.2) t)).2.1) (j₂Of e))).prod
          else 0 := by
      intro l
      induction l with
      | nil =>
        intro _ s t
        simp only [List.foldr_nil, List.map_nil, List.prod_nil, List.not_mem_nil,
          not_false_eq_true, forall_const, Matrix.one_apply]
        by_cases hst : s = t
        · subst hst; rw [if_pos rfl, dif_pos ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩]
        · rw [if_neg hst]
          have hnot : ¬ (∃ hα : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) t)).1,
              (∀ c, (ec c (restrictSpin (hCellSub c) s)).2.2 =
                (hα c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.2) ∧
              (∀ c (j : Fin (deg c)), (ec c (restrictSpin (hCellSub c) s)).2.1 j =
                ((hα c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.1) j)) := by
            rintro ⟨hα, hg, hf⟩; apply hst; funext x
            have hx : (x : Site) ∈ Finset.univ.biUnion cell := hCellCover.symm ▸ x.2
            obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.mp hx
            have hcell_eq : restrictSpin (hCellSub c) s = restrictSpin (hCellSub c) t := by
              apply (ec c).injective
              have haux_eq : ∀ (u v : Σ α : Fin (Kc c), ((k : Fin (deg c)) → Fin (nc c α k)) × Fin (mc c α))
                  (h1 : u.1 = v.1), u.2.2 = h1.symm ▸ v.2.2 → (∀ j, u.2.1 j = (h1.symm ▸ v.2.1) j) → u = v := by
                rintro ⟨α1, f1, g1⟩ ⟨α2, f2, g2⟩ h1 h2 h3
                dsimp only at h1; subst h1; dsimp only at h2 h3
                rw [h2, funext h3]
              exact haux_eq _ _ (hα c) (hg c) (hf c)
            exact congrFun hcell_eq ⟨x.1, hxc⟩
          rw [dif_neg hnot]
      | cons e es ih =>
        intro hnod s t
        obtain ⟨he_not, hes_nod⟩ := List.nodup_cons.mp hnod
        rw [List.foldr_cons, Matrix.mul_apply]
        by_cases hα : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) t)).1
        · let fγ : (c : Fin q × Fin q) → (k : Fin (deg c)) → Fin (nc c (ec c (restrictSpin (hCellSub c) s)).1 k) :=
            fun c k =>
              if (incEquiv c k).1 = e.1 then ((hα c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.1) k
              else (ec c (restrictSpin (hCellSub c) s)).2.1 k
          let γ₀ : SpinBasis Λ d := fun x =>
            have hex : ∃ c, (x : Site) ∈ cell c := by
              have hx : (x : Site) ∈ Finset.univ.biUnion cell := hCellCover.symm ▸ x.2
              obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.mp hx; exact ⟨c, hxc⟩
            (ec (Classical.choose hex)).symm
              ⟨(ec (Classical.choose hex) (restrictSpin (hCellSub (Classical.choose hex)) s)).1,
               (fγ (Classical.choose hex), (ec (Classical.choose hex) (restrictSpin (hCellSub (Classical.choose hex)) s)).2.2)⟩
              ⟨x.1, Classical.choose_spec hex⟩
          have hγ₀_ec : ∀ c, ec c (restrictSpin (hCellSub c) γ₀) =
              ⟨(ec c (restrictSpin (hCellSub c) s)).1, (fγ c, (ec c (restrictSpin (hCellSub c) s)).2.2)⟩ := by
            intro c
            have hr : restrictSpin (hCellSub c) γ₀ =
                (ec c).symm ⟨(ec c (restrictSpin (hCellSub c) s)).1, (fγ c, (ec c (restrictSpin (hCellSub c) s)).2.2)⟩ := by
              funext ⟨x, hxc⟩
              simp only [restrictSpin, γ₀]
              have hex : ∃ c', x ∈ cell c' := ⟨c, hxc⟩
              have hch : Classical.choose hex = c := by
                by_contra hne; exact (Finset.disjoint_left.mp (hCellDisj _ _ hne)) (Classical.choose_spec hex) hxc
              exact haux_choose _ c hch (fun c' => (ec c').symm
                ⟨(ec c' (restrictSpin (hCellSub c') s)).1, (fγ c', (ec c' (restrictSpin (hCellSub c') s)).2.2)⟩)
                x _ hxc
            rw [hr, Equiv.apply_symm_apply]
          rw [Finset.sum_eq_single γ₀]
          · rw [hE_single e s γ₀, ih hes_nod γ₀ t]
            have hα_sγ : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) γ₀)).1 :=
              fun c => by rw [hγ₀_ec c]
            have haux_γ : ∀ (c : Fin q × Fin q)
                (u v : Σ β : Fin (Kc c), ((k : Fin (deg c)) → Fin (nc c β k)) × Fin (mc c β))
                (huv : u = v) (h1 : v.1 = u.1),
                (h1.symm ▸ u.2.1) = v.2.1 ∧ (h1.symm ▸ u.2.2) = v.2.2 := by
              rintro c u _ rfl _; exact ⟨rfl, rfl⟩
            have h1_ok : ∃ hα1 : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) γ₀)).1,
                (∀ c, c ≠ e.1.1 → c ≠ e.1.2 → restrictSpin (hCellSub c) s = restrictSpin (hCellSub c) γ₀) ∧
                (∀ k ≠ j₁Of e, (ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).2.1 k =
                  ((hα1 e.1.1).symm ▸ (ec e.1.1 (restrictSpin (hCellSub e.1.1) γ₀)).2.1) k) ∧
                ((ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).2.2 =
                  (hα1 e.1.1).symm ▸ (ec e.1.1 (restrictSpin (hCellSub e.1.1) γ₀)).2.2) ∧
                (∀ k ≠ j₂Of e, (ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).2.1 k =
                  ((hα1 e.1.2).symm ▸ (ec e.1.2 (restrictSpin (hCellSub e.1.2) γ₀)).2.1) k) ∧
                ((ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).2.2 =
                  (hα1 e.1.2).symm ▸ (ec e.1.2 (restrictSpin (hCellSub e.1.2) γ₀)).2.2) := by
              refine ⟨hα_sγ, fun c h1 h2 => ?_, ?_, ?_, ?_, ?_⟩
              · apply (ec c).injective; rw [hγ₀_ec c]
                have hfeq : fγ c = (ec c (restrictSpin (hCellSub c) s)).2.1 := funext fun k => by
                  have hne_e : (incEquiv c k).1 ≠ e.1 := fun heq => by
                    rcases (incEquiv c k).2.2 with h | h <;> rw [heq] at h <;> [exact h1 h.symm; exact h2 h.symm]
                  simp [fγ, hne_e]
                rw [hfeq]
              · intro k hk
                rw [(haux_γ e.1.1 _ _ (hγ₀_ec e.1.1) (hα_sγ e.1.1)).1]
                have hne_e : (incEquiv e.1.1 k).1 ≠ e.1 := fun heq => hk (by
                  apply (incEquiv e.1.1).injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext heq)
                simp [fγ, hne_e]
              · exact ((haux_γ e.1.1 _ _ (hγ₀_ec e.1.1) (hα_sγ e.1.1)).2).symm
              · intro k hk
                rw [(haux_γ e.1.2 _ _ (hγ₀_ec e.1.2) (hα_sγ e.1.2)).1]
                have hne_e : (incEquiv e.1.2 k).1 ≠ e.1 := fun heq => hk (by
                  apply (incEquiv e.1.2).injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext heq)
                simp [fγ, hne_e]
              · exact ((haux_γ e.1.2 _ _ (hγ₀_ec e.1.2) (hα_sγ e.1.2)).2).symm
            rw [dif_pos h1_ok]
            have haux_γt : ∀ (c : Fin q × Fin q)
                (u v : Σ β : Fin (Kc c), ((k : Fin (deg c)) → Fin (nc c β k)) × Fin (mc c β))
                (huv : u = v) (αt : Fin (Kc c)) (hu : u.1 = αt) (hv : v.1 = αt)
                (ft : (k : Fin (deg c)) → Fin (nc c αt k)) (gt : Fin (mc c αt)),
                (u.2.2 = hu.symm ▸ gt ↔ v.2.2 = hv.symm ▸ gt) ∧
                (∀ j, u.2.1 j = (hu.symm ▸ ft) j ↔ v.2.1 j = (hv.symm ▸ ft) j) := by
              rintro c u _ rfl αt hu _ ft gt; exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
            have hcond_iff :
                (∃ hα2 : ∀ c, (ec c (restrictSpin (hCellSub c) γ₀)).1 = (ec c (restrictSpin (hCellSub c) t)).1,
                 (∀ c, (ec c (restrictSpin (hCellSub c) γ₀)).2.2 =
                   (hα2 c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.2) ∧
                 (∀ c (j : Fin (deg c)), (⟨(incEquiv c j).1, (incEquiv c j).2.1⟩ : {e // e ∈ edges}) ∉ es →
                   (ec c (restrictSpin (hCellSub c) γ₀)).2.1 j =
                     ((hα2 c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.1) j)) ↔
                (∃ hα3 : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) t)).1,
                 (∀ c, (ec c (restrictSpin (hCellSub c) s)).2.2 =
                   (hα3 c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.2) ∧
                 (∀ c (j : Fin (deg c)), (⟨(incEquiv c j).1, (incEquiv c j).2.1⟩ : {e // e ∈ edges}) ∉ e :: es →
                   (ec c (restrictSpin (hCellSub c) s)).2.1 j =
                     ((hα3 c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.1) j)) := by
              constructor
              · rintro ⟨hα2, hg, hf⟩
                refine ⟨hα, fun c => (haux_γt c _ _ (hγ₀_ec c) _ (hα2 c) (hα c)
                  (ec c (restrictSpin (hCellSub c) t)).2.1 (ec c (restrictSpin (hCellSub c) t)).2.2).1.mp (hg c),
                  fun c j hj => ?_⟩
                have hne_e : (incEquiv c j).1 ≠ e.1 := fun heq => hj (by
                  have : (⟨(incEquiv c j).1, (incEquiv c j).2.1⟩ : {e // e ∈ edges}) = e := Subtype.ext heq
                  rw [this]; exact List.mem_cons_self ..)
                have h1 := ((haux_γt c _ _ (hγ₀_ec c) _ (hα2 c) (hα c)
                  (ec c (restrictSpin (hCellSub c) t)).2.1 (ec c (restrictSpin (hCellSub c) t)).2.2).2 j).mp
                  (hf c j (fun h => hj (List.mem_cons_of_mem e h)))
                simpa [fγ, hne_e] using h1
              · rintro ⟨hα3, hg, hf⟩
                have hα2 : ∀ c, (ec c (restrictSpin (hCellSub c) γ₀)).1 = (ec c (restrictSpin (hCellSub c) t)).1 :=
                  fun c => by rw [hγ₀_ec c]; exact hα3 c
                refine ⟨hα2, fun c => (haux_γt c _ _ (hγ₀_ec c) _ (hα2 c) (hα3 c)
                  (ec c (restrictSpin (hCellSub c) t)).2.1 (ec c (restrictSpin (hCellSub c) t)).2.2).1.mpr (hg c),
                  fun c j hj => ?_⟩
                rw [(haux_γt c _ _ (hγ₀_ec c) _ (hα2 c) (hα3 c)
                  (ec c (restrictSpin (hCellSub c) t)).2.1 (ec c (restrictSpin (hCellSub c) t)).2.2).2 j]
                by_cases heq : (incEquiv c j).1 = e.1
                · simp [fγ, heq]
                · simp only [fγ, heq, ↓reduceIte]
                  exact hf c j (by
                    intro hm; rcases List.mem_cons.mp hm with hm | hm
                    · exact heq (congrArg Subtype.val hm)
                    · exact hj hm)
            by_cases hgoal : ∃ hα3 : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) t)).1,
                (∀ c, (ec c (restrictSpin (hCellSub c) s)).2.2 =
                  (hα3 c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.2) ∧
                (∀ c (j : Fin (deg c)), (⟨(incEquiv c j).1, (incEquiv c j).2.1⟩ : {e // e ∈ edges}) ∉ e :: es →
                  (ec c (restrictSpin (hCellSub c) s)).2.1 j =
                    ((hα3 c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.1) j)
            · rw [dif_pos (hcond_iff.mpr hgoal), dif_pos hgoal, List.map_cons, List.prod_cons]
              congr 1
              · congr 1; apply Prod.ext
                · rw [(haux_γ e.1.1 _ _ (hγ₀_ec e.1.1) (hα_sγ e.1.1)).1]; simp [fγ, j₁Of]
                · rw [(haux_γ e.1.2 _ _ (hγ₀_ec e.1.2) (hα_sγ e.1.2)).1]; simp [fγ, j₂Of]
              · apply congrArg List.prod
                apply List.map_congr_left; intro e' he'
                have hne_e : e'.1 ≠ e.1 := fun h => he_not (Subtype.ext h ▸ he')
                have hj1 : (incEquiv e'.1.1 (j₁Of e')).1 ≠ e.1 := by simpa [j₁Of] using hne_e
                have hj2 : (incEquiv e'.1.2 (j₂Of e')).1 ≠ e.1 := by simpa [j₂Of] using hne_e
                have haux_ME_γ : ∀ (u₁ v₁ : Σ β : Fin (Kc e'.1.1), ((k : Fin (deg e'.1.1)) → Fin (nc e'.1.1 β k)) × Fin (mc e'.1.1 β))
                    (u₂ v₂ : Σ β : Fin (Kc e'.1.2), ((k : Fin (deg e'.1.2)) → Fin (nc e'.1.2 β k)) × Fin (mc e'.1.2 β))
                    (h1 : u₁ = v₁) (h2 : u₂ = v₂)
                    (ht1 : u₁.1 = (ec e'.1.1 (restrictSpin (hCellSub e'.1.1) t)).1)
                    (ht2 : u₂.1 = (ec e'.1.2 (restrictSpin (hCellSub e'.1.2) t)).1)
                    (hv1 : v₁.1 = (ec e'.1.1 (restrictSpin (hCellSub e'.1.1) t)).1)
                    (hv2 : v₂.1 = (ec e'.1.2 (restrictSpin (hCellSub e'.1.2) t)).1),
                    ME e' u₁.1 u₂.1 (u₁.2.1 (j₁Of e'), u₂.2.1 (j₂Of e'))
                      ((ht1.symm ▸ (ec e'.1.1 (restrictSpin (hCellSub e'.1.1) t)).2.1) (j₁Of e'),
                       (ht2.symm ▸ (ec e'.1.2 (restrictSpin (hCellSub e'.1.2) t)).2.1) (j₂Of e')) =
                    ME e' v₁.1 v₂.1 (v₁.2.1 (j₁Of e'), v₂.2.1 (j₂Of e'))
                      ((hv1.symm ▸ (ec e'.1.1 (restrictSpin (hCellSub e'.1.1) t)).2.1) (j₁Of e'),
                       (hv2.symm ▸ (ec e'.1.2 (restrictSpin (hCellSub e'.1.2) t)).2.1) (j₂Of e')) := by
                  rintro _ _ _ _ rfl rfl _ _ _ _; rfl
                rw [haux_ME_γ _ _ _ _ (hγ₀_ec e'.1.1) (hγ₀_ec e'.1.2)
                  (by rw [hγ₀_ec e'.1.1]; exact hα e'.1.1) (by rw [hγ₀_ec e'.1.2]; exact hα e'.1.2)
                  (hα e'.1.1) (hα e'.1.2)]
                simp only [fγ, hj1, hj2, ↓reduceIte]
            · rw [dif_neg (mt hcond_iff.mp hgoal), dif_neg hgoal, mul_zero]
          · intro γ _ hne
            rw [hE_single e s γ, ih hes_nod γ t]
            by_cases h1 : ∃ hα1 : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) γ)).1,
                (∀ c, c ≠ e.1.1 → c ≠ e.1.2 → restrictSpin (hCellSub c) s = restrictSpin (hCellSub c) γ) ∧
                (∀ k ≠ j₁Of e, (ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).2.1 k =
                  ((hα1 e.1.1).symm ▸ (ec e.1.1 (restrictSpin (hCellSub e.1.1) γ)).2.1) k) ∧
                ((ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).2.2 =
                  (hα1 e.1.1).symm ▸ (ec e.1.1 (restrictSpin (hCellSub e.1.1) γ)).2.2) ∧
                (∀ k ≠ j₂Of e, (ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).2.1 k =
                  ((hα1 e.1.2).symm ▸ (ec e.1.2 (restrictSpin (hCellSub e.1.2) γ)).2.1) k) ∧
                ((ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).2.2 =
                  (hα1 e.1.2).symm ▸ (ec e.1.2 (restrictSpin (hCellSub e.1.2) γ)).2.2)
            · obtain ⟨hα1, h1_out, h1_f1, h1_g1, h1_f2, h1_g2⟩ := h1
              have hnot2 : ¬ (∃ hα2 : ∀ c, (ec c (restrictSpin (hCellSub c) γ)).1 = (ec c (restrictSpin (hCellSub c) t)).1,
                  (∀ c, (ec c (restrictSpin (hCellSub c) γ)).2.2 =
                    (hα2 c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.2) ∧
                  (∀ c (j : Fin (deg c)), (⟨(incEquiv c j).1, (incEquiv c j).2.1⟩ : {e // e ∈ edges}) ∉ es →
                    (ec c (restrictSpin (hCellSub c) γ)).2.1 j =
                      ((hα2 c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.1) j)) := by
                rintro ⟨hα2, hg2, hf2⟩
                apply hne; funext x
                have hx : (x : Site) ∈ Finset.univ.biUnion cell := hCellCover.symm ▸ x.2
                obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.mp hx
                have hcell_eq : restrictSpin (hCellSub c) γ = restrictSpin (hCellSub c) γ₀ := by
                  apply (ec c).injective; rw [hγ₀_ec c]
                  have haux_c : ∀ (us uγ ut : Σ α : Fin (Kc c), ((k : Fin (deg c)) → Fin (nc c α k)) × Fin (mc c α))
                      (ha1 : us.1 = uγ.1) (ha2 : uγ.1 = ut.1),
                      us.2.2 = ha1.symm ▸ uγ.2.2 →
                      (∀ k, uγ.2.1 k = ha1 ▸ (if (incEquiv c k).1 = e.1 then ((ha1.trans ha2).symm ▸ ut.2.1) k else us.2.1 k)) →
                      uγ = ⟨us.1, (fun k => if (incEquiv c k).1 = e.1 then ((ha1.trans ha2).symm ▸ ut.2.1) k else us.2.1 k, us.2.2)⟩ := by
                    rintro ⟨αs, fs, gs⟩ ⟨αγ, fγ', gγ'⟩ ⟨αt, ft, gt⟩ ha1 ha2 hgg hff
                    dsimp only at ha1 ha2; subst ha1; subst ha2; dsimp only at hgg hff
                    rw [hgg, funext hff]
                  apply haux_c _ _ _ (hα1 c) (hα2 c)
                  · by_cases hc1 : c = e.1.1
                    · subst hc1; exact h1_g1
                    · by_cases hc2 : c = e.1.2
                      · subst hc2; exact h1_g2
                      · have haux_eq : ∀ (x y : SpinBasis (cell c) d) (h : x = y) (p : (ec c x).1 = (ec c y).1),
                            (ec c x).2.2 = p.symm ▸ (ec c y).2.2 := by rintro x _ rfl _; rfl
                        exact haux_eq _ _ (h1_out c hc1 hc2) (hα1 c)
                  · intro k
                    by_cases heq : (incEquiv c k).1 = e.1
                    · have hnot_es : (⟨(incEquiv c k).1, (incEquiv c k).2.1⟩ : {e // e ∈ edges}) ∉ es := by
                        have : (⟨(incEquiv c k).1, (incEquiv c k).2.1⟩ : {e // e ∈ edges}) = e := Subtype.ext heq
                        rw [this]; exact he_not
                      have hfk := hf2 c k hnot_es
                      rw [if_pos heq]
                      have haux_tr : ∀ (αs αγ αt : Fin (Kc c)) (p1 : αs = αγ) (p2 : αγ = αt)
                          (ft : (j : Fin (deg c)) → Fin (nc c αt j)),
                          (p2.symm ▸ ft) k = p1 ▸ (((p1.trans p2).symm ▸ ft) k) := by
                        rintro αs _ _ rfl rfl ft; rfl
                      exact hfk.trans (haux_tr _ _ _ (hα1 c) (hα2 c) _)
                    · rw [if_neg heq]
                      by_cases hc1 : c = e.1.1
                      · subst hc1
                        have hkj : k ≠ j₁Of e := fun h => heq (by rw [h]; simp [j₁Of])
                        have hk := h1_f1 k hkj
                        have haux_inv : ∀ (αs αγ : Fin (Kc e.1.1)) (p1 : αs = αγ)
                            (fs : (j : Fin (deg e.1.1)) → Fin (nc e.1.1 αs j))
                            (fγ' : (j : Fin (deg e.1.1)) → Fin (nc e.1.1 αγ j)),
                            fs k = (p1.symm ▸ fγ') k → fγ' k = p1 ▸ (fs k) := by
                          rintro αs _ rfl fs fγ' h; exact h.symm
                        exact haux_inv _ _ (hα1 e.1.1) _ _ hk
                      · by_cases hc2 : c = e.1.2
                        · subst hc2
                          have hkj : k ≠ j₂Of e := fun h => heq (by rw [h]; simp [j₂Of])
                          have hk := h1_f2 k hkj
                          have haux_inv : ∀ (αs αγ : Fin (Kc e.1.2)) (p1 : αs = αγ)
                              (fs : (j : Fin (deg e.1.2)) → Fin (nc e.1.2 αs j))
                              (fγ' : (j : Fin (deg e.1.2)) → Fin (nc e.1.2 αγ j)),
                              fs k = (p1.symm ▸ fγ') k → fγ' k = p1 ▸ (fs k) := by
                            rintro αs _ rfl fs fγ' h; exact h.symm
                          exact haux_inv _ _ (hα1 e.1.2) _ _ hk
                        · have haux_eq : ∀ (x y : SpinBasis (cell c) d) (h : x = y) (p : (ec c x).1 = (ec c y).1),
                              (ec c y).2.1 k = p ▸ (ec c x).2.1 k := by rintro x _ rfl _; rfl
                          exact haux_eq _ _ (h1_out c hc1 hc2) (hα1 c)
                exact congrFun hcell_eq ⟨x.1, hxc⟩
              rw [dif_neg hnot2, mul_zero]
            · rw [dif_neg h1, zero_mul]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · rw [dif_neg (by rintro ⟨h, _⟩; exact hα h)]
          apply Finset.sum_eq_zero; intro γ _
          rw [hE_single e s γ, ih hes_nod γ t]
          by_cases h1 : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) γ)).1
          · have h2 : ¬ ∀ c, (ec c (restrictSpin (hCellSub c) γ)).1 = (ec c (restrictSpin (hCellSub c) t)).1 :=
              fun h2 => hα fun c => (h1 c).trans (h2 c)
            conv_lhs => arg 2; rw [dif_neg (by rintro ⟨h, _⟩; exact h2 h)]
            rw [mul_zero]
          · rw [dif_neg (by rintro ⟨h, _⟩; exact h1 h), zero_mul]
    -- Finally multiply `hE_prod` and `hS_prod` to get `hUWU_entry`!
    intro s t
    rw [hUWU_fac]
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    by_cases hα : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) t)).1
    · rw [dif_pos hα]
      let γ₀ : SpinBasis Λ d := fun x =>
        have hex : ∃ c, (x : Site) ∈ cell c := by
          have hx : (x : Site) ∈ Finset.univ.biUnion cell := hCellCover.symm ▸ x.2
          obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.mp hx; exact ⟨c, hxc⟩
        (ec (Classical.choose hex)).symm
          ⟨(ec (Classical.choose hex) (restrictSpin (hCellSub (Classical.choose hex)) s)).1,
           ((hα (Classical.choose hex)).symm ▸ (ec (Classical.choose hex) (restrictSpin (hCellSub (Classical.choose hex)) t)).2.1,
            (ec (Classical.choose hex) (restrictSpin (hCellSub (Classical.choose hex)) s)).2.2)⟩
          ⟨x.1, Classical.choose_spec hex⟩
      have hγ₀_ec : ∀ c, ec c (restrictSpin (hCellSub c) γ₀) =
          ⟨(ec c (restrictSpin (hCellSub c) s)).1,
           ((hα c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.1, (ec c (restrictSpin (hCellSub c) s)).2.2)⟩ := by
        intro c
        have hr : restrictSpin (hCellSub c) γ₀ =
            (ec c).symm ⟨(ec c (restrictSpin (hCellSub c) s)).1,
              ((hα c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.1, (ec c (restrictSpin (hCellSub c) s)).2.2)⟩ := by
          funext ⟨x, hxc⟩; simp only [restrictSpin, γ₀]
          have hex : ∃ c', x ∈ cell c' := ⟨c, hxc⟩
          have hch : Classical.choose hex = c := by
            by_contra hne; exact (Finset.disjoint_left.mp (hCellDisj _ _ hne)) (Classical.choose_spec hex) hxc
          exact haux_choose _ c hch (fun c' => (ec c').symm
            ⟨(ec c' (restrictSpin (hCellSub c') s)).1,
              ((hα c').symm ▸ (ec c' (restrictSpin (hCellSub c') t)).2.1,
               (ec c' (restrictSpin (hCellSub c') s)).2.2)⟩) x _ hxc
        rw [hr, Equiv.apply_symm_apply]
      rw [Finset.sum_eq_single γ₀]
      · rw [hE_prod _ (Finset.nodup_toList _) s γ₀, hS_prod γ₀ t]
        have hα_sγ : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) γ₀)).1 :=
          fun c => by rw [hγ₀_ec c]
        have hα_γt : ∀ c, (ec c (restrictSpin (hCellSub c) γ₀)).1 = (ec c (restrictSpin (hCellSub c) t)).1 :=
          fun c => by rw [hγ₀_ec c]; exact hα c
        have hcast_ec1 : ∀ (c : Fin q × Fin q)
            (u v : Σ α : Fin (Kc c), ((k : Fin (deg c)) → Fin (nc c α k)) × Fin (mc c α))
            (huv : u = v) (h1 : v.1 = u.1),
            v.2.2 = h1.symm ▸ u.2.2 ∧ (h1.symm ▸ u.2.1) = v.2.1 := by
          rintro c u _ rfl _; exact ⟨rfl, rfl⟩
        have hcast_ec2 : ∀ (c : Fin q × Fin q)
            (u v : Σ α : Fin (Kc c), ((k : Fin (deg c)) → Fin (nc c α k)) × Fin (mc c α))
            (huv : u = v) (αt : Fin (Kc c)) (ht : u.1 = αt) (htv : v.1 = αt)
            (ft : (k : Fin (deg c)) → Fin (nc c αt k)),
            v.2.1 = htv.symm ▸ ft → u.2.1 = ht.symm ▸ ft := by
          rintro c u _ rfl αt ht _ ft hf; exact hf
        have hE_ok : ∃ hα1 : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) γ₀)).1,
            (∀ c, (ec c (restrictSpin (hCellSub c) s)).2.2 =
              (hα1 c).symm ▸ (ec c (restrictSpin (hCellSub c) γ₀)).2.2) ∧
            (∀ c (j : Fin (deg c)),
              (⟨(incEquiv c j).1, (incEquiv c j).2.1⟩ : {e // e ∈ edges}) ∉ (Finset.univ : Finset {e // e ∈ edges}).toList →
              (ec c (restrictSpin (hCellSub c) s)).2.1 j =
                ((hα1 c).symm ▸ (ec c (restrictSpin (hCellSub c) γ₀)).2.1) j) :=
          ⟨hα_sγ, fun c => (hcast_ec1 c _ _ (hγ₀_ec c) (hα_sγ c)).1,
           fun _ _ h => False.elim (h (Finset.mem_toList.mpr (Finset.mem_univ _)))⟩
        have hS_ok : ∃ hα2 : ∀ c, (ec c (restrictSpin (hCellSub c) γ₀)).1 = (ec c (restrictSpin (hCellSub c) t)).1,
            ∀ c, (ec c (restrictSpin (hCellSub c) γ₀)).2.1 =
              (hα2 c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.1 :=
          ⟨hα_γt, fun c => hcast_ec2 c _ _ (hγ₀_ec c) _ (hα_γt c) (hα c) _ rfl⟩
        rw [dif_pos hE_ok, dif_pos hS_ok, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList, mul_assoc]
        congr 1; congr 1
        · change (∏ e : {e // e ∈ edges}, _) = _
          apply Finset.prod_congr rfl; intro e _
          have h1 := (hcast_ec1 e.1.1 _ _ (hγ₀_ec e.1.1) (hα_sγ e.1.1)).2
          have h2 := (hcast_ec1 e.1.2 _ _ (hγ₀_ec e.1.2) (hα_sγ e.1.2)).2
          rw [h1, h2]
        · apply Finset.prod_congr rfl; intro c _
          have haux_ns : ∀ (u v : Σ α : Fin (Kc c), ((k : Fin (deg c)) → Fin (nc c α k)) × Fin (mc c α))
              (huv : u = v) (αt : Fin (Kc c)) (ht : u.1 = αt) (htv : v.1 = αt) (gt : Fin (mc c αt)),
              NS c u.1 u.2.2 (ht.symm ▸ gt) = NS c v.1 v.2.2 (htv.symm ▸ gt) := by
            rintro u _ rfl αt ht _ gt; rfl
          exact haux_ns _ _ (hγ₀_ec c) _ (hα_γt c) (hα c) _
      · intro γ _ hne
        rw [hE_prod _ (Finset.nodup_toList _) s γ, hS_prod γ t]
        by_cases hE_c : ∃ hα1 : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) γ)).1,
            (∀ c, (ec c (restrictSpin (hCellSub c) s)).2.2 =
              (hα1 c).symm ▸ (ec c (restrictSpin (hCellSub c) γ)).2.2) ∧
            (∀ c (j : Fin (deg c)),
              (⟨(incEquiv c j).1, (incEquiv c j).2.1⟩ : {e // e ∈ edges}) ∉ (Finset.univ : Finset {e // e ∈ edges}).toList →
              (ec c (restrictSpin (hCellSub c) s)).2.1 j =
                ((hα1 c).symm ▸ (ec c (restrictSpin (hCellSub c) γ)).2.1) j)
        · obtain ⟨hα1, hg1, _⟩ := hE_c
          have hnotS : ¬ (∃ hα2 : ∀ c, (ec c (restrictSpin (hCellSub c) γ)).1 = (ec c (restrictSpin (hCellSub c) t)).1,
              ∀ c, (ec c (restrictSpin (hCellSub c) γ)).2.1 =
                (hα2 c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.1) := by
            rintro ⟨hα2, hf2⟩; apply hne; funext x
            have hx : (x : Site) ∈ Finset.univ.biUnion cell := hCellCover.symm ▸ x.2
            obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.mp hx
            have hcell_eq : restrictSpin (hCellSub c) γ = restrictSpin (hCellSub c) γ₀ := by
              apply (ec c).injective; rw [hγ₀_ec c]
              have haux_eq2 : ∀ (us uγ ut : Σ α : Fin (Kc c), ((k : Fin (deg c)) → Fin (nc c α k)) × Fin (mc c α))
                  (ha1 : us.1 = uγ.1) (ha2 : uγ.1 = ut.1),
                  us.2.2 = ha1.symm ▸ uγ.2.2 → uγ.2.1 = ha2.symm ▸ ut.2.1 →
                  uγ = ⟨us.1, ((ha1.trans ha2).symm ▸ ut.2.1, us.2.2)⟩ := by
                rintro ⟨αs, fs, gs⟩ ⟨αγ, fγ', gγ'⟩ ⟨αt, ft, gt⟩ ha1 ha2 hgg hff
                dsimp only at ha1 ha2; subst ha1; subst ha2; dsimp only at hgg hff
                rw [hgg, hff]
              exact haux_eq2 _ _ _ (hα1 c) (hα2 c) (hg1 c) (hf2 c)
            exact congrFun hcell_eq ⟨x.1, hxc⟩
          rw [dif_neg hnotS, mul_zero]
        · rw [dif_neg hE_c, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [dif_neg hα]
      have h0 : ∑ γ : SpinBasis Λ d,
          ((Finset.univ : Finset {e // e ∈ edges}).toList.foldr (fun e acc => (U_glob * E_op e * U_globᴴ) * acc) 1) s γ *
          ((Finset.univ : Finset (Fin q × Fin q)).toList.foldr (fun c acc => (U_glob * S_op c * U_globᴴ) * acc) 1) γ t = 0 := by
        apply Finset.sum_eq_zero; intro γ _
        rw [hE_prod _ (Finset.nodup_toList _) s γ, hS_prod γ t]
        by_cases h1 : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) γ)).1
        · have h2 : ¬ ∀ c, (ec c (restrictSpin (hCellSub c) γ)).1 = (ec c (restrictSpin (hCellSub c) t)).1 :=
            fun h2 => hα fun c => (h1 c).trans (h2 c)
          have hnotS : ¬ (∃ hα2 : ∀ c, (ec c (restrictSpin (hCellSub c) γ)).1 = (ec c (restrictSpin (hCellSub c) t)).1,
              ∀ c, (ec c (restrictSpin (hCellSub c) γ)).2.1 =
                (hα2 c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.1) := by
            rintro ⟨h, _⟩; exact h2 h
          rw [dif_neg hnotS, mul_zero]
        · rw [dif_neg (by rintro ⟨h, _⟩; exact h1 h), zero_mul]
      rw [h0, mul_zero]
  -- Step 5: Decompose `W_word = ∑ α : Alpha, ω_α` where `ω_α := U_globᴴ * (D_α α * (U_glob * W_word * U_globᴴ) * D_α α) * U_glob`!
  let ω_α : Alpha → SpinOp Λ d := fun α =>
    U_globᴴ * (D_α α * (U_glob * W_word * U_globᴴ) * D_α α) * U_glob
  have hW_pos : W_word.PosSemidef := by
    have hE_p : ((Finset.univ : Finset {e // e ∈ edges}).toList.foldr (fun e acc => E_op e * acc) 1).PosSemidef :=
      posSemidef_foldr_mul_b1 E_op _ (fun e _ => hE_pos e) (fun e₁ _ e₂ _ => hEE_comm e₁ e₂)
    have hS_p : ((Finset.univ : Finset (Fin q × Fin q)).toList.foldr (fun c acc => S_op c * acc) 1).PosSemidef :=
      posSemidef_foldr_mul_b1 S_op _ (fun c _ => hS_pos c) (fun c₁ _ c₂ _ => by
        by_cases h : c₁ = c₂
        · subst h; rfl
        · exact spinSupportedOn_comm_b1 (hS_supp c₁) (hS_supp c₂) (hCellDisj c₁ c₂ h))
    have hc : ((Finset.univ : Finset {e // e ∈ edges}).toList.foldr (fun e acc => E_op e * acc) 1) *
        ((Finset.univ : Finset (Fin q × Fin q)).toList.foldr (fun c acc => S_op c * acc) 1) =
        ((Finset.univ : Finset (Fin q × Fin q)).toList.foldr (fun c acc => S_op c * acc) 1) *
        ((Finset.univ : Finset {e // e ∈ edges}).toList.foldr (fun e acc => E_op e * acc) 1) := by
      apply foldr_mul_comm_left_b1; intro c _; symm
      apply foldr_mul_comm_left_b1; intro e _; exact (hES_comm e c).symm
    exact (posSemidef_mul_comm_b1 hE_p hS_p hc).smul (complex_ofReal_nonneg_b1 hcw.le)
  have hω_pos : ∀ α : Alpha, (ω_α α).PosSemidef := by
    intro α
    have h1 : (U_glob * W_word * U_globᴴ).PosSemidef := by
      have := hW_pos.conjTranspose_mul_mul_same U_globᴴ
      simpa only [Matrix.conjTranspose_conjTranspose] using this
    have hD_herm : (D_α α).IsHermitian := by
      ext s t; simp only [Matrix.conjTranspose_apply, D_α, Matrix.diagonal_apply]
      by_cases h : s = t
      · subst h; simp only [↓reduceIte]; split_ifs <;> simp
      · simp [h, Ne.symm h]
    have h2 : (D_α α * (U_glob * W_word * U_globᴴ) * D_α α).PosSemidef := by
      have := h1.conjTranspose_mul_mul_same (D_α α)
      simpa only [hD_herm.eq] using this
    exact h2.conjTranspose_mul_mul_same U_glob
  have hω_sum : W_word = ∑ α : Alpha, ω_α α := by
    have hblk : U_glob * W_word * U_globᴴ = ∑ α : Alpha, D_α α * (U_glob * W_word * U_globᴴ) * D_α α := by
      ext s t
      simp only [Matrix.sum_apply, D_α, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hα : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) t)).1
      · rw [Finset.sum_eq_single (fun c => (ec c (restrictSpin (hCellSub c) s)).1)]
        · simp [hα]
        · intro α _ hne
          have hnot : ¬ ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = α c := fun h => hne (funext h).symm
          rw [if_neg hnot, zero_mul, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [hUWU_entry s t, dif_neg hα]
        symm; apply Finset.sum_eq_zero; intro α _
        by_cases h1 : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = α c
        · have h2 : ¬ ∀ c, (ec c (restrictSpin (hCellSub c) t)).1 = α c := fun h2 =>
            hα fun c => (h1 c).trans (h2 c).symm
          rw [if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul, zero_mul]
    calc W_word = U_globᴴ * (U_glob * W_word * U_globᴴ) * U_glob := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U_globᴴ U_glob, hUglob_unit, Matrix.one_mul, Matrix.mul_one]
      _ = U_globᴴ * (∑ α : Alpha, D_α α * (U_glob * W_word * U_globᴴ) * D_α α) * U_glob := by
            conv_lhs => rw [hblk]
      _ = ∑ α : Alpha, ω_α α := by simp only [ω_α, Finset.mul_sum, Finset.sum_mul]
  -- Combine sectors with weights `q_α := (ω_α α).trace.re / W_word.trace.re`!
  let q_α : Alpha → ℝ := fun α => (ω_α α).trace.re / W_word.trace.re
  have hq_nn : ∀ α, 0 ≤ q_α α := fun α => div_nonneg (posSemidef_trace_re_nonneg (hω_pos α)) htr_pos.le
  have hq_sum : ∑ α : Alpha, q_α α = 1 := by
    simp only [q_α, ← Finset.sum_div]
    have htr_sum : ∑ α : Alpha, (ω_α α).trace.re = W_word.trace.re := by
      conv_rhs => rw [hω_sum]
      rw [Matrix.trace_sum, Complex.re_sum]
    rw [htr_sum, div_self htr_pos.ne']
  let ρ_α : Alpha → SpinOp Λ d := fun α => ((ω_α α).trace)⁻¹ • ω_α α
  have hmix_eq : (W_word.trace)⁻¹ • W_word = ∑ α : Alpha, (q_α α : ℂ) • ρ_α α := by
    have hW_tr : W_word.trace = (W_word.trace.re : ℂ) := posSemidef_trace_eq_ofReal hW_pos
    rw [hW_tr]
    conv_lhs => arg 2; rw [hω_sum]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro α _
    by_cases h0 : (ω_α α).trace.re = 0
    · have hω0 := posSemidef_eq_zero_of_trace_re_eq_zero (hω_pos α) h0
      simp [q_α, ρ_α, hω0]
    · have hα_tr : (ω_α α).trace = ((ω_α α).trace.re : ℂ) := posSemidef_trace_eq_ofReal (hω_pos α)
      simp only [q_α, ρ_α, smul_smul]
      rw [hα_tr, Complex.ofReal_re]
      congr 1
      have hne1 : (W_word.trace.re : ℂ) ≠ 0 := by exact_mod_cast htr_pos.ne'
      have hne2 : ((ω_α α).trace.re : ℂ) ≠ 0 := by exact_mod_cast h0
      push_cast; field_simp [hne1, hne2]
  rw [hmix_eq]
  apply b1_triviality_convex_mix q_α ρ_α hq_nn hq_sum
  intro α hqα_pos
  have hωα_tr_pos : 0 < (ω_α α).trace.re := by
    have h1 : 0 < (ω_α α).trace.re / W_word.trace.re := hqα_pos
    exact (div_pos_iff_of_pos_right htr_pos).mp h1
  -- Since `0 < (ω_α α).trace.re`, EVERY slot dimension `nc c (α c) j` and `mc c (α c)` MUST be positive!
  have hdims_pos : (∀ c (j : Fin (deg c)), 0 < nc c (α c) j) ∧ (∀ c, 0 < mc c (α c)) := by
    by_contra hnot
    have hD0 : D_α α = 0 := by
      ext s t; simp only [D_α, Matrix.diagonal_apply, Matrix.zero_apply]
      split_ifs with h1 h2
      · exfalso; apply hnot
        refine ⟨fun c j => ?_, fun c => ?_⟩
        · rcases h : ec c (restrictSpin (hCellSub c) s) with ⟨β, f, g⟩
          have hβ : β = α c := by simpa [h] using h2 c
          subst hβ; have := (f j).isLt; omega
        · rcases h : ec c (restrictSpin (hCellSub c) s) with ⟨β, f, g⟩
          have hβ : β = α c := by simpa [h] using h2 c
          subst hβ; have := g.isLt; omega
      · rfl
      · rfl
    have hω0 : ω_α α = 0 := by simp [ω_α, hD0]
    rw [hω0, Matrix.trace_zero, Complex.zero_re] at hωα_tr_pos
    exact lt_irrefl 0 hωα_tr_pos
  -- Show `(NS c (α c)).PosSemidef` and `(ME e (α e.1) (α e.2)).PosSemidef` as principal submatrices!
  have hNS_pos : ∀ c, (NS c (α c)).PosSemidef := by
    intro c
    let f₀ : (k : Fin (deg c)) → Fin (nc c (α c) k) := fun k => ⟨0, hdims_pos.1 c k⟩
    let emb : Fin (mc c (α c)) → SpinBasis (cell c) d := fun g => (ec c).symm ⟨α c, (f₀, g)⟩
    have hsub : NS c (α c) = (Uc c * S_loc c * (Uc c)ᴴ).submatrix emb emb := by
      ext g₁ g₂
      simpa [emb, Matrix.submatrix_apply] using (hNS c (α c) (α c) f₀ g₁ f₀ g₂).symm
    rw [hsub]
    have hpos : (Uc c * S_loc c * (Uc c)ᴴ).PosSemidef := by
      have := (restrictSpinOp_posSemidef hd (hCellSub c) (hS_pos c)).conjTranspose_mul_mul_same (Uc c)ᴴ
      simpa only [Matrix.conjTranspose_conjTranspose] using this
    exact hpos.submatrix emb
  have hME_pos : ∀ e : {e // e ∈ edges}, (ME e (α e.1.1) (α e.1.2)).PosSemidef := by
    intro e
    let UE := embedSpinOp (Finset.subset_union_left : cell e.1.1 ⊆ cell e.1.1 ∪ cell e.1.2) (Uc e.1.1) *
              embedSpinOp (Finset.subset_union_right : cell e.1.2 ⊆ cell e.1.1 ∪ cell e.1.2) (Uc e.1.2)
    let f₀₁ : Fin (nc e.1.1 (α e.1.1) (j₁Of e)) → ((k : Fin (deg e.1.1)) → Fin (nc e.1.1 (α e.1.1) k)) :=
      fun a k => if h : k = j₁Of e then h ▸ a else ⟨0, hdims_pos.1 e.1.1 k⟩
    let f₀₂ : Fin (nc e.1.2 (α e.1.2) (j₂Of e)) → ((k : Fin (deg e.1.2)) → Fin (nc e.1.2 (α e.1.2) k)) :=
      fun b k => if h : k = j₂Of e then h ▸ b else ⟨0, hdims_pos.1 e.1.2 k⟩
    let g₀₁ : Fin (mc e.1.1 (α e.1.1)) := ⟨0, hdims_pos.2 e.1.1⟩
    let g₀₂ : Fin (mc e.1.2 (α e.1.2)) := ⟨0, hdims_pos.2 e.1.2⟩
    let emb : Fin (nc e.1.1 (α e.1.1) (j₁Of e)) × Fin (nc e.1.2 (α e.1.2) (j₂Of e)) →
        SpinBasis (cell e.1.1 ∪ cell e.1.2) d := fun p x =>
      if hx : (x : Site) ∈ cell e.1.1 then (ec e.1.1).symm ⟨α e.1.1, (f₀₁ p.1, g₀₁)⟩ ⟨x.1, hx⟩
      else (ec e.1.2).symm ⟨α e.1.2, (f₀₂ p.2, g₀₂)⟩ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
    have hsub : ME e (α e.1.1) (α e.1.2) =
        (UE * restrictSpinOp (D := cell e.1.1 ∪ cell e.1.2) hd (E_op e) * UEᴴ).submatrix emb emb := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      have h := hME e (α e.1.1) (α e.1.2) (f₀₁ a₁) g₀₁ (f₀₂ b₁) g₀₂ (f₀₁ a₂) g₀₁ (f₀₂ b₂) g₀₂
      have hc : (∀ k ≠ j₁Of e, f₀₁ a₁ k = f₀₁ a₂ k) ∧ g₀₁ = g₀₁ ∧
          (∀ k ≠ j₂Of e, f₀₂ b₁ k = f₀₂ b₂ k) ∧ g₀₂ = g₀₂ :=
        ⟨fun k hk => by simp [f₀₁, hk], rfl, fun k hk => by simp [f₀₂, hk], rfl⟩
      dsimp only at h
      rw [if_pos hc] at h
      simp only [f₀₁, f₀₂, dif_pos rfl] at h
      exact h.symm
    rw [hsub]
    have hpos : (UE * restrictSpinOp (D := cell e.1.1 ∪ cell e.1.2) hd (E_op e) * UEᴴ).PosSemidef := by
      have := (restrictSpinOp_posSemidef hd (Finset.union_subset (hCellSub e.1.1) (hCellSub e.1.2)) (hE_pos e)).conjTranspose_mul_mul_same UEᴴ
      simpa only [Matrix.conjTranspose_conjTranspose] using this
    exact hpos.submatrix emb
  -- Compute `(ω_α α).trace = c_w * (∏_e (ME e).trace) * (∏_c (NS c).trace)`!
  have htr_fac : (ω_α α).trace =
      (c_w : ℂ) * (∏ e : {e // e ∈ edges}, (ME e (α e.1.1) (α e.1.2)).trace) *
        (∏ c : Fin q × Fin q, (NS c (α c)).trace) := by
    have htr_cyc : (ω_α α).trace = (D_α α * (U_glob * W_word * U_globᴴ) * D_α α).trace := by
      simp only [ω_α]
      rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hUglob_UU', Matrix.one_mul]
    rw [htr_cyc, Matrix.trace]
    let VType := (c : Fin q × Fin q) → (j : Fin (deg c)) → Fin (nc c (α c) j)
    let GType := (c : Fin q × Fin q) → Fin (mc c (α c))
    let mkS : VType × GType → SpinBasis Λ d := fun vg x =>
      have hex : ∃ c, (x : Site) ∈ cell c := by
        have hx : (x : Site) ∈ Finset.univ.biUnion cell := hCellCover.symm ▸ x.2
        obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.mp hx; exact ⟨c, hxc⟩
      (ec (Classical.choose hex)).symm ⟨α (Classical.choose hex), (vg.1 (Classical.choose hex), vg.2 (Classical.choose hex))⟩
        ⟨x.1, Classical.choose_spec hex⟩
    have haux_choose2 : ∀ (c₁ c₂ : Fin q × Fin q) (hc : c₁ = c₂)
        (f : (c : Fin q × Fin q) → SpinBasis (cell c) d)
        (x : Site) (hx1 : x ∈ cell c₁) (hx2 : x ∈ cell c₂),
        f c₁ ⟨x, hx1⟩ = f c₂ ⟨x, hx2⟩ := by rintro c₁ _ rfl f x hx1 hx2; rfl
    have hmkS_ec : ∀ vg c, ec c (restrictSpin (hCellSub c) (mkS vg)) = ⟨α c, (vg.1 c, vg.2 c)⟩ := by
      intro vg c
      have hr : restrictSpin (hCellSub c) (mkS vg) = (ec c).symm ⟨α c, (vg.1 c, vg.2 c)⟩ := by
        funext ⟨x, hxc⟩; simp only [restrictSpin, mkS]
        have hex : ∃ c', x ∈ cell c' := ⟨c, hxc⟩
        have hch : Classical.choose hex = c := by
          by_contra hne; exact (Finset.disjoint_left.mp (hCellDisj _ _ hne)) (Classical.choose_spec hex) hxc
        exact haux_choose2 _ c hch (fun c' => (ec c').symm ⟨α c', (vg.1 c', vg.2 c')⟩) x _ hxc
      rw [hr, Equiv.apply_symm_apply]
    have hmkS_inj : Function.Injective mkS := by
      intro ⟨v₁, g₁⟩ ⟨v₂, g₂⟩ heq
      have hc : ∀ c, (v₁ c, g₁ c) = (v₂ c, g₂ c) := fun c => by
        have h1 := hmkS_ec (v₁, g₁) c
        have h2 := hmkS_ec (v₂, g₂) c
        rw [heq] at h1
        have h3 := h1.symm.trans h2
        simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using h3
      exact Prod.ext (funext fun c => congrArg Prod.fst (hc c)) (funext fun c => congrArg Prod.snd (hc c))
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkS))]
    · rw [Finset.sum_image (fun a _ b _ h => hmkS_inj h), Fintype.sum_prod_type]
      have hterm : ∀ (v : VType) (g : GType),
          (D_α α * (U_glob * W_word * U_globᴴ) * D_α α) (mkS (v, g)) (mkS (v, g)) =
            (c_w : ℂ) *
              (∏ e : {e // e ∈ edges}, ME e (α e.1.1) (α e.1.2)
                (v e.1.1 (j₁Of e), v e.1.2 (j₂Of e)) (v e.1.1 (j₁Of e), v e.1.2 (j₂Of e))) *
              (∏ c : Fin q × Fin q, NS c (α c) (g c) (g c)) := by
        intro v g
        simp only [D_α, Matrix.diagonal_mul, Matrix.mul_diagonal]
        have hsec : ∀ c, (ec c (restrictSpin (hCellSub c) (mkS (v, g)))).1 = α c := fun c => by rw [hmkS_ec]
        rw [if_pos hsec, one_mul, mul_one, hUWU_entry, dif_pos (fun _ => rfl)]
        dsimp only
        congr 1; congr 1
        · apply Finset.prod_congr rfl; intro e _
          have haux_e : ∀ (u₁ : Σ β : Fin (Kc e.1.1), ((k : Fin (deg e.1.1)) → Fin (nc e.1.1 β k)) × Fin (mc e.1.1 β))
              (u₂ : Σ β : Fin (Kc e.1.2), ((k : Fin (deg e.1.2)) → Fin (nc e.1.2 β k)) × Fin (mc e.1.2 β)),
              u₁ = ⟨α e.1.1, (v e.1.1, g e.1.1)⟩ → u₂ = ⟨α e.1.2, (v e.1.2, g e.1.2)⟩ →
              ME e u₁.1 u₂.1 (u₁.2.1 (j₁Of e), u₂.2.1 (j₂Of e)) (u₁.2.1 (j₁Of e), u₂.2.1 (j₂Of e)) =
                ME e (α e.1.1) (α e.1.2) (v e.1.1 (j₁Of e), v e.1.2 (j₂Of e)) (v e.1.1 (j₁Of e), v e.1.2 (j₂Of e)) := by
            rintro _ _ rfl rfl; rfl
          exact haux_e _ _ (hmkS_ec (v, g) e.1.1) (hmkS_ec (v, g) e.1.2)
        · apply Finset.prod_congr rfl; intro c _
          have haux_c : ∀ (u : Σ β : Fin (Kc c), ((k : Fin (deg c)) → Fin (nc c β k)) × Fin (mc c β)),
              u = ⟨α c, (v c, g c)⟩ → NS c u.1 u.2.2 u.2.2 = NS c (α c) (g c) (g c) := by
            rintro _ rfl; rfl
          exact haux_c _ (hmkS_ec (v, g) c)
      simp only [Matrix.diag_apply]
      simp_rw [hterm]
      -- Factor `∑ v, ∑ g, c_w * (∏_e ME ...) * (∏_c NS ...)`!
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hG_sum : ∑ g : GType, ∏ c : Fin q × Fin q, NS c (α c) (g c) (g c) =
          ∏ c : Fin q × Fin q, (NS c (α c)).trace := (Fintype.prod_sum fun c g => NS c (α c) g g).symm
      -- Reindex `VType ≃ ((e : {e // e ∈ edges}) → Fin (nc e.1.1 ...) × Fin (nc e.1.2 ...))`!
      have hinv1 : ∀ c (j : Fin (deg c)) (_h : (incEquiv c j).1.1 = c),
          nc (incEquiv c j).1.1 (α (incEquiv c j).1.1) (j₁Of ⟨(incEquiv c j).1, (incEquiv c j).2.1⟩) = nc c (α c) j := by
        intro c j h
        have haux : ∀ (e : (Fin q × Fin q) × (Fin q × Fin q)) (he : e ∈ edges) (h1 : e.1 = c)
            (hj : incEquiv c j = ⟨e, he, Or.inl h1⟩),
            nc e.1 (α e.1) (j₁Of ⟨e, he⟩) = nc c (α c) j := by
          rintro e he rfl hj
          have : j₁Of ⟨e, he⟩ = j := (incEquiv e.1).injective (by rw [hj]; simp [j₁Of])
          rw [this]
        exact haux (incEquiv c j).1 (incEquiv c j).2.1 h (Subtype.ext rfl)
      have hinv2 : ∀ c (j : Fin (deg c)) (h : (incEquiv c j).1.1 ≠ c),
          nc (incEquiv c j).1.2 (α (incEquiv c j).1.2) (j₂Of ⟨(incEquiv c j).1, (incEquiv c j).2.1⟩) = nc c (α c) j := by
        intro c j h
        have h2 : (incEquiv c j).1.2 = c := (incEquiv c j).2.2.resolve_left h
        have haux : ∀ (e : (Fin q × Fin q) × (Fin q × Fin q)) (he : e ∈ edges) (h2' : e.2 = c)
            (hj : incEquiv c j = ⟨e, he, Or.inr h2'⟩),
            nc e.2 (α e.2) (j₂Of ⟨e, he⟩) = nc c (α c) j := by
          rintro e he rfl hj
          have : j₂Of ⟨e, he⟩ = j := (incEquiv e.2).injective (by rw [hj]; simp [j₂Of])
          rw [this]
        exact haux (incEquiv c j).1 (incEquiv c j).2.1 h2 (Subtype.ext rfl)
      let eV : VType ≃ ((e : {e // e ∈ edges}) →
          Fin (nc e.1.1 (α e.1.1) (j₁Of e)) × Fin (nc e.1.2 (α e.1.2) (j₂Of e))) :=
        { toFun := fun v e => (v e.1.1 (j₁Of e), v e.1.2 (j₂Of e))
          invFun := fun p c j =>
            if h : (incEquiv c j).1.1 = c then
              Fin.cast (hinv1 c j h) (p ⟨(incEquiv c j).1, (incEquiv c j).2.1⟩).1
            else
              Fin.cast (hinv2 c j h) (p ⟨(incEquiv c j).1, (incEquiv c j).2.1⟩).2
          left_inv := fun v => funext fun c => funext fun j => by
            by_cases h : (incEquiv c j).1.1 = c
            · simp only [dif_pos h]; apply Fin.ext; simp only [Fin.val_cast]
              have haux : ∀ (e : (Fin q × Fin q) × (Fin q × Fin q)) (he : e ∈ edges) (h1 : e.1 = c)
                  (hj : incEquiv c j = ⟨e, he, Or.inl h1⟩),
                  (v e.1 (j₁Of ⟨e, he⟩)).1 = (v c j).1 := by
                rintro e he rfl hj
                have : j₁Of ⟨e, he⟩ = j := (incEquiv e.1).injective (by rw [hj]; simp [j₁Of])
                rw [this]
              exact haux (incEquiv c j).1 (incEquiv c j).2.1 h (Subtype.ext rfl)
            · simp only [dif_neg h]; apply Fin.ext; simp only [Fin.val_cast]
              have h2 : (incEquiv c j).1.2 = c := (incEquiv c j).2.2.resolve_left h
              have haux : ∀ (e : (Fin q × Fin q) × (Fin q × Fin q)) (he : e ∈ edges) (h2' : e.2 = c)
                  (hj : incEquiv c j = ⟨e, he, Or.inr h2'⟩),
                  (v e.2 (j₂Of ⟨e, he⟩)).1 = (v c j).1 := by
                rintro e he rfl hj
                have : j₂Of ⟨e, he⟩ = j := (incEquiv e.2).injective (by rw [hj]; simp [j₂Of])
                rw [this]
              exact haux (incEquiv c j).1 (incEquiv c j).2.1 h2 (Subtype.ext rfl)
          right_inv := fun p => funext fun ⟨e, he⟩ => Prod.ext
            (by
              have h1 : (incEquiv e.1 (j₁Of ⟨e, he⟩)).1.1 = e.1 := by simp [j₁Of]
              simp only [dif_pos h1]; apply Fin.ext; simp only [Fin.val_cast]
              have hsub : (⟨(incEquiv e.1 (j₁Of ⟨e, he⟩)).1, (incEquiv e.1 (j₁Of ⟨e, he⟩)).2.1⟩ : {e // e ∈ edges}) = ⟨e, he⟩ :=
                Subtype.ext (by simp [j₁Of])
              have haux : ∀ (x y : {e // e ∈ edges}), x = y → (p x).1.val = (p y).1.val := by rintro x _ rfl; rfl
              exact haux _ _ hsub)
            (by
              have hne : e.1 ≠ e.2 := hedge_ne e he
              have h1 : (incEquiv e.2 (j₂Of ⟨e, he⟩)).1.1 ≠ e.2 := by simpa [j₂Of] using hne
              simp only [dif_neg h1]; apply Fin.ext; simp only [Fin.val_cast]
              have hsub : (⟨(incEquiv e.2 (j₂Of ⟨e, he⟩)).1, (incEquiv e.2 (j₂Of ⟨e, he⟩)).2.1⟩ : {e // e ∈ edges}) = ⟨e, he⟩ :=
                Subtype.ext (by simp [j₂Of])
              have haux : ∀ (x y : {e // e ∈ edges}), x = y → (p x).2.val = (p y).2.val := by rintro x _ rfl; rfl
              exact haux _ _ hsub) }
      have hV_sum : ∑ v : VType, ∏ e : {e // e ∈ edges},
            ME e (α e.1.1) (α e.1.2) (v e.1.1 (j₁Of e), v e.1.2 (j₂Of e)) (v e.1.1 (j₁Of e), v e.1.2 (j₂Of e)) =
          ∏ e : {e // e ∈ edges}, (ME e (α e.1.1) (α e.1.2)).trace := by
        rw [← Equiv.sum_comp eV.symm]
        have hcomp : ∀ p, (∏ e : {e // e ∈ edges},
            ME e (α e.1.1) (α e.1.2) ((eV.symm p) e.1.1 (j₁Of e), (eV.symm p) e.1.2 (j₂Of e))
              ((eV.symm p) e.1.1 (j₁Of e), (eV.symm p) e.1.2 (j₂Of e))) =
            ∏ e : {e // e ∈ edges}, ME e (α e.1.1) (α e.1.2) (p e) (p e) := by
          intro p; apply Finset.prod_congr rfl; intro e _
          have := congrFun (eV.apply_symm_apply p) e
          simpa [eV] using congrArg (fun x => ME e (α e.1.1) (α e.1.2) x x) this
        simp_rw [hcomp]
        exact (Fintype.prod_sum fun e x => ME e (α e.1.1) (α e.1.2) x x).symm
      rw [hG_sum, ← Finset.mul_sum, hV_sum]
    · intro s _ hnot
      have hnot_sec : ¬ ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = α c := by
        intro hall; apply hnot
        let vg : VType × GType :=
          (fun c => (hall c) ▸ (ec c (restrictSpin (hCellSub c) s)).2.1,
           fun c => (hall c) ▸ (ec c (restrictSpin (hCellSub c) s)).2.2)
        refine Finset.mem_image.mpr ⟨vg, Finset.mem_univ _, ?_⟩
        funext x
        have hx : (x : Site) ∈ Finset.univ.biUnion cell := hCellCover.symm ▸ x.2
        obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.mp hx
        have hcell_eq : restrictSpin (hCellSub c) (mkS vg) = restrictSpin (hCellSub c) s := by
          apply (ec c).injective; rw [hmkS_ec]
          have haux_vg : ∀ (u : Σ β : Fin (Kc c), ((j : Fin (deg c)) → Fin (nc c β j)) × Fin (mc c β))
              (hu : u.1 = α c),
              (⟨α c, (hu ▸ u.2.1, hu ▸ u.2.2)⟩ :
                Σ β : Fin (Kc c), ((j : Fin (deg c)) → Fin (nc c β j)) × Fin (mc c β)) = u := by
            rintro ⟨β, f, g⟩ hu; dsimp only at hu; subst hu; rfl
          exact haux_vg _ (hall c)
        exact congrFun hcell_eq ⟨x.1, hxc⟩
      dsimp only [D_α]
      rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, if_neg hnot_sec, zero_mul, mul_zero]
  -- Since `0 < (ω_α α).trace.re`, EVERY `(ME e).trace.re > 0` and `(NS c).trace.re > 0`!
  have htr_re_fac : (ω_α α).trace.re =
      c_w * (∏ e : {e // e ∈ edges}, (ME e (α e.1.1) (α e.1.2)).trace.re) *
        (∏ c : Fin q × Fin q, (NS c (α c)).trace.re) := by
    have h1 := htr_fac
    have hE_re : (∏ e : {e // e ∈ edges}, (ME e (α e.1.1) (α e.1.2)).trace) =
        ((∏ e : {e // e ∈ edges}, (ME e (α e.1.1) (α e.1.2)).trace.re : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun e _ => posSemidef_trace_eq_ofReal (hME_pos e)
    have hS_re : (∏ c : Fin q × Fin q, (NS c (α c)).trace) =
        ((∏ c : Fin q × Fin q, (NS c (α c)).trace.re : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun c _ => posSemidef_trace_eq_ofReal (hNS_pos c)
    rw [hE_re, hS_re, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at h1
    have h2 := congrArg Complex.re h1
    rw [Complex.ofReal_re] at h2
    exact h2
  have hME_tr_pos : ∀ e : {e // e ∈ edges}, 0 < (ME e (α e.1.1) (α e.1.2)).trace.re := by
    intro e
    have hnn := posSemidef_trace_re_nonneg (hME_pos e)
    by_contra hle; push Not at hle
    have h0 : (ME e (α e.1.1) (α e.1.2)).trace.re = 0 := le_antisymm hle hnn
    have hprod0 : ∏ e' : {e // e ∈ edges}, (ME e' (α e'.1.1) (α e'.1.2)).trace.re = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) h0
    rw [hprod0, mul_zero, zero_mul] at htr_re_fac
    linarith
  have hNS_tr_pos : ∀ c : Fin q × Fin q, 0 < (NS c (α c)).trace.re := by
    intro c
    have hnn := posSemidef_trace_re_nonneg (hNS_pos c)
    by_contra hle; push Not at hle
    have h0 : (NS c (α c)).trace.re = 0 := le_antisymm hle hnn
    have hprod0 : ∏ c' : Fin q × Fin q, (NS c' (α c')).trace.re = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ c) h0
    rw [hprod0, mul_zero] at htr_re_fac
    linarith
  -- Step 6: Invoke `b1_factorized_sector_triviality` on the normalized `ρ_e`, `σ_c`!
  let n_slot : (c : Fin q × Fin q) → (e : Inc c) → ℕ := fun c e => nc c (α c) ((incEquiv c).symm e)
  let m_slot : (Fin q × Fin q) → ℕ := fun c => mc c (α c)
  let emb_c : (c : Fin q × Fin q) → (((e : Inc c) → Fin (n_slot c e)) × Fin (m_slot c)) → SpinBasis (cell c) d :=
    fun c p => (ec c).symm ⟨α c, (fun j => cast (by simp [n_slot]) (p.1 (incEquiv c j)), p.2)⟩
  have hemb_inj : ∀ c, Function.Injective (emb_c c) := by
    intro c ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ heq
    have h1 := (ec c).symm.injective heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at h1
    refine Prod.ext (funext fun e => ?_) h1.2
    have h2 := congrFun h1.1 ((incEquiv c).symm e)
    generalize_proofs hp at h2
    have heq' : incEquiv c ((incEquiv c).symm e) = e := (incEquiv c).apply_symm_apply e
    revert hp h2; rw [heq']; intro hp h2; exact h2
  let ρ_e : (e : {e // e ∈ edges}) →
      Matrix (Fin (n_slot e.1.1 ⟨e.1, e.2, Or.inl rfl⟩) × Fin (n_slot e.1.2 ⟨e.1, e.2, Or.inr rfl⟩))
             (Fin (n_slot e.1.1 ⟨e.1, e.2, Or.inl rfl⟩) × Fin (n_slot e.1.2 ⟨e.1, e.2, Or.inr rfl⟩)) ℂ :=
    fun e => ((ME e (α e.1.1) (α e.1.2)).trace)⁻¹ • ME e (α e.1.1) (α e.1.2)
  let σ_c : (c : Fin q × Fin q) → Matrix (Fin (m_slot c)) (Fin (m_slot c)) ℂ :=
    fun c => ((NS c (α c)).trace)⁻¹ • NS c (α c)
  have hρe_dens : ∀ e, IsDensityMat (ρ_e e) := fun e => by
    have ht := posSemidef_trace_eq_ofReal (hME_pos e)
    have hne : (ME e (α e.1.1) (α e.1.2)).trace ≠ 0 := by rw [ht]; exact_mod_cast (hME_tr_pos e).ne'
    refine ⟨(hME_pos e).smul (by rw [ht]; exact_mod_cast inv_nonneg.mpr (hME_tr_pos e).le), ?_⟩
    rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hne]
  have hσc_dens : ∀ c, IsDensityMat (σ_c c) := fun c => by
    have ht := posSemidef_trace_eq_ofReal (hNS_pos c)
    have hne : (NS c (α c)).trace ≠ 0 := by rw [ht]; exact_mod_cast (hNS_tr_pos c).ne'
    refine ⟨(hNS_pos c).smul (by rw [ht]; exact_mod_cast inv_nonneg.mpr (hNS_tr_pos c).le), ?_⟩
    rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hne]
  have hsynth := b1_factorized_sector_triviality hd cell hCellSub hCellNe hCellDisj hCellCover
    hCellDiam hAdjDist edges hEdgesKing n_slot m_slot
    (fun c e => hdims_pos.1 c ((incEquiv c).symm e)) (fun c => hdims_pos.2 c)
    Uc hUc_unit emb_c hemb_inj ρ_e hρe_dens σ_c hσc_dens
  -- Show `ρ_α α` equals the target matrix of `hsynth`!
  have hρ_match : ρ_α α =
      U_globᴴ *
        (Matrix.of fun s t : SpinBasis Λ d =>
          if h : (∀ c, ∃ p, emb_c c p = restrictSpin (hCellSub c) s) ∧
                 (∀ c, ∃ p, emb_c c p = restrictSpin (hCellSub c) t) then
            let p1 := fun c => Classical.choose (h.1 c)
            let p2 := fun c => Classical.choose (h.2 c)
            (∏ e : {e // e ∈ edges},
              ρ_e e ((p1 e.1.1).1 ⟨e.1, e.2, Or.inl rfl⟩, (p1 e.1.2).1 ⟨e.1, e.2, Or.inr rfl⟩)
                    ((p2 e.1.1).1 ⟨e.1, e.2, Or.inl rfl⟩, (p2 e.1.2).1 ⟨e.1, e.2, Or.inr rfl⟩)) *
            (∏ c : Fin q × Fin q, σ_c c (p1 c).2 (p2 c).2)
          else 0) *
        U_glob := by
    have hsmul_in : ρ_α α =
        U_globᴴ * (((ω_α α).trace)⁻¹ • (D_α α * (U_glob * W_word * U_globᴴ) * D_α α)) * U_glob := by
      simp only [ρ_α, ω_α, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsmul_in]
    congr 2
    ext s t
    simp only [Matrix.smul_apply, smul_eq_mul, D_α, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.of_apply]
    have hiff_sec : ∀ u : SpinBasis Λ d,
        (∀ c, ∃ p, emb_c c p = restrictSpin (hCellSub c) u) ↔
        (∀ c, (ec c (restrictSpin (hCellSub c) u)).1 = α c) := by
      intro u; constructor
      · intro h c; obtain ⟨p, hp⟩ := h c; rw [← hp]; simp [emb_c]
      · intro h c
        refine ⟨(fun e => cast (congrArg (fun a => Fin (nc c a ((incEquiv c).symm e))) (h c))
            ((ec c (restrictSpin (hCellSub c) u)).2.1 ((incEquiv c).symm e)),
          cast (congrArg (fun a => Fin (mc c a)) (h c)) (ec c (restrictSpin (hCellSub c) u)).2.2), ?_⟩
        apply (ec c).injective; simp only [emb_c, Equiv.apply_symm_apply]
        have haux_emb : ∀ (x : Σ β : Fin (Kc c), ((j : Fin (deg c)) → Fin (nc c β j)) × Fin (mc c β))
            (hx : x.1 = α c),
            (⟨α c, (fun j => cast (by simp [n_slot])
              (cast (congrArg (fun a => Fin (nc c a ((incEquiv c).symm (incEquiv c j)))) hx)
                (x.2.1 ((incEquiv c).symm (incEquiv c j)))),
              cast (congrArg (fun a => Fin (mc c a)) hx) x.2.2)⟩ :
              Σ β : Fin (Kc c), ((j : Fin (deg c)) → Fin (nc c β j)) × Fin (mc c β)) = x := by
          rintro ⟨β, f, g⟩ hx; dsimp only at hx; subst hx
          have hcast_fin_val : ∀ {a b : ℕ} (h : Fin a = Fin b) (x : Fin a), (cast h x).val = x.val := by
            intro a b h x
            have hab : a = b := by simpa [Nat.card_fin] using congrArg Nat.card h
            subst hab; rfl
          congr 1; refine Prod.ext (funext fun j => Fin.ext ?_) (Fin.ext ?_)
          · dsimp only
            rw [hcast_fin_val, hcast_fin_val, Equiv.symm_apply_apply]
          · dsimp only
            rw [hcast_fin_val]
        exact haux_emb _ (h c)
    by_cases hst : (∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = α c) ∧
                   (∀ c, (ec c (restrictSpin (hCellSub c) t)).1 = α c)
    · have hst' : (∀ c, ∃ p, emb_c c p = restrictSpin (hCellSub c) s) ∧
                  (∀ c, ∃ p, emb_c c p = restrictSpin (hCellSub c) t) :=
        ⟨(hiff_sec s).mpr hst.1, (hiff_sec t).mpr hst.2⟩
      rw [if_pos hst.1, if_pos hst.2, one_mul, mul_one, dif_pos hst']
      have hα_st : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = (ec c (restrictSpin (hCellSub c) t)).1 :=
        fun c => (hst.1 c).trans (hst.2 c).symm
      rw [hUWU_entry s t, dif_pos hα_st]
      -- Identify `Classical.choose (hst'.1 c)` and `Classical.choose (hst'.2 c)` with `(ec c ...).2`!
      have haux_p : ∀ (c : Fin q × Fin q)
          (p : ((e : Inc c) → Fin (n_slot c e)) × Fin (m_slot c))
          (u : Σ β : Fin (Kc c), ((j : Fin (deg c)) → Fin (nc c β j)) × Fin (mc c β))
          (hu : u.1 = α c),
          (⟨α c, (fun j => cast (by simp [n_slot]) (p.1 (incEquiv c j)), p.2)⟩ :
            Σ β : Fin (Kc c), ((j : Fin (deg c)) → Fin (nc c β j)) × Fin (mc c β)) = u →
          p.1 = (fun e => cast (congrArg (fun a => Fin (nc c a ((incEquiv c).symm e))) hu)
            (u.2.1 ((incEquiv c).symm e))) ∧
          p.2 = cast (congrArg (fun a => Fin (mc c a)) hu) u.2.2 := by
        rintro c ⟨p1, p2⟩ ⟨β, f, g⟩ hu heq
        dsimp only at hu; subst hu
        simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at heq
        refine ⟨funext fun e => ?_, heq.2⟩
        have h2 := congrFun heq.1 ((incEquiv c).symm e)
        generalize_proofs hp at h2
        have h3 : incEquiv c ((incEquiv c).symm e) = e := (incEquiv c).apply_symm_apply e
        revert hp h2; rw [h3]; intro hp h2; exact h2
      have hp1 : ∀ c, (Classical.choose (hst'.1 c)).1 =
          (fun e => cast (congrArg (fun a => Fin (nc c a ((incEquiv c).symm e))) (hst.1 c))
            ((ec c (restrictSpin (hCellSub c) s)).2.1 ((incEquiv c).symm e))) ∧
          (Classical.choose (hst'.1 c)).2 =
            cast (congrArg (fun a => Fin (mc c a)) (hst.1 c)) (ec c (restrictSpin (hCellSub c) s)).2.2 := by
        intro c
        have heq := congrArg (ec c) (Classical.choose_spec (hst'.1 c))
        simp only [emb_c, Equiv.apply_symm_apply] at heq
        exact haux_p c _ _ (hst.1 c) heq
      have hp2 : ∀ c, (Classical.choose (hst'.2 c)).1 =
          (fun e => cast (congrArg (fun a => Fin (nc c a ((incEquiv c).symm e))) (hst.2 c))
            ((ec c (restrictSpin (hCellSub c) t)).2.1 ((incEquiv c).symm e))) ∧
          (Classical.choose (hst'.2 c)).2 =
            cast (congrArg (fun a => Fin (mc c a)) (hst.2 c)) (ec c (restrictSpin (hCellSub c) t)).2.2 := by
        intro c
        have heq := congrArg (ec c) (Classical.choose_spec (hst'.2 c))
        simp only [emb_c, Equiv.apply_symm_apply] at heq
        exact haux_p c _ _ (hst.2 c) heq
      -- Compare scalars and factors!
      rw [htr_fac]
      simp only [ρ_e, σ_c, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_inv]
      have hcw_ne : (c_w : ℂ) ≠ 0 := by exact_mod_cast hcw.ne'
      have hprod_inv_E : (∏ e : {e // e ∈ edges}, (ME e (α e.1.1) (α e.1.2)).trace)⁻¹ =
          ∏ e : {e // e ∈ edges}, ((ME e (α e.1.1) (α e.1.2)).trace)⁻¹ := by
        rw [Finset.prod_inv_distrib]
      have hprod_inv_S : (∏ c : Fin q × Fin q, (NS c (α c)).trace)⁻¹ =
          ∏ c : Fin q × Fin q, ((NS c (α c)).trace)⁻¹ := by
        rw [Finset.prod_inv_distrib]
      rw [hprod_inv_E, hprod_inv_S]
      have hE_eq : (∏ e : {e // e ∈ edges},
            ME e (ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).1 (ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).1
              ((ec e.1.1 (restrictSpin (hCellSub e.1.1) s)).2.1 (j₁Of e),
               (ec e.1.2 (restrictSpin (hCellSub e.1.2) s)).2.1 (j₂Of e))
              (((hα_st e.1.1).symm ▸ (ec e.1.1 (restrictSpin (hCellSub e.1.1) t)).2.1) (j₁Of e),
               ((hα_st e.1.2).symm ▸ (ec e.1.2 (restrictSpin (hCellSub e.1.2) t)).2.1) (j₂Of e))) =
          ∏ e : {e // e ∈ edges},
            ME e (α e.1.1) (α e.1.2)
              ((Classical.choose (hst'.1 e.1.1)).1 ⟨e.1, e.2, Or.inl rfl⟩,
               (Classical.choose (hst'.1 e.1.2)).1 ⟨e.1, e.2, Or.inr rfl⟩)
              ((Classical.choose (hst'.2 e.1.1)).1 ⟨e.1, e.2, Or.inl rfl⟩,
               (Classical.choose (hst'.2 e.1.2)).1 ⟨e.1, e.2, Or.inr rfl⟩) := by
        apply Finset.prod_congr rfl; intro e _
        rw [(hp1 e.1.1).1, (hp1 e.1.2).1, (hp2 e.1.1).1, (hp2 e.1.2).1]
        have haux_e : ∀ (u₁ t₁ : Σ β : Fin (Kc e.1.1), ((k : Fin (deg e.1.1)) → Fin (nc e.1.1 β k)) × Fin (mc e.1.1 β))
            (u₂ t₂ : Σ β : Fin (Kc e.1.2), ((k : Fin (deg e.1.2)) → Fin (nc e.1.2 β k)) × Fin (mc e.1.2 β))
            (h1 : u₁.1 = α e.1.1) (h2 : u₂.1 = α e.1.2) (h3 : t₁.1 = α e.1.1) (h4 : t₂.1 = α e.1.2)
            (h13 : u₁.1 = t₁.1) (h24 : u₂.1 = t₂.1),
            ME e u₁.1 u₂.1 (u₁.2.1 (j₁Of e), u₂.2.1 (j₂Of e))
              ((h13.symm ▸ t₁.2.1) (j₁Of e), (h24.symm ▸ t₂.2.1) (j₂Of e)) =
            ME e (α e.1.1) (α e.1.2)
              (cast (congrArg (fun a => Fin (nc e.1.1 a (j₁Of e))) h1) (u₁.2.1 (j₁Of e)),
               cast (congrArg (fun a => Fin (nc e.1.2 a (j₂Of e))) h2) (u₂.2.1 (j₂Of e)))
              (cast (congrArg (fun a => Fin (nc e.1.1 a (j₁Of e))) h3) (t₁.2.1 (j₁Of e)),
               cast (congrArg (fun a => Fin (nc e.1.2 a (j₂Of e))) h4) (t₂.2.1 (j₂Of e))) := by
          rintro ⟨a1, f1, g1⟩ ⟨b1, ft1, gt1⟩ ⟨a2, f2, g2⟩ ⟨b2, ft2, gt2⟩ h1 h2 h3 h4 h13 h24
          dsimp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl
        exact haux_e _ _ _ _ (hst.1 e.1.1) (hst.1 e.1.2) (hst.2 e.1.1) (hst.2 e.1.2) (hα_st e.1.1) (hα_st e.1.2)
      have hS_eq : (∏ c : Fin q × Fin q,
            NS c (ec c (restrictSpin (hCellSub c) s)).1
              (ec c (restrictSpin (hCellSub c) s)).2.2
              ((hα_st c).symm ▸ (ec c (restrictSpin (hCellSub c) t)).2.2)) =
          ∏ c : Fin q × Fin q, NS c (α c) (Classical.choose (hst'.1 c)).2 (Classical.choose (hst'.2 c)).2 := by
        apply Finset.prod_congr rfl; intro c _
        rw [(hp1 c).2, (hp2 c).2]
        have haux_s : ∀ (u t' : Σ β : Fin (Kc c), ((k : Fin (deg c)) → Fin (nc c β k)) × Fin (mc c β))
            (h1 : u.1 = α c) (h2 : t'.1 = α c) (h12 : u.1 = t'.1),
            NS c u.1 u.2.2 (h12.symm ▸ t'.2.2) =
            NS c (α c) (cast (congrArg (fun a => Fin (mc c a)) h1) u.2.2)
              (cast (congrArg (fun a => Fin (mc c a)) h2) t'.2.2) := by
          rintro ⟨a1, f1, g1⟩ ⟨b1, f2, g2⟩ h1 h2 h12
          dsimp only at h1 h2; subst h1 h2; rfl
        exact haux_s _ _ (hst.1 c) (hst.2 c) (hα_st c)
      rw [hE_eq, hS_eq]
      field_simp [hcw_ne]
    · have hnst' : ¬ ((∀ c, ∃ p, emb_c c p = restrictSpin (hCellSub c) s) ∧
                      (∀ c, ∃ p, emb_c c p = restrictSpin (hCellSub c) t)) :=
        fun h => hst ⟨(hiff_sec s).mp h.1, (hiff_sec t).mp h.2⟩
      rw [dif_neg hnst']
      by_cases h1 : ∀ c, (ec c (restrictSpin (hCellSub c) s)).1 = α c
      · have h2 : ¬ ∀ c, (ec c (restrictSpin (hCellSub c) t)).1 = α c := fun h2 => hst ⟨h1, h2⟩
        rw [if_neg h2, mul_zero, mul_zero]
      · rw [if_neg h1, zero_mul, zero_mul, mul_zero]
  rw [hρ_match]
  exact hsynth

end PerturbedThermalTriviality
