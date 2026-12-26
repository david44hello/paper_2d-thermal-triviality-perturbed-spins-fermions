-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.B2_PolymerTreeBound
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

set_option synthInstance.maxSize 4096

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder ContDiff

attribute [local instance] Classical.propDecidable

namespace PerturbedThermalTriviality

/-! ### 6. Exact BKAR Single-Tree / Rest-of-Forest Recursion (`b2ZTerm_bkar_recursion`) -/

/-- Helper: `iterEdgeDeriv es (F ∘ L) x = iterEdgeDeriv es F (L x)` when `L` is a continuous
linear map fixing `x` and every `symEdgeDir e` for `e ∈ es`. -/
private lemma iterEdgeDeriv_comp_linear_fixed {q : ℕ}
    (L : (Fin q → Fin q → ℝ) →L[ℝ] (Fin q → Fin q → ℝ))
    (es : List (Sym2 (Fin q)))
    (hL_dir : ∀ e ∈ es, L (symEdgeDir e) = symEdgeDir e)
    (F : (Fin q → Fin q → ℝ) → ℂ) (hF : ContDiff ℝ ∞ F) :
    ∀ x : Fin q → Fin q → ℝ, L x = x →
      iterEdgeDeriv es (fun t => F (L t)) x = iterEdgeDeriv es F x := by
  -- Prove the stronger statement: `∀ x, iterEdgeDeriv es (F ∘ L) x = iterEdgeDeriv es F (L x)`!
  have hgen : ∀ (l : List (Sym2 (Fin q))), (∀ e ∈ l, L (symEdgeDir e) = symEdgeDir e) →
      ∀ (x : Fin q → Fin q → ℝ), iterEdgeDeriv l (fun t => F (L t)) x = iterEdgeDeriv l F (L x) := by
    intro l
    induction l with
    | nil => intro _ x; rfl
    | cons e ls ih =>
      intro hl x
      have hle : L (symEdgeDir e) = symEdgeDir e := hl e List.mem_cons_self
      have hls : ∀ e' ∈ ls, L (symEdgeDir e') = symEdgeDir e' := fun e' he' => hl e' (List.mem_cons_of_mem _ he')
      have hfn : iterEdgeDeriv ls (fun t => F (L t)) = (iterEdgeDeriv ls F) ∘ L := by
        ext t; exact ih hls t
      change fderiv ℝ (iterEdgeDeriv ls (fun t => F (L t))) x (symEdgeDir e) =
        fderiv ℝ (iterEdgeDeriv ls F) (L x) (symEdgeDir e)
      rw [hfn]
      have hd : DifferentiableAt ℝ (iterEdgeDeriv ls F) (L x) :=
        (iterEdgeDeriv_contDiff ls hF).differentiable (by simp) |>.differentiableAt
      rw [fderiv_comp x hd L.differentiableAt, ContinuousLinearMap.comp_apply, L.fderiv, hle]
  intro x hx
  rw [hgen es hL_dir x, hx]

/-- Swapping two adjacent blocks of lengths `l₁, l₂` in `pfaffianList` when cross-contractions vanish. -/
private lemma pfaffianList_swap_blocks {κ : Type*} [Fintype κ]
    (W : Matrix κ κ ℂ) (P A B Q : List (κ → ℂ))
    (hortho : ∀ u ∈ A, ∀ v ∈ B, u ⬝ᵥ (W *ᵥ v) = 0 ∧ v ⬝ᵥ (W *ᵥ u) = 0) :
    pfaffianList W (P ++ A ++ B ++ Q) =
      ((-1 : ℂ) ^ (A.length * B.length)) * pfaffianList W (P ++ B ++ A ++ Q) := by
  -- Induction on `A`: move each element of `A` past `B` (incurring `(-1)^B.length` each time)!
  have hsingle : ∀ (P' : List (κ → ℂ)) (a : κ → ℂ) (B' Q' : List (κ → ℂ)),
      (∀ v ∈ B', a ⬝ᵥ (W *ᵥ v) = 0 ∧ v ⬝ᵥ (W *ᵥ a) = 0) →
      pfaffianList W (P' ++ a :: (B' ++ Q')) =
        ((-1 : ℂ) ^ B'.length) * pfaffianList W (P' ++ B' ++ a :: Q') := by
    intro P' a B' Q' haB
    induction B' generalizing P' with
    | nil => simp
    | cons b bs ihb =>
      simp only [List.cons_append, List.length_cons, pow_succ']
      rw [pfaffianList_swap_adj W P'.length P' a b (bs ++ Q') rfl (haB b List.mem_cons_self).1 (haB b List.mem_cons_self).2]
      have h1 := ihb (P' ++ [b]) (fun v hv => haB v (List.mem_cons_of_mem _ hv))
      simp only [List.append_assoc, List.singleton_append] at h1 ⊢
      rw [h1]; ring
  induction A generalizing P with
  | nil => simp
  | cons a as iha =>
    simp only [List.length_cons, List.cons_append, List.append_assoc]
    have h1 := iha (P ++ [a]) (fun u hu => hortho u (List.mem_cons_of_mem _ hu))
    simp only [List.append_assoc, List.singleton_append] at h1
    rw [List.cons_append] at h1
    have h2 := hsingle P a B (as ++ Q) (hortho a List.mem_cons_self)
    simp only [List.append_assoc] at h2
    rw [h1, List.cons_append, h2, ← mul_assoc, ← pow_add]
    congr 2; ring

/-- Gram-matrix congruence for `pfaffianList`: two equal-length vector lists with matching
bilinear pairings `u_i ⬝ᵥ (W *ᵥ u_j)` have equal Pfaffians. -/
lemma pfaffianList_congr_gram {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂]
    (W₁ : Matrix α₁ α₁ ℂ) (W₂ : Matrix α₂ α₂ ℂ)
    (n : ℕ) : ∀ (xs₁ : List (α₁ → ℂ)) (xs₂ : List (α₂ → ℂ))
    (h1 : xs₁.length = n) (h2 : xs₂.length = n),
    (∀ (i j : ℕ) (hi : i < n) (hj : j < n),
      xs₁[i]'(by omega) ⬝ᵥ (W₁ *ᵥ xs₁[j]'(by omega)) = xs₂[i]'(by omega) ⬝ᵥ (W₂ *ᵥ xs₂[j]'(by omega))) →
    pfaffianList W₁ xs₁ = pfaffianList W₂ xs₂ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs₁ xs₂ h1 h2 hpair
    cases xs₁ with
    | nil =>
      cases xs₂ with
      | nil => rw [pfaffianList, pfaffianList]
      | cons _ _ => simp at h1 h2; omega
    | cons c₁ cs₁ =>
      cases xs₂ with
      | nil => simp at h1 h2; omega
      | cons c₂ cs₂ =>
        rw [pfaffianList, pfaffianList]
        have hcs1 : cs₁.length + 1 = n := by simpa using h1
        have hcs2 : cs₂.length + 1 = n := by simpa using h2
        have hcs : cs₁.length = cs₂.length := by omega
        refine Finset.sum_bij (fun j _ => ⟨j.1, by have := j.2; omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.1, by have := j.2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          fun j _ => ?_
        have hj := j.2
        have h0j := hpair 0 (j.1 + 1) (by omega) (by omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0j
        have hlt : (cs₁.eraseIdx j.1).length < n := by rw [List.length_eraseIdx_of_lt hj]; omega
        have hrec : pfaffianList W₁ (cs₁.eraseIdx j.1) = pfaffianList W₂ (cs₂.eraseIdx j.1) := by
          apply ih _ hlt _ _ rfl (by rw [List.length_eraseIdx_of_lt hj, List.length_eraseIdx_of_lt (by omega), hcs])
          intro a b ha hb
          have ha_lt : a < cs₁.length - 1 := by rw [List.length_eraseIdx_of_lt hj] at ha; exact ha
          have hb_lt : b < cs₁.length - 1 := by rw [List.length_eraseIdx_of_lt hj] at hb; exact hb
          by_cases ha' : a < j.1 <;> by_cases hb' : b < j.1
          · rw [List.getElem_eraseIdx, dif_pos ha', List.getElem_eraseIdx, dif_pos hb',
                List.getElem_eraseIdx, dif_pos ha', List.getElem_eraseIdx, dif_pos hb']
            simpa using hpair (a + 1) (b + 1) (by omega) (by omega)
          · rw [List.getElem_eraseIdx, dif_pos ha', List.getElem_eraseIdx, dif_neg hb',
                List.getElem_eraseIdx, dif_pos ha', List.getElem_eraseIdx, dif_neg hb']
            simpa using hpair (a + 1) (b + 2) (by omega) (by omega)
          · rw [List.getElem_eraseIdx, dif_neg ha', List.getElem_eraseIdx, dif_pos hb',
                List.getElem_eraseIdx, dif_neg ha', List.getElem_eraseIdx, dif_pos hb']
            simpa using hpair (a + 2) (b + 1) (by omega) (by omega)
          · rw [List.getElem_eraseIdx, dif_neg ha', List.getElem_eraseIdx, dif_neg hb',
                List.getElem_eraseIdx, dif_neg ha', List.getElem_eraseIdx, dif_neg hb']
            simpa using hpair (a + 2) (b + 2) (by omega) (by omega)
        simp only [Fin.getElem_fin]
        rw [h0j, hrec]

set_option maxHeartbeats 600000 in
/-- Bubble-sorting a list of `m` insertions split into `S` and `Sᶜ` with disjoint labels and
vanishing cross-block contractions in `t` incurs TOTAL sign `+1`! -/
private lemma block_split_dyson_pfaffian
    {T K : Finset Site} {k₀ r m k q q₁ q₂ : ℕ}
    (C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
    (recs : Fin m → Σ x : T, InsRec T K k₀ r x)
    (S : Finset (Fin m)) (hScard : S.card = k) (hSccard : Sᶜ.card = m - k)
    (eS : Fin k ≃o S) (eSc : Fin (m - k) ≃o (Sᶜ : Finset (Fin m)))
    (hdisj_S : ∀ a ∈ S, ∀ b ∉ S, Disjoint ((recs a).2.labels (recs a).1) ((recs b).2.labels (recs b).1))
    (compOf : Fin m → Fin q) (eCompSplit : Fin q₁ ⊕ Fin q₂ ≃ Fin q)
    (comp1 : Fin k → Fin q₁) (comp2 : Fin (m - k) → Fin q₂)
    (hcomp1 : ∀ j : Fin k, compOf (eS j).1 = eCompSplit (Sum.inl (comp1 j)))
    (hcomp2 : ∀ j : Fin (m - k), compOf (eSc j).1 = eCompSplit (Sum.inr (comp2 j)))
    (t : Fin q → Fin q → ℝ)
    (ht_block : ∀ c₁ : Fin q₁, ∀ c₂ : Fin q₂,
      t (eCompSplit (Sum.inl c₁)) (eCompSplit (Sum.inr c₂)) = 0 ∧
      t (eCompSplit (Sum.inr c₂)) (eCompSplit (Sum.inl c₁)) = 0)
    (s : Fin m → ℝ) (hs_inj : Function.Injective s) :
    let σ := timeSortPerm s
    let σ₁ := timeSortPerm (fun j : Fin k => s (eS j).1)
    let σ₂ := timeSortPerm (fun j : Fin (m - k) => s (eSc j).1)
    let L_full : List (Fin q × MajoranaIdx T k₀) :=
      (List.finRange m).flatMap fun j => (recs (σ j)).2.auxModes.map fun a => (compOf (σ j), a)
    let L₁ : List (Fin q₁ × MajoranaIdx T k₀) :=
      (List.finRange k).flatMap fun j => (recs (eS (σ₁ j)).1).2.auxModes.map fun a => (comp1 (σ₁ j), a)
    let L₂ : List (Fin q₂ × MajoranaIdx T k₀) :=
      (List.finRange (m - k)).flatMap fun j => (recs (eSc (σ₂ j)).1).2.auxModes.map fun a => (comp2 (σ₂ j), a)
    let t₁ : Fin q₁ → Fin q₁ → ℝ := fun a b => t (eCompSplit (Sum.inl a)) (eCompSplit (Sum.inl b))
    let t₂ : Fin q₂ → Fin q₂ → ℝ := fun a b => t (eCompSplit (Sum.inr a)) (eCompSplit (Sum.inr b))
    (interSign (fun j => recs (σ j)) * pfaffianSingle C L_full t) •
      ((List.finRange m).foldr (fun j acc => (recs (σ j)).2.physOp * acc) 1) =
    ((interSign (fun j => recs (eS (σ₁ j)).1) * pfaffianSingle C L₁ t₁) •
      ((List.finRange k).foldr (fun j acc => (recs (eS (σ₁ j)).1).2.physOp * acc) 1)) *
    ((interSign (fun j => recs (eSc (σ₂ j)).1) * pfaffianSingle C L₂ t₂) •
      ((List.finRange (m - k)).foldr (fun j acc => (recs (eSc (σ₂ j)).1).2.physOp * acc) 1)) := by
  intro σ σ₁ σ₂ L_full L₁ L₂ t₁ t₂
  -- General list-level statement: for ANY list `l : List (Fin m)`, moving all `S`-elements
  -- ahead of `Sᶜ`-elements (preserving relative order in `S` and `Sᶜ`) leaves
  -- `(interSignList l * pfaffianSingle C (flatMap l) t) • foldr physOp l` INVARIANT!
  let interSignList : List (Fin m) → ℂ := fun l =>
    (-1 : ℂ) ^ (∑ i : Fin l.length, ∑ j : Fin l.length, if i < j then (recs l[i]).2.q * (recs l[j]).2.p else 0)
  let flatAux : List (Fin m) → List (Fin q × MajoranaIdx T k₀) := fun l =>
    l.flatMap fun a => (recs a).2.auxModes.map fun x => (compOf a, x)
  let foldPhys : List (Fin m) → ClOp K k₀ := fun l =>
    l.foldr (fun a acc => (recs a).2.physOp * acc) 1
  -- Adjacent swap of `a ∉ S` and `b ∈ S`:
  have hswap_ab : ∀ (P : List (Fin m)) (a b : Fin m) (Q : List (Fin m)), a ∉ S → b ∈ S →
      (interSignList (P ++ a :: b :: Q) * pfaffianSingle C (flatAux (P ++ a :: b :: Q)) t) • foldPhys (P ++ a :: b :: Q) =
      (interSignList (P ++ b :: a :: Q) * pfaffianSingle C (flatAux (P ++ b :: a :: Q)) t) • foldPhys (P ++ b :: a :: Q) := by
    intro P a b Q ha hb
    have hdisj_J : Disjoint (recs a).2.2.1.1 (recs b).2.2.1.1 := by
      rw [Finset.disjoint_left]; intro u hua hub
      exact Finset.disjoint_left.mp (hdisj_S b hb a ha)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hub))
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hua))
    -- 1) Physical operator swap gives `(-1)^(p_a * p_b)`
    have hphys : foldPhys (P ++ a :: b :: Q) =
        ((-1 : ℂ) ^ ((recs a).2.p * (recs b).2.p)) • foldPhys (P ++ b :: a :: Q) := by
      have hfold_app : ∀ l₁ l₂ : List (Fin m), foldPhys (l₁ ++ l₂) = foldPhys l₁ * foldPhys l₂ := fun l₁ l₂ => by
        induction l₁ with | nil => simp [foldPhys] | cons x xs ihx => simp only [List.cons_append, foldPhys, List.foldr_cons, ihx, Matrix.mul_assoc]
      rw [hfold_app, hfold_app]
      have hfold_ab : foldPhys (a :: b :: Q) = (recs a).2.physOp * ((recs b).2.physOp * foldPhys Q) := rfl
      have hfold_ba : foldPhys (b :: a :: Q) = (recs b).2.physOp * ((recs a).2.physOp * foldPhys Q) := rfl
      rw [hfold_ab, hfold_ba]
      have hcm : (recs a).2.physOp * (recs b).2.physOp =
          ((-1 : ℂ) ^ ((recs a).2.p * (recs b).2.p)) • ((recs b).2.physOp * (recs a).2.physOp) :=
        majoranaMonomial_comm_of_disjoint (recs a).2.2.1.1 (recs b).2.2.1.1 hdisj_J
      rw [← Matrix.mul_assoc (recs a).2.physOp, hcm, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    -- 2) Pfaffian swap gives `(-1)^(q_a * q_b)`
    have hpf : pfaffianSingle C (flatAux (P ++ a :: b :: Q)) t =
        ((-1 : ℂ) ^ ((recs a).2.q * (recs b).2.q)) * pfaffianSingle C (flatAux (P ++ b :: a :: Q)) t := by
      have ha_c : ∃ c₂ : Fin q₂, compOf a = eCompSplit (Sum.inr c₂) := by
        let ja := eSc.symm ⟨a, Finset.mem_compl.mpr ha⟩
        refine ⟨comp2 ja, ?_⟩
        have heq : (eSc ja).1 = a := congrArg Subtype.val (eSc.apply_symm_apply ⟨a, Finset.mem_compl.mpr ha⟩)
        rw [← heq, hcomp2]
      have hb_c : ∃ c₁ : Fin q₁, compOf b = eCompSplit (Sum.inl c₁) := by
        let jb := eS.symm ⟨b, hb⟩
        refine ⟨comp1 jb, ?_⟩
        have heq : (eS jb).1 = b := congrArg Subtype.val (eS.apply_symm_apply ⟨b, hb⟩)
        rw [← heq, hcomp1]
      rcases ha_c with ⟨c₂, hac⟩; rcases hb_c with ⟨c₁, hbc⟩
      unfold pfaffianSingle
      simp only [flatAux, List.flatMap_append, List.flatMap_cons, List.map_append]
      have haux_ortho : ∀ u ∈ ((recs a).2.auxModes.map fun x => (compOf a, x)).map (fun p => (Pi.single p (1 : ℂ) : Fin q × MajoranaIdx T k₀ → ℂ)),
          ∀ v ∈ ((recs b).2.auxModes.map fun x => (compOf b, x)).map (fun p => (Pi.single p (1 : ℂ) : Fin q × MajoranaIdx T k₀ → ℂ)),
          u ⬝ᵥ ((fun p₁ p₂ => (t p₁.1 p₂.1 : ℂ) * C p₁.2 p₂.2) *ᵥ v) = 0 ∧
          v ⬝ᵥ ((fun p₁ p₂ => (t p₁.1 p₂.1 : ℂ) * C p₁.2 p₂.2) *ᵥ u) = 0 := by
        intro u hu v hv
        rcases List.mem_map.mp hu with ⟨⟨ca, xa⟩, hxa, rfl⟩
        rcases List.mem_map.mp hxa with ⟨x, _, hca⟩; rcases Prod.mk.inj hca with ⟨rfl, rfl⟩
        rcases List.mem_map.mp hv with ⟨⟨cb, xb⟩, hxb, rfl⟩
        rcases List.mem_map.mp hxb with ⟨y, _, hcb⟩; rcases Prod.mk.inj hcb with ⟨rfl, rfl⟩
        simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          hac, hbc, (ht_block c₁ c₂).1, (ht_block c₁ c₂).2, Complex.ofReal_zero, zero_mul, and_self]
      have hswap := pfaffianList_swap_blocks (fun p₁ p₂ => (t p₁.1 p₂.1 : ℂ) * C p₁.2 p₂.2)
        ((flatAux P).map fun p => Pi.single p (1 : ℂ))
        (((recs a).2.auxModes.map fun x => (compOf a, x)).map fun p => Pi.single p (1 : ℂ))
        (((recs b).2.auxModes.map fun x => (compOf b, x)).map fun p => Pi.single p (1 : ℂ))
        ((flatAux Q).map fun p => Pi.single p (1 : ℂ)) haux_ortho
      have hlena : (((recs a).2.auxModes.map fun x => (compOf a, x)).map fun p => (Pi.single p (1 : ℂ) : Fin q × MajoranaIdx T k₀ → ℂ)).length = (recs a).2.q := by
        unfold InsRec.auxModes InsRec.q; rw [List.length_map, List.length_map, List.length_map, List.length_finRange]
      have hlenb : (((recs b).2.auxModes.map fun x => (compOf b, x)).map fun p => (Pi.single p (1 : ℂ) : Fin q × MajoranaIdx T k₀ → ℂ)).length = (recs b).2.q := by
        unfold InsRec.auxModes InsRec.q; rw [List.length_map, List.length_map, List.length_map, List.length_finRange]
      rw [hlena, hlenb] at hswap
      simpa only [flatAux, List.append_assoc] using hswap
    -- 3) `interSignList` is invariant mod 2 since `q_a * p_b ≡ q_b * p_a (mod 2)`!
    have hIS : interSignList (P ++ a :: b :: Q) = interSignList (P ++ b :: a :: Q) := by
      unfold interSignList
      let l1 := P ++ a :: b :: Q
      let l2 := P ++ b :: a :: Q
      have hlen1 : l1.length = P.length + 2 + Q.length := by simp [l1]; omega
      have hlen2 : l2.length = P.length + 2 + Q.length := by simp [l2]; omega
      let sw : Fin l1.length → Fin l2.length := fun i =>
        if i.1 = P.length then ⟨P.length + 1, by omega⟩
        else if i.1 = P.length + 1 then ⟨P.length, by omega⟩
        else ⟨i.1, by have := i.2; omega⟩
      let sw_inv : Fin l2.length → Fin l1.length := fun i =>
        if i.1 = P.length then ⟨P.length + 1, by omega⟩
        else if i.1 = P.length + 1 then ⟨P.length, by omega⟩
        else ⟨i.1, by have := i.2; omega⟩
      have hsw_lr : ∀ i : Fin l1.length, sw_inv (sw i) = i := fun i => by
        have := i.2; apply Fin.ext
        by_cases h1 : i.1 = P.length
        · simp [sw, sw_inv, h1]
        · by_cases h2 : i.1 = P.length + 1
          · simp [sw, sw_inv, h1, h2]
          · simp [sw, sw_inv, h1, h2]
      have hsw_rl : ∀ i : Fin l2.length, sw (sw_inv i) = i := fun i => by
        have := i.2; apply Fin.ext
        by_cases h1 : i.1 = P.length
        · simp [sw, sw_inv, h1]
        · by_cases h2 : i.1 = P.length + 1
          · simp [sw, sw_inv, h1, h2]
          · simp [sw, sw_inv, h1, h2]
      have hget : ∀ i : Fin l1.length, l2[sw i] = l1[i] := fun i => by
        have hi := i.2
        simp only [sw, l1, l2, Fin.getElem_fin]
        split_ifs with h1 h2
        · dsimp only
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          simp [h1]
        · dsimp only
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          simp [h2]
        · dsimp only
          by_cases hlt : i.1 < P.length
          · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hcons : ∀ (x y : Fin m) (n : ℕ) (hn : n < (x :: y :: Q).length), 2 ≤ n →
                (x :: y :: Q)[n]'hn = Q[n - 2]'(by simp at hn; omega) := by
              intro x y n hn h2; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h2; simp
            rw [hcons b a (i.1 - P.length) _ (by omega), hcons a b (i.1 - P.length) _ (by omega)]
      -- Every pair `(i, j)` with `i < j` stays ordered under `sw` EXCEPT `(P.length, P.length + 1)` which swaps `q_a * p_b` ↔ `q_b * p_a`!
      have hmod_sum :
          (∑ i : Fin l1.length, ∑ j : Fin l1.length, if i < j then (recs l1[i]).2.q * (recs l1[j]).2.p else 0) % 2 =
          (∑ i : Fin l2.length, ∑ j : Fin l2.length, if i < j then (recs l2[i]).2.q * (recs l2[j]).2.p else 0) % 2 := by
        -- Biject `Fin l1.length × Fin l1.length` to `Fin l2.length × Fin l2.length` via `(i, j) ↦ if (i, j) = (P, P+1) then (P, P+1) else (sw i, sw j)`!
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        let f : Fin l1.length × Fin l1.length → Fin l2.length × Fin l2.length := fun ij =>
          if ij.1.1 = P.length ∧ ij.2.1 = P.length + 1 then (⟨P.length, by omega⟩, ⟨P.length + 1, by omega⟩)
          else if ij.1.1 = P.length + 1 ∧ ij.2.1 = P.length then (⟨P.length + 1, by omega⟩, ⟨P.length, by omega⟩)
          else (sw ij.1, sw ij.2)
        let f_inv : Fin l2.length × Fin l2.length → Fin l1.length × Fin l1.length := fun uv =>
          if uv.1.1 = P.length ∧ uv.2.1 = P.length + 1 then (⟨P.length, by omega⟩, ⟨P.length + 1, by omega⟩)
          else if uv.1.1 = P.length + 1 ∧ uv.2.1 = P.length then (⟨P.length + 1, by omega⟩, ⟨P.length, by omega⟩)
          else (sw_inv uv.1, sw_inv uv.2)
        have hsw_val_eq : ∀ i : Fin l1.length, ((sw i).1 = P.length ↔ i.1 = P.length + 1) ∧ ((sw i).1 = P.length + 1 ↔ i.1 = P.length) := fun i => by
          dsimp only [sw]; split_ifs <;> dsimp only <;> omega
        have hsw_inv_val_eq : ∀ u : Fin l2.length, ((sw_inv u).1 = P.length ↔ u.1 = P.length + 1) ∧ ((sw_inv u).1 = P.length + 1 ↔ u.1 = P.length) := fun u => by
          dsimp only [sw_inv]; split_ifs <;> dsimp only <;> omega
        have hf_lr : ∀ ij, f_inv (f ij) = ij := fun ⟨i, j⟩ => by
          by_cases h1 : i.1 = P.length ∧ j.1 = P.length + 1
          · simp only [f, f_inv, h1, ↓reduceIte, true_and]; exact Prod.ext (Fin.ext h1.1.symm) (Fin.ext h1.2.symm)
          · by_cases h2 : i.1 = P.length + 1 ∧ j.1 = P.length
            · have hne : ¬ (P.length + 1 = P.length ∧ P.length = P.length + 1) := by omega
              simp only [f, f_inv, h1, h2, hne, ↓reduceIte, and_self]; exact Prod.ext (Fin.ext h2.1.symm) (Fin.ext h2.2.symm)
            · have hnot1 : ¬ ((sw i).1 = P.length ∧ (sw j).1 = P.length + 1) := by
                rw [(hsw_val_eq i).1, (hsw_val_eq j).2]; exact h2
              have hnot2 : ¬ ((sw i).1 = P.length + 1 ∧ (sw j).1 = P.length) := by
                rw [(hsw_val_eq i).2, (hsw_val_eq j).1]; exact h1
              simp only [f, f_inv, h1, h2, hnot1, hnot2, ↓reduceIte, hsw_lr]
        have hf_rl : ∀ uv, f (f_inv uv) = uv := fun ⟨u, v⟩ => by
          by_cases h1 : u.1 = P.length ∧ v.1 = P.length + 1
          · simp only [f, f_inv, h1, ↓reduceIte, true_and]; exact Prod.ext (Fin.ext h1.1.symm) (Fin.ext h1.2.symm)
          · by_cases h2 : u.1 = P.length + 1 ∧ v.1 = P.length
            · have hne : ¬ (P.length + 1 = P.length ∧ P.length = P.length + 1) := by omega
              simp only [f, f_inv, h1, h2, hne, ↓reduceIte, and_self]; exact Prod.ext (Fin.ext h2.1.symm) (Fin.ext h2.2.symm)
            · have hnot1 : ¬ ((sw_inv u).1 = P.length ∧ (sw_inv v).1 = P.length + 1) := by
                rw [(hsw_inv_val_eq u).1, (hsw_inv_val_eq v).2]; exact h2
              have hnot2 : ¬ ((sw_inv u).1 = P.length + 1 ∧ (sw_inv v).1 = P.length) := by
                rw [(hsw_inv_val_eq u).2, (hsw_inv_val_eq v).1]; exact h1
              simp only [f, f_inv, h1, h2, hnot1, hnot2, ↓reduceIte, hsw_rl]
        have hsum_eq :
            (∑ ij : Fin l2.length × Fin l2.length, if ij.1 < ij.2 then (recs l2[ij.1]).2.q * (recs l2[ij.2]).2.p else 0) =
            ∑ ij : Fin l1.length × Fin l1.length, if (f ij).1 < (f ij).2 then (recs l2[(f ij).1]).2.q * (recs l2[(f ij).2]).2.p else 0 := by
          symm
          refine Finset.sum_bij (fun ij _ => f ij) (fun _ _ => Finset.mem_univ _)
            (fun x _ y _ hxy => by rw [← hf_lr x, ← hf_lr y, hxy])
            (fun uv _ => ⟨f_inv uv, Finset.mem_univ _, hf_rl uv⟩) (fun _ _ => rfl)
        rw [hsum_eq]
        have hsum_mod : ∀ (U : Finset (Fin l1.length × Fin l1.length)) (g₁ g₂ : Fin l1.length × Fin l1.length → ℕ),
            (∀ x ∈ U, g₁ x % 2 = g₂ x % 2) → (∑ x ∈ U, g₁ x) % 2 = (∑ x ∈ U, g₂ x) % 2 := by
          intro U g₁ g₂ hg
          induction U using Finset.induction_on with
          | empty => simp
          | insert x s hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx, Nat.add_mod,
              hg x (Finset.mem_insert_self _ _), ih fun y hy => hg y (Finset.mem_insert_of_mem hy), ← Nat.add_mod]
        refine hsum_mod Finset.univ _ _ fun ⟨i, j⟩ _ => ?_
        have hcongr_pair : ∀ (p q : Fin l2.length × Fin l2.length), p = q →
            (if p.1 < p.2 then (recs l2[p.1]).2.q * (recs l2[p.2]).2.p else 0) =
            (if q.1 < q.2 then (recs l2[q.1]).2.q * (recs l2[q.2]).2.p else 0) := by
          rintro p _ rfl; rfl
        by_cases h1 : i.1 = P.length ∧ j.1 = P.length + 1
        · rw [hcongr_pair (f (i, j)) (⟨P.length, by omega⟩, ⟨P.length + 1, by omega⟩) (by simp only [f, h1, ↓reduceIte, and_self])]
          have hlt1 : i < j := by change i.1 < j.1; omega
          have hlt2 : (⟨P.length, by omega⟩ : Fin l2.length) < ⟨P.length + 1, by omega⟩ := by change P.length < P.length + 1; omega
          dsimp only
          rw [if_pos hlt1, if_pos hlt2]
          have hi1 : l1[i] = a := by rw [Fin.getElem_fin]; simp [l1, h1.1]
          have hj1 : l1[j] = b := by rw [Fin.getElem_fin]; simp [l1, h1.2, List.getElem_append_right (by omega : P.length ≤ P.length + 1)]
          have hi2 : l2[(⟨P.length, by omega⟩ : Fin l2.length)] = b := by simp [l2, Fin.getElem_fin, List.getElem_append_right (le_refl _)]
          have hj2 : l2[(⟨P.length + 1, by omega⟩ : Fin l2.length)] = a := by simp [l2, Fin.getElem_fin, List.getElem_append_right (by omega : P.length ≤ P.length + 1)]
          rw [hi1, hj1, hi2, hj2]
          have ha_p : (recs a).2.q % 2 = (recs a).2.p % 2 := by rcases (recs a).2.p_add_q_even with ⟨c, hc⟩; omega
          have hb_p : (recs b).2.q % 2 = (recs b).2.p % 2 := by rcases (recs b).2.p_add_q_even with ⟨c, hc⟩; omega
          rw [Nat.mul_mod (recs a).2.q, Nat.mul_mod (recs b).2.q, ha_p, hb_p, mul_comm]
        · by_cases h2 : i.1 = P.length + 1 ∧ j.1 = P.length
          · have hne : ¬ (P.length + 1 = P.length ∧ P.length = P.length + 1) := by omega
            rw [hcongr_pair (f (i, j)) (⟨P.length + 1, by omega⟩, ⟨P.length, by omega⟩) (by simp only [f, h1, h2, hne, ↓reduceIte, and_self])]
            have hnot1 : ¬ i < j := by change ¬ i.1 < j.1; omega
            have hnot2 : ¬ (⟨P.length + 1, by omega⟩ : Fin l2.length) < ⟨P.length, by omega⟩ := by change ¬ P.length + 1 < P.length; omega
            dsimp only
            rw [if_neg hnot1, if_neg hnot2]
          · rw [hcongr_pair (f (i, j)) (sw i, sw j) (by simp only [f, h1, h2, ↓reduceIte])]
            have hlt_iff : i < j ↔ sw i < sw j := by
              have hsw_val : ∀ u : Fin l1.length, (sw u).1 =
                  if u.1 = P.length then P.length + 1
                  else if u.1 = P.length + 1 then P.length
                  else u.1 := fun u => by
                dsimp only [sw]; split_ifs <;> rfl
              change i.1 < j.1 ↔ (sw i).1 < (sw j).1
              rw [hsw_val i, hsw_val j]
              split_ifs <;> omega
            dsimp only
            rw [hget i, hget j]
            by_cases hlt : i < j
            · rw [if_pos hlt, if_pos (hlt_iff.mp hlt)]
            · rw [if_neg hlt, if_neg (mt hlt_iff.mpr hlt)]
      have hpow_mod : ∀ u v : ℕ, u % 2 = v % 2 → (-1 : ℂ) ^ u = (-1 : ℂ) ^ v := fun u v h => by
        rw [← Nat.div_add_mod u 2, ← Nat.div_add_mod v 2, h, pow_add, pow_add, pow_mul, pow_mul]; norm_num
      exact hpow_mod _ _ hmod_sum
    -- 4) Total sign: `(-1)^(q_a * q_b) * (-1)^(p_a * p_b) = 1`!
    rw [hIS, hpf, hphys, smul_smul]
    congr 1
    have hmod_pq : ((recs a).2.q * (recs b).2.q + (recs a).2.p * (recs b).2.p) % 2 = 0 := by
      have ha_p : (recs a).2.q % 2 = (recs a).2.p % 2 := by rcases (recs a).2.p_add_q_even with ⟨c, hc⟩; omega
      have hb_p : (recs b).2.q % 2 = (recs b).2.p % 2 := by rcases (recs b).2.p_add_q_even with ⟨c, hc⟩; omega
      rw [Nat.add_mod, Nat.mul_mod, ha_p, hb_p, ← Nat.mul_mod]; omega
    have hsign1 : ((-1 : ℂ) ^ ((recs a).2.q * (recs b).2.q)) * ((-1 : ℂ) ^ ((recs a).2.p * (recs b).2.p)) = 1 := by
      rw [← pow_add, ← Nat.div_add_mod (_ + _) 2, hmod_pq, add_zero, pow_mul]; norm_num
    calc interSignList (P ++ b :: a :: Q) * (((-1 : ℂ) ^ ((recs a).2.q * (recs b).2.q)) * pfaffianSingle C _ t) *
          ((-1 : ℂ) ^ ((recs a).2.p * (recs b).2.p))
        = (((-1 : ℂ) ^ ((recs a).2.q * (recs b).2.q)) * ((-1 : ℂ) ^ ((recs a).2.p * (recs b).2.p))) *
          (interSignList (P ++ b :: a :: Q) * pfaffianSingle C _ t) := by ring
      _ = interSignList (P ++ b :: a :: Q) * pfaffianSingle C _ t := by rw [hsign1, one_mul]
  -- Bubble all `S`-elements in ANY list `l` to the front (`l.filter (· ∈ S) ++ l.filter (· ∉ S)`)!
  have hbubble : ∀ (l : List (Fin m)) (P : List (Fin m)),
      (interSignList (P ++ l) * pfaffianSingle C (flatAux (P ++ l)) t) • foldPhys (P ++ l) =
      (interSignList (P ++ l.filter (fun x => decide (x ∈ S)) ++ l.filter (fun x => decide (x ∉ S))) *
        pfaffianSingle C (flatAux (P ++ l.filter (fun x => decide (x ∈ S)) ++ l.filter (fun x => decide (x ∉ S)))) t) •
        foldPhys (P ++ l.filter (fun x => decide (x ∈ S)) ++ l.filter (fun x => decide (x ∉ S))) := by
    intro l
    induction l with
    | nil => intro P; simp
    | cons x xs ih =>
      intro P
      by_cases hx : x ∈ S
      · have h1 := ih (P ++ [x])
        simp only [List.append_assoc, List.singleton_append] at h1
        simpa [hx] using h1
      · have h1 := ih (P ++ [x])
        simp only [List.append_assoc, List.singleton_append] at h1
        rw [show P ++ x :: xs = P ++ x :: xs from rfl, h1]
        -- Move `x ∉ S` past `xs.filter (· ∈ S)` using `hswap_ab`!
        have hpass : ∀ (P' U Q' : List (Fin m)), (∀ y ∈ U, y ∈ S) →
            (interSignList (P' ++ x :: (U ++ Q')) * pfaffianSingle C (flatAux (P' ++ x :: (U ++ Q'))) t) • foldPhys (P' ++ x :: (U ++ Q')) =
            (interSignList (P' ++ U ++ x :: Q') * pfaffianSingle C (flatAux (P' ++ U ++ x :: Q')) t) • foldPhys (P' ++ U ++ x :: Q') := by
          intro P' U Q' hU
          induction U generalizing P' with
          | nil => simp
          | cons u us ihu =>
            simp only [List.cons_append]
            rw [hswap_ab P' x u (us ++ Q') hx (hU u List.mem_cons_self)]
            have h2 := ihu (P' ++ [u]) (fun y hy => hU y (List.mem_cons_of_mem _ hy))
            simp only [List.append_assoc, List.singleton_append] at h2 ⊢
            exact h2
        simpa [hx, List.append_assoc] using
          hpass P (xs.filter fun y => decide (y ∈ S)) (xs.filter fun y => decide (y ∉ S))
            (fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2)
  -- Apply `hbubble` to `l_σ := (List.finRange m).map σ`, noting its filters are `(List.finRange k).map (eS ∘ σ₁)` and `(List.finRange (m-k)).map (eSc ∘ σ₂)`!
  let l_σ : List (Fin m) := (List.finRange m).map σ
  let l₁ : List (Fin m) := (List.finRange k).map fun j => (eS (σ₁ j)).1
  let l₂ : List (Fin m) := (List.finRange (m - k)).map fun j => (eSc (σ₂ j)).1
  have hfilt1 : l_σ.filter (fun x => decide (x ∈ S)) = l₁ := by
    have hnd1 : (l_σ.filter (fun x => decide (x ∈ S))).Nodup :=
      ((List.nodup_finRange m).map σ.injective).filter _
    have hnd2 : l₁.Nodup :=
      (List.nodup_finRange k).map (fun a b h => σ₁.injective (eS.injective (Subtype.ext h)))
    have hpw1 : (l_σ.filter (fun x => decide (x ∈ S))).Pairwise (fun a b => s b < s a) := by
      refine List.Pairwise.filter _ ?_
      rw [List.pairwise_map]
      exact (List.pairwise_iff_getElem.mpr fun i j _ _ hij => by simp [hij]).imp
        fun {a b} hab => timeSortPerm_strictAnti hs_inj a b hab
    have hpw2 : l₁.Pairwise (fun a b => s b < s a) := by
      rw [List.pairwise_map]
      have hs1_inj : Function.Injective (fun j : Fin k => s (eS j).1) := fun a b h =>
        eS.injective (Subtype.ext (hs_inj h))
      exact (List.pairwise_iff_getElem.mpr fun i j _ _ hij => by simp [hij]).imp
        fun {a b} hab => timeSortPerm_strictAnti hs1_inj a b hab
    have hperm : (l_σ.filter (fun x => decide (x ∈ S))).Perm l₁ := by
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]; intro x
      simp only [l_σ, l₁, List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨_, hxS⟩; exact ⟨σ₁⁻¹ (eS.symm ⟨x, hxS⟩), by simp⟩
      · rintro ⟨j, rfl⟩; exact ⟨⟨σ⁻¹ (eS (σ₁ j)).1, by simp⟩, (eS (σ₁ j)).2⟩
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd h2 (lt_asymm h1)) hpw1 hpw2
  have hfilt2 : l_σ.filter (fun x => decide (x ∉ S)) = l₂ := by
    have hnd1 : (l_σ.filter (fun x => decide (x ∉ S))).Nodup :=
      ((List.nodup_finRange m).map σ.injective).filter _
    have hnd2 : l₂.Nodup :=
      (List.nodup_finRange (m - k)).map (fun a b h => σ₂.injective (eSc.injective (Subtype.ext h)))
    have hpw1 : (l_σ.filter (fun x => decide (x ∉ S))).Pairwise (fun a b => s b < s a) := by
      refine List.Pairwise.filter _ ?_
      rw [List.pairwise_map]
      exact (List.pairwise_iff_getElem.mpr fun i j _ _ hij => by simp [hij]).imp
        fun {a b} hab => timeSortPerm_strictAnti hs_inj a b hab
    have hpw2 : l₂.Pairwise (fun a b => s b < s a) := by
      rw [List.pairwise_map]
      have hs2_inj : Function.Injective (fun j : Fin (m - k) => s (eSc j).1) := fun a b h =>
        eSc.injective (Subtype.ext (hs_inj h))
      exact (List.pairwise_iff_getElem.mpr fun i j _ _ hij => by simp [hij]).imp
        fun {a b} hab => timeSortPerm_strictAnti hs2_inj a b hab
    have hperm : (l_σ.filter (fun x => decide (x ∉ S))).Perm l₂ := by
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]; intro x
      simp only [l_σ, l₂, List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨_, hxS⟩; exact ⟨σ₂⁻¹ (eSc.symm ⟨x, Finset.mem_compl.mpr hxS⟩), by simp⟩
      · rintro ⟨j, rfl⟩; exact ⟨⟨σ⁻¹ (eSc (σ₂ j)).1, by simp⟩, Finset.mem_compl.mp (eSc (σ₂ j)).2⟩
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd h2 (lt_asymm h1)) hpw1 hpw2
  have hlhs_eq :
      (interSign (fun j => recs (σ j)) * pfaffianSingle C L_full t) •
        ((List.finRange m).foldr (fun j acc => (recs (σ j)).2.physOp * acc) 1) =
      (interSignList l_σ * pfaffianSingle C (flatAux l_σ) t) • foldPhys l_σ := by
    have hIS : interSign (fun j => recs (σ j)) = interSignList l_σ := by
      unfold interSign interSignList
      have hlen : l_σ.length = m := by simp [l_σ]
      congr 1
      refine Finset.sum_bij (fun i _ => (⟨i.1, by have := i.2; omega⟩ : Fin l_σ.length)) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.1, by have := i.2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        fun i _ => Finset.sum_bij (fun j _ => (⟨j.1, by have := j.2; omega⟩ : Fin l_σ.length)) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.1, by have := j.2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          fun j _ => by
            have hi : l_σ[i.1]'(by have := i.2; omega) = σ i := by simp [l_σ]
            have hj : l_σ[j.1]'(by have := j.2; omega) = σ j := by simp [l_σ]
            refine if_congr Iff.rfl ?_ rfl
            rw [Fin.getElem_fin, Fin.getElem_fin, hi, hj]
    have hflat : L_full = flatAux l_σ := by simp [L_full, flatAux, l_σ, List.flatMap_map]
    have hfold : ((List.finRange m).foldr (fun j acc => (recs (σ j)).2.physOp * acc) 1) = foldPhys l_σ := by
      simp [foldPhys, l_σ, List.foldr_map]
    rw [hIS, hflat, hfold]
  rw [hlhs_eq, show l_σ = [] ++ l_σ from rfl, hbubble l_σ [], List.nil_append, hfilt1, hfilt2]
  -- Now factor `interSignList (l₁ ++ l₂)`, `pfaffianSingle C (flatAux (l₁ ++ l₂)) t`, and `foldPhys (l₁ ++ l₂)`!
  have hfold_split : foldPhys (l₁ ++ l₂) =
      ((List.finRange k).foldr (fun j acc => (recs (eS (σ₁ j)).1).2.physOp * acc) 1) *
      ((List.finRange (m - k)).foldr (fun j acc => (recs (eSc (σ₂ j)).1).2.physOp * acc) 1) := by
    have hfold_app : ∀ a b : List (Fin m), foldPhys (a ++ b) = foldPhys a * foldPhys b := fun a b => by
      induction a with | nil => simp [foldPhys] | cons x xs ihx => simp only [List.cons_append, foldPhys, List.foldr_cons, ihx, Matrix.mul_assoc]
    rw [hfold_app]; simp [foldPhys, l₁, l₂, List.foldr_map]
  have hpf_split : pfaffianSingle C (flatAux (l₁ ++ l₂)) t =
      pfaffianSingle C L₁ t₁ * pfaffianSingle C L₂ t₂ := by
    have hfa : flatAux (l₁ ++ l₂) =
        (L₁.map fun p => (eCompSplit (Sum.inl p.1), p.2)) ++
        (L₂.map fun p => (eCompSplit (Sum.inr p.1), p.2)) := by
      simp only [flatAux, List.flatMap_append, l₁, l₂, L₁, L₂, List.flatMap_map, List.map_flatMap, List.map_map]
      congr 1
      · congr 1; funext j; simp [Function.comp_def, hcomp1]
      · congr 1; funext j; simp [Function.comp_def, hcomp2]
    unfold pfaffianSingle
    rw [hfa, List.map_append]
    let Wfull : Matrix (Fin q × MajoranaIdx T k₀) (Fin q × MajoranaIdx T k₀) ℂ :=
      fun p₁ p₂ => (t p₁.1 p₂.1 : ℂ) * C p₁.2 p₂.2
    let xs1 : List (Fin q × MajoranaIdx T k₀ → ℂ) :=
      (L₁.map fun p => (eCompSplit (Sum.inl p.1), p.2)).map fun p => Pi.single p (1 : ℂ)
    let xs2 : List (Fin q × MajoranaIdx T k₀ → ℂ) :=
      (L₂.map fun p => (eCompSplit (Sum.inr p.1), p.2)).map fun p => Pi.single p (1 : ℂ)
    have hpf_app := pfaffianList_append_of_ortho Wfull xs1.length xs1 xs2 rfl (fun u hu v hv => by
      rcases List.mem_map.mp hu with ⟨⟨ca, xa⟩, hxa, rfl⟩
      rcases List.mem_map.mp hxa with ⟨⟨c₁, _⟩, _, hca⟩; rcases Prod.mk.inj hca with ⟨rfl, rfl⟩
      rcases List.mem_map.mp hv with ⟨⟨cb, xb⟩, hxb, rfl⟩
      rcases List.mem_map.mp hxb with ⟨⟨c₂, _⟩, _, hcb⟩; rcases Prod.mk.inj hcb with ⟨rfl, rfl⟩
      simp [Wfull, dotProduct, Matrix.mulVec, Pi.single_apply, (ht_block c₁ c₂).1, (ht_block c₁ c₂).2])
    change pfaffianList Wfull (xs1 ++ xs2) = _
    rw [hpf_app]
    -- Match each factor with `pfaffianSingle C L₁ t₁` and `pfaffianSingle C L₂ t₂`!
    congr 1
    · refine pfaffianList_congr_gram _ _ L₁.length _ _ (by simp [xs1]) (by simp) fun i j hi hj => ?_
      simp [xs1, Wfull, dotProduct, Matrix.mulVec, Pi.single_apply, t₁]
    · refine pfaffianList_congr_gram _ _ L₂.length _ _ (by simp [xs2]) (by simp) fun i j hi hj => ?_
      simp [xs2, Wfull, dotProduct, Matrix.mulVec, Pi.single_apply, t₂]
  have hIS_split : interSignList (l₁ ++ l₂) =
      ((-1 : ℂ) ^ ((∑ a : Fin k, (recs (eS (σ₁ a)).1).2.q) * (∑ b : Fin (m - k), (recs (eSc (σ₂ b)).1).2.p))) *
      interSign (fun j => recs (eS (σ₁ j)).1) * interSign (fun j => recs (eSc (σ₂ j)).1) := by
    unfold interSignList interSign
    rw [← pow_add, ← pow_add]; congr 1
    have hlen1 : l₁.length = k := by simp [l₁]
    have hlen2 : l₂.length = m - k := by simp [l₂]
    have hlen12 : (l₁ ++ l₂).length = k + (m - k) := by simp [hlen1, hlen2]
    let eIdx : Fin k ⊕ Fin (m - k) ≃ Fin (l₁ ++ l₂).length :=
      { toFun := fun x => match x with
          | Sum.inl i => ⟨i.1, by have := i.2; omega⟩
          | Sum.inr j => ⟨k + j.1, by have := j.2; omega⟩
        invFun := fun i => if h : i.1 < k then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - k, by have := i.2; omega⟩
        left_inv := fun x => by cases x with | inl i => simp [i.2] | inr j => simp [show ¬ k + j.1 < k by omega]
        right_inv := fun i => by
          by_cases h : i.1 < k
          · simp [h]
          · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp only; omega }
    rw [← Equiv.sum_comp eIdx]
    conv_lhs => enter [2, x]; rw [← Equiv.sum_comp eIdx]
    simp only [Fintype.sum_sum_type, eIdx, Equiv.coe_fn_mk]
    have hget1 : ∀ i : Fin k, (l₁ ++ l₂)[i.1]'(by omega) = (eS (σ₁ i)).1 := fun i => by
      rw [List.getElem_append_left (by omega)]; simp [l₁]
    have hget2 : ∀ j : Fin (m - k), (l₁ ++ l₂)[k + j.1]'(by omega) = (eSc (σ₂ j)).1 := fun j => by
      rw [List.getElem_append_right (by omega)]; simp [l₂, hlen1]
    have hcross0 : ∑ i : Fin (m - k), ∑ j : Fin k,
        (if (⟨k + i.1, by omega⟩ : Fin (l₁ ++ l₂).length) < ⟨j.1, by omega⟩ then
          (recs ((l₁ ++ l₂)[k + i.1]'(by omega))).2.q * (recs ((l₁ ++ l₂)[j.1]'(by omega))).2.p else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => if_neg (by change ¬ k + i.1 < j.1; omega)
    have hcross1 : ∑ i : Fin k, ∑ j : Fin (m - k),
        (if (⟨i.1, by omega⟩ : Fin (l₁ ++ l₂).length) < ⟨k + j.1, by omega⟩ then
          (recs ((l₁ ++ l₂)[i.1]'(by omega))).2.q * (recs ((l₁ ++ l₂)[k + j.1]'(by omega))).2.p else 0) =
        (∑ a : Fin k, (recs (eS (σ₁ a)).1).2.q) * (∑ b : Fin (m - k), (recs (eSc (σ₂ b)).1).2.p) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      rw [if_pos (by change i.1 < k + j.1; omega), hget1, hget2]
    have h11 : ∑ i : Fin k, ∑ j : Fin k,
        (if (⟨i.1, by omega⟩ : Fin (l₁ ++ l₂).length) < ⟨j.1, by omega⟩ then
          (recs ((l₁ ++ l₂)[i.1]'(by omega))).2.q * (recs ((l₁ ++ l₂)[j.1]'(by omega))).2.p else 0) =
        ∑ i : Fin k, ∑ j : Fin k, if i < j then (recs (eS (σ₁ i)).1).2.q * (recs (eS (σ₁ j)).1).2.p else 0 := by
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      refine if_congr Iff.rfl ?_ rfl
      rw [hget1 i, hget1 j]
    have h22 : ∑ i : Fin (m - k), ∑ j : Fin (m - k),
        (if (⟨k + i.1, by omega⟩ : Fin (l₁ ++ l₂).length) < ⟨k + j.1, by omega⟩ then
          (recs ((l₁ ++ l₂)[k + i.1]'(by omega))).2.q * (recs ((l₁ ++ l₂)[k + j.1]'(by omega))).2.p else 0) =
        ∑ i : Fin (m - k), ∑ j : Fin (m - k), if i < j then (recs (eSc (σ₂ i)).1).2.q * (recs (eSc (σ₂ j)).1).2.p else 0 := by
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      refine if_congr (by change k + i.1 < k + j.1 ↔ i.1 < j.1; omega) ?_ rfl
      rw [hget2 i, hget2 j]
    simp_rw [Finset.sum_add_distrib]
    simp only [Fin.getElem_fin]
    rw [hcross0, zero_add, hcross1, h11, h22]; ring
  rw [hfold_split, hpf_split, hIS_split, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hL1_len : L₁.length = ∑ a : Fin k, (recs (eS (σ₁ a)).1).2.q := by
    simp only [L₁, List.length_flatMap]
    have h1 : ∀ (l : List (Fin k)), l.Nodup →
        (l.map fun j => ((recs (eS (σ₁ j)).1).2.auxModes.map fun a => (comp1 (σ₁ j), a)).length).sum =
        ∑ j ∈ l.toFinset, (recs (eS (σ₁ j)).1).2.q := fun l => by
      induction l with
      | nil => intro _; simp
      | cons a tl iht =>
        intro hnd; rcases List.nodup_cons.mp hnd with ⟨hat, hndt⟩
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (show a ∉ tl.toFinset from fun h => hat (List.mem_toFinset.mp h)), iht hndt]
        congr 1; unfold InsRec.auxModes InsRec.q; rw [List.length_map, List.length_map, List.length_finRange]
    rw [h1 _ (List.nodup_finRange k)]; congr 1; ext j; simp
  by_cases hEv : Even (∑ a : Fin k, (recs (eS (σ₁ a)).1).2.q)
  · have hsign1 : (-1 : ℂ) ^ ((∑ a : Fin k, (recs (eS (σ₁ a)).1).2.q) * (∑ b : Fin (m - k), (recs (eSc (σ₂ b)).1).2.p)) = 1 :=
      (hEv.mul_right _).neg_one_pow
    rw [hsign1, one_mul]; congr 1; ring
  · have hOdd : Odd (L₁.map fun p => (Pi.single p (1 : ℂ) : Fin q₁ × MajoranaIdx T k₀ → ℂ)).length := by
      rw [List.length_map, hL1_len]; exact Nat.not_even_iff_odd.mp hEv
    have h0 : pfaffianSingle C L₁ t₁ = 0 := pfaffianList_odd_zero _ _ _ rfl hOdd
    rw [h0]; simp

private lemma measurableEquiv_piCongrLeft_real_apply {α β : Type*} (e : α ≃ β) (f : α → ℝ) (b : β) :
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) e f b = f (e.symm b) := by
  change Equiv.piCongrLeft (fun _ => ℝ) e f b = f (e.symm b)
  rw [Equiv.piCongrLeft_apply_eq_cast]; rfl

private lemma volume_preserving_piCongrLeft_real {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    MeasureTheory.MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e)
      MeasureTheory.volume MeasureTheory.volume := by
  refine ⟨(MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).measurable, ?_⟩
  symm; apply MeasureTheory.Measure.pi_eq; intro s hs
  rw [MeasureTheory.Measure.map_apply (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).measurable (MeasurableSet.univ_pi hs)]
  have hpre_pi : (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun a => s (e a)) := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
      measurableEquiv_piCongrLeft_real_apply]
    exact ⟨fun h a => by simpa using h (e a), fun h b => by simpa using h (e.symm b)⟩
  rw [hpre_pi, MeasureTheory.volume_pi_pi]
  exact Equiv.prod_comp e (fun b => MeasureTheory.volume (s b))

/-- Helper: Fubini factorization of the unit hypercube integral over `Sym2 (Fin q)` when `Fin q`
is partitioned via `e : Fin q₁ ⊕ Fin q₂ ≃ Fin q` and the integrand factors as `f₁(w₁) * f₂(w₂)`
with no dependence on cross-edges. -/
private lemma bkar_cube_integral_factor {q q₁ q₂ : ℕ}
    (e : Fin q₁ ⊕ Fin q₂ ≃ Fin q)
    (f₁ : (Sym2 (Fin q₁) → ℝ) → ℂ) (f₂ : (Sym2 (Fin q₂) → ℝ) → ℂ) :
    let emb1 : Sym2 (Fin q₁) ↪ Sym2 (Fin q) := ⟨Sym2.map (fun a => e (Sum.inl a)),
      Sym2.map.injective (e.injective.comp Sum.inl_injective)⟩
    let emb2 : Sym2 (Fin q₂) ↪ Sym2 (Fin q) := ⟨Sym2.map (fun b => e (Sum.inr b)),
      Sym2.map.injective (e.injective.comp Sum.inr_injective)⟩
    ∫ w in Set.univ.pi (fun _ : Sym2 (Fin q) => Set.Icc (0 : ℝ) 1),
      f₁ (fun e₁ => w (emb1 e₁)) * f₂ (fun e₂ => w (emb2 e₂)) =
    (∫ w₁ in Set.univ.pi (fun _ : Sym2 (Fin q₁) => Set.Icc (0 : ℝ) 1), f₁ w₁) *
    (∫ w₂ in Set.univ.pi (fun _ : Sym2 (Fin q₂) => Set.Icc (0 : ℝ) 1), f₂ w₂) := by
  intro emb1 emb2
  let E₁ : Finset (Sym2 (Fin q)) := Finset.univ.image emb1
  let E₂ : Finset (Sym2 (Fin q)) := Finset.univ.image emb2
  have hdisj12 : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, heq⟩
    rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
    simp only [emb1, emb2, Function.Embedding.coeFn_mk, Sym2.map_mk] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Sum.inr_ne_inl (e.injective h)
  let E_rest : Finset (Sym2 (Fin q)) := (E₁ ∪ E₂)ᶜ
  -- Equivalence `Sym2 (Fin q) ≃ (Sym2 (Fin q₁) ⊕ Sym2 (Fin q₂)) ⊕ E_rest`
  let eqE : Sym2 (Fin q) ≃ (Sym2 (Fin q₁) ⊕ Sym2 (Fin q₂)) ⊕ {x : Sym2 (Fin q) // x ∈ E_rest} :=
    { toFun := fun x =>
        if h1 : x ∈ E₁ then Sum.inl (Sum.inl (Classical.choose (Finset.mem_image.mp h1)))
        else if h2 : x ∈ E₂ then Sum.inl (Sum.inr (Classical.choose (Finset.mem_image.mp h2)))
        else Sum.inr ⟨x, Finset.mem_compl.mpr (by rw [Finset.mem_union]; tauto)⟩
      invFun := fun y => match y with
        | Sum.inl (Sum.inl e₁) => emb1 e₁
        | Sum.inl (Sum.inr e₂) => emb2 e₂
        | Sum.inr z => z.1
      left_inv := fun x => by
        by_cases h1 : x ∈ E₁
        · simp only [h1, ↓reduceDIte]; exact (Classical.choose_spec (Finset.mem_image.mp h1)).2
        · by_cases h2 : x ∈ E₂
          · simp only [h1, h2, ↓reduceDIte]; exact (Classical.choose_spec (Finset.mem_image.mp h2)).2
          · simp only [h1, h2, ↓reduceDIte]
      right_inv := fun y => by
        cases y with
        | inl y' =>
          cases y' with
          | inl e₁ =>
            have hm : emb1 e₁ ∈ E₁ := Finset.mem_image_of_mem _ (Finset.mem_univ e₁)
            simp only [hm, ↓reduceDIte]
            congr 2; exact emb1.injective (Classical.choose_spec (Finset.mem_image.mp hm)).2
          | inr e₂ =>
            have hm : emb2 e₂ ∈ E₂ := Finset.mem_image_of_mem _ (Finset.mem_univ e₂)
            have hnot : emb2 e₂ ∉ E₁ := Finset.disjoint_right.mp hdisj12 hm
            simp only [hnot, hm, ↓reduceDIte]
            congr 2; exact emb2.injective (Classical.choose_spec (Finset.mem_image.mp hm)).2
        | inr z =>
          have hnot1 : z.1 ∉ E₁ := fun h => Finset.mem_compl.mp z.2 (Finset.mem_union_left _ h)
          have hnot2 : z.1 ∉ E₂ := fun h => Finset.mem_compl.mp z.2 (Finset.mem_union_right _ h)
          simp only [hnot1, hnot2, ↓reduceDIte] }
  let e1 : (Sym2 (Fin q) → ℝ) ≃ᵐ ((Sym2 (Fin q₁) ⊕ Sym2 (Fin q₂)) ⊕ {x : Sym2 (Fin q) // x ∈ E_rest} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) eqE
  let e2 : ((Sym2 (Fin q₁) ⊕ Sym2 (Fin q₂)) ⊕ {x : Sym2 (Fin q) // x ∈ E_rest} → ℝ) ≃ᵐ
      ((Sym2 (Fin q₁) ⊕ Sym2 (Fin q₂) → ℝ) × ({x : Sym2 (Fin q) // x ∈ E_rest} → ℝ)) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)
  let e3 : ((Sym2 (Fin q₁) ⊕ Sym2 (Fin q₂) → ℝ) × ({x : Sym2 (Fin q) // x ∈ E_rest} → ℝ)) ≃ᵐ
      (((Sym2 (Fin q₁) → ℝ) × (Sym2 (Fin q₂) → ℝ)) × ({x : Sym2 (Fin q) // x ∈ E_rest} → ℝ)) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)).prodCongr (MeasurableEquiv.refl _)
  let eAll := (e1.trans e2).trans e3
  have hmp1 : MeasureTheory.MeasurePreserving e1 MeasureTheory.volume MeasureTheory.volume :=
    volume_preserving_piCongrLeft_real eqE
  have hmp2 : MeasureTheory.MeasurePreserving e2 MeasureTheory.volume (MeasureTheory.volume.prod MeasureTheory.volume) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ => (MeasureTheory.volume : MeasureTheory.Measure ℝ))
  have hmp3 : MeasureTheory.MeasurePreserving e3 (MeasureTheory.volume.prod MeasureTheory.volume)
      ((MeasureTheory.volume.prod MeasureTheory.volume).prod MeasureTheory.volume) :=
    (MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ => (MeasureTheory.volume : MeasureTheory.Measure ℝ))).prod
      (MeasureTheory.MeasurePreserving.id _)
  have hmpAll : MeasureTheory.MeasurePreserving eAll MeasureTheory.volume
      ((MeasureTheory.volume.prod MeasureTheory.volume).prod MeasureTheory.volume) :=
    (hmp1.trans hmp2).trans hmp3
  let I1 := Set.univ.pi (fun _ : Sym2 (Fin q₁) => Set.Icc (0 : ℝ) 1)
  let I2 := Set.univ.pi (fun _ : Sym2 (Fin q₂) => Set.Icc (0 : ℝ) 1)
  let Ir := Set.univ.pi (fun _ : {x : Sym2 (Fin q) // x ∈ E_rest} => Set.Icc (0 : ℝ) 1)
  have heAll_apply : ∀ w : Sym2 (Fin q) → ℝ,
      eAll w = ((fun e₁ => w (emb1 e₁), fun e₂ => w (emb2 e₂)), fun z => w z.1) := fun w => by
    simp only [eAll, e1, e2, e3, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_sumPiEquivProdPi]
    change (((e1 w) ∘ Sum.inl ∘ Sum.inl, (e1 w) ∘ Sum.inl ∘ Sum.inr), (e1 w) ∘ Sum.inr) = _
    simp only [e1, Function.comp_def, measurableEquiv_piCongrLeft_real_apply, eqE, Equiv.coe_fn_symm_mk]
  have hpre : eAll ⁻¹' ((I1 ×ˢ I2) ×ˢ Ir) = Set.univ.pi (fun _ : Sym2 (Fin q) => Set.Icc (0 : ℝ) 1) := by
    ext w
    simp only [Set.mem_preimage, heAll_apply, Set.mem_prod, I1, I2, Ir, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨⟨h1, h2⟩, hr⟩ x
      have hlr := eqE.symm_apply_apply x
      cases hq : eqE x with
      | inl y => cases y with
        | inl a => rw [← hlr, hq]; exact h1 a
        | inr b => rw [← hlr, hq]; exact h2 b
      | inr z => rw [← hlr, hq]; exact hr z
    · intro hw; exact ⟨⟨fun _ => hw _, fun _ => hw _⟩, fun _ => hw _⟩
  have hfn : (fun w : Sym2 (Fin q) → ℝ => f₁ (fun e₁ => w (emb1 e₁)) * f₂ (fun e₂ => w (emb2 e₂))) =
      (fun w : Sym2 (Fin q) → ℝ => (f₁ (eAll w).1.1 * f₂ (eAll w).1.2) * (1 : ℂ)) := by
    funext w; simp only [heAll_apply, mul_one]
  rw [← hpre, hfn, hmpAll.setIntegral_preimage_emb eAll.measurableEmbedding
      (fun p : ((Sym2 (Fin q₁) → ℝ) × (Sym2 (Fin q₂) → ℝ)) × ({x : Sym2 (Fin q) // x ∈ E_rest} → ℝ) =>
        (f₁ p.1.1 * f₂ p.1.2) * (1 : ℂ)) ((I1 ×ˢ I2) ×ˢ Ir),
    MeasureTheory.setIntegral_prod_mul (f := fun p : (Sym2 (Fin q₁) → ℝ) × (Sym2 (Fin q₂) → ℝ) => f₁ p.1 * f₂ p.2)
      (g := fun _ : {x : Sym2 (Fin q) // x ∈ E_rest} → ℝ => (1 : ℂ)),
    MeasureTheory.setIntegral_prod_mul f₁ f₂]
  have hvol_Ir : ∫ _ in Ir, (1 : ℂ) = 1 := by
    have hvol_enn : MeasureTheory.volume Ir = 1 := by
      simp only [Ir, MeasureTheory.volume_pi_pi, Real.volume_Icc]
      rw [show (1 : ℝ) - 0 = 1 by norm_num, ENNReal.ofReal_one, Finset.prod_const_one]
    have hvol : MeasureTheory.volume.real Ir = 1 := by simp [MeasureTheory.Measure.real, hvol_enn]
    simp [MeasureTheory.setIntegral_const, hvol]
  rw [hvol_Ir, mul_one]

/-- Factoring an integral of a matrix product over `symDysonCube β m` along a subset `S ⊆ Fin m`. -/
lemma b2_cube_split_factor {K : Finset Site} {k₀ m k : ℕ}
    (β : ℝ) (S : Finset (Fin m)) (hSc : S.card = k)
    (F1 : (Fin k → ℝ) → ClOp K k₀) (F2 : (Fin (m - k) → ℝ) → ClOp K k₀)
    (hint1 : MeasureTheory.IntegrableOn F1 (symDysonCube β k) MeasureTheory.volume)
    (hint2 : MeasureTheory.IntegrableOn F2 (symDysonCube β (m - k)) MeasureTheory.volume) :
    let eS : Fin k ≃o S := S.orderIsoOfFin hSc
    let eSc : Fin (m - k) ≃o (Sᶜ : Finset (Fin m)) :=
      Sᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hSc])
    (∫ s in symDysonCube β m, F1 (fun j => s (eS j).1) * F2 (fun j => s (eSc j).1)) =
    (∫ s₁ in symDysonCube β k, F1 s₁) * (∫ s₂ in symDysonCube β (m - k), F2 s₂) := by
  intro eS eSc
  let eqS : Fin m ≃ Fin k ⊕ Fin (m - k) :=
    { toFun := fun i => if h : i ∈ S then Sum.inl (eS.symm ⟨i, h⟩) else Sum.inr (eSc.symm ⟨i, Finset.mem_compl.mpr h⟩)
      invFun := Sum.elim (fun j => (eS j).1) (fun j => (eSc j).1)
      left_inv := fun i => by by_cases h : i ∈ S <;> simp [h]
      right_inv := fun x => by cases x with | inl j => simp [(eS j).2] | inr j => simp [Finset.mem_compl.mp (eSc j).2] }
  let eCube : (Fin m → ℝ) ≃ᵐ (Fin k → ℝ) × (Fin (m - k) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eqS).trans (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))
  have heCube_apply : ∀ s : Fin m → ℝ,
      eCube s = (fun j => s (eS j).1, fun j => s (eSc j).1) := fun s => by
    simp only [eCube, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_sumPiEquivProdPi]
    change (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eqS s ∘ Sum.inl,
            MeasurableEquiv.piCongrLeft (fun _ => ℝ) eqS s ∘ Sum.inr) = _
    simp only [Function.comp_def, measurableEquiv_piCongrLeft_real_apply, eqS, Equiv.coe_fn_symm_mk,
      Sum.elim_inl, Sum.elim_inr]
  have hmpCube : MeasureTheory.MeasurePreserving eCube MeasureTheory.volume
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (volume_preserving_piCongrLeft_real eqS).trans
      (MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ => (MeasureTheory.volume : MeasureTheory.Measure ℝ)))
  have hpreCube : eCube ⁻¹' (symDysonCube β k ×ˢ symDysonCube β (m - k)) = symDysonCube β m := by
    ext s
    simp only [Set.mem_preimage, heCube_apply, Set.mem_prod, symDysonCube, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i ∈ S
      · have heq : (eS (eS.symm ⟨i, hi⟩)).1 = i := congrArg Subtype.val (eS.apply_symm_apply ⟨i, hi⟩)
        rw [← heq]; exact h1 _
      · have heq : (eSc (eSc.symm ⟨i, Finset.mem_compl.mpr hi⟩)).1 = i :=
          congrArg Subtype.val (eSc.apply_symm_apply ⟨i, Finset.mem_compl.mpr hi⟩)
        rw [← heq]; exact h2 _
    · intro h; exact ⟨fun j => h (eS j).1, fun j => h (eSc j).1⟩
  have hfn_eq : (fun s : Fin m → ℝ => F1 (fun j => s (eS j).1) * F2 (fun j => s (eSc j).1)) =
      fun s => F1 (eCube s).1 * F2 (eCube s).2 := by
    funext s; simp only [heCube_apply]
  rw [← hpreCube, hfn_eq, hmpCube.setIntegral_preimage_emb eCube.measurableEmbedding
    (fun p : (Fin k → ℝ) × (Fin (m - k) → ℝ) => F1 p.1 * F2 p.2)
    (symDysonCube β k ×ˢ symDysonCube β (m - k))]
  ext σ₁ σ₂
  let ev : (FockBasis K k₀) → (FockBasis K k₀) → (ClOp K k₀ →L[ℝ] ℂ) := fun a b =>
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M a b
        map_add' := fun _ _ => rfl
        map_smul' := fun r M => by simp [Complex.real_smul] }
  have hint12 : MeasureTheory.IntegrableOn (fun p : (Fin k → ℝ) × (Fin (m - k) → ℝ) => F1 p.1 * F2 p.2)
      (symDysonCube β k ×ˢ symDysonCube β (m - k)) (MeasureTheory.volume.prod MeasureTheory.volume) := by
    rw [MeasureTheory.IntegrableOn, ← MeasureTheory.Measure.prod_restrict]
    exact (hint1.norm.mul_prod hint2.norm).mono'
      ((hint1.aestronglyMeasurable.comp_fst).mul (hint2.aestronglyMeasurable.comp_snd))
      (Filter.Eventually.of_forall fun p => norm_mul_le _ _)
  change ev σ₁ σ₂ (∫ p : (Fin k → ℝ) × (Fin (m - k) → ℝ) in _, F1 p.1 * F2 p.2 ∂_) =
    ∑ τ, ev σ₁ τ (∫ s₁ in _, F1 s₁) * ev τ σ₂ (∫ s₂ in _, F2 s₂)
  rw [← (ev σ₁ σ₂).integral_comp_comm hint12]
  simp_rw [← (ev σ₁ _).integral_comp_comm hint1, ← (ev _ σ₂).integral_comp_comm hint2]
  have hmat_mul : (fun p : (Fin k → ℝ) × (Fin (m - k) → ℝ) => ev σ₁ σ₂ (F1 p.1 * F2 p.2)) =
      fun p => ∑ τ : FockBasis K k₀, ev σ₁ τ (F1 p.1) * ev τ σ₂ (F2 p.2) := by
    ext p; rfl
  rw [hmat_mul, integral_finset_sum' _ fun τ _ => by
    rw [← MeasureTheory.Measure.prod_restrict]
    exact ((ev σ₁ τ).integrable_comp hint1).mul_prod ((ev τ σ₂).integrable_comp hint2)]
  apply Finset.sum_congr rfl; intro τ _
  exact MeasureTheory.setIntegral_prod_mul (fun s₁ => ev σ₁ τ (F1 s₁)) (fun s₂ => ev τ σ₂ (F2 s₂))
    (symDysonCube β k) (symDysonCube β (m - k))

/-- Integrability of a split matrix product on `symDysonCube β m`. -/
lemma b2_cube_split_integrableOn {K : Finset Site} {k₀ m k : ℕ}
    (β : ℝ) (S : Finset (Fin m)) (hSc : S.card = k)
    (F1 : (Fin k → ℝ) → ClOp K k₀) (F2 : (Fin (m - k) → ℝ) → ClOp K k₀)
    (hint1 : MeasureTheory.IntegrableOn F1 (symDysonCube β k) MeasureTheory.volume)
    (hint2 : MeasureTheory.IntegrableOn F2 (symDysonCube β (m - k)) MeasureTheory.volume) :
    let eS : Fin k ≃o S := S.orderIsoOfFin hSc
    let eSc : Fin (m - k) ≃o (Sᶜ : Finset (Fin m)) :=
      Sᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hSc])
    MeasureTheory.IntegrableOn
      (fun s : Fin m → ℝ => F1 (fun j => s (eS j).1) * F2 (fun j => s (eSc j).1))
      (symDysonCube β m) MeasureTheory.volume := by
  intro eS eSc
  let eqS : Fin m ≃ Fin k ⊕ Fin (m - k) :=
    { toFun := fun i => if h : i ∈ S then Sum.inl (eS.symm ⟨i, h⟩) else Sum.inr (eSc.symm ⟨i, Finset.mem_compl.mpr h⟩)
      invFun := Sum.elim (fun j => (eS j).1) (fun j => (eSc j).1)
      left_inv := fun i => by by_cases h : i ∈ S <;> simp [h]
      right_inv := fun x => by cases x with | inl j => simp [(eS j).2] | inr j => simp [Finset.mem_compl.mp (eSc j).2] }
  let eCube : (Fin m → ℝ) ≃ᵐ (Fin k → ℝ) × (Fin (m - k) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eqS).trans (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))
  have heCube_apply : ∀ s : Fin m → ℝ,
      eCube s = (fun j => s (eS j).1, fun j => s (eSc j).1) := fun s => by
    simp only [eCube, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_sumPiEquivProdPi]
    change (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eqS s ∘ Sum.inl,
            MeasurableEquiv.piCongrLeft (fun _ => ℝ) eqS s ∘ Sum.inr) = _
    simp only [Function.comp_def, measurableEquiv_piCongrLeft_real_apply, eqS, Equiv.coe_fn_symm_mk,
      Sum.elim_inl, Sum.elim_inr]
  have hmpCube : MeasureTheory.MeasurePreserving eCube MeasureTheory.volume
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (volume_preserving_piCongrLeft_real eqS).trans
      (MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ => (MeasureTheory.volume : MeasureTheory.Measure ℝ)))
  have hpreCube : eCube ⁻¹' (symDysonCube β k ×ˢ symDysonCube β (m - k)) = symDysonCube β m := by
    ext s
    simp only [Set.mem_preimage, heCube_apply, Set.mem_prod, symDysonCube, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i ∈ S
      · have heq : (eS (eS.symm ⟨i, hi⟩)).1 = i := congrArg Subtype.val (eS.apply_symm_apply ⟨i, hi⟩)
        rw [← heq]; exact h1 _
      · have heq : (eSc (eSc.symm ⟨i, Finset.mem_compl.mpr hi⟩)).1 = i :=
          congrArg Subtype.val (eSc.apply_symm_apply ⟨i, Finset.mem_compl.mpr hi⟩)
        rw [← heq]; exact h2 _
    · intro h; exact ⟨fun j => h (eS j).1, fun j => h (eSc j).1⟩
  have hint12 : MeasureTheory.IntegrableOn
      (fun p : (Fin k → ℝ) × (Fin (m - k) → ℝ) => F1 p.1 * F2 p.2)
      (symDysonCube β k ×ˢ symDysonCube β (m - k)) (MeasureTheory.volume.prod MeasureTheory.volume) := by
    rw [MeasureTheory.IntegrableOn, ← MeasureTheory.Measure.prod_restrict]
    exact (hint1.norm.mul_prod hint2.norm).mono'
      ((hint1.aestronglyMeasurable.comp_fst).mul (hint2.aestronglyMeasurable.comp_snd))
      (Filter.Eventually.of_forall fun _ => norm_mul_le _ _)
  have hfn_eq : (fun s : Fin m → ℝ => F1 (fun j => s (eS j).1) * F2 (fun j => s (eSc j).1)) =
      (fun p : (Fin k → ℝ) × (Fin (m - k) → ℝ) => F1 p.1 * F2 p.2) ∘ eCube := by
    funext s; simp only [Function.comp_apply, heCube_apply]
  rw [← hpreCube, hfn_eq]
  exact (hmpCube.integrableOn_comp_preimage eCube.measurableEmbedding).mpr hint12

set_option maxHeartbeats 1200000 in
/-- Component-splitting equivalence and exact pointwise BKAR integrand factorization for merging
a single tree `τ₁` on `S ⊆ Fin m` with an acyclic forest `ℱ₂` on `Sᶜ`. -/
theorem b2_merge_components_factor
    {T K : Finset Site} {k₀ r : ℕ} {J_ham lam : ℝ}
    (sys : QuadraticMajoranaHam T k₀ r J_ham lam)
    (B : Matrix (MajoranaIdx T k₀) (MajoranaIdx K k₀) ℂ)
    (C : Matrix (MajoranaIdx T k₀) (MajoranaIdx T k₀) ℂ)
    (U : Finset (B2Label T K k₀)) (w : B2Label T K k₀) (m : ℕ)
    (s : Fin m → ℝ) (hs_inj : Function.Injective s) :
    let Ins := Σ x : T, InsRec T K k₀ r x
    let σ := timeSortPerm s
    ∀ (P : Finset (B2Label T K k₀)) (hPU : P ⊆ U) (hwP : w ∈ P)
      (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m)
      (S : Finset (Fin m)) (hSc : S.card = k)
      (eS : Fin k ≃o S) (eSc : Fin (m - k) ≃o (Sᶜ : Finset (Fin m)))
      (recs₁ : Fin k → Ins) (hrec1 : recsLabelUnion recs₁ = P)
      (recs₂ : Fin (m - k) → Ins) (hrec2 : ∀ j, (recs₂ j).2.labels (recs₂ j).1 ⊆ U \ P),
      let recs : Fin m → Ins := fun a =>
        if h : a ∈ S then recs₁ (eS.symm ⟨a, h⟩) else recs₂ (eSc.symm ⟨a, Finset.mem_compl.mpr h⟩)
      let G := ovGraph recs; let G₁ := ovGraph recs₁; let G₂ := ovGraph recs₂
      let q := Fintype.card G.ConnectedComponent
      let q₁ := Fintype.card G₁.ConnectedComponent
      let q₂ := Fintype.card G₂.ConnectedComponent
      let eComp := Fintype.equivFin G.ConnectedComponent
      let eComp1 := Fintype.equivFin G₁.ConnectedComponent
      let eComp2 := Fintype.equivFin G₂.ConnectedComponent
      -- Canonical component-splitting equivalence `Fin q₁ ⊕ Fin q₂ ≃ Fin q`!
      ∃ (eSplit : Fin q₁ ⊕ Fin q₂ ≃ Fin q),
        (∀ j : Fin k, eComp (G.connectedComponentMk (eS j).1) = eSplit (Sum.inl (eComp1 (G₁.connectedComponentMk j)))) ∧
        (∀ j : Fin (m - k), eComp (G.connectedComponentMk (eSc j).1) = eSplit (Sum.inr (eComp2 (G₂.connectedComponentMk j)))) ∧
        ∀ (τ₁ : SimpleGraph (Fin q₁)) (hτ₁ : τ₁.IsTree)
          (ℱ₂ : SimpleGraph (Fin q₂)) (hℱ₂ : ℱ₂.IsAcyclic),
          let ℱ : SimpleGraph (Fin q) := SimpleGraph.fromEdgeSet
            (τ₁.edgeSet.image (Sym2.map fun a => eSplit (Sum.inl a)) ∪
             ℱ₂.edgeSet.image (Sym2.map fun b => eSplit (Sum.inr b)))
          ℱ.IsAcyclic ∧
          (∀ c : Fin q, (∃ a : Fin q₁, c = eSplit (Sum.inl a)) ↔
            ∀ c_w : Fin q, (∀ j : Fin m, w ∈ (recs j).2.labels (recs j).1 → eComp (G.connectedComponentMk j) = c_w) →
              ℱ.Reachable c_w c) ∧
          ((interSign (fun j => recs (σ j)) *
            (∏ j : Fin m, (recs (σ j)).2.coeff sys B (recs (σ j)).1 (s (σ j))) *
            ∫ x in Set.univ.pi (fun _ : Sym2 (Fin q) => Set.Icc (0 : ℝ) 1),
              iterEdgeDeriv ℱ.edgeFinset.toList
                (pfaffianSingle C ((List.finRange m).flatMap fun j => (recs (σ j)).2.auxModes.map fun a => (eComp (G.connectedComponentMk (σ j)), a)))
                (bkarGramMatrix ℱ x)) •
            ((List.finRange m).foldr (fun j acc => (recs (σ j)).2.physOp * acc) 1) =
           ((interSign (fun j => recs₁ (timeSortPerm (fun i => s (eS i).1) j)) *
             (∏ j : Fin k, (recs₁ (timeSortPerm (fun i => s (eS i).1) j)).2.coeff sys B (recs₁ (timeSortPerm (fun i => s (eS i).1) j)).1 (s (eS (timeSortPerm (fun i => s (eS i).1) j)).1)) *
             ∫ x₁ in Set.univ.pi (fun _ : Sym2 (Fin q₁) => Set.Icc (0 : ℝ) 1),
               iterEdgeDeriv τ₁.edgeFinset.toList
                 (pfaffianSingle C ((List.finRange k).flatMap fun j => (recs₁ (timeSortPerm (fun i => s (eS i).1) j)).2.auxModes.map fun a => (eComp1 (G₁.connectedComponentMk (timeSortPerm (fun i => s (eS i).1) j)), a)))
                 (bkarGramMatrix τ₁ x₁)) •
             ((List.finRange k).foldr (fun j acc => (recs₁ (timeSortPerm (fun i => s (eS i).1) j)).2.physOp * acc) 1)) *
           ((interSign (fun j => recs₂ (timeSortPerm (fun i => s (eSc i).1) j)) *
             (∏ j : Fin (m - k), (recs₂ (timeSortPerm (fun i => s (eSc i).1) j)).2.coeff sys B (recs₂ (timeSortPerm (fun i => s (eSc i).1) j)).1 (s (eSc (timeSortPerm (fun i => s (eSc i).1) j)).1)) *
             ∫ x₂ in Set.univ.pi (fun _ : Sym2 (Fin q₂) => Set.Icc (0 : ℝ) 1),
               iterEdgeDeriv ℱ₂.edgeFinset.toList
                 (pfaffianSingle C ((List.finRange (m - k)).flatMap fun j => (recs₂ (timeSortPerm (fun i => s (eSc i).1) j)).2.auxModes.map fun a => (eComp2 (G₂.connectedComponentMk (timeSortPerm (fun i => s (eSc i).1) j)), a)))
                 (bkarGramMatrix ℱ₂ x₂)) •
             ((List.finRange (m - k)).foldr (fun j acc => (recs₂ (timeSortPerm (fun i => s (eSc i).1) j)).2.physOp * acc) 1))) := by
  intro Ins σ P hPU hwP k hk1 hkm S hSc eS eSc recs₁ hrec1 recs₂ hrec2 recs G G₁ G₂ q q₁ q₂ eComp eComp1 eComp2
  have hdisj_S : ∀ a ∈ S, ∀ b ∉ S, Disjoint ((recs a).2.labels (recs a).1) ((recs b).2.labels (recs b).1) := by
    intro a ha b hb
    have hrecs_a : recs a = recs₁ (eS.symm ⟨a, ha⟩) := dif_pos ha
    have hrecs_b : recs b = recs₂ (eSc.symm ⟨b, Finset.mem_compl.mpr hb⟩) := dif_neg hb
    rw [hrecs_a, hrecs_b]
    have haP : (recs₁ (eS.symm ⟨a, ha⟩)).2.labels (recs₁ (eS.symm ⟨a, ha⟩)).1 ⊆ P := by
      rw [← hrec1]
      exact Finset.subset_biUnion_of_mem (fun j => (recs₁ j).2.labels (recs₁ j).1) (Finset.mem_univ _)
    exact Disjoint.mono haP (hrec2 _) disjoint_sdiff_self_right
  have hG_no_cross : ∀ a ∈ S, ∀ b ∉ S, ¬ G.Adj a b := fun a ha b hb hadj => hadj.2 (hdisj_S a ha b hb)
  have hG_reach_mem : ∀ a b : Fin m, G.Reachable a b → (a ∈ S ↔ b ∈ S) := by
    intro a b ⟨walk⟩
    induction walk with
    | nil => rfl
    | @cons x y z hxy _ ihw =>
      have hxy_S : x ∈ S ↔ y ∈ S := by
        constructor
        · intro hx; by_contra hy; exact hG_no_cross x hx y hy hxy
        · intro hy; by_contra hx; exact hG_no_cross y hy x hx hxy.symm
      exact hxy_S.trans ihw
  have hG_S_iff : ∀ j₁ j₂ : Fin k, G.Adj (eS j₁).1 (eS j₂).1 ↔ G₁.Adj j₁ j₂ := fun j₁ j₂ => by
    have hr : ∀ j : Fin k, recs (eS j).1 = recs₁ j := fun j => by
      dsimp only [recs]; rw [dif_pos (eS j).2]; simp
    change (eS j₁).1 ≠ (eS j₂).1 ∧ ¬ Disjoint ((recs (eS j₁).1).2.labels (recs (eS j₁).1).1) ((recs (eS j₂).1).2.labels (recs (eS j₂).1).1) ↔
      j₁ ≠ j₂ ∧ ¬ Disjoint ((recs₁ j₁).2.labels (recs₁ j₁).1) ((recs₁ j₂).2.labels (recs₁ j₂).1)
    rw [hr j₁, hr j₂]
    simp only [ne_eq, Subtype.val_inj, EmbeddingLike.apply_eq_iff_eq]
  have hG_Sc_iff : ∀ j₁ j₂ : Fin (m - k), G.Adj (eSc j₁).1 (eSc j₂).1 ↔ G₂.Adj j₁ j₂ := fun j₁ j₂ => by
    have hr : ∀ j : Fin (m - k), recs (eSc j).1 = recs₂ j := fun j => by
      dsimp only [recs]; rw [dif_neg (Finset.mem_compl.mp (eSc j).2)]; simp
    change (eSc j₁).1 ≠ (eSc j₂).1 ∧ ¬ Disjoint ((recs (eSc j₁).1).2.labels (recs (eSc j₁).1).1) ((recs (eSc j₂).1).2.labels (recs (eSc j₂).1).1) ↔
      j₁ ≠ j₂ ∧ ¬ Disjoint ((recs₂ j₁).2.labels (recs₂ j₁).1) ((recs₂ j₂).2.labels (recs₂ j₂).1)
    rw [hr j₁, hr j₂]
    simp only [ne_eq, Subtype.val_inj, EmbeddingLike.apply_eq_iff_eq]
  -- Build the equivalence `G₁.ConnectedComponent ⊕ G₂.ConnectedComponent ≃ G.ConnectedComponent`!
  let embC1 : G₁.ConnectedComponent → G.ConnectedComponent :=
    Quot.lift (fun j => G.connectedComponentMk (eS j).1) fun j₁ j₂ h => by
      apply SimpleGraph.ConnectedComponent.sound
      obtain ⟨walk⟩ := h
      exact ⟨walk.map ⟨fun j => (eS j).1, fun {a b} hab => (hG_S_iff a b).mpr hab⟩⟩
  let embC2 : G₂.ConnectedComponent → G.ConnectedComponent :=
    Quot.lift (fun j => G.connectedComponentMk (eSc j).1) fun j₁ j₂ h => by
      apply SimpleGraph.ConnectedComponent.sound
      obtain ⟨walk⟩ := h
      exact ⟨walk.map ⟨fun j => (eSc j).1, fun {a b} hab => (hG_Sc_iff a b).mpr hab⟩⟩
  let splitC : G.ConnectedComponent → G₁.ConnectedComponent ⊕ G₂.ConnectedComponent :=
    Quot.lift (fun a => if h : a ∈ S then Sum.inl (G₁.connectedComponentMk (eS.symm ⟨a, h⟩))
        else Sum.inr (G₂.connectedComponentMk (eSc.symm ⟨a, Finset.mem_compl.mpr h⟩)))
      fun a b hab => by
        have hiff := hG_reach_mem a b hab
        by_cases ha : a ∈ S
        · have hb : b ∈ S := hiff.mp ha
          simp only [ha, hb, ↓reduceDIte]; congr 1
          apply SimpleGraph.ConnectedComponent.sound
          obtain ⟨walk⟩ := hab
          have hall : ∀ v ∈ walk.support, v ∈ S := fun v hv =>
            (hG_reach_mem a v ⟨walk.takeUntil v hv⟩).mp ha
          -- Lift walk into `G₁`!
          have hwalk1 : ∀ {x y : Fin m} (w : G.Walk x y) (hx : x ∈ S) (hy : y ∈ S),
              G₁.Reachable (eS.symm ⟨x, hx⟩) (eS.symm ⟨y, hy⟩) := by
            intro x y w; induction w with
            | nil => intro hx hy; exact SimpleGraph.Reachable.refl _
            | @cons u v z huv w' ihw =>
              intro hu hz
              have hv : v ∈ S := (hG_reach_mem u v huv.reachable).mp hu
              have hadj1 : G₁.Adj (eS.symm ⟨u, hu⟩) (eS.symm ⟨v, hv⟩) := by
                rw [← hG_S_iff]; simpa using huv
              exact hadj1.reachable.trans (ihw hv hz)
          exact hwalk1 walk ha hb
        · have hb : b ∉ S := mt hiff.mpr ha
          simp only [ha, hb, ↓reduceDIte]; congr 1
          apply SimpleGraph.ConnectedComponent.sound
          obtain ⟨walk⟩ := hab
          have hwalk2 : ∀ {x y : Fin m} (w : G.Walk x y) (hx : x ∉ S) (hy : y ∉ S),
              G₂.Reachable (eSc.symm ⟨x, Finset.mem_compl.mpr hx⟩) (eSc.symm ⟨y, Finset.mem_compl.mpr hy⟩) := by
            intro x y w; induction w with
            | nil => intro hx hy; exact SimpleGraph.Reachable.refl _
            | @cons u v z huv w' ihw =>
              intro hu hz
              have hv : v ∉ S := mt (hG_reach_mem u v huv.reachable).mpr hu
              have hadj2 : G₂.Adj (eSc.symm ⟨u, Finset.mem_compl.mpr hu⟩) (eSc.symm ⟨v, Finset.mem_compl.mpr hv⟩) := by
                rw [← hG_Sc_iff]; simpa using huv
              exact hadj2.reachable.trans (ihw hv hz)
          exact hwalk2 walk ha hb
  let eqComp : G₁.ConnectedComponent ⊕ G₂.ConnectedComponent ≃ G.ConnectedComponent :=
    { toFun := Sum.elim embC1 embC2
      invFun := splitC
      left_inv := fun x => by
        cases x with
        | inl c₁ =>
          refine Quot.inductionOn c₁ fun j => ?_
          change splitC (G.connectedComponentMk (eS j).1) = Sum.inl (G₁.connectedComponentMk j)
          change (if h : (eS j).1 ∈ S then Sum.inl (G₁.connectedComponentMk (eS.symm ⟨(eS j).1, h⟩))
            else Sum.inr (G₂.connectedComponentMk (eSc.symm ⟨(eS j).1, Finset.mem_compl.mpr h⟩))) = _
          rw [dif_pos (eS j).2]; simp
        | inr c₂ =>
          refine Quot.inductionOn c₂ fun j => ?_
          change splitC (G.connectedComponentMk (eSc j).1) = Sum.inr (G₂.connectedComponentMk j)
          change (if h : (eSc j).1 ∈ S then Sum.inl (G₁.connectedComponentMk (eS.symm ⟨(eSc j).1, h⟩))
            else Sum.inr (G₂.connectedComponentMk (eSc.symm ⟨(eSc j).1, Finset.mem_compl.mpr h⟩))) = _
          rw [dif_neg (Finset.mem_compl.mp (eSc j).2)]; simp
      right_inv := fun c => by
        refine Quot.inductionOn c fun a => ?_
        change Sum.elim embC1 embC2 (if h : a ∈ S then Sum.inl (G₁.connectedComponentMk (eS.symm ⟨a, h⟩))
          else Sum.inr (G₂.connectedComponentMk (eSc.symm ⟨a, Finset.mem_compl.mpr h⟩))) = G.connectedComponentMk a
        by_cases ha : a ∈ S
        · rw [dif_pos ha]; change G.connectedComponentMk (eS (eS.symm ⟨a, ha⟩)).1 = _; simp
        · rw [dif_neg ha]; change G.connectedComponentMk (eSc (eSc.symm ⟨a, Finset.mem_compl.mpr ha⟩)).1 = _; simp }
  let eSplit : Fin q₁ ⊕ Fin q₂ ≃ Fin q :=
    ((eComp1.symm.sumCongr eComp2.symm).trans eqComp).trans eComp
  have hcomp1 : ∀ j : Fin k, eComp (G.connectedComponentMk (eS j).1) = eSplit (Sum.inl (eComp1 (G₁.connectedComponentMk j))) :=
    fun j => by
      change eComp (G.connectedComponentMk (eS j).1) =
        eComp (eqComp (Sum.inl (eComp1.symm (eComp1 (G₁.connectedComponentMk j)))))
      rw [eComp1.symm_apply_apply]; rfl
  have hcomp2 : ∀ j : Fin (m - k), eComp (G.connectedComponentMk (eSc j).1) = eSplit (Sum.inr (eComp2 (G₂.connectedComponentMk j))) :=
    fun j => by
      change eComp (G.connectedComponentMk (eSc j).1) =
        eComp (eqComp (Sum.inr (eComp2.symm (eComp2 (G₂.connectedComponentMk j)))))
      rw [eComp2.symm_apply_apply]; rfl
  refine ⟨eSplit, hcomp1, hcomp2, ?_⟩
  intro τ₁ hτ₁ ℱ₂ hℱ₂ ℱ
  have hℱ_adj : ∀ x y : Fin q, ℱ.Adj x y ↔
      (∃ a₁ a₂ : Fin q₁, x = eSplit (Sum.inl a₁) ∧ y = eSplit (Sum.inl a₂) ∧ τ₁.Adj a₁ a₂) ∨
      (∃ b₁ b₂ : Fin q₂, x = eSplit (Sum.inr b₁) ∧ y = eSplit (Sum.inr b₂) ∧ ℱ₂.Adj b₁ b₂) := by
    intro x y
    rw [SimpleGraph.fromEdgeSet_adj]
    constructor
    · rintro ⟨hmem, hne⟩
      rcases hmem with ⟨e', he', hmap⟩ | ⟨e', he', hmap⟩
      · rcases e' with ⟨a₁, a₂⟩; simp only [Sym2.map_mk] at hmap
        rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨a₁, a₂, rfl, rfl, he'⟩
        · exact Or.inl ⟨a₂, a₁, rfl, rfl, he'.symm⟩
      · rcases e' with ⟨b₁, b₂⟩; simp only [Sym2.map_mk] at hmap
        rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨b₁, b₂, rfl, rfl, he'⟩
        · exact Or.inr ⟨b₂, b₁, rfl, rfl, he'.symm⟩
    · rintro (⟨a₁, a₂, rfl, rfl, hadj⟩ | ⟨b₁, b₂, rfl, rfl, hadj⟩)
      · exact ⟨Or.inl ⟨s(a₁, a₂), hadj, rfl⟩, fun h => τ₁.ne_of_adj hadj (Sum.inl_injective (eSplit.injective h))⟩
      · exact ⟨Or.inr ⟨s(b₁, b₂), hadj, rfl⟩, fun h => ℱ₂.ne_of_adj hadj (Sum.inr_injective (eSplit.injective h))⟩
  have hℱ_reach_inl : ∀ a₁ a₂ : Fin q₁, ℱ.Reachable (eSplit (Sum.inl a₁)) (eSplit (Sum.inl a₂)) := by
    intro a₁ a₂; obtain ⟨w⟩ := hτ₁.connected a₁ a₂
    exact ⟨w.map ⟨fun a => eSplit (Sum.inl a), fun {u v} huv => (hℱ_adj _ _).mpr (Or.inl ⟨u, v, rfl, rfl, huv⟩)⟩⟩
  have hℱ_no_cross : ∀ (a : Fin q₁) (b : Fin q₂), ¬ ℱ.Reachable (eSplit (Sum.inl a)) (eSplit (Sum.inr b)) := by
    intro a b ⟨walk⟩
    have hstay : ∀ {x y : Fin q} (w : ℱ.Walk x y), (∃ u : Fin q₁, x = eSplit (Sum.inl u)) →
        ∃ v : Fin q₁, y = eSplit (Sum.inl v) := by
      intro x y w; induction w with
      | nil => intro h; exact h
      | @cons x y z hxy w' ihw =>
        rintro ⟨u, rfl⟩
        rcases (hℱ_adj _ _).mp hxy with ⟨a₁, a₂, h1, rfl, _⟩ | ⟨b₁, _, h1, _, _⟩
        · exact ihw ⟨a₂, rfl⟩
        · exact absurd (eSplit.injective h1) Sum.inl_ne_inr
    rcases hstay walk ⟨a, rfl⟩ with ⟨v, hv⟩
    exact Sum.inr_ne_inl (eSplit.injective hv)
  have hℱ_acyc : ℱ.IsAcyclic := by
    intro v p hp
    cases hve : eSplit.symm v with
    | inl a =>
      have hv : v = eSplit (Sum.inl a) := (Equiv.symm_apply_eq eSplit).mp hve
      subst hv
      -- Lift cycle `p` into `τ₁`, contradicting `hτ₁.isAcyclic`!
      have hlift1 : ∀ {x y : Fin q} (w : ℱ.Walk x y) (a₁ a₂ : Fin q₁)
          (h1 : x = eSplit (Sum.inl a₁)) (h2 : y = eSplit (Sum.inl a₂)),
          ∃ w₁ : τ₁.Walk a₁ a₂, w₁.map ⟨fun u => eSplit (Sum.inl u), fun {u v} h => (hℱ_adj _ _).mpr (Or.inl ⟨u, v, rfl, rfl, h⟩)⟩ =
            w.copy h1 h2 := by
        intro x y w; induction w with
        | nil =>
          intro a₁ a₂ h1 h2
          subst h1
          have h12 : a₁ = a₂ := Sum.inl_injective (eSplit.injective h2)
          subst h12; exact ⟨SimpleGraph.Walk.nil, rfl⟩
        | @cons x y z hxy w' ihw =>
          intro a₁ a₂ h1 h2; subst h1
          rcases (hℱ_adj _ _).mp hxy with ⟨u₁, u₂, he1, rfl, hadj⟩ | ⟨b₁, _, he1, _, _⟩
          · have hu : a₁ = u₁ := Sum.inl_injective (eSplit.injective he1); subst hu
            obtain ⟨w₁', hw₁'⟩ := ihw u₂ a₂ rfl h2
            refine ⟨SimpleGraph.Walk.cons hadj w₁', ?_⟩
            subst h2; simpa using hw₁'
          · exact absurd (eSplit.injective he1) Sum.inl_ne_inr
      obtain ⟨p₁, hp₁⟩ := hlift1 p a a rfl rfl
      have hp₁_cyc : p₁.IsCycle := by
        rw [SimpleGraph.Walk.copy_rfl_rfl] at hp₁
        have hmap_cyc : (p₁.map ⟨fun u => eSplit (Sum.inl u), fun {u v} h => (hℱ_adj _ _).mpr (Or.inl ⟨u, v, rfl, rfl, h⟩)⟩).IsCycle := hp₁ ▸ hp
        exact hmap_cyc.of_map
      exact hτ₁.isAcyclic p₁ hp₁_cyc
    | inr b =>
      have hv : v = eSplit (Sum.inr b) := (Equiv.symm_apply_eq eSplit).mp hve
      subst hv
      have hlift2 : ∀ {x y : Fin q} (w : ℱ.Walk x y) (b₁ b₂ : Fin q₂)
          (h1 : x = eSplit (Sum.inr b₁)) (h2 : y = eSplit (Sum.inr b₂)),
          ∃ w₂ : ℱ₂.Walk b₁ b₂, w₂.map ⟨fun u => eSplit (Sum.inr u), fun {u v} h => (hℱ_adj _ _).mpr (Or.inr ⟨u, v, rfl, rfl, h⟩)⟩ =
            w.copy h1 h2 := by
        intro x y w; induction w with
        | nil =>
          intro b₁ b₂ h1 h2
          subst h1
          have h12 : b₁ = b₂ := Sum.inr_injective (eSplit.injective h2)
          subst h12; exact ⟨SimpleGraph.Walk.nil, rfl⟩
        | @cons x y z hxy w' ihw =>
          intro b₁ b₂ h1 h2; subst h1
          rcases (hℱ_adj _ _).mp hxy with ⟨a₁, _, he1, _, _⟩ | ⟨u₁, u₂, he1, rfl, hadj⟩
          · exact absurd (eSplit.injective he1) Sum.inr_ne_inl
          · have hu : b₁ = u₁ := Sum.inr_injective (eSplit.injective he1); subst hu
            obtain ⟨w₂', hw₂'⟩ := ihw u₂ b₂ rfl h2
            refine ⟨SimpleGraph.Walk.cons hadj w₂', ?_⟩
            subst h2; simpa using hw₂'
      obtain ⟨p₂, hp₂⟩ := hlift2 p b b rfl rfl
      have hp₂_cyc : p₂.IsCycle := by
        rw [SimpleGraph.Walk.copy_rfl_rfl] at hp₂
        exact (hp₂ ▸ hp).of_map
      exact hℱ₂ p₂ hp₂_cyc
  refine ⟨hℱ_acyc, ?_, ?_⟩
  · -- Component of `c_w` in `ℱ` is EXACTLY `eSplit '' (inl '' univ)`!
    intro c
    have hex_j1 : ∃ j₀ : Fin k, w ∈ (recs (eS j₀).1).2.labels (recs (eS j₀).1).1 := by
      rw [← hrec1] at hwP; rcases Finset.mem_biUnion.mp hwP with ⟨j₀, _, hj₀⟩
      have hr : recs (eS j₀).1 = recs₁ j₀ := by dsimp only [recs]; rw [dif_pos (eS j₀).2]; simp
      exact ⟨j₀, by rw [hr]; exact hj₀⟩
    rcases hex_j1 with ⟨j₀, hj₀⟩
    constructor
    · rintro ⟨a, rfl⟩ c_w hcw
      rw [← hcw (eS j₀).1 hj₀, hcomp1 j₀]
      exact hℱ_reach_inl _ a
    · intro hall
      have hc_w_spec : ∀ j : Fin m, w ∈ (recs j).2.labels (recs j).1 →
          eComp (G.connectedComponentMk j) = eComp (G.connectedComponentMk (eS j₀).1) := fun j hj => by
        congr 1; apply SimpleGraph.ConnectedComponent.sound
        by_cases hjj : j = (eS j₀).1
        · subst hjj; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable ⟨hjj, Finset.not_disjoint_iff.mpr ⟨w, hj, hj₀⟩⟩
      have hr := hall (eComp (G.connectedComponentMk (eS j₀).1)) hc_w_spec
      rw [hcomp1 j₀] at hr
      cases hc : eSplit.symm c with
      | inl a => exact ⟨a, ((Equiv.symm_apply_eq eSplit).mp hc)⟩
      | inr b =>
        have hcb : c = eSplit (Sum.inr b) := (Equiv.symm_apply_eq eSplit).mp hc
        rw [hcb] at hr; exact absurd hr (hℱ_no_cross _ b)
  · -- Exact integrand factorization via `restrictBlock`, `block_split_dyson_pfaffian`, `iterEdgeDeriv_prod_disjoint`, and `bkar_cube_integral_factor`!
    -- 1) Product of `coeff` splits into `∏_{Fin k}` * `∏_{Fin (m - k)}`!
    have hcoeff_split :
        (∏ j : Fin m, (recs (σ j)).2.coeff sys B (recs (σ j)).1 (s (σ j))) =
        (∏ j : Fin k, (recs₁ (timeSortPerm (fun i => s (eS i).1) j)).2.coeff sys B (recs₁ (timeSortPerm (fun i => s (eS i).1) j)).1 (s (eS (timeSortPerm (fun i => s (eS i).1) j)).1)) *
        (∏ j : Fin (m - k), (recs₂ (timeSortPerm (fun i => s (eSc i).1) j)).2.coeff sys B (recs₂ (timeSortPerm (fun i => s (eSc i).1) j)).1 (s (eSc (timeSortPerm (fun i => s (eSc i).1) j)).1)) := by
      rw [Equiv.prod_comp σ (fun a => (recs a).2.coeff sys B (recs a).1 (s a)),
        Equiv.prod_comp (timeSortPerm (fun i => s (eS i).1)) (fun i => (recs₁ i).2.coeff sys B (recs₁ i).1 (s (eS i).1)),
        Equiv.prod_comp (timeSortPerm (fun i => s (eSc i).1)) (fun i => (recs₂ i).2.coeff sys B (recs₂ i).1 (s (eSc i).1))]
      rw [← Finset.prod_mul_prod_compl S (fun a => (recs a).2.coeff sys B (recs a).1 (s a))]
      congr 1
      · rw [← Finset.prod_coe_sort S]
        refine (Equiv.prod_comp eS.toEquiv (fun a : S => (recs a.1).2.coeff sys B (recs a.1).1 (s a.1))).symm.trans ?_
        apply Finset.prod_congr rfl; intro j _
        have hr : recs (eS j).1 = recs₁ j := by dsimp only [recs]; rw [dif_pos (eS j).2]; simp
        change (recs (eS j).1).2.coeff sys B (recs (eS j).1).1 (s (eS j).1) = _
        rw [hr]
      · rw [← Finset.prod_coe_sort Sᶜ]
        refine (Equiv.prod_comp eSc.toEquiv (fun a : (Sᶜ : Finset (Fin m)) => (recs a.1).2.coeff sys B (recs a.1).1 (s a.1))).symm.trans ?_
        apply Finset.prod_congr rfl; intro j _
        have hr : recs (eSc j).1 = recs₂ j := by dsimp only [recs]; rw [dif_neg (Finset.mem_compl.mp (eSc j).2)]; simp
        change (recs (eSc j).1).2.coeff sys B (recs (eSc j).1).1 (s (eSc j).1) = _
        rw [hr]
    -- 2) Define `restrictBlock : (Fin q → Fin q → ℝ) →L[ℝ] (Fin q → Fin q → ℝ)` zeroing cross-entries!
    let isLeft : Fin q → Bool := fun c => match eSplit.symm c with | Sum.inl _ => true | Sum.inr _ => false
    let restrictBlock : (Fin q → Fin q → ℝ) →L[ℝ] (Fin q → Fin q → ℝ) := LinearMap.toContinuousLinearMap
      { toFun := fun t a b => if isLeft a = isLeft b then t a b else 0
        map_add' := fun x y => by ext a b; simp only [Pi.add_apply]; split_ifs <;> simp
        map_smul' := fun r x => by ext a b; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp }
    have hRB_app : ∀ t a b, restrictBlock t a b = if isLeft a = isLeft b then t a b else 0 := fun _ _ _ => rfl
    have hRB_dir : ∀ e ∈ ℱ.edgeFinset.toList, restrictBlock (symEdgeDir e) = symEdgeDir e := by
      intro e he
      rw [Finset.mem_toList, SimpleGraph.mem_edgeFinset] at he
      ext a b; rw [hRB_app]
      by_cases h1 : isLeft a = isLeft b
      · exact if_pos h1
      · rw [show (if isLeft a = isLeft b then symEdgeDir e a b else 0) = 0 from if_neg h1]
        symm; unfold symEdgeDir
        refine if_neg fun h2 => ?_
        have he_adj : ℱ.Adj a b := by rw [← SimpleGraph.mem_edgeSet, h2.1]; exact he
        rcases (hℱ_adj a b).mp he_adj with ⟨a₁, a₂, rfl, rfl, _⟩ | ⟨b₁, b₂, rfl, rfl, _⟩
        · exact h1 (by simp [isLeft])
        · exact h1 (by simp [isLeft])
    have hRB_gram : ∀ x : Sym2 (Fin q) → ℝ, restrictBlock (bkarGramMatrix ℱ x) = bkarGramMatrix ℱ x := by
      intro x; ext a b
      rw [hRB_app]
      by_cases h1 : isLeft a = isLeft b
      · exact if_pos h1
      · rw [show (if isLeft a = isLeft b then bkarGramMatrix ℱ x a b else 0) = 0 from if_neg h1]
        symm; unfold bkarGramMatrix
        refine (if_neg fun (heq : a = b) => h1 (heq ▸ rfl)).trans (if_neg fun hreach => ?_)
        cases ha : eSplit.symm a with
        | inl a₁ =>
          cases hb : eSplit.symm b with
          | inl a₂ => exact h1 (by simp [isLeft, ha, hb])
          | inr b₂ =>
            rw [(Equiv.symm_apply_eq eSplit).mp ha, (Equiv.symm_apply_eq eSplit).mp hb] at hreach
            exact hℱ_no_cross a₁ b₂ hreach
        | inr b₁ =>
          cases hb : eSplit.symm b with
          | inl a₂ =>
            rw [(Equiv.symm_apply_eq eSplit).mp ha, (Equiv.symm_apply_eq eSplit).mp hb] at hreach
            exact hℱ_no_cross a₂ b₁ hreach.symm
          | inr b₂ => exact h1 (by simp [isLeft, ha, hb])
    -- 3) Apply `block_split_dyson_pfaffian` to `restrictBlock t`!
    -- Note: `restrictBlock t` satisfies `ht_block` for EVERY `t : Fin q → Fin q → ℝ`!
    let L_full : List (Fin q × MajoranaIdx T k₀) :=
      (List.finRange m).flatMap fun j => (recs (σ j)).2.auxModes.map fun a => (eComp (G.connectedComponentMk (σ j)), a)
    let σ₁ := timeSortPerm (fun i : Fin k => s (eS i).1)
    let σ₂ := timeSortPerm (fun i : Fin (m - k) => s (eSc i).1)
    let L₁ : List (Fin q₁ × MajoranaIdx T k₀) :=
      (List.finRange k).flatMap fun j => (recs₁ (σ₁ j)).2.auxModes.map fun a => (eComp1 (G₁.connectedComponentMk (σ₁ j)), a)
    let L₂ : List (Fin q₂ × MajoranaIdx T k₀) :=
      (List.finRange (m - k)).flatMap fun j => (recs₂ (σ₂ j)).2.auxModes.map fun a => (eComp2 (G₂.connectedComponentMk (σ₂ j)), a)
    have hblock_t : ∀ t : Fin q → Fin q → ℝ,
        (interSign (fun j => recs (σ j)) * pfaffianSingle C L_full (restrictBlock t)) •
          ((List.finRange m).foldr (fun j acc => (recs (σ j)).2.physOp * acc) 1) =
        ((interSign (fun j => recs₁ (σ₁ j)) * pfaffianSingle C L₁ (fun a b => t (eSplit (Sum.inl a)) (eSplit (Sum.inl b)))) •
          ((List.finRange k).foldr (fun j acc => (recs₁ (σ₁ j)).2.physOp * acc) 1)) *
        ((interSign (fun j => recs₂ (σ₂ j)) * pfaffianSingle C L₂ (fun a b => t (eSplit (Sum.inr a)) (eSplit (Sum.inr b)))) •
          ((List.finRange (m - k)).foldr (fun j acc => (recs₂ (σ₂ j)).2.physOp * acc) 1)) := by
      intro t
      have htb : ∀ c₁ c₂, restrictBlock t (eSplit (Sum.inl c₁)) (eSplit (Sum.inr c₂)) = 0 ∧
          restrictBlock t (eSplit (Sum.inr c₂)) (eSplit (Sum.inl c₁)) = 0 := fun c₁ c₂ => by
        simp [restrictBlock, isLeft]
      have h1 := block_split_dyson_pfaffian C recs S hSc (by rw [Finset.card_compl, Fintype.card_fin, hSc])
        eS eSc hdisj_S (fun a => eComp (G.connectedComponentMk a)) eSplit
        (fun j => eComp1 (G₁.connectedComponentMk j)) (fun j => eComp2 (G₂.connectedComponentMk j))
        hcomp1 hcomp2 (restrictBlock t) htb s hs_inj
      have hrecs1 : ∀ j : Fin k, recs (eS j).1 = recs₁ j := fun j => by dsimp only [recs]; rw [dif_pos (eS j).2]; simp
      have hrecs2 : ∀ j : Fin (m - k), recs (eSc j).1 = recs₂ j := fun j => by dsimp only [recs]; rw [dif_neg (Finset.mem_compl.mp (eSc j).2)]; simp
      have ht1 : (fun a b : Fin q₁ => restrictBlock t (eSplit (Sum.inl a)) (eSplit (Sum.inl b))) =
          fun a b => t (eSplit (Sum.inl a)) (eSplit (Sum.inl b)) := by ext a b; rw [hRB_app]; simp [isLeft]
      have ht2 : (fun a b : Fin q₂ => restrictBlock t (eSplit (Sum.inr a)) (eSplit (Sum.inr b))) =
          fun a b => t (eSplit (Sum.inr a)) (eSplit (Sum.inr b)) := by ext a b; rw [hRB_app]; simp [isLeft]
      have haux_eq : ∀ {r₁ r₂ : Ins}, r₁ = r₂ → r₁.2.auxModes = r₂.2.auxModes := by rintro _ _ rfl; rfl
      have hphys_eq : ∀ {r₁ r₂ : Ins}, r₁ = r₂ → r₁.2.physOp = r₂.2.physOp := by rintro _ _ rfl; rfl
      have hL1_eq : ((List.finRange k).flatMap fun j => (recs (eS (σ₁ j)).1).2.auxModes.map fun a => (eComp1 (G₁.connectedComponentMk (σ₁ j)), a)) = L₁ := by
        dsimp only [L₁]; congr 1; funext j; rw [haux_eq (hrecs1 (σ₁ j))]
      have hL2_eq : ((List.finRange (m - k)).flatMap fun j => (recs (eSc (σ₂ j)).1).2.auxModes.map fun a => (eComp2 (G₂.connectedComponentMk (σ₂ j)), a)) = L₂ := by
        dsimp only [L₂]; congr 1; funext j; rw [haux_eq (hrecs2 (σ₂ j))]
      have hIS1_eq : interSign (fun j => recs (eS (σ₁ j)).1) = interSign (fun j => recs₁ (σ₁ j)) := by simp only [hrecs1]
      have hIS2_eq : interSign (fun j => recs (eSc (σ₂ j)).1) = interSign (fun j => recs₂ (σ₂ j)) := by simp only [hrecs2]
      have hF1_eq : ((List.finRange k).foldr (fun j acc => (recs (eS (σ₁ j)).1).2.physOp * acc) 1) =
          ((List.finRange k).foldr (fun j acc => (recs₁ (σ₁ j)).2.physOp * acc) 1) := by
        congr 1; funext j acc; rw [hphys_eq (hrecs1 (σ₁ j))]
      have hF2_eq : ((List.finRange (m - k)).foldr (fun j acc => (recs (eSc (σ₂ j)).1).2.physOp * acc) 1) =
          ((List.finRange (m - k)).foldr (fun j acc => (recs₂ (σ₂ j)).2.physOp * acc) 1) := by
        congr 1; funext j acc; rw [hphys_eq (hrecs2 (σ₂ j))]
      change (interSign (fun j => recs (σ j)) * pfaffianSingle C L_full (restrictBlock t)) •
          ((List.finRange m).foldr (fun j acc => (recs (σ j)).2.physOp * acc) 1) =
        ((interSign (fun j => recs (eS (σ₁ j)).1) * pfaffianSingle C
            ((List.finRange k).flatMap fun j => (recs (eS (σ₁ j)).1).2.auxModes.map fun a => (eComp1 (G₁.connectedComponentMk (σ₁ j)), a))
            (fun a b => restrictBlock t (eSplit (Sum.inl a)) (eSplit (Sum.inl b)))) •
          ((List.finRange k).foldr (fun j acc => (recs (eS (σ₁ j)).1).2.physOp * acc) 1)) *
        ((interSign (fun j => recs (eSc (σ₂ j)).1) * pfaffianSingle C
            ((List.finRange (m - k)).flatMap fun j => (recs (eSc (σ₂ j)).1).2.auxModes.map fun a => (eComp2 (G₂.connectedComponentMk (σ₂ j)), a))
            (fun a b => restrictBlock t (eSplit (Sum.inr a)) (eSplit (Sum.inr b)))) •
          ((List.finRange (m - k)).foldr (fun j acc => (recs (eSc (σ₂ j)).1).2.physOp * acc) 1)) at h1
      rw [h1, ht1, ht2, hL1_eq, hL2_eq, hIS1_eq, hIS2_eq, hF1_eq, hF2_eq]
    -- 4) Apply `iterEdgeDeriv ℱ.edgeFinset.toList` to the scalar identity (testing against `1`, or directly by
    -- differentiating `hblock_t` as a `ClOp K k₀`-valued function — wait: `iterEdgeDeriv` is linear on scalar multiples of a constant matrix `M`!)
    -- Even cleaner: `hblock_t` says `F_L(t) • M_L = (F_1(t) * F_2(t)) • M_R`!
    -- Apply `iterEdgeDeriv ℱ.edgeFinset.toList` to BOTH sides as `ClOp K k₀`-valued functions!
    have hiter_smul_const : ∀ (es : List (Sym2 (Fin q))) (f : (Fin q → Fin q → ℝ) → ℂ) (M : ClOp K k₀),
        ContDiff ℝ ∞ f →
        ∀ t, iterEdgeDeriv es (fun u => f u • M) t = iterEdgeDeriv es f t • M := by
      intro es f M hf
      let smCLM : ℂ →L[ℝ] ClOp K k₀ := LinearMap.toContinuousLinearMap
        { toFun := fun z => z • M, map_add' := fun _ _ => add_smul _ _ _,
          map_smul' := fun r z => by
            simp only [RingHom.id_apply, Complex.real_smul, ← smul_assoc] }
      induction es with
      | nil => intro t; rfl
      | cons e ls ih =>
        intro t
        have hfn : iterEdgeDeriv ls (fun u => f u • M) = smCLM ∘ iterEdgeDeriv ls f := by funext u; exact ih u
        change fderiv ℝ (iterEdgeDeriv ls (fun u => f u • M)) t (symEdgeDir e) = _
        have hd := ((iterEdgeDeriv_contDiff ls hf).differentiable (by simp) |>.differentiableAt (x := t))
        rw [hfn, (smCLM.hasFDerivAt.comp t hd.hasFDerivAt).fderiv]
        rfl
    -- Split `ℱ.edgeFinset.toList` into `es₁ ++ es₂` (up to `List.Perm`)!
    let es₁ : List (Sym2 (Fin q)) := τ₁.edgeFinset.toList.map (Sym2.map fun a => eSplit (Sum.inl a))
    let es₂ : List (Sym2 (Fin q)) := ℱ₂.edgeFinset.toList.map (Sym2.map fun b => eSplit (Sum.inr b))
    have hperm_es : ℱ.edgeFinset.toList.Perm (es₁ ++ es₂) := by
      have hinj1 : Function.Injective (Sym2.map fun a : Fin q₁ => eSplit (Sum.inl a)) :=
        Sym2.map.injective (eSplit.injective.comp Sum.inl_injective)
      have hinj2 : Function.Injective (Sym2.map fun b : Fin q₂ => eSplit (Sum.inr b)) :=
        Sym2.map.injective (eSplit.injective.comp Sum.inr_injective)
      have hnd12 : (es₁ ++ es₂).Nodup := by
        rw [List.nodup_append]
        refine ⟨τ₁.edgeFinset.nodup_toList.map hinj1, ℱ₂.edgeFinset.nodup_toList.map hinj2, ?_⟩
        intro x hx1 y hy2 heq; subst heq
        rcases List.mem_map.mp hx1 with ⟨⟨a₁, a₂⟩, _, rfl⟩
        rcases List.mem_map.mp hy2 with ⟨⟨b₁, b₂⟩, _, h2⟩
        simp only [Sym2.map_mk] at h2
        rcases Sym2.eq_iff.mp h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Sum.inr_ne_inl (eSplit.injective h)
      rw [List.perm_ext_iff_of_nodup ℱ.edgeFinset.nodup_toList hnd12]
      intro e; rcases e with ⟨u, v⟩
      simp only [Finset.mem_toList, SimpleGraph.mem_edgeFinset, List.mem_append, List.mem_map, es₁, es₂]
      change ℱ.Adj u v ↔ _
      rw [hℱ_adj]
      constructor
      · rintro (⟨a₁, a₂, rfl, rfl, h⟩ | ⟨b₁, b₂, rfl, rfl, h⟩)
        · exact Or.inl ⟨s(a₁, a₂), h, rfl⟩
        · exact Or.inr ⟨s(b₁, b₂), h, rfl⟩
      · rintro (⟨⟨a₁, a₂⟩, h, heq⟩ | ⟨⟨b₁, b₂⟩, h, heq⟩)
        · simp only [Sym2.map_mk] at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨a₁, a₂, rfl, rfl, h⟩
          · exact Or.inl ⟨a₂, a₁, rfl, rfl, h.symm⟩
        · simp only [Sym2.map_mk] at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨b₁, b₂, rfl, rfl, h⟩
          · exact Or.inr ⟨b₂, b₁, rfl, rfl, h.symm⟩
    -- Evaluate `iterEdgeDeriv` at `bkarGramMatrix ℱ x` using `iterEdgeDeriv_prod_disjoint`!
    let proj1 : (Fin q → Fin q → ℝ) →L[ℝ] (Fin q₁ → Fin q₁ → ℝ) := LinearMap.toContinuousLinearMap
      { toFun := fun t a b => t (eSplit (Sum.inl a)) (eSplit (Sum.inl b))
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let proj2 : (Fin q → Fin q → ℝ) →L[ℝ] (Fin q₂ → Fin q₂ → ℝ) := LinearMap.toContinuousLinearMap
      { toFun := fun t a b => t (eSplit (Sum.inr a)) (eSplit (Sum.inr b))
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hproj1_app : ∀ t a b, proj1 t a b = t (eSplit (Sum.inl a)) (eSplit (Sum.inl b)) := fun _ _ _ => rfl
    have hproj2_app : ∀ t a b, proj2 t a b = t (eSplit (Sum.inr a)) (eSplit (Sum.inr b)) := fun _ _ _ => rfl
    let F₁ : (Fin q → Fin q → ℝ) → ℂ := fun t => pfaffianSingle C L₁ (proj1 t)
    let F₂ : (Fin q → Fin q → ℝ) → ℂ := fun t => pfaffianSingle C L₂ (proj2 t)
    have hF₁_cd : ContDiff ℝ ∞ F₁ := (pfaffianSingle_contDiff C L₁.length L₁ rfl).comp proj1.contDiff
    have hF₂_cd : ContDiff ℝ ∞ F₂ := (pfaffianSingle_contDiff C L₂.length L₂ rfl).comp proj2.contDiff
    have hF₁_es2 : ∀ e ∈ es₂, ∀ t, fderiv ℝ F₁ t (symEdgeDir e) = 0 := by
      intro e he t
      rcases List.mem_map.mp he with ⟨⟨b₁, b₂⟩, _, rfl⟩
      have hp0 : proj1 (symEdgeDir (Sym2.map (fun b => eSplit (Sum.inr b)) s(b₁, b₂))) = 0 := by
        ext a₁ a₂; rw [hproj1_app]
        simp only [symEdgeDir, Sym2.map_mk, Pi.zero_apply]
        refine if_neg fun h => ?_
        rcases Sym2.eq_iff.mp h.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inl_ne_inr (eSplit.injective h1)
      have hd := (pfaffianSingle_contDiff C L₁.length L₁ rfl).differentiable (by simp) |>.differentiableAt (x := proj1 t)
      change fderiv ℝ (pfaffianSingle C L₁ ∘ proj1) t _ = 0
      rw [fderiv_comp t hd proj1.differentiableAt, ContinuousLinearMap.comp_apply, proj1.fderiv, hp0, map_zero]
    have hF₂_es1 : ∀ e ∈ es₁, ∀ t, fderiv ℝ F₂ t (symEdgeDir e) = 0 := by
      intro e he t
      rcases List.mem_map.mp he with ⟨⟨a₁, a₂⟩, _, rfl⟩
      have hp0 : proj2 (symEdgeDir (Sym2.map (fun a => eSplit (Sum.inl a)) s(a₁, a₂))) = 0 := by
        ext b₁ b₂; rw [hproj2_app]
        simp only [symEdgeDir, Sym2.map_mk, Pi.zero_apply]
        refine if_neg fun h => ?_
        rcases Sym2.eq_iff.mp h.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inr_ne_inl (eSplit.injective h1)
      have hd := (pfaffianSingle_contDiff C L₂.length L₂ rfl).differentiable (by simp) |>.differentiableAt (x := proj2 t)
      change fderiv ℝ (pfaffianSingle C L₂ ∘ proj2) t _ = 0
      rw [fderiv_comp t hd proj2.differentiableAt, ContinuousLinearMap.comp_apply, proj2.fderiv, hp0, map_zero]
    have hiter_F₁ : ∀ (l : List (Sym2 (Fin q₁))) (t : Fin q → Fin q → ℝ),
        iterEdgeDeriv (l.map (Sym2.map fun a => eSplit (Sum.inl a))) F₁ t =
        iterEdgeDeriv l (pfaffianSingle C L₁) (proj1 t) := by
      intro l; induction l with
      | nil => intro t; rfl
      | cons e ls ih =>
        intro t
        have hfn : iterEdgeDeriv (ls.map (Sym2.map fun a => eSplit (Sum.inl a))) F₁ =
            (iterEdgeDeriv ls (pfaffianSingle C L₁)) ∘ proj1 := by ext u; exact ih u
        change fderiv ℝ (iterEdgeDeriv (ls.map _) F₁) t _ = _
        rw [hfn, fderiv_comp t ((iterEdgeDeriv_contDiff ls (pfaffianSingle_contDiff C L₁.length L₁ rfl)).differentiable (by simp) |>.differentiableAt) proj1.differentiableAt,
          ContinuousLinearMap.comp_apply, proj1.fderiv]
        congr 1
        ext a₁ a₂; rcases e with ⟨u, v⟩
        rw [hproj1_app]
        simp only [symEdgeDir, Sym2.map_mk]
        have hiff : (s(eSplit (Sum.inl a₁), eSplit (Sum.inl a₂)) = s(eSplit (Sum.inl u), eSplit (Sum.inl v)) ∧
            eSplit (Sum.inl a₁) ≠ eSplit (Sum.inl a₂)) ↔ (s(a₁, a₂) = s(u, v) ∧ a₁ ≠ a₂) := by
          have hinj := eSplit.injective.comp Sum.inl_injective
          simp [hinj.eq_iff]
        exact if_congr hiff rfl rfl
    have hiter_F₂ : ∀ (l : List (Sym2 (Fin q₂))) (t : Fin q → Fin q → ℝ),
        iterEdgeDeriv (l.map (Sym2.map fun b => eSplit (Sum.inr b))) F₂ t =
        iterEdgeDeriv l (pfaffianSingle C L₂) (proj2 t) := by
      intro l; induction l with
      | nil => intro t; rfl
      | cons e ls ih =>
        intro t
        have hfn : iterEdgeDeriv (ls.map (Sym2.map fun b => eSplit (Sum.inr b))) F₂ =
            (iterEdgeDeriv ls (pfaffianSingle C L₂)) ∘ proj2 := by ext u; exact ih u
        change fderiv ℝ (iterEdgeDeriv (ls.map _) F₂) t _ = _
        rw [hfn, fderiv_comp t ((iterEdgeDeriv_contDiff ls (pfaffianSingle_contDiff C L₂.length L₂ rfl)).differentiable (by simp) |>.differentiableAt) proj2.differentiableAt,
          ContinuousLinearMap.comp_apply, proj2.fderiv]
        congr 1
        ext b₁ b₂; rcases e with ⟨u, v⟩
        rw [hproj2_app]
        simp only [symEdgeDir, Sym2.map_mk]
        have hiff : (s(eSplit (Sum.inr b₁), eSplit (Sum.inr b₂)) = s(eSplit (Sum.inr u), eSplit (Sum.inr v)) ∧
            eSplit (Sum.inr b₁) ≠ eSplit (Sum.inr b₂)) ↔ (s(b₁, b₂) = s(u, v) ∧ b₁ ≠ b₂) := by
          have hinj := eSplit.injective.comp Sum.inr_injective
          simp [hinj.eq_iff]
        exact if_congr hiff rfl rfl
    -- Match `proj1 (bkarGramMatrix ℱ x) = bkarGramMatrix τ₁ x₁` and `proj2 (bkarGramMatrix ℱ x) = bkarGramMatrix ℱ₂ x₂`!
    let emb1 : Sym2 (Fin q₁) ↪ Sym2 (Fin q) := ⟨Sym2.map fun a => eSplit (Sum.inl a), Sym2.map.injective (eSplit.injective.comp Sum.inl_injective)⟩
    let emb2 : Sym2 (Fin q₂) ↪ Sym2 (Fin q) := ⟨Sym2.map fun b => eSplit (Sum.inr b), Sym2.map.injective (eSplit.injective.comp Sum.inr_injective)⟩
    let hom1 : τ₁ →g ℱ := ⟨fun a => eSplit (Sum.inl a), fun {u v} h => (hℱ_adj _ _).mpr (Or.inl ⟨u, v, rfl, rfl, h⟩)⟩
    let hom2 : ℱ₂ →g ℱ := ⟨fun b => eSplit (Sum.inr b), fun {u v} h => (hℱ_adj _ _).mpr (Or.inr ⟨u, v, rfl, rfl, h⟩)⟩
    have hlift1_walk : ∀ {u v : Fin q} (w' : ℱ.Walk u v) (c₁ c₂ : Fin q₁)
        (h1 : u = eSplit (Sum.inl c₁)) (h2 : v = eSplit (Sum.inl c₂)),
        ∃ w₁ : τ₁.Walk c₁ c₂, w₁.map hom1 = w'.copy h1 h2 := by
      intro u v w'; induction w' with
      | nil =>
        intro c₁ c₂ h1 h2
        subst h1
        have hc : c₁ = c₂ := (eSplit.injective.comp Sum.inl_injective) h2; subst hc
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | @cons u v z huv w'' ihw =>
        intro c₁ c₂ h1 h2; subst h1
        rcases (hℱ_adj _ _).mp huv with ⟨u₁, u₂, he1, rfl, hadj⟩ | ⟨b₁, _, he1, _, _⟩
        · have hu : c₁ = u₁ := (eSplit.injective.comp Sum.inl_injective) he1; subst hu
          obtain ⟨w₁, hw₁⟩ := ihw u₂ c₂ rfl h2
          refine ⟨SimpleGraph.Walk.cons hadj w₁, ?_⟩
          subst h2; simpa [hom1] using hw₁
        · exact absurd (eSplit.injective he1) Sum.inl_ne_inr
    have hlift2_walk : ∀ {u v : Fin q} (w' : ℱ.Walk u v) (c₁ c₂ : Fin q₂)
        (h1 : u = eSplit (Sum.inr c₁)) (h2 : v = eSplit (Sum.inr c₂)),
        ∃ w₂ : ℱ₂.Walk c₁ c₂, w₂.map hom2 = w'.copy h1 h2 := by
      intro u v w'; induction w' with
      | nil =>
        intro c₁ c₂ h1 h2
        subst h1
        have hc : c₁ = c₂ := (eSplit.injective.comp Sum.inr_injective) h2; subst hc
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | @cons u v z huv w'' ihw =>
        intro c₁ c₂ h1 h2; subst h1
        rcases (hℱ_adj _ _).mp huv with ⟨a₁, _, he1, _, _⟩ | ⟨u₁, u₂, he1, rfl, hadj⟩
        · exact absurd (eSplit.injective he1) Sum.inr_ne_inl
        · have hu : c₁ = u₁ := (eSplit.injective.comp Sum.inr_injective) he1; subst hu
          obtain ⟨w₂, hw₂⟩ := ihw u₂ c₂ rfl h2
          refine ⟨SimpleGraph.Walk.cons hadj w₂, ?_⟩
          subst h2; simpa [hom2] using hw₂
    have hgram1 : ∀ (x : Sym2 (Fin q) → ℝ),
        proj1 (bkarGramMatrix ℱ x) = bkarGramMatrix τ₁ (fun e₁ => x (emb1 e₁)) := by
      intro x; ext a₁ a₂; rw [hproj1_app]
      have hinj := eSplit.injective.comp Sum.inl_injective
      by_cases ha : a₁ = a₂
      · subst ha; simp [bkarGramMatrix]
      · have h1 : eSplit (Sum.inl a₁) ≠ eSplit (Sum.inl a₂) := fun h => ha (hinj h)
        unfold bkarGramMatrix
        refine Eq.trans (if_neg h1) (Eq.trans ?_ (if_neg ha).symm)
        refine Eq.trans (if_pos (hℱ_reach_inl a₁ a₂)) (Eq.trans ?_ (if_pos (hτ₁.connected a₁ a₂)).symm)
        congr 1; ext r; simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨w, hwp, rfl⟩
          obtain ⟨w₁, hw₁⟩ := hlift1_walk w a₁ a₂ rfl rfl
          rw [SimpleGraph.Walk.copy_rfl_rfl] at hw₁
          refine ⟨w₁, (hw₁ ▸ hwp).of_map, ?_⟩
          rw [← hw₁]; simp [hom1, emb1, SimpleGraph.Walk.edges_map, List.map_map, Function.comp_def]
        · rintro ⟨w₁, hwp, rfl⟩
          refine ⟨w₁.map hom1, hwp.map hinj, ?_⟩
          simp [hom1, emb1, SimpleGraph.Walk.edges_map, List.map_map, Function.comp_def]
    have hgram2 : ∀ (x : Sym2 (Fin q) → ℝ),
        proj2 (bkarGramMatrix ℱ x) = bkarGramMatrix ℱ₂ (fun e₂ => x (emb2 e₂)) := by
      intro x; ext b₁ b₂; rw [hproj2_app]
      have hinj := eSplit.injective.comp Sum.inr_injective
      by_cases hb : b₁ = b₂
      · subst hb; simp [bkarGramMatrix]
      · have h1 : eSplit (Sum.inr b₁) ≠ eSplit (Sum.inr b₂) := fun h => hb (hinj h)
        have hreach_iff : ℱ.Reachable (eSplit (Sum.inr b₁)) (eSplit (Sum.inr b₂)) ↔ ℱ₂.Reachable b₁ b₂ := by
          constructor
          · rintro ⟨w⟩; obtain ⟨w₂, _⟩ := hlift2_walk w b₁ b₂ rfl rfl; exact ⟨w₂⟩
          · rintro ⟨w₂⟩; exact ⟨w₂.map hom2⟩
        unfold bkarGramMatrix
        refine Eq.trans (if_neg h1) (Eq.trans ?_ (if_neg hb).symm)
        refine if_congr hreach_iff ?_ rfl
        congr 1; ext r; simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨w, hwp, rfl⟩
          obtain ⟨w₂, hw₂⟩ := hlift2_walk w b₁ b₂ rfl rfl
          rw [SimpleGraph.Walk.copy_rfl_rfl] at hw₂
          refine ⟨w₂, (hw₂ ▸ hwp).of_map, ?_⟩
          rw [← hw₂]; simp [hom2, emb2, SimpleGraph.Walk.edges_map, List.map_map, Function.comp_def]
        · rintro ⟨w₂, hwp, rfl⟩
          refine ⟨w₂.map hom2, hwp.map hinj, ?_⟩
          simp [hom2, emb2, SimpleGraph.Walk.edges_map, List.map_map, Function.comp_def]
    have hval_x : ∀ x : Sym2 (Fin q) → ℝ,
        (interSign (fun j => recs (σ j)) * iterEdgeDeriv ℱ.edgeFinset.toList (pfaffianSingle C L_full) (bkarGramMatrix ℱ x)) •
          ((List.finRange m).foldr (fun j acc => (recs (σ j)).2.physOp * acc) 1) =
        ((interSign (fun j => recs₁ (σ₁ j)) * iterEdgeDeriv τ₁.edgeFinset.toList (pfaffianSingle C L₁) (bkarGramMatrix τ₁ (fun e₁ => x (emb1 e₁)))) •
          ((List.finRange k).foldr (fun j acc => (recs₁ (σ₁ j)).2.physOp * acc) 1)) *
        ((interSign (fun j => recs₂ (σ₂ j)) * iterEdgeDeriv ℱ₂.edgeFinset.toList (pfaffianSingle C L₂) (bkarGramMatrix ℱ₂ (fun e₂ => x (emb2 e₂)))) •
          ((List.finRange (m - k)).foldr (fun j acc => (recs₂ (σ₂ j)).2.physOp * acc) 1)) := by
      intro x
      rw [← iterEdgeDeriv_comp_linear_fixed restrictBlock ℱ.edgeFinset.toList hRB_dir
        (pfaffianSingle C L_full) (pfaffianSingle_contDiff C L_full.length L_full rfl) (bkarGramMatrix ℱ x) (hRB_gram x)]
      have hLHS_cd : ContDiff ℝ ∞ (fun t : Fin q → Fin q → ℝ =>
          interSign (fun j => recs (σ j)) * pfaffianSingle C L_full (restrictBlock t)) :=
        contDiff_const.mul ((pfaffianSingle_contDiff C L_full.length L_full rfl).comp restrictBlock.contDiff)
      have hRHS_cd : ContDiff ℝ ∞ (fun t : Fin q → Fin q → ℝ =>
          (interSign (fun j => recs₁ (σ₁ j)) * interSign (fun j => recs₂ (σ₂ j))) * (F₁ t * F₂ t)) :=
        contDiff_const.mul (hF₁_cd.mul hF₂_cd)
      have hsmul_lin : ∀ (c : ℂ) (f : (Fin q → Fin q → ℝ) → ℂ) (l : List (Sym2 (Fin q))), ContDiff ℝ ∞ f →
          ∀ t, iterEdgeDeriv l (fun u => c * f u) t = c * iterEdgeDeriv l f t := by
        intro c f l hf
        induction l with
        | nil => intro t; rfl
        | cons e ls ih =>
          intro t
          have hstep : ∀ g : (Fin q → Fin q → ℝ) → ℂ,
              iterEdgeDeriv (e :: ls) g = fun u => fderiv ℝ (iterEdgeDeriv ls g) u (symEdgeDir e) := fun _ => rfl
          have hfn : iterEdgeDeriv ls (fun u => c * f u) = c • iterEdgeDeriv ls f := by ext u; exact ih u
          rw [hstep, hfn]
          dsimp only
          rw [fderiv_const_smul ((iterEdgeDeriv_contDiff ls hf).differentiable (by simp) |>.differentiableAt)]
          change c • _ = c * _; exact smul_eq_mul c _
      have hfn_eq : (fun t : Fin q → Fin q → ℝ =>
          (interSign (fun j => recs (σ j)) * pfaffianSingle C L_full (restrictBlock t)) •
            ((List.finRange m).foldr (fun j acc => (recs (σ j)).2.physOp * acc) 1)) =
          (fun t : Fin q → Fin q → ℝ =>
            ((interSign (fun j => recs₁ (σ₁ j)) * interSign (fun j => recs₂ (σ₂ j))) * (F₁ t * F₂ t)) •
              (((List.finRange k).foldr (fun j acc => (recs₁ (σ₁ j)).2.physOp * acc) 1) *
               ((List.finRange (m - k)).foldr (fun j acc => (recs₂ (σ₂ j)).2.physOp * acc) 1))) := by
        funext t; rw [hblock_t t, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1
        change _ = _ * (pfaffianSingle C L₁ (fun a b => t (eSplit (Sum.inl a)) (eSplit (Sum.inl b))) *
          pfaffianSingle C L₂ (fun a b => t (eSplit (Sum.inr a)) (eSplit (Sum.inr b))))
        ring
      have hpf_rb_cd : ContDiff ℝ ∞ (fun t : Fin q → Fin q → ℝ => pfaffianSingle C L_full (restrictBlock t)) :=
        (pfaffianSingle_contDiff C L_full.length L_full rfl).comp restrictBlock.contDiff
      have h1 := congrArg (fun G => iterEdgeDeriv ℱ.edgeFinset.toList G (bkarGramMatrix ℱ x)) hfn_eq
      rw [hiter_smul_const ℱ.edgeFinset.toList _ _ hLHS_cd,
        hiter_smul_const ℱ.edgeFinset.toList _ _ hRHS_cd,
        hsmul_lin _ _ _ hpf_rb_cd,
        hsmul_lin _ _ _ (hF₁_cd.mul hF₂_cd),
        iterEdgeDeriv_perm hperm_es (hF₁_cd.mul hF₂_cd)] at h1
      -- Apply `iterEdgeDeriv_prod_disjoint` on `S₁ = eSplit '' (inl '' univ)` and `S₂ = eSplit '' (inr '' univ)`!
      let S₁ : Finset (Fin q) := Finset.univ.image fun a : Fin q₁ => eSplit (Sum.inl a)
      let S₂ : Finset (Fin q) := Finset.univ.image fun b : Fin q₂ => eSplit (Sum.inr b)
      have hDisj12 : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        rcases Finset.mem_image.mp hz1 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hz2 with ⟨b, _, heq⟩
        exact Sum.inr_ne_inl (eSplit.injective heq)
      have hdep1 : ∀ t₁ t₂, (∀ a ∈ S₁, ∀ b ∈ S₁, t₁ a b = t₂ a b) → F₁ t₁ = F₁ t₂ := fun t₁ t₂ h => by
        have hp : proj1 t₁ = proj1 t₂ := by
          ext a b; exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))
        simp [F₁, hp]
      have hdep2 : ∀ t₁ t₂, (∀ a ∈ S₂, ∀ b ∈ S₂, t₁ a b = t₂ a b) → F₂ t₁ = F₂ t₂ := fun t₁ t₂ h => by
        have hp : proj2 t₁ = proj2 t₂ := by
          ext a b; exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))
        simp [F₂, hp]
      have hes12 : ∀ e ∈ es₁ ++ es₂, (∀ v ∈ e, v ∈ S₁) ∨ (∀ v ∈ e, v ∈ S₂) := by
        intro e he; rcases List.mem_append.mp he with h1 | h2
        · left; rcases List.mem_map.mp h1 with ⟨⟨a₁, a₂⟩, _, rfl⟩
          intro v hv; simp only [Sym2.map_mk, Sym2.mem_iff] at hv
          rcases hv with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · right; rcases List.mem_map.mp h2 with ⟨⟨b₁, b₂⟩, _, rfl⟩
          intro v hv; simp only [Sym2.map_mk, Sym2.mem_iff] at hv
          rcases hv with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hprod_disj := congrFun (iterEdgeDeriv_prod_disjoint S₁ S₂ hDisj12 F₁ F₂ hF₁_cd hF₂_cd hdep1 hdep2 (es₁ ++ es₂) hes12) (bkarGramMatrix ℱ x)
      have hfilt_es1 : (es₁ ++ es₂).filter (fun e => decide (∀ v ∈ e, v ∈ S₁)) = es₁ := by
        rw [List.filter_append]
        have h1f : es₁.filter (fun e => decide (∀ v ∈ e, v ∈ S₁)) = es₁ := by
          rw [List.filter_eq_self]; intro e he; simp only [decide_eq_true_eq]
          rcases List.mem_map.mp he with ⟨⟨a₁, a₂⟩, _, rfl⟩
          intro v hv; simp only [Sym2.map_mk, Sym2.mem_iff] at hv
          rcases hv with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have h2f : es₂.filter (fun e => decide (∀ v ∈ e, v ∈ S₁)) = [] := by
          rw [List.filter_eq_nil_iff]; intro e he; simp only [decide_eq_true_eq]
          rcases List.mem_map.mp he with ⟨⟨b₁, b₂⟩, _, rfl⟩
          intro hall
          exact Finset.disjoint_left.mp hDisj12 (hall _ (by simp)) (Finset.mem_image_of_mem _ (Finset.mem_univ b₁))
        rw [h1f, h2f, List.append_nil]
      have hfilt_es2 : (es₁ ++ es₂).filter (fun e => decide (∀ v ∈ e, v ∈ S₂)) = es₂ := by
        rw [List.filter_append]
        have h1f : es₁.filter (fun e => decide (∀ v ∈ e, v ∈ S₂)) = [] := by
          rw [List.filter_eq_nil_iff]; intro e he; simp only [decide_eq_true_eq]
          rcases List.mem_map.mp he with ⟨⟨a₁, a₂⟩, _, rfl⟩
          intro hall
          exact Finset.disjoint_left.mp hDisj12 (Finset.mem_image_of_mem _ (Finset.mem_univ a₁)) (hall _ (by simp))
        have h2f : es₂.filter (fun e => decide (∀ v ∈ e, v ∈ S₂)) = es₂ := by
          rw [List.filter_eq_self]; intro e he; simp only [decide_eq_true_eq]
          rcases List.mem_map.mp he with ⟨⟨b₁, b₂⟩, _, rfl⟩
          intro v hv; simp only [Sym2.map_mk, Sym2.mem_iff] at hv
          rcases hv with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        rw [h1f, h2f, List.nil_append]
      rw [hfilt_es1, hfilt_es2] at hprod_disj
      rw [hprod_disj, hiter_F₁, hiter_F₂, hgram1 x, hgram2 x] at h1
      rw [h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
    -- Integrate `hval_x` over `x ∈ [0, 1]^{Sym2 (Fin q)}` via `MeasureTheory.integral_smul_const` + `bkar_cube_integral_factor`!
    have hint_eq :
        (interSign (fun j => recs (σ j)) *
          ∫ x in Set.univ.pi (fun _ : Sym2 (Fin q) => Set.Icc (0 : ℝ) 1),
            iterEdgeDeriv ℱ.edgeFinset.toList (pfaffianSingle C L_full) (bkarGramMatrix ℱ x)) •
          ((List.finRange m).foldr (fun j acc => (recs (σ j)).2.physOp * acc) 1) =
        ((interSign (fun j => recs₁ (σ₁ j)) *
          ∫ x₁ in Set.univ.pi (fun _ : Sym2 (Fin q₁) => Set.Icc (0 : ℝ) 1),
            iterEdgeDeriv τ₁.edgeFinset.toList (pfaffianSingle C L₁) (bkarGramMatrix τ₁ x₁)) •
          ((List.finRange k).foldr (fun j acc => (recs₁ (σ₁ j)).2.physOp * acc) 1)) *
        ((interSign (fun j => recs₂ (σ₂ j)) *
          ∫ x₂ in Set.univ.pi (fun _ : Sym2 (Fin q₂) => Set.Icc (0 : ℝ) 1),
            iterEdgeDeriv ℱ₂.edgeFinset.toList (pfaffianSingle C L₂) (bkarGramMatrix ℱ₂ x₂)) •
          ((List.finRange (m - k)).foldr (fun j acc => (recs₂ (σ₂ j)).2.physOp * acc) 1)) := by
      have hval_x' : ∀ x : Sym2 (Fin q) → ℝ,
          (interSign (fun j => recs (σ j)) * iterEdgeDeriv ℱ.edgeFinset.toList (pfaffianSingle C L_full) (bkarGramMatrix ℱ x)) •
            ((List.finRange m).foldr (fun j acc => (recs (σ j)).2.physOp * acc) 1) =
          ((interSign (fun j => recs₁ (σ₁ j)) * interSign (fun j => recs₂ (σ₂ j))) *
            (iterEdgeDeriv τ₁.edgeFinset.toList (pfaffianSingle C L₁) (bkarGramMatrix τ₁ (fun e₁ => x (emb1 e₁))) *
             iterEdgeDeriv ℱ₂.edgeFinset.toList (pfaffianSingle C L₂) (bkarGramMatrix ℱ₂ (fun e₂ => x (emb2 e₂))))) •
            (((List.finRange k).foldr (fun j acc => (recs₁ (σ₁ j)).2.physOp * acc) 1) *
             ((List.finRange (m - k)).foldr (fun j acc => (recs₂ (σ₂ j)).2.physOp * acc) 1)) := fun x => by
        rw [hval_x x, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
      have h1 := congrArg (fun f : (Sym2 (Fin q) → ℝ) → ClOp K k₀ =>
        ∫ x in Set.univ.pi (fun _ : Sym2 (Fin q) => Set.Icc (0 : ℝ) 1), f x) (funext hval_x')
      simp only [integral_smul_const, MeasureTheory.integral_const_mul] at h1
      have hfac := bkar_cube_integral_factor eSplit
        (fun w₁ => iterEdgeDeriv τ₁.edgeFinset.toList (pfaffianSingle C L₁) (bkarGramMatrix τ₁ w₁))
        (fun w₂ => iterEdgeDeriv ℱ₂.edgeFinset.toList (pfaffianSingle C L₂) (bkarGramMatrix ℱ₂ w₂))
      change ∫ (x : Sym2 (Fin q) → ℝ) in Set.univ.pi (fun _ : Sym2 (Fin q) => Set.Icc (0 : ℝ) 1),
        iterEdgeDeriv τ₁.edgeFinset.toList (pfaffianSingle C L₁) (bkarGramMatrix τ₁ fun e₁ => x (emb1 e₁)) *
        iterEdgeDeriv ℱ₂.edgeFinset.toList (pfaffianSingle C L₂) (bkarGramMatrix ℱ₂ fun e₂ => x (emb2 e₂)) = _ at hfac
      rw [hfac] at h1
      rw [h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
    rw [hcoeff_split]
    have hstep1 :
        (interSign (fun j => recs (σ j)) *
          ((∏ j : Fin k, (recs₁ (σ₁ j)).2.coeff sys B (recs₁ (σ₁ j)).1 (s (eS (σ₁ j)).1)) *
           (∏ j : Fin (m - k), (recs₂ (σ₂ j)).2.coeff sys B (recs₂ (σ₂ j)).1 (s (eSc (σ₂ j)).1))) *
          ∫ x in Set.univ.pi (fun _ : Sym2 (Fin q) => Set.Icc (0 : ℝ) 1),
            iterEdgeDeriv ℱ.edgeFinset.toList (pfaffianSingle C L_full) (bkarGramMatrix ℱ x)) •
          ((List.finRange m).foldr (fun j acc => (recs (σ j)).2.physOp * acc) 1) =
        ((∏ j : Fin k, (recs₁ (σ₁ j)).2.coeff sys B (recs₁ (σ₁ j)).1 (s (eS (σ₁ j)).1)) *
         (∏ j : Fin (m - k), (recs₂ (σ₂ j)).2.coeff sys B (recs₂ (σ₂ j)).1 (s (eSc (σ₂ j)).1))) •
        ((interSign (fun j => recs (σ j)) *
          ∫ x in Set.univ.pi (fun _ : Sym2 (Fin q) => Set.Icc (0 : ℝ) 1),
            iterEdgeDeriv ℱ.edgeFinset.toList (pfaffianSingle C L_full) (bkarGramMatrix ℱ x)) •
          ((List.finRange m).foldr (fun j acc => (recs (σ j)).2.physOp * acc) 1)) := by
      rw [smul_smul]; congr 1; ring
    rw [hstep1, hint_eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring

end PerturbedThermalTriviality
