-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Defs
public import PerturbedThermalTriviality.Proofs.MatrixBasics

/-!
# Section 5.1: Noncommutative positive polymer expansion and deletion-ratio bounds for Theorem B1

Proves all results of Section 5.1 of the paper:
1. Site-assigned perturbation `V_x` and symmetric Dyson operator `Z_U = e^{β H₀/2} e^{-β(H₀ + ∑_{x ∈ U} V_x)} e^{β H₀/2}`.
2. Inclusion--exclusion polymer activities `K_P` on the `6R`-graph (`deg ≤ D = (12R+1)²`),
   Hermiticity, support in `2R`-balls, factorization on disconnected sets, and norm bound `‖K_P‖ ≤ (a/2)^{|P|}`.
3. Shifted positive operators `B_P = I + a^{-|P|} K_P` (`I/2 ≤ B_P ≤ 3I/2`) and exact mixture
   identity `(5.1)`: `Z_U = ∑_ℱ z_{U \ N[ℱ]} ∏_{P ∈ ℱ} a^{|P|} B_P`.
4. Inductive deletion-ratio bound `‖Y_U Y_{U\x}⁻¹ - I‖ ≤ θ = 4 a` for both scalar `z_U` (`z_U > 0`)
   and matrix `Z_U` (`(1 - θ) Z_{U\x} ≤ Z_U ≤ (1 + θ) Z_{U\x}` and `Z_U > 0`).
5. Tail operator inequality `(5.2)`: for any compatible family `ℱ₀` of total size `s`,
   `(∏_{P ∈ ℱ₀} a^{|P|} B_P) Z_{U \ N[ℱ₀]} ≤ ν^s Z_U` with `ν = 3 e a / 2`.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

/-- `6R`-adjacency graph on a finite lattice `Λ`: two distinct sites are adjacent iff `linfDist x y ≤ 6 * R`. -/
def b1Graph (R : ℕ) (x y : Site) : Prop :=
  x ≠ y ∧ linfDist x y ≤ 6 * R

/-- Closed neighborhood `N[P]` of a subset `P ⊆ Λ` in the `6R`-graph. -/
def b1ClosedNbhd (Λ : Finset Site) (R : ℕ) (P : Finset Site) : Finset Site :=
  Λ.filter fun y => ∃ x ∈ P, linfDist x y ≤ 6 * R

/-- A subset `P ⊆ Λ` is `6R`-connected if it is nonempty and connected in the `6R`-graph. -/
def IsB1Connected (R : ℕ) (P : Finset Site) : Prop :=
  P.Nonempty ∧
    ∀ A B : Finset Site, A.Nonempty → B.Nonempty → P = A ∪ B → Disjoint A B →
      ∃ x ∈ A, ∃ y ∈ B, linfDist x y ≤ 6 * R

/-- Two subsets `P, Q` are `6R`-compatible if every site of `P` is at `ℓ∞`-distance `> 6R` from `Q`. -/
def B1Compatible (R : ℕ) (P Q : Finset Site) : Prop :=
  ∀ x ∈ P, ∀ y ∈ Q, 6 * R < linfDist x y

/-- A family `ℱ` of polymers in `U` is valid if all members are nonempty `6R`-connected subsets of `U`
that are pairwise `6R`-compatible. -/
def IsB1ValidFamily (R : ℕ) (U : Finset Site) (ℱ : Finset (Finset Site)) : Prop :=
  (∀ P ∈ ℱ, P ⊆ U ∧ IsB1Connected R P) ∧
  (∀ P ∈ ℱ, ∀ Q ∈ ℱ, P ≠ Q → B1Compatible R P Q)

/-- Neighborhood size bound in `ℤ²`: `|{y ∈ Λ : linfDist x y ≤ r}| ≤ (2r + 1)²`. -/
theorem card_linfBall_le (Λ : Finset Site) (r : ℕ) (x : Site) :
    (linfBall Λ r x).card ≤ (2 * r + 1) ^ 2 := by
  let box : Finset Site :=
    (Finset.Icc (x.1 - (r : ℤ)) (x.1 + (r : ℤ))) ×ˢ
      (Finset.Icc (x.2 - (r : ℤ)) (x.2 + (r : ℤ)))
  have hsub : linfBall Λ r x ⊆ box := by
    intro y hy
    simp only [linfBall, Finset.mem_filter, linfDist, max_le_iff] at hy
    simp only [box, Finset.mem_product, Finset.mem_Icc]
    have h1 : (x.1 - y.1).natAbs ≤ r := hy.2.1
    have h2 : (x.2 - y.2).natAbs ≤ r := hy.2.2
    omega
  have hcard : box.card = (2 * r + 1) ^ 2 := by
    simp only [box, Finset.card_product, Int.card_Icc]
    have h1 : (x.1 + (r : ℤ) + 1 - (x.1 - (r : ℤ))).toNat = 2 * r + 1 := by omega
    have h2 : (x.2 + (r : ℤ) + 1 - (x.2 - (r : ℤ))).toNat = 2 * r + 1 := by omega
    rw [h1, h2, sq]
  exact le_trans (Finset.card_le_card hsub) hcard.le

/-! ### Helper lemmas for `card_connected_rooted_le` -/

/-- Stack-based DFS walk decoder: given a neighbor map `nbr : Site → Fin D → Site`,
a stack of currently active sites, a bitstring of forward (`true`) / backtrack (`false`) moves,
and a list of neighbor indices for forward moves, returns the finset of visited sites. -/
private def decodeB1Walk {D : ℕ} (nbr : Site → Fin D → Site) :
    List Site → List Bool → List (Fin D) → Finset Site
  | [], _, _ => ∅
  | cur :: _, [], _ => {cur}
  | cur :: stack, false :: bs, cs => insert cur (decodeB1Walk nbr stack bs cs)
  | cur :: _, true :: _, [] => {cur}
  | cur :: stack, true :: bs, c :: cs =>
      insert cur (decodeB1Walk nbr (nbr cur c :: cur :: stack) bs cs)

private lemma mem_decodeB1Walk_head {D : ℕ} (nbr : Site → Fin D → Site)
    (cur : Site) (stack : List Site) (bs : List Bool) (cs : List (Fin D)) :
    cur ∈ decodeB1Walk nbr (cur :: stack) bs cs := by
  cases bs with
  | nil => simp [decodeB1Walk]
  | cons b bs' =>
    cases b with
    | false => simp [decodeB1Walk]
    | true =>
      cases cs with
      | nil => simp [decodeB1Walk]
      | cons c cs' => simp [decodeB1Walk]

private lemma linfDist_symm (x y : Site) : linfDist x y = linfDist y x := by
  simp only [linfDist]
  rw [← Int.natAbs_neg (x.1 - y.1), ← Int.natAbs_neg (x.2 - y.2)]
  simp

private lemma linfDist_self (x : Site) : linfDist x x = 0 := by
  simp [linfDist]

/-- Decomposition of a `6R`-connected set `P` with `x ∈ P` and `|P| ≥ 2` into a connected
component `C` of `P.erase x` and the remaining connected set `P \ C` containing `x`,
with an edge from `x` to some `y ∈ C`. -/
private lemma b1Connected_split {R : ℕ} {P : Finset Site} {x : Site}
    (hconn : IsB1Connected R P) (hx : x ∈ P) (hcard : 2 ≤ P.card) :
    ∃ (C : Finset Site) (y : Site),
      C ⊆ P.erase x ∧ C.Nonempty ∧ IsB1Connected R C ∧
      IsB1Connected R (P \ C) ∧ y ∈ C ∧ linfDist x y ≤ 6 * R := by
  classical
  let Q : Finset Site := P.erase x
  have hQcard : 1 ≤ Q.card := by
    have h := Finset.card_erase_of_mem hx
    change Q.card = P.card - 1 at h
    omega
  obtain ⟨z, hz⟩ : Q.Nonempty := Finset.card_pos.mp (by omega)
  let adj : Site → Site → Prop := fun u v => u ∈ Q ∧ v ∈ Q ∧ linfDist u v ≤ 6 * R
  let C : Finset Site := Q.filter fun w => Relation.ReflTransGen adj z w
  have hCsub : C ⊆ Q := Finset.filter_subset _ _
  have hzC : z ∈ C := Finset.mem_filter.mpr ⟨hz, Relation.ReflTransGen.refl⟩
  have hCne : C.Nonempty := ⟨z, hzC⟩
  have hCclosed : ∀ u ∈ C, ∀ v ∈ Q, linfDist u v ≤ 6 * R → v ∈ C := by
    intro u hu v hv huv
    have huQ : u ∈ Q := (Finset.mem_filter.mp hu).1
    have hreach : Relation.ReflTransGen adj z u := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨hv, hreach.tail ⟨huQ, hv, huv⟩⟩
  have hCconn : IsB1Connected R C := by
    refine ⟨hCne, fun A B hAne hBne hAB hdisj => ?_⟩
    have hzAB : z ∈ A ∪ B := hAB ▸ hzC
    suffices hstep : ∀ (A' B' : Finset Site), C = A' ∪ B' → Disjoint A' B' →
        z ∈ A' → B'.Nonempty → ∃ u ∈ A', ∃ v ∈ B', linfDist u v ≤ 6 * R by
      rcases Finset.mem_union.mp hzAB with hzA | hzB
      · exact hstep A B hAB hdisj hzA hBne
      · obtain ⟨u, huB, v, hvA, huv⟩ := hstep B A (by rw [hAB, Finset.union_comm]) hdisj.symm hzB hAne
        exact ⟨v, hvA, u, huB, by rw [linfDist_symm]; exact huv⟩
    intro A' B' hEq hD hzA' ⟨w, hwB'⟩
    have hwC : w ∈ C := hEq ▸ Finset.mem_union_right A' hwB'
    have hreach : Relation.ReflTransGen adj z w := (Finset.mem_filter.mp hwC).2
    have hind : ∀ {w' : Site}, Relation.ReflTransGen adj z w' → w' ∈ B' →
        ∃ u ∈ A', ∃ v ∈ B', linfDist u v ≤ 6 * R := by
      intro w' hr
      induction hr with
      | refl =>
        intro hzB'
        exact False.elim ((Finset.disjoint_left.mp hD) hzA' hzB')
      | @tail b c hrab hbc ih =>
        intro hcB'
        have hbC : b ∈ C := Finset.mem_filter.mpr ⟨hbc.1, hrab⟩
        rcases Finset.mem_union.mp (hEq ▸ hbC) with hbA' | hbB'
        · exact ⟨b, hbA', c, hcB', hbc.2.2⟩
        · exact ih hbB'
    exact hind hreach hwB'
  have hxnotC : x ∉ C := fun hxC => (Finset.mem_erase.mp (hCsub hxC)).1 rfl
  have hxPC : x ∈ P \ C := Finset.mem_sdiff.mpr ⟨hx, hxnotC⟩
  have hPCconn : IsB1Connected R (P \ C) := by
    refine ⟨⟨x, hxPC⟩, fun A B hAne hBne hAB hdisj => ?_⟩
    suffices hstep : ∀ (A' B' : Finset Site), P \ C = A' ∪ B' → Disjoint A' B' →
        x ∈ A' → B'.Nonempty → ∃ u ∈ A', ∃ v ∈ B', linfDist u v ≤ 6 * R by
      rcases Finset.mem_union.mp (hAB ▸ hxPC) with hxA | hxB
      · exact hstep A B hAB hdisj hxA hBne
      · obtain ⟨u, huB, v, hvA, huv⟩ := hstep B A (by rw [hAB, Finset.union_comm]) hdisj.symm hxB hAne
        exact ⟨v, hvA, u, huB, by rw [linfDist_symm]; exact huv⟩
    intro A' B' hEq hD hxA' hB'ne
    have hCsubP : C ⊆ P := Finset.Subset.trans hCsub (Finset.erase_subset x P)
    have hPeq : P = (A' ∪ C) ∪ B' := by
      ext w
      constructor
      · intro hwP
        by_cases hwC : w ∈ C
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hwC)
        · have hwPC : w ∈ P \ C := Finset.mem_sdiff.mpr ⟨hwP, hwC⟩
          rcases Finset.mem_union.mp (hEq ▸ hwPC) with hwA' | hwB'
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hwA')
          · exact Finset.mem_union_right _ hwB'
      · intro hw
        rcases Finset.mem_union.mp hw with hwAC | hwB'
        · rcases Finset.mem_union.mp hwAC with hwA' | hwC
          · exact (Finset.mem_sdiff.mp (hEq.symm ▸ Finset.mem_union_left B' hwA')).1
          · exact hCsubP hwC
        · exact (Finset.mem_sdiff.mp (hEq.symm ▸ Finset.mem_union_right A' hwB')).1
    have hdisjCB' : Disjoint C B' := by
      rw [Finset.disjoint_left]
      intro w hwC hwB'
      exact (Finset.mem_sdiff.mp (hEq.symm ▸ Finset.mem_union_right A' hwB')).2 hwC
    have hdisjACB' : Disjoint (A' ∪ C) B' := Finset.disjoint_union_left.mpr ⟨hD, hdisjCB'⟩
    obtain ⟨u, huAC, v, hvB', huv⟩ := hconn.2 (A' ∪ C) B' ⟨x, Finset.mem_union_left _ hxA'⟩
      hB'ne hPeq hdisjACB'
    rcases Finset.mem_union.mp huAC with huA' | huC
    · exact ⟨u, huA', v, hvB', huv⟩
    · exfalso
      have hvPC : v ∈ P \ C := hEq.symm ▸ Finset.mem_union_right A' hvB'
      have hvP : v ∈ P := (Finset.mem_sdiff.mp hvPC).1
      have hvnotC : v ∉ C := (Finset.mem_sdiff.mp hvPC).2
      have hvne : v ≠ x := fun hvx => (Finset.disjoint_left.mp hD) hxA' (hvx ▸ hvB')
      have hvQ : v ∈ Q := Finset.mem_erase.mpr ⟨hvne, hvP⟩
      exact hvnotC (hCclosed u huC v hvQ huv)
  -- Find an edge between `P \ C` and `C`; it must come from `x`.
  have hCsubP : C ⊆ P := Finset.Subset.trans hCsub (Finset.erase_subset x P)
  have hPsplit : P = (P \ C) ∪ C := (Finset.sdiff_union_of_subset hCsubP).symm
  obtain ⟨u, huPC, y, hyC, huy⟩ :=
    hconn.2 (P \ C) C ⟨x, hxPC⟩ hCne hPsplit Finset.sdiff_disjoint
  have hux : u = x := by
    by_contra hne
    have huP : u ∈ P := (Finset.mem_sdiff.mp huPC).1
    have hunotC : u ∉ C := (Finset.mem_sdiff.mp huPC).2
    have huQ : u ∈ Q := Finset.mem_erase.mpr ⟨hne, huP⟩
    exact hunotC (hCclosed y hyC u huQ (by rw [linfDist_symm]; exact huy))
  subst hux
  exact ⟨C, y, hCsub, hCne, hCconn, hPCconn, hyC, huy⟩

/-- Every `6R`-connected subset `P ⊆ Λ` of size `s ≥ 1` containing `x` is realized by a
DFS walk code `(bs, cs)` of lengths `(2*(s-1), s-1)`. -/
private lemma b1Connected_exists_walk {Λ : Finset Site} {R D : ℕ}
    (nbr : Site → Fin D → Site)
    (hnbr : ∀ u ∈ Λ, ∀ v ∈ Λ, linfDist u v ≤ 6 * R → ∃ c : Fin D, nbr u c = v) :
    ∀ s : ℕ, 1 ≤ s → ∀ (P : Finset Site) (x : Site),
      P ⊆ Λ → x ∈ P → P.card = s → IsB1Connected R P →
      ∃ (bs : List Bool) (cs : List (Fin D)),
        bs.length = 2 * (s - 1) ∧ cs.length = s - 1 ∧
        ∀ (stack : List Site) (bs' : List Bool) (cs' : List (Fin D)),
          decodeB1Walk nbr (x :: stack) (bs ++ bs') (cs ++ cs') =
            P ∪ decodeB1Walk nbr (x :: stack) bs' cs' := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs P x hPsub hx hcard hconn
    by_cases hs1 : s = 1
    · subst hs1
      refine ⟨[], [], rfl, rfl, fun stack bs' cs' => ?_⟩
      have hPeq : P = {x} := Finset.card_eq_one.mp hcard |> fun ⟨a, ha⟩ => by
        rw [ha] at hx ⊢
        rw [Finset.mem_singleton.mp hx]
      rw [List.nil_append, List.nil_append, hPeq, Finset.singleton_union,
        Finset.insert_eq_of_mem (mem_decodeB1Walk_head nbr x stack bs' cs')]
    · have hs2 : 2 ≤ s := by omega
      obtain ⟨C, y, hCsub, hCne, hCconn, hPCconn, hyC, hxy⟩ :=
        b1Connected_split hconn hx (hcard ▸ hs2)
      have hCsubP : C ⊆ P := Finset.Subset.trans hCsub (Finset.erase_subset x P)
      have hCsubΛ : C ⊆ Λ := Finset.Subset.trans hCsubP hPsub
      have hPCsubΛ : P \ C ⊆ Λ := Finset.Subset.trans Finset.sdiff_subset hPsub
      have hxnotC : x ∉ C := fun hxC => (Finset.mem_erase.mp (hCsub hxC)).1 rfl
      have hxPC : x ∈ P \ C := Finset.mem_sdiff.mpr ⟨hx, hxnotC⟩
      have hs1_pos : 1 ≤ C.card := Finset.card_pos.mpr hCne
      have hs2_pos : 1 ≤ (P \ C).card := Finset.card_pos.mpr ⟨x, hxPC⟩
      have hsum : C.card + (P \ C).card = s := by
        rw [← hcard, add_comm, Finset.card_sdiff_add_card_eq_card hCsubP]
      have hs1_lt : C.card < s := by omega
      have hs2_lt : (P \ C).card < s := by omega
      obtain ⟨c, hc⟩ := hnbr x (hPsub hx) y (hCsubΛ hyC) hxy
      obtain ⟨bs₁, cs₁, hbs₁, hcs₁, hwalk₁⟩ :=
        ih C.card hs1_lt hs1_pos C y hCsubΛ hyC rfl hCconn
      obtain ⟨bs₂, cs₂, hbs₂, hcs₂, hwalk₂⟩ :=
        ih (P \ C).card hs2_lt hs2_pos (P \ C) x hPCsubΛ hxPC rfl hPCconn
      refine ⟨true :: (bs₁ ++ false :: bs₂), c :: (cs₁ ++ cs₂), ?_, ?_, ?_⟩
      · simp only [List.length_cons, List.length_append, hbs₁, hbs₂]
        omega
      · simp only [List.length_cons, List.length_append, hcs₁, hcs₂]
        omega
      · intro stack bs' cs'
        simp only [List.cons_append, List.append_assoc, decodeB1Walk, hc]
        rw [hwalk₁ (x :: stack) (false :: (bs₂ ++ bs')) (cs₂ ++ cs')]
        simp only [decodeB1Walk]
        rw [hwalk₂ stack bs' cs']
        ext w
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (rfl | hwC | rfl | ⟨hwP, _⟩ | hwrest)
          · exact Or.inl hx
          · exact Or.inl (hCsubP hwC)
          · exact Or.inl (hCsubP hyC)
          · exact Or.inl hwP
          · exact Or.inr hwrest
        · rintro (hwP | hwrest)
          · by_cases hwC : w ∈ C
            · exact Or.inr (Or.inl hwC)
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hwP, hwC⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr hwrest)))

/-- Rooted connected-set count on a graph of closed-neighborhood size `≤ D`:
at most `(4 D)^{s - 1}` connected subsets of size `s ≥ 1` containing a fixed site `x`. -/
theorem card_connected_rooted_le (Λ : Finset Site) (R s : ℕ) (x : Site)
    (hR : 1 ≤ R) (hs : 1 ≤ s) (hx : x ∈ Λ) :
    open Classical in
    let D : ℕ := (12 * R + 1) ^ 2
    ((Λ.powerset.filter fun (P : Finset Site) => x ∈ P ∧ P.card = s ∧ IsB1Connected R P).card : ℝ) ≤
      ((4 * D : ℕ) : ℝ) ^ (s - 1) := by
  classical
  dsimp only
  set D : ℕ := (12 * R + 1) ^ 2
  let nbr : Site → Fin D → Site := fun u i => (linfBall Λ (6 * R) u).toList.getD i.1 u
  have hnbr : ∀ u ∈ Λ, ∀ v ∈ Λ, linfDist u v ≤ 6 * R → ∃ c : Fin D, nbr u c = v := by
    intro u _ v hv huv
    have hvball : v ∈ linfBall Λ (6 * R) u := Finset.mem_filter.mpr ⟨hv, huv⟩
    have hvlist : v ∈ (linfBall Λ (6 * R) u).toList := Finset.mem_toList.mpr hvball
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hvlist
    have hlen : (linfBall Λ (6 * R) u).toList.length ≤ D := by
      rw [Finset.length_toList]
      have h := card_linfBall_le Λ (6 * R) u
      simpa only [D, show 2 * (6 * R) + 1 = 12 * R + 1 by omega] using h
    refine ⟨⟨k, lt_of_lt_of_le hk hlen⟩, ?_⟩
    simp only [nbr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hget]
  let S := Λ.powerset.filter fun (P : Finset Site) => x ∈ P ∧ P.card = s ∧ IsB1Connected R P
  let decode : (Fin (2 * (s - 1)) → Bool) × (Fin (s - 1) → Fin D) → Finset Site :=
    fun p => decodeB1Walk nbr [x] (List.ofFn p.1) (List.ofFn p.2)
  have hsub : S ⊆ Finset.univ.image decode := by
    intro P hP
    simp only [S, Finset.mem_filter, Finset.mem_powerset] at hP
    obtain ⟨hPsub, hxP, hcard, hconn⟩ := hP
    obtain ⟨bs, cs, hbs, hcs, hwalk⟩ :=
      b1Connected_exists_walk nbr hnbr s hs P x hPsub hxP hcard hconn
    let b : Fin (2 * (s - 1)) → Bool := fun i => bs[i.1]'(by rw [hbs]; exact i.2)
    let c : Fin (s - 1) → Fin D := fun i => cs[i.1]'(by rw [hcs]; exact i.2)
    have hbof : List.ofFn b = bs := by
      apply List.ext_getElem (by simp [hbs])
      intro i hi1 hi2
      simp [b]
    have hcof : List.ofFn c = cs := by
      apply List.ext_getElem (by simp [hcs])
      intro i hi1 hi2
      simp [c]
    refine Finset.mem_image.mpr ⟨(b, c), Finset.mem_univ _, ?_⟩
    simp only [decode, hbof, hcof]
    have hw := hwalk [] [] []
    simp only [List.append_nil, decodeB1Walk] at hw
    rw [hw, Finset.union_singleton, Finset.insert_eq_of_mem hxP]
  have hnat : S.card ≤ (4 * D) ^ (s - 1) := by
    calc S.card ≤ (Finset.univ.image decode).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset ((Fin (2 * (s - 1)) → Bool) × (Fin (s - 1) → Fin D))).card :=
          Finset.card_image_le
      _ = 2 ^ (2 * (s - 1)) * D ^ (s - 1) := by
          simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      _ = (4 * D) ^ (s - 1) := by
          rw [mul_pow, pow_mul]
          norm_num
  exact_mod_cast hnat

/-! ### Helper lemmas for `b1_polymer_expansion_engine` -/

section PolymerEngineHelpers

/-- `foldr` multiplication of pairwise commuting elements is permutation-invariant. -/
private lemma foldr_mul_perm {α M : Type*} [Monoid M] (f : α → M)
    {l₁ l₂ : List α} (hperm : l₁.Perm l₂)
    (hcomm : ∀ x ∈ l₁, ∀ y ∈ l₁, f x * f y = f y * f x) :
    l₁.foldr (fun x acc => f x * acc) 1 = l₂.foldr (fun x acc => f x * acc) 1 := by
  induction hperm with
  | nil => rfl
  | @cons x l₁ l₂ _ ih =>
    simp only [List.foldr_cons]
    congr 1
    exact ih fun a ha b hb => hcomm a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)
  | @swap x y l =>
    simp only [List.foldr_cons, ← mul_assoc]
    congr 1
    exact hcomm y (List.mem_cons_self ..) x (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  | @trans l₁ l₂ l₃ h12 h23 ih1 ih2 =>
    have hcomm2 : ∀ a ∈ l₂, ∀ b ∈ l₂, f a * f b = f b * f a :=
      fun a ha b hb => hcomm a (h12.mem_iff.mpr ha) b (h12.mem_iff.mpr hb)
    exact (ih1 hcomm).trans (ih2 hcomm2)

private lemma finset_foldr_empty {α M : Type*} [Monoid M] (f : α → M) :
    (∅ : Finset α).toList.foldr (fun x acc => f x * acc) 1 = 1 := by
  simp

private lemma finset_foldr_insert {α M : Type*} [DecidableEq α] [Monoid M] (f : α → M)
    {a : α} {s : Finset α} (ha : a ∉ s)
    (hcomm : ∀ x ∈ insert a s, ∀ y ∈ insert a s, f x * f y = f y * f x) :
    (insert a s).toList.foldr (fun x acc => f x * acc) 1 =
      f a * s.toList.foldr (fun x acc => f x * acc) 1 := by
  have hperm := Finset.toList_insert ha
  rw [foldr_mul_perm f hperm]
  · rfl
  · intro x hx y hy
    exact hcomm x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy)

private lemma finset_foldr_comm_left {α M : Type*} [Monoid M] (f : α → M)
    (l : List α) (A : M) (hcomm : ∀ x ∈ l, A * f x = f x * A) :
    A * l.foldr (fun x acc => f x * acc) 1 = l.foldr (fun x acc => f x * acc) 1 * A := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [← mul_assoc, hcomm x (List.mem_cons_self ..), mul_assoc,
      ih (fun y hy => hcomm y (List.mem_cons_of_mem x hy)), ← mul_assoc]

private lemma finset_foldr_smul_one {α : Type*} [DecidableEq α]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : α → ℂ) (s : Finset α) :
    s.toList.foldr (fun x acc => (c x • (1 : Matrix ι ι ℂ)) * acc) 1 =
      (∏ x ∈ s, c x) • (1 : Matrix ι ι ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [finset_foldr_insert (fun x => c x • (1 : Matrix ι ι ℂ)) ha]
    · rw [ih, Finset.prod_insert ha, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    · intro x _ y _
      simp only [Matrix.mul_smul, Matrix.mul_one]
      rw [smul_comm]

private lemma finset_foldr_add {α R : Type*} [DecidableEq α] [Ring R]
    (g h : α → R) (s : Finset α)
    (hgg : ∀ x ∈ s, ∀ y ∈ s, g x * g y = g y * g x)
    (hhh : ∀ x ∈ s, ∀ y ∈ s, h x * h y = h y * h x)
    (hgh : ∀ x ∈ s, ∀ y ∈ s, g x * h y = h y * g x) :
    s.toList.foldr (fun x acc => (g x + h x) * acc) 1 =
      ∑ t ∈ s.powerset,
        (t.toList.foldr (fun x acc => g x * acc) 1) *
          ((s \ t).toList.foldr (fun x acc => h x * acc) 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcomm_sum : ∀ x ∈ insert a s, ∀ y ∈ insert a s,
        (g x + h x) * (g y + h y) = (g y + h y) * (g x + h x) := by
      intro x hx y hy
      simp only [add_mul, mul_add, hgg x hx y hy, hhh x hx y hy, hgh x hx y hy,
        (hgh y hy x hx).symm]
      abel
    rw [finset_foldr_insert (fun x => g x + h x) ha hcomm_sum]
    rw [ih
      (fun x hx y hy => hgg x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      (fun x hx y hy => hhh x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      (fun x hx y hy => hgh x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))]
    rw [add_mul, Finset.mul_sum, Finset.mul_sum]
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [add_comm]
        congr 1
        · apply Finset.sum_congr rfl; intro t ht
          have hts : t ⊆ s := Finset.mem_powerset.mp ht
          have hat : a ∉ t := fun h => ha (hts h)
          have hsdiff : insert a s \ t = insert a (s \ t) := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hzs, hzt⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hzs, hzt⟩
            · rintro (rfl | ⟨hzs, hzt⟩)
              · exact ⟨Or.inl rfl, hat⟩
              · exact ⟨Or.inr hzs, hzt⟩
          rw [hsdiff, finset_foldr_insert h (fun h => ha (Finset.mem_sdiff.mp h).1)]
          · rw [← mul_assoc,
              finset_foldr_comm_left g t.toList (h a) (fun x hx =>
                (hgh x (Finset.mem_insert_of_mem (hts (Finset.mem_toList.mp hx))) a
                  (Finset.mem_insert_self a s)).symm),
              mul_assoc]
          · intro x hx y hy
            have hx' : x ∈ insert a s := by
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hx).1
            have hy' : y ∈ insert a s := by
              rcases Finset.mem_insert.mp hy with rfl | hy
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hy).1
            exact hhh x hx' y hy'
        · apply Finset.sum_congr rfl; intro t ht
          have hts : t ⊆ s := Finset.mem_powerset.mp ht
          have hat : a ∉ t := fun h => ha (hts h)
          have hsdiff : insert a s \ insert a t = s \ t := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hzs, hzt⟩
              · exact False.elim (hzt (Or.inl rfl))
              · exact ⟨hzs, fun h => hzt (Or.inr h)⟩
            · rintro ⟨hzs, hzt⟩
              refine ⟨Or.inr hzs, ?_⟩
              rintro (rfl | h)
              · exact ha hzs
              · exact hzt h
          rw [hsdiff, finset_foldr_insert g hat]
          · rw [mul_assoc]
          · intro x hx y hy
            have hx' : x ∈ insert a s := by
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (hts hx)
            have hy' : y ∈ insert a s := by
              rcases Finset.mem_insert.mp hy with rfl | hy
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (hts hy)
            exact hgg x hx' y hy'
      · intro t₁ ht₁ t₂ ht₂ heq
        have ha1 : a ∉ t₁ := fun h => ha (Finset.mem_powerset.mp ht₁ h)
        have ha2 : a ∉ t₂ := fun h => ha (Finset.mem_powerset.mp ht₂ h)
        have := congrArg (fun u => u.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro t ht htim
      obtain ⟨t', _, rfl⟩ := Finset.mem_image.mp htim
      exact ha (Finset.mem_powerset.mp ht (Finset.mem_insert_self a t'))

private lemma finset_foldr_isHermitian {α : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : α → Matrix ι ι ℂ) (l : List α)
    (hherm : ∀ x ∈ l, (f x).IsHermitian)
    (hcomm : ∀ x ∈ l, ∀ y ∈ l, f x * f y = f y * f x) :
    (l.foldr (fun x acc => f x * acc) 1).IsHermitian := by
  induction l with
  | nil => simp [Matrix.isHermitian_one]
  | cons x xs ih =>
    simp only [List.foldr_cons]
    have hxs := ih (fun y hy => hherm y (List.mem_cons_of_mem x hy))
      (fun a ha b hb => hcomm a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
    have hx := hherm x (List.mem_cons_self ..)
    have hxc := finset_foldr_comm_left f xs (f x)
      (fun y hy => hcomm x (List.mem_cons_self ..) y (List.mem_cons_of_mem x hy))
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hx.eq, hxs.eq, ← hxc]

private lemma complex_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨by simpa using hr, by simp⟩

private lemma isUnit_det_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsUnit M) : IsUnit M.det := by
  obtain ⟨u, rfl⟩ := hM
  refine isUnit_iff_exists_inv.mpr ⟨u.inv.det, ?_⟩
  rw [← Matrix.det_mul, u.val_inv, Matrix.det_one]

private lemma opNorm_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    opNorm (1 : Matrix ι ι ℂ) ≤ 1 := by
  change ‖(Matrix.toEuclideanLin (1 : Matrix ι ι ℂ)).toContinuousLinearMap‖ ≤ 1
  rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
  intro x
  simp

/-- If `M *ᵥ v = 0 → v = 0`, then `M` is a unit in `Matrix ι ι ℂ`. -/
private lemma matrix_isUnit_of_mulVec_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (h : ∀ v : ι → ℂ, M *ᵥ v = 0 → v = 0) : IsUnit M := by
  have hinj : Function.Injective (Matrix.mulVecLin M) := by
    intro u v huv
    have h0 : M *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr huv
    exact sub_eq_zero.mp (h (u - v) h0)
  have hbij : Function.Bijective (Matrix.mulVecLin M) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e := LinearEquiv.ofBijective (Matrix.mulVecLin M) hbij
  let N : Matrix ι ι ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hMN : M * N = 1 := by
    apply Matrix.toLin'.injective
    change (M * N).mulVecLin = (1 : Matrix ι ι ℂ).mulVecLin
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one, LinearMap.mulVecLin_toMatrix']
    apply LinearMap.ext
    intro v
    exact e.apply_symm_apply v
  have hNM : N * M = 1 := by
    apply Matrix.toLin'.injective
    change (N * M).mulVecLin = (1 : Matrix ι ι ℂ).mulVecLin
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one, LinearMap.mulVecLin_toMatrix']
    apply LinearMap.ext
    intro v
    exact e.symm_apply_apply v
  exact ⟨⟨M, N, hMN, hNM⟩, rfl⟩

private lemma posDef_isUnit_mat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y : Matrix ι ι ℂ} (hY : Y.PosDef) : IsUnit Y := by
  apply matrix_isUnit_of_mulVec_eq_zero
  intro v hv
  by_contra hne
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hY).2 hne
  rw [hv, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- For `Y.PosDef`, construct an explicit Hermitian invertible square root `R` (`R * R = Y`)
and its Hermitian inverse `Rinv` (`R * Rinv = 1`, `Rinv * R = 1`, `Rinv * Rinv = Y⁻¹`). -/
private lemma posDef_exists_sqrt_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y : Matrix ι ι ℂ} (hY : Y.PosDef) :
    ∃ R Rinv : Matrix ι ι ℂ,
      R.IsHermitian ∧ Rinv.IsHermitian ∧
      R * R = Y ∧ R * Rinv = 1 ∧ Rinv * R = 1 ∧ Rinv * Rinv = Y⁻¹ := by
  let hH := hY.isHermitian
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hspec : Y = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have heig_pos : ∀ i : ι, 0 < hH.eigenvalues i := fun i => hY.eigenvalues_pos i
  let d : ι → ℂ := fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)
  let dinv : ι → ℂ := fun i => ((Real.sqrt (hH.eigenvalues i))⁻¹ : ℂ)
  let R : Matrix ι ι ℂ := U * Matrix.diagonal d * Uᴴ
  let Rinv : Matrix ι ι ℂ := U * Matrix.diagonal dinv * Uᴴ
  have hRherm : R.IsHermitian := by
    simp only [R, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [d]
    · simp [hij]
  have hRinvherm : Rinv.IsHermitian := by
    simp only [Rinv, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [dinv]
    · simp [hij]
  have hRR : R * R = Y := by
    calc R * R = U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal d * Uᴴ := by
            simp only [R, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᴴ := by
            rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_apply_eq, d, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
              norm_cast
              exact Real.mul_self_sqrt (heig_pos i).le
            · simp [hij]
      _ = Y := hspec.symm
  have hRRinv : R * Rinv = 1 := by
    calc R * Rinv = U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal dinv * Uᴴ := by
            simp only [R, Rinv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal dinv) * Uᴴ := by
            rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (1 : Matrix ι ι ℂ) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij
              have hne : Real.sqrt (hH.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr (heig_pos i)).ne'
              simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, d, dinv]
              norm_cast
              exact mul_inv_cancel₀ hne
            · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have hRinvR : Rinv * R = 1 := by
    calc Rinv * R = U * Matrix.diagonal dinv * (Uᴴ * U) * Matrix.diagonal d * Uᴴ := by
            simp only [R, Rinv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dinv * Matrix.diagonal d) * Uᴴ := by
            rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (1 : Matrix ι ι ℂ) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij
              have hne : Real.sqrt (hH.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr (heig_pos i)).ne'
              simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, d, dinv]
              norm_cast
              exact inv_mul_cancel₀ hne
            · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have hRinv2 : Rinv * Rinv = Y⁻¹ := by
    have hYdet : IsUnit Y.det := isUnit_det_of_isUnit (posDef_isUnit_mat hY)
    have hmul : Y * (Rinv * Rinv) = 1 := by
      calc Y * (Rinv * Rinv) = (R * R) * (Rinv * Rinv) := by rw [hRR]
        _ = R * (R * Rinv) * Rinv := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hRRinv, Matrix.mul_one, hRRinv]
    calc Rinv * Rinv = 1 * (Rinv * Rinv) := (Matrix.one_mul _).symm
      _ = (Y⁻¹ * Y) * (Rinv * Rinv) := by rw [Matrix.nonsing_inv_mul Y hYdet]
      _ = Y⁻¹ * (Y * (Rinv * Rinv)) := Matrix.mul_assoc _ _ _
      _ = Y⁻¹ := by rw [hmul, Matrix.mul_one]
  exact ⟨R, Rinv, hRherm, hRinvherm, hRR, hRRinv, hRinvR, hRinv2⟩

/-- Product of two commuting positive semidefinite matrices is positive semidefinite. -/
private lemma posSemidef_mul_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hcomm : A * B = B * A) :
    (A * B).PosSemidef := by
  let hHB := hB.isHermitian
  let U : Matrix ι ι ℂ := (hHB.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hHB.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hHB.eigenvectorUnitary.2
  have hspec : B = U * Matrix.diagonal (RCLike.ofReal ∘ hHB.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hHB.spectral_theorem
  have heig_nn : ∀ i : ι, 0 ≤ hHB.eigenvalues i := fun i => hB.eigenvalues_nonneg i
  let d : ι → ℂ := fun i => (Real.sqrt (hHB.eigenvalues i) : ℂ)
  let R : Matrix ι ι ℂ := U * Matrix.diagonal d * Uᴴ
  have hRherm : R.IsHermitian := by
    simp only [R, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [d]
    · simp [hij]
  have hRR : R * R = B := by
    calc R * R = U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal d * Uᴴ := by
            simp only [R, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᴴ := by
            rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hHB.eigenvalues) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_apply_eq, d, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
              norm_cast
              exact Real.mul_self_sqrt (heig_nn i)
            · simp [hij]
      _ = B := hspec.symm
  -- Show `A' := Uᴴ * A * U` commutes with `diagonal d`, hence `A` commutes with `R`.
  let A' : Matrix ι ι ℂ := Uᴴ * A * U
  have hA'D : A' * Matrix.diagonal (RCLike.ofReal ∘ hHB.eigenvalues) =
      Matrix.diagonal (RCLike.ofReal ∘ hHB.eigenvalues) * A' := by
    calc A' * Matrix.diagonal (RCLike.ofReal ∘ hHB.eigenvalues)
        = Uᴴ * A * (U * Matrix.diagonal (RCLike.ofReal ∘ hHB.eigenvalues) * Uᴴ) * U := by
            simp only [A', Matrix.mul_assoc]; rw [hU'U, Matrix.mul_one]
      _ = Uᴴ * (A * B) * U := by rw [← hspec]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (B * A) * U := by rw [hcomm]
      _ = Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ hHB.eigenvalues) * Uᴴ) * A * U := by
            conv_lhs => rw [hspec]
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ hHB.eigenvalues) * A' := by
            simp only [A', Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul]
  have hA'd : A' * Matrix.diagonal d = Matrix.diagonal d * A' := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hij := congrFun (congrFun hA'D i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal] at hij
    by_cases heq : hHB.eigenvalues i = hHB.eigenvalues j
    · simp only [d, heq, mul_comm]
    · have hsub : ((hHB.eigenvalues j : ℂ) - (hHB.eigenvalues i : ℂ)) * A' i j = 0 := by
        linear_combination hij
      have hne : ((hHB.eigenvalues j : ℂ) - (hHB.eigenvalues i : ℂ)) ≠ 0 := by
        intro h0
        apply heq
        exact Complex.ofReal_injective (sub_eq_zero.mp h0).symm
      have hA'0 : A' i j = 0 := (mul_eq_zero.mp hsub).resolve_left hne
      simp [hA'0]
  have hAR : A * R = R * A := by
    calc A * R = (U * Uᴴ) * A * (U * Matrix.diagonal d * Uᴴ) := by
            rw [hUU, Matrix.one_mul]
      _ = U * (A' * Matrix.diagonal d) * Uᴴ := by
            simp only [A', Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * A') * Uᴴ := by rw [hA'd]
      _ = (U * Matrix.diagonal d * Uᴴ) * A * (U * Uᴴ) := by
            simp only [A', Matrix.mul_assoc]
      _ = R * A := by rw [hUU, Matrix.mul_one]
  have heq : A * B = Rᴴ * A * R := by
    rw [hRherm.eq, ← hRR, ← Matrix.mul_assoc, hAR, Matrix.mul_assoc]
  rw [heq]
  exact hA.conjTranspose_mul_mul_same R

/-- Euclidean norm bound `‖M *ᵥ v‖₂ ≤ opNorm M * ‖v‖₂`. -/
private lemma euclidean_norm_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    ‖(WithLp.equiv 2 (ι → ℂ)).symm (M *ᵥ v)‖ ≤ opNorm M * ‖(WithLp.equiv 2 (ι → ℂ)).symm v‖ := by
  let L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    (Matrix.toEuclideanLin M).toContinuousLinearMap
  have hL : ‖L‖ = opNorm M := by
    change ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ = ‖M‖
    rw [Matrix.l2_opNorm_def]; rfl
  rw [← hL]
  exact ContinuousLinearMap.le_opNorm L ((WithLp.equiv 2 (ι → ℂ)).symm v)

/-- Key linear-algebra step of the deletion-ratio induction:
if `Y` is `PosDef`, `X` is Hermitian, and `opNorm (X * Y⁻¹ - 1) ≤ θ` with `0 ≤ θ < 1`, then:
1. `X.PosDef`
2. `(1 - θ) • Y ≤ₗ X ≤ₗ (1 + θ) • Y`
3. `opNorm (Y * X⁻¹) ≤ (1 - θ)⁻¹`. -/
private lemma deletion_ratio_spectral_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} {θ : ℝ}
    (hY : Y.PosDef) (hX : X.IsHermitian)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hclose : opNorm (X * Y⁻¹ - 1) ≤ θ) :
    X.PosDef ∧
    loewnerLe (((1 - θ : ℝ) : ℂ) • Y) X ∧
    loewnerLe X (((1 + θ : ℝ) : ℂ) • Y) ∧
    opNorm (Y * X⁻¹) ≤ (1 - θ)⁻¹ := by
  obtain ⟨R, Rinv, hRherm, hRinvherm, hRR, hRRinv, hRinvR, hRinv2⟩ := posDef_exists_sqrt_inv hY
  let S : Matrix ι ι ℂ := Rinv * X * Rinv
  have hSherm : S.IsHermitian := by
    simp only [S, Matrix.IsHermitian, Matrix.conjTranspose_mul, hRinvherm.eq, hX.eq,
      Matrix.mul_assoc]
  let A : Matrix ι ι ℂ := S - 1
  have hAherm : A.IsHermitian := hSherm.sub Matrix.isHermitian_one
  have hsim : R * A * Rinv = X * Y⁻¹ - 1 := by
    simp only [A, S, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R Rinv, hRRinv, Matrix.one_mul, hRinv2]
  -- Every eigenvalue `λ` of Hermitian `A = S - 1` satisfies `|λ| ≤ θ`.
  have heig_le : ∀ i : ι, |hAherm.eigenvalues i| ≤ θ := by
    intro i
    let v : ι → ℂ := (hAherm.eigenvectorBasis i : EuclideanSpace ℂ ι)
    have hv_ne : v ≠ 0 := by
      intro h0
      have hnorm : ‖(hAherm.eigenvectorBasis i : EuclideanSpace ℂ ι)‖ = 1 :=
        hAherm.eigenvectorBasis.orthonormal.1 i
      have : (hAherm.eigenvectorBasis i : EuclideanSpace ℂ ι) = 0 := by
        ext j; exact congrFun h0 j
      rw [this, norm_zero] at hnorm
      norm_num at hnorm
    have hAv : A *ᵥ v = (hAherm.eigenvalues i : ℂ) • v := by
      simpa [v] using hAherm.mulVec_eigenvectorBasis i
    let w : ι → ℂ := R *ᵥ v
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hv_ne
      calc v = (1 : Matrix ι ι ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (Rinv * R) *ᵥ v := by rw [hRinvR]
        _ = Rinv *ᵥ w := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hw0, Matrix.mulVec_zero]
    have hMw : (X * Y⁻¹ - 1) *ᵥ w = (hAherm.eigenvalues i : ℂ) • w := by
      calc (X * Y⁻¹ - 1) *ᵥ w = (R * A * Rinv) *ᵥ (R *ᵥ v) := by rw [← hsim]
        _ = (R * A * (Rinv * R)) *ᵥ v := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = R *ᵥ (A *ᵥ v) := by rw [hRinvR, Matrix.mul_one, Matrix.mulVec_mulVec]
        _ = R *ᵥ ((hAherm.eigenvalues i : ℂ) • v) := by rw [hAv]
        _ = (hAherm.eigenvalues i : ℂ) • w := by rw [Matrix.mulVec_smul]
    let we : EuclideanSpace ℂ ι := (WithLp.equiv 2 (ι → ℂ)).symm w
    have hwe_pos : 0 < ‖we‖ := norm_pos_iff.mpr fun h0 => hw_ne (by
      ext j; exact congrFun (congrArg (WithLp.equiv 2 (ι → ℂ)) h0) j)
    have hbd := euclidean_norm_mulVec_le (X * Y⁻¹ - 1) w
    rw [hMw] at hbd
    have hlhs : ‖(WithLp.equiv 2 (ι → ℂ)).symm ((hAherm.eigenvalues i : ℂ) • w)‖ =
        |hAherm.eigenvalues i| * ‖we‖ := by
      change ‖(hAherm.eigenvalues i : ℂ) • we‖ = |hAherm.eigenvalues i| * ‖we‖
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [hlhs] at hbd
    have hle : |hAherm.eigenvalues i| * ‖we‖ ≤ θ * ‖we‖ :=
      le_trans hbd (mul_le_mul_of_nonneg_right hclose (norm_nonneg _))
    exact le_of_mul_le_mul_right hle hwe_pos
  -- From `|λ| ≤ θ` on eigenvalues of `A = S - 1`, deduce `-θ • 1 ≤ₗ A ≤ₗ θ • 1` via spectral theorem.
  let U : Matrix ι ι ℂ := (hAherm.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hAherm.eigenvectorUnitary.2
  have hAspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hAherm.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hAherm.spectral_theorem
  have hS_low : loewnerLe (((1 - θ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) S := by
    unfold loewnerLe
    have heq : S - ((1 - θ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
        U * Matrix.diagonal (fun i => ((hAherm.eigenvalues i + θ : ℝ) : ℂ)) * Uᴴ := by
      have h1 : S - ((1 - θ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) = A + (θ : ℂ) • 1 := by
        simp only [A, sub_smul, one_smul, Complex.ofReal_sub, Complex.ofReal_one]
        abel
      rw [h1]
      conv_lhs => rw [hAspec]
      have h2 : (θ : ℂ) • (1 : Matrix ι ι ℂ) =
          U * Matrix.diagonal (fun _ : ι => (θ : ℂ)) * Uᴴ := by
        rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
      rw [h2, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp [Complex.ofReal_add]
      · simp [hij]
    rw [heq]
    have hdiag : (Matrix.diagonal (fun i : ι => ((hAherm.eigenvalues i + θ : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact complex_ofReal_nonneg (by linarith [(abs_le.mp (heig_le i)).1])
    have hcong := hdiag.mul_mul_conjTranspose_same U
    simpa only [Matrix.mul_assoc] using hcong
  have hS_hi : loewnerLe S (((1 + θ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
    unfold loewnerLe
    have heq : ((1 + θ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - S =
        U * Matrix.diagonal (fun i => ((θ - hAherm.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      have h1 : ((1 + θ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - S = (θ : ℂ) • 1 - A := by
        simp only [A, add_smul, one_smul, Complex.ofReal_add, Complex.ofReal_one]
        abel
      rw [h1]
      conv_lhs => rw [hAspec]
      have h2 : (θ : ℂ) • (1 : Matrix ι ι ℂ) =
          U * Matrix.diagonal (fun _ : ι => (θ : ℂ)) * Uᴴ := by
        rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
      rw [h2, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp [Complex.ofReal_sub]
      · simp [hij]
    rw [heq]
    have hdiag : (Matrix.diagonal (fun i : ι => ((θ - hAherm.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact complex_ofReal_nonneg (by linarith [(abs_le.mp (heig_le i)).2])
    have hcong := hdiag.mul_mul_conjTranspose_same U
    simpa only [Matrix.mul_assoc] using hcong
  -- Conjugate by `R = Rᴴ`: `Rᴴ * S * R = X` and `Rᴴ * 1 * R = Y`.
  have hRSR : Rᴴ * S * R = X := by
    rw [hRherm.eq]
    calc R * (Rinv * X * Rinv) * R = (R * Rinv) * X * (Rinv * R) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hRRinv, hRinvR, Matrix.one_mul, Matrix.mul_one]
  have hX_low : loewnerLe (((1 - θ : ℝ) : ℂ) • Y) X := by
    have h := loewnerLe_conj hS_low R
    rw [hRSR] at h
    simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRherm.eq, hRR] using h
  have hX_hi : loewnerLe X (((1 + θ : ℝ) : ℂ) • Y) := by
    have h := loewnerLe_conj hS_hi R
    rw [hRSR] at h
    simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRherm.eq, hRR] using h
  have hX_posDef : X.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hX, fun v hv => ?_⟩
    have h1 : (0 : ℂ) < ((1 - θ : ℝ) : ℂ) * (star v ⬝ᵥ (Y *ᵥ v)) := by
      have hposY := (Matrix.posDef_iff_dotProduct_mulVec.mp hY).2 hv
      have h1θ : (0 : ℂ) < ((1 - θ : ℝ) : ℂ) := by
        rw [Complex.pos_iff]; exact ⟨by simp; linarith, by simp⟩
      exact mul_pos h1θ hposY
    have h2 : (0 : ℂ) ≤ star v ⬝ᵥ ((X - ((1 - θ : ℝ) : ℂ) • Y) *ᵥ v) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX_low).2 v
    have h3 : star v ⬝ᵥ (X *ᵥ v) =
        ((1 - θ : ℝ) : ℂ) * (star v ⬝ᵥ (Y *ᵥ v)) +
          star v ⬝ᵥ ((X - ((1 - θ : ℝ) : ℂ) • Y) *ᵥ v) := by
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
    rw [h3]
    exact add_pos_of_pos_of_nonneg h1 h2
  -- Finally, bound `opNorm (Y * X⁻¹) ≤ (1 - θ)⁻¹`.
  have hYXinv_norm : opNorm (Y * X⁻¹) ≤ (1 - θ)⁻¹ := by
    have hXdet : IsUnit X.det := isUnit_det_of_isUnit (posDef_isUnit_mat hX_posDef)
    have hYdet : IsUnit Y.det := isUnit_det_of_isUnit (posDef_isUnit_mat hY)
    have hprod : (X * Y⁻¹) * (Y * X⁻¹) = 1 := by
      calc (X * Y⁻¹) * (Y * X⁻¹) = X * (Y⁻¹ * Y) * X⁻¹ := by simp only [Matrix.mul_assoc]
        _ = X * X⁻¹ := by rw [Matrix.nonsing_inv_mul Y hYdet, Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv X hXdet
    change ‖(Matrix.toEuclideanLin (Y * X⁻¹)).toContinuousLinearMap‖ ≤ (1 - θ)⁻¹
    rw [ContinuousLinearMap.opNorm_le_iff (inv_nonneg.mpr (by linarith))]
    intro x
    let u : ι → ℂ := (WithLp.equiv 2 (ι → ℂ)) x
    let v : ι → ℂ := (Y * X⁻¹) *ᵥ u
    let ve : EuclideanSpace ℂ ι := (WithLp.equiv 2 (ι → ℂ)).symm v
    have hMv : (X * Y⁻¹) *ᵥ v = u := by
      rw [Matrix.mulVec_mulVec, hprod, Matrix.one_mulVec]
    have hEv : (X * Y⁻¹ - 1) *ᵥ v = u - v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hMv]
    have htri : ‖ve‖ - ‖x‖ ≤ ‖(WithLp.equiv 2 (ι → ℂ)).symm (u - v)‖ := by
      have h1 : ‖ve‖ - ‖x‖ ≤ ‖ve - x‖ := norm_sub_norm_le ve x
      have h2 : ‖ve - x‖ = ‖x - ve‖ := norm_sub_rev ve x
      have h3 : x - ve = (WithLp.equiv 2 (ι → ℂ)).symm (u - v) := rfl
      rw [← h3, ← h2]
      exact h1
    have hbd := euclidean_norm_mulVec_le (X * Y⁻¹ - 1) v
    rw [hEv] at hbd
    have hle1 : ‖ve‖ - ‖x‖ ≤ θ * ‖ve‖ :=
      le_trans htri (le_trans hbd (mul_le_mul_of_nonneg_right hclose (norm_nonneg _)))
    have hle2 : (1 - θ) * ‖ve‖ ≤ ‖x‖ := by linarith
    have h1θpos : 0 < 1 - θ := by linarith
    have hle3 : ‖ve‖ ≤ (1 - θ)⁻¹ * ‖x‖ := by
      rw [inv_mul_eq_div, le_div_iff₀' h1θpos]
      exact hle2
    exact hle3
  exact ⟨hX_posDef, hX_low, hX_hi, hYXinv_norm⟩

private lemma b1ClosedNbhd_eq_biUnion (Λ : Finset Site) (R : ℕ) (P : Finset Site) :
    b1ClosedNbhd Λ R P = P.biUnion fun x => linfBall Λ (6 * R) x := by
  ext y
  simp only [b1ClosedNbhd, Finset.mem_filter, Finset.mem_biUnion, linfBall]
  constructor
  · rintro ⟨hyΛ, x, hxP, hdist⟩
    exact ⟨x, hxP, hyΛ, hdist⟩
  · rintro ⟨x, hxP, hyΛ, hdist⟩
    exact ⟨hyΛ, x, hxP, hdist⟩

private lemma card_b1ClosedNbhd_le (Λ : Finset Site) (R : ℕ) (P : Finset Site) :
    (b1ClosedNbhd Λ R P).card ≤ P.card * (12 * R + 1) ^ 2 := by
  rw [b1ClosedNbhd_eq_biUnion]
  calc (P.biUnion fun x => linfBall Λ (6 * R) x).card
      ≤ ∑ x ∈ P, (linfBall Λ (6 * R) x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ P, (12 * R + 1) ^ 2 := by
        apply Finset.sum_le_sum
        intro x _
        simpa [show 2 * (6 * R) + 1 = 12 * R + 1 by omega] using card_linfBall_le Λ (6 * R) x
    _ = P.card * (12 * R + 1) ^ 2 := by simp

private lemma b1ParamA_pos (R : ℕ) : 0 < b1ParamA R := by
  unfold b1ParamA
  positivity

private lemma b1ParamA_mul_D (R : ℕ) :
    ((12 * R + 1 : ℕ) : ℝ) ^ 2 * b1ParamA R = (10 : ℝ) ^ (-12 : ℤ) := by
  unfold b1ParamA
  have hD : ((12 * R + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp [hD]

private lemma inv_one_sub_four_a_pow_D_le_exp (R : ℕ) (hR : 1 ≤ R) :
    let a := b1ParamA R
    let D := (12 * R + 1) ^ 2
    ((1 - 4 * a)⁻¹) ^ D ≤ Real.exp 1 := by
  intro a D
  have ha_pos : 0 < a := b1ParamA_pos R
  have hDa : (D : ℝ) * a = (10 : ℝ) ^ (-12 : ℤ) := by
    have hDcast : (D : ℝ) = ((12 * R + 1 : ℕ) : ℝ) ^ 2 := by push_cast [D]; rfl
    rw [hDcast]
    exact b1ParamA_mul_D R
  have hDge : (1 : ℝ) ≤ (D : ℝ) := by
    have : 1 ≤ D := by dsimp [D]; nlinarith
    exact_mod_cast this
  have ha_small : 8 * a ≤ 1 := by
    have h1 : (D : ℝ) * a ≤ (1 : ℝ) / 100 := by rw [hDa]; norm_num
    nlinarith
  have hinv_le : (1 - 4 * a)⁻¹ ≤ Real.exp (8 * a) := by
    have h14 : 0 < 1 - 4 * a := by linarith
    have h1 : (1 - 4 * a)⁻¹ ≤ 1 + 8 * a := by
      rw [inv_le_iff_one_le_mul₀ h14]
      nlinarith
    exact le_trans h1 (by linarith [Real.add_one_le_exp (8 * a)])
  calc ((1 - 4 * a)⁻¹) ^ D
      ≤ (Real.exp (8 * a)) ^ D :=
        pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hinv_le D
    _ = Real.exp ((D : ℝ) * (8 * a)) := by rw [← Real.exp_natCast_mul]
    _ = Real.exp (8 * ((D : ℝ) * a)) := by ring_nf
    _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        rw [hDa]
        norm_num

private lemma exp_one_le_256_div_81 : Real.exp 1 ≤ (256 : ℝ) / 81 := by
  have h1 : (3 : ℝ) / 4 ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 4 : ℝ))
    linarith
  have h2 : Real.exp (1 / 4 : ℝ) ≤ (4 : ℝ) / 3 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
    rw [le_inv_comm₀ (by norm_num) hpos] at h1
    linarith
  have h3 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [← h3]
  have h4 := pow_le_pow_left₀ (Real.exp_pos _).le h2 4
  norm_num at h4
  exact h4

private lemma b1_geom_sum_le_four_a (R N : ℕ) (hR : 1 ≤ R) :
    let a := b1ParamA R
    let D := (12 * R + 1) ^ 2
    ∑ s ∈ Finset.Icc 1 N, ((4 * D : ℕ) : ℝ) ^ (s - 1) * a ^ s * (Real.exp 1) ^ s ≤ 4 * a := by
  intro a D
  have ha_pos : 0 < a := b1ParamA_pos R
  have hDa : (D : ℝ) * a = (10 : ℝ) ^ (-12 : ℤ) := by
    have hDcast : (D : ℝ) = ((12 * R + 1 : ℕ) : ℝ) ^ 2 := by push_cast [D]; rfl
    rw [hDcast]
    exact b1ParamA_mul_D R
  have hexp_le : Real.exp 1 ≤ (256 : ℝ) / 81 := exp_one_le_256_div_81
  let r : ℝ := ((4 * D : ℕ) : ℝ) * a * Real.exp 1
  have hr_nn : 0 ≤ r := by positivity
  have hr_le : r ≤ (1 : ℝ) / 100 := by
    have hr_eq : r = 4 * ((D : ℝ) * a) * Real.exp 1 := by
      simp only [r]; push_cast; ring
    rw [hr_eq, hDa]
    nlinarith [Real.exp_pos 1]
  have hterm : ∀ s ∈ Finset.Icc 1 N,
      ((4 * D : ℕ) : ℝ) ^ (s - 1) * a ^ s * (Real.exp 1) ^ s =
        (a * Real.exp 1) * r ^ (s - 1) := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hpow : s = (s - 1) + 1 := (Nat.sub_add_cancel hs1).symm
    have ha_s : a ^ s = a ^ (s - 1) * a := by conv_lhs => rw [hpow]; exact pow_succ a (s - 1)
    have he_s : (Real.exp 1) ^ s = (Real.exp 1) ^ (s - 1) * Real.exp 1 := by
      conv_lhs => rw [hpow]; exact pow_succ (Real.exp 1) (s - 1)
    rw [ha_s, he_s]
    simp only [r, mul_pow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hgeom : ∑ s ∈ Finset.Icc 1 N, r ^ (s - 1) ≤ (1 - r)⁻¹ := by
    have hreindex : ∑ s ∈ Finset.Icc 1 N, r ^ (s - 1) = ∑ k ∈ Finset.range N, r ^ k := by
      refine Finset.sum_bij (fun s _ => s - 1) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_Icc] at hs
        simp only [Finset.mem_range]
        omega
      · intro s₁ hs₁ s₂ hs₂ h
        simp only [Finset.mem_Icc] at hs₁ hs₂
        omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s _; rfl
    rw [hreindex, geom_sum_eq (ne_of_lt (lt_of_le_of_lt hr_le (by norm_num)))]
    have h1r : 0 < 1 - r := by linarith
    have hrN : 0 ≤ r ^ N := pow_nonneg hr_nn N
    rw [div_eq_mul_inv]
    have : (r ^ N - 1) * (r - 1)⁻¹ = (1 - r ^ N) * (1 - r)⁻¹ := by
      have hne1 : r - 1 ≠ 0 := by linarith
      have hne2 : 1 - r ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    rw [this]
    have hle1 : 1 - r ^ N ≤ 1 := by linarith
    simpa using mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr h1r.le)
  have hinv_le : (1 - r)⁻¹ ≤ (100 : ℝ) / 99 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hprod : (a * Real.exp 1) * ∑ s ∈ Finset.Icc 1 N, r ^ (s - 1) ≤
      (a * Real.exp 1) * ((100 : ℝ) / 99) :=
    mul_le_mul_of_nonneg_left (le_trans hgeom hinv_le) (by positivity)
  nlinarith

/-- General deletion-ratio induction engine for any Hermitian polymer activities `K` with
`opNorm (K P) ≤ (b1ParamA R) ^ P.card`. Applied both to the matrix activities `K` and
(on `Fin 1`) to the scalar activities `-a^{|P|}`. -/
private lemma b1_deletion_ratio_general
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Λ : Finset Site) (R : ℕ) (hR : 1 ≤ R)
    (K : Finset Site → Matrix ι ι ℂ)
    (hHerm : ∀ P : Finset Site, (K P).IsHermitian)
    (hComm : ∀ P Q : Finset Site, B1Compatible R P Q → K P * K Q = K Q * K P)
    (hNorm : ∀ P : Finset Site, IsB1Connected R P → opNorm (K P) ≤ (b1ParamA R) ^ P.card) :
    open Classical in
    let a : ℝ := b1ParamA R
    let Z : Finset Site → Matrix ι ι ℂ := fun U =>
      ∑ ℱ ∈ Λ.powerset.powerset.filter (IsB1ValidFamily R U),
        ℱ.toList.foldr (fun P acc => K P * acc) 1
    ∀ U : Finset Site, U ⊆ Λ →
      (Z U).PosDef ∧
      (∀ x ∈ U,
        opNorm (Z U * (Z (U.erase x))⁻¹ - 1) ≤ 4 * a ∧
        loewnerLe (((1 - 4 * a : ℝ) : ℂ) • Z (U.erase x)) (Z U) ∧
        loewnerLe (Z U) (((1 + 4 * a : ℝ) : ℂ) • Z (U.erase x)) ∧
        opNorm (Z (U.erase x) * (Z U)⁻¹) ≤ (1 - 4 * a)⁻¹) := by
  classical
  intro a Z
  let valid : Finset Site → Finset (Finset (Finset Site)) :=
    fun U => Λ.powerset.powerset.filter (IsB1ValidFamily R U)
  have hZ_herm : ∀ U : Finset Site, (Z U).IsHermitian := by
    intro U
    simp only [Z, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro ℱ hℱ
    have hval := (Finset.mem_filter.mp hℱ).2
    exact (finset_foldr_isHermitian K ℱ.toList (fun P _ => hHerm P) (fun P hP Q hQ => by
      by_cases hPQ : P = Q
      · subst hPQ; rfl
      · exact hComm P Q (hval.2 P (Finset.mem_toList.mp hP) Q (Finset.mem_toList.mp hQ) hPQ))).eq
  -- Deletion identity: `Z U - Z (U.erase x) = ∑_{P ⊆ U, x ∈ P, conn} K P * Z (U \ N[P])`.
  have hdel : ∀ (U : Finset Site) (x : Site), U ⊆ Λ → x ∈ U →
      Z U - Z (U.erase x) =
        ∑ P ∈ Λ.powerset.filter (fun P => P ⊆ U ∧ x ∈ P ∧ IsB1Connected R P),
          K P * Z (U \ b1ClosedNbhd Λ R P) := by
    intro U x hUΛ hxU
    have hsub_valid : valid (U.erase x) ⊆ valid U := by
      intro ℱ hℱ
      simp only [valid, Finset.mem_filter] at hℱ ⊢
      refine ⟨hℱ.1, ⟨fun P hP => ⟨Finset.Subset.trans (hℱ.2.1 P hP).1 (Finset.erase_subset x U),
        (hℱ.2.1 P hP).2⟩, hℱ.2.2⟩⟩
    have hdiff : Z U - Z (U.erase x) =
        ∑ ℱ ∈ valid U \ valid (U.erase x), ℱ.toList.foldr (fun P acc => K P * acc) 1 := by
      simp only [Z]
      rw [← Finset.sum_sdiff hsub_valid]
      abel
    rw [hdiff]
    -- Reindex `valid U \ valid (U.erase x)` via `(P, ℱ') ↦ insert P ℱ'`.
    let Ps := Λ.powerset.filter fun P => P ⊆ U ∧ x ∈ P ∧ IsB1Connected R P
    have hRHS : ∑ P ∈ Ps, K P * Z (U \ b1ClosedNbhd Λ R P) =
        ∑ p ∈ Ps.sigma (fun P => valid (U \ b1ClosedNbhd Λ R P)),
          K p.1 * p.2.toList.foldr (fun Q acc => K Q * acc) 1 := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro P _
      simp only [Z, valid, Finset.mul_sum]
    rw [hRHS]
    symm
    refine Finset.sum_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_ ?_
    · -- maps into `valid U \ valid (U.erase x)`
      intro ⟨P, ℱ'⟩ hp
      simp only [Finset.mem_sigma, Ps, valid, Finset.mem_filter, Finset.mem_powerset] at hp
      obtain ⟨⟨hPΛ, hPU, hxP, hPconn⟩, ⟨hℱ'Λ, hℱ'sub, hℱ'comp⟩⟩ := hp
      have hcompat : ∀ Q ∈ ℱ', B1Compatible R P Q ∧ B1Compatible R Q P := by
        intro Q hQ
        have hQW : Q ⊆ U \ b1ClosedNbhd Λ R P := (hℱ'sub Q hQ).1
        have h1 : B1Compatible R P Q := by
          intro u hu v hv
          have hvW := hQW hv
          have hvU : v ∈ U := (Finset.mem_sdiff.mp hvW).1
          have hvnot : v ∉ b1ClosedNbhd Λ R P := (Finset.mem_sdiff.mp hvW).2
          by_contra hle
          push_neg at hle
          exact hvnot (Finset.mem_filter.mpr ⟨hUΛ hvU, u, hu, hle⟩)
        exact ⟨h1, fun v hv u hu => by rw [linfDist_symm]; exact h1 u hu v hv⟩
      have hmem_valid : insert P ℱ' ∈ valid U := by
        simp only [valid, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_powerset.mpr hPΛ, hℱ'Λ⟩, ?_, ?_⟩
        · intro Q hQ
          rcases Finset.mem_insert.mp hQ with rfl | hQ'
          · exact ⟨hPU, hPconn⟩
          · exact ⟨Finset.Subset.trans (hℱ'sub Q hQ').1 Finset.sdiff_subset, (hℱ'sub Q hQ').2⟩
        · intro Q₁ hQ₁ Q₂ hQ₂ hne
          rcases Finset.mem_insert.mp hQ₁ with rfl | hQ₁' <;>
          rcases Finset.mem_insert.mp hQ₂ with rfl | hQ₂'
          · exact False.elim (hne rfl)
          · exact (hcompat Q₂ hQ₂').1
          · exact (hcompat Q₁ hQ₁').2
          · exact hℱ'comp Q₁ hQ₁' Q₂ hQ₂' hne
      have hnot_erase : insert P ℱ' ∉ valid (U.erase x) := by
        intro hmem
        have hPsub := ((Finset.mem_filter.mp hmem).2.1 P (Finset.mem_insert_self P ℱ')).1
        exact (Finset.mem_erase.mp (hPsub hxP)).1 rfl
      exact Finset.mem_sdiff.mpr ⟨hmem_valid, hnot_erase⟩
    · -- injective
      intro ⟨P₁, ℱ₁⟩ hp₁ ⟨P₂, ℱ₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Ps, valid, Finset.mem_filter, Finset.mem_powerset] at hp₁ hp₂
      have hP1not : P₁ ∉ ℱ₁ := by
        intro h
        have hxW := (hp₁.2.2.1 P₁ h).1 hp₁.1.2.2.1
        exact (Finset.mem_sdiff.mp hxW).2
          (Finset.mem_filter.mpr ⟨hUΛ hxU, x, hp₁.1.2.2.1, by simp [linfDist_self]⟩)
      have hP2not : P₂ ∉ ℱ₂ := by
        intro h
        have hxW := (hp₂.2.2.1 P₂ h).1 hp₂.1.2.2.1
        exact (Finset.mem_sdiff.mp hxW).2
          (Finset.mem_filter.mpr ⟨hUΛ hxU, x, hp₂.1.2.2.1, by simp [linfDist_self]⟩)
      have hPeq : P₁ = P₂ := by
        have hP1in : P₁ ∈ insert P₂ ℱ₂ := heq ▸ Finset.mem_insert_self P₁ ℱ₁
        rcases Finset.mem_insert.mp hP1in with rfl | hP1in2
        · rfl
        · exfalso
          have hxW := (hp₂.2.2.1 P₁ hP1in2).1 hp₁.1.2.2.1
          exact (Finset.mem_sdiff.mp hxW).2
            (Finset.mem_filter.mpr ⟨hUΛ hxU, x, hp₂.1.2.2.1, by simp [linfDist_self]⟩)
      subst hPeq
      have hℱeq : ℱ₁ = ℱ₂ := by
        have := congrArg (fun S => S.erase P₁) heq
        simpa [Finset.erase_insert hP1not, Finset.erase_insert hP2not] using this
      subst hℱeq
      rfl
    · -- surjective
      intro ℱ hℱ
      obtain ⟨hℱU, hℱnot⟩ := Finset.mem_sdiff.mp hℱ
      simp only [valid, Finset.mem_filter, Finset.mem_powerset] at hℱU hℱnot
      have hexP : ∃ P ∈ ℱ, x ∈ P := by
        by_contra hno
        push_neg at hno
        apply hℱnot
        refine ⟨hℱU.1, ⟨fun P hP => ⟨fun y hy => Finset.mem_erase.mpr
          ⟨fun hyx => hno P hP (hyx ▸ hy), (hℱU.2.1 P hP).1 hy⟩, (hℱU.2.1 P hP).2⟩, hℱU.2.2⟩⟩
      obtain ⟨P, hPℱ, hxP⟩ := hexP
      refine ⟨⟨P, ℱ.erase P⟩, ?_, Finset.insert_erase hPℱ⟩
      simp only [Finset.mem_sigma, Ps, valid, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨Finset.mem_powerset.mp (hℱU.1 hPℱ), (hℱU.2.1 P hPℱ).1, hxP, (hℱU.2.1 P hPℱ).2⟩,
        ⟨Finset.Subset.trans (Finset.erase_subset P ℱ) hℱU.1, ?_, ?_⟩⟩
      · intro Q hQ
        obtain ⟨hQne, hQℱ⟩ := Finset.mem_erase.mp hQ
        refine ⟨fun y hy => Finset.mem_sdiff.mpr ⟨(hℱU.2.1 Q hQℱ).1 hy, ?_⟩, (hℱU.2.1 Q hQℱ).2⟩
        intro hyN
        obtain ⟨_, u, huP, hdist⟩ := Finset.mem_filter.mp hyN
        have hlt := hℱU.2.2 P hPℱ Q hQℱ hQne.symm u huP y hy
        omega
      · intro Q₁ hQ₁ Q₂ hQ₂ hne
        exact hℱU.2.2 Q₁ (Finset.mem_of_mem_erase hQ₁) Q₂ (Finset.mem_of_mem_erase hQ₂) hne
    · -- function values match
      intro ⟨P, ℱ'⟩ hp
      simp only [Finset.mem_sigma, Ps, valid, Finset.mem_filter, Finset.mem_powerset] at hp
      have hPnot : P ∉ ℱ' := by
        intro h
        have hxW := (hp.2.2.1 P h).1 hp.1.2.2.1
        exact (Finset.mem_sdiff.mp hxW).2
          (Finset.mem_filter.mpr ⟨hUΛ hxU, x, hp.1.2.2.1, by simp [linfDist_self]⟩)
      rw [finset_foldr_insert K hPnot]
      intro Q₁ hQ₁ Q₂ hQ₂
      by_cases h12 : Q₁ = Q₂
      · subst h12; rfl
      · rcases Finset.mem_insert.mp hQ₁ with h1 | hQ₁' <;>
        rcases Finset.mem_insert.mp hQ₂ with h2 | hQ₂'
        · exact False.elim (h12 (h1.trans h2.symm))
        · rw [h1]
          apply hComm P Q₂
          intro u hu v hv
          have hvW := (hp.2.2.1 Q₂ hQ₂').1 hv
          by_contra hle; push Not at hle
          exact (Finset.mem_sdiff.mp hvW).2
            (Finset.mem_filter.mpr ⟨hUΛ (Finset.mem_sdiff.mp hvW).1, u, hu, hle⟩)
        · rw [h2]
          apply hComm Q₁ P
          intro v hv u hu
          have hvW := (hp.2.2.1 Q₁ hQ₁').1 hv
          by_contra hle; push Not at hle
          rw [linfDist_symm] at hle
          exact (Finset.mem_sdiff.mp hvW).2
            (Finset.mem_filter.mpr ⟨hUΛ (Finset.mem_sdiff.mp hvW).1, u, hu, hle⟩)
        · exact hComm Q₁ Q₂ (hp.2.2.2 Q₁ hQ₁' Q₂ hQ₂' h12)
  -- Main strong induction on `n = U.card`.
  have hmain : ∀ n : ℕ, ∀ U : Finset Site, U ⊆ Λ → U.card = n →
      (Z U).PosDef ∧
      (∀ x ∈ U,
        opNorm (Z U * (Z (U.erase x))⁻¹ - 1) ≤ 4 * a ∧
        loewnerLe (((1 - 4 * a : ℝ) : ℂ) • Z (U.erase x)) (Z U) ∧
        loewnerLe (Z U) (((1 + 4 * a : ℝ) : ℂ) • Z (U.erase x)) ∧
        opNorm (Z (U.erase x) * (Z U)⁻¹) ≤ (1 - 4 * a)⁻¹) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hUΛ hcard
      by_cases hUempty : U = ∅
      · subst hUempty
        have hZempty : Z ∅ = 1 := by
          have hval0 : valid ∅ = {∅} := by
            ext ℱ
            simp only [valid, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
            constructor
            · rintro ⟨_, h1, _⟩
              ext P
              simp only [Finset.notMem_empty, iff_false]
              intro hP
              have hne := (h1 P hP).2.1
              have hsub := (h1 P hP).1
              obtain ⟨y, hy⟩ := hne
              exact Finset.notMem_empty y (hsub hy)
            · rintro rfl
              exact ⟨Finset.empty_subset _, ⟨fun _ h => False.elim (Finset.notMem_empty _ h),
                fun _ h => False.elim (Finset.notMem_empty _ h)⟩⟩
          simp [Z, show Λ.powerset.powerset.filter (IsB1ValidFamily R ∅) = {∅} from hval0]
        rw [hZempty]
        exact ⟨Matrix.PosDef.one, fun x hx => False.elim (Finset.notMem_empty x hx)⟩
      · -- `U` is nonempty; first prove for ANY `x ∈ U` that `opNorm (Z U * (Z (U.erase x))⁻¹ - 1) ≤ 4 * a`.
        have ha_pos : 0 < a := b1ParamA_pos R
        have h4a_lt : 4 * a < 1 := by
          have hDa := b1ParamA_mul_D R
          have hDge : (1 : ℝ) ≤ ((12 * R + 1 : ℕ) : ℝ) ^ 2 := by
            have : 1 ≤ (12 * R + 1) ^ 2 := by nlinarith
            exact_mod_cast this
          have h1 : ((12 * R + 1 : ℕ) : ℝ) ^ 2 * a ≤ (1 : ℝ) / 100 := by rw [hDa]; norm_num
          nlinarith
        -- Telescoping ratio bound for subsets `W ⊆ V` with `V.card < n`.
        have htelescope : ∀ k : ℕ, ∀ (V W : Finset Site),
            V ⊆ Λ → V.card < n → W ⊆ V → (V \ W).card = k →
            opNorm (Z W * (Z V)⁻¹) ≤ ((1 - 4 * a)⁻¹) ^ k := by
          intro k
          induction k with
          | zero =>
            intro V W hVΛ hVlt hWV hk0
            have hW_eq : W = V := by
              have hdiff0 : V \ W = ∅ := Finset.card_eq_zero.mp hk0
              exact Finset.Subset.antisymm hWV (Finset.sdiff_eq_empty_iff_subset.mp hdiff0)
            subst hW_eq
            have hVpos : (Z W).PosDef := (ih W.card hVlt W hVΛ rfl).1
            have hVdet : IsUnit (Z W).det := isUnit_det_of_isUnit (posDef_isUnit_mat hVpos)
            rw [Matrix.mul_nonsing_inv (Z W) hVdet, pow_zero]
            exact opNorm_one_le
          | succ k ihk =>
            intro V W hVΛ hVlt hWV hk1
            have hne : (V \ W).Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨y, hy⟩ := hne
            have hyV : y ∈ V := (Finset.mem_sdiff.mp hy).1
            have hynotW : y ∉ W := (Finset.mem_sdiff.mp hy).2
            let V' := V.erase y
            have hV'sub : V' ⊆ V := Finset.erase_subset y V
            have hV'Λ : V' ⊆ Λ := Finset.Subset.trans hV'sub hVΛ
            have hV'lt : V'.card < n := lt_of_lt_of_le (Finset.card_erase_lt_of_mem hyV) hVlt.le
            have hWV' : W ⊆ V' := fun z hz => Finset.mem_erase.mpr ⟨fun hzy => hynotW (hzy ▸ hz), hWV hz⟩
            have hcard' : (V' \ W).card = k := by
              have heq : V' \ W = (V \ W).erase y := by
                ext z; simp [V', Finset.mem_sdiff, Finset.mem_erase]; tauto
              rw [heq, Finset.card_erase_of_mem hy, hk1]
              rfl
            have hstep1 := ihk V' W hV'Λ hV'lt hWV' hcard'
            have hstep2 := ((ih V.card hVlt V hVΛ rfl).2 y hyV).2.2.2
            have hV'pos : (Z V').PosDef := (ih V'.card hV'lt V' hV'Λ rfl).1
            have hV'det : IsUnit (Z V').det := isUnit_det_of_isUnit (posDef_isUnit_mat hV'pos)
            have hfac : Z W * (Z V)⁻¹ = (Z W * (Z V')⁻¹) * (Z V' * (Z V)⁻¹) := by
              calc Z W * (Z V)⁻¹ = Z W * ((Z V')⁻¹ * Z V') * (Z V)⁻¹ := by
                      rw [Matrix.nonsing_inv_mul (Z V') hV'det, Matrix.mul_one]
                _ = (Z W * (Z V')⁻¹) * (Z V' * (Z V)⁻¹) := by simp only [Matrix.mul_assoc]
            rw [hfac, pow_succ]
            exact le_trans (opNorm_mul_le _ _)
              (mul_le_mul hstep1 hstep2 (opNorm_nonneg _) (pow_nonneg (inv_nonneg.mpr (by linarith)) k))
        -- For any `x ∈ U`, prove `opNorm (Z U * (Z (U.erase x))⁻¹ - 1) ≤ 4 * a`.
        have hclose_all : ∀ x ∈ U, opNorm (Z U * (Z (U.erase x))⁻¹ - 1) ≤ 4 * a := by
          intro x hxU
          have hUxΛ : U.erase x ⊆ Λ := Finset.Subset.trans (Finset.erase_subset x U) hUΛ
          have hUxlt : (U.erase x).card < n := by
            rw [← hcard]; exact Finset.card_erase_lt_of_mem hxU
          have hUxpos : (Z (U.erase x)).PosDef := (ih (U.erase x).card hUxlt (U.erase x) hUxΛ rfl).1
          have hUxdet : IsUnit (Z (U.erase x)).det :=
            isUnit_det_of_isUnit (posDef_isUnit_mat hUxpos)
          have hdiff_mul : Z U * (Z (U.erase x))⁻¹ - 1 =
              (Z U - Z (U.erase x)) * (Z (U.erase x))⁻¹ := by
            rw [Matrix.sub_mul, Matrix.mul_nonsing_inv (Z (U.erase x)) hUxdet]
          rw [hdiff_mul, hdel U x hUΛ hxU, Finset.sum_mul]
          let Ps := Λ.powerset.filter fun P => P ⊆ U ∧ x ∈ P ∧ IsB1Connected R P
          have htri : opNorm (∑ P ∈ Ps, K P * Z (U \ b1ClosedNbhd Λ R P) * (Z (U.erase x))⁻¹) ≤
              ∑ P ∈ Ps, opNorm (K P * (Z (U \ b1ClosedNbhd Λ R P) * (Z (U.erase x))⁻¹)) := by
            have h1 : opNorm (∑ P ∈ Ps, K P * Z (U \ b1ClosedNbhd Λ R P) * (Z (U.erase x))⁻¹) ≤
                ∑ P ∈ Ps, opNorm (K P * Z (U \ b1ClosedNbhd Λ R P) * (Z (U.erase x))⁻¹) :=
              norm_sum_le _ _
            simpa only [Matrix.mul_assoc] using h1
          have hterm_bd : ∀ P ∈ Ps,
              opNorm (K P * (Z (U \ b1ClosedNbhd Λ R P) * (Z (U.erase x))⁻¹)) ≤
                a ^ P.card * (Real.exp 1) ^ P.card := by
            intro P hP
            simp only [Ps, Finset.mem_filter, Finset.mem_powerset] at hP
            obtain ⟨_, hPU, hxP, hPconn⟩ := hP
            have hWsub : U \ b1ClosedNbhd Λ R P ⊆ U.erase x := by
              intro y hy
              obtain ⟨hyU, hynot⟩ := Finset.mem_sdiff.mp hy
              refine Finset.mem_erase.mpr ⟨?_, hyU⟩
              intro hyx
              subst hyx
              exact hynot (Finset.mem_filter.mpr ⟨hUΛ hxU, y, hxP, by simp [linfDist_self]⟩)
            have hdiff_card : (U.erase x \ (U \ b1ClosedNbhd Λ R P)).card ≤
                P.card * (12 * R + 1) ^ 2 := by
              have hsubN : U.erase x \ (U \ b1ClosedNbhd Λ R P) ⊆ b1ClosedNbhd Λ R P := by
                intro y hy
                obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
                have hyU : y ∈ U := Finset.mem_of_mem_erase hy1
                by_contra hnot
                exact hy2 (Finset.mem_sdiff.mpr ⟨hyU, hnot⟩)
              exact le_trans (Finset.card_le_card hsubN) (card_b1ClosedNbhd_le Λ R P)
            have hratio1 := htelescope (U.erase x \ (U \ b1ClosedNbhd Λ R P)).card
              (U.erase x) (U \ b1ClosedNbhd Λ R P) hUxΛ hUxlt hWsub rfl
            have hinv_ge1 : (1 : ℝ) ≤ (1 - 4 * a)⁻¹ := by
              rw [one_le_inv₀ (by linarith)]; linarith
            have hratio2 : ((1 - 4 * a)⁻¹) ^ (U.erase x \ (U \ b1ClosedNbhd Λ R P)).card ≤
                (Real.exp 1) ^ P.card := by
              calc ((1 - 4 * a)⁻¹) ^ (U.erase x \ (U \ b1ClosedNbhd Λ R P)).card
                  ≤ ((1 - 4 * a)⁻¹) ^ (P.card * (12 * R + 1) ^ 2) :=
                    pow_le_pow_right₀ hinv_ge1 hdiff_card
                _ = (((1 - 4 * a)⁻¹) ^ ((12 * R + 1) ^ 2)) ^ P.card := by
                    rw [Nat.mul_comm P.card, pow_mul]
                _ ≤ (Real.exp 1) ^ P.card :=
                    pow_le_pow_left₀ (pow_nonneg (inv_nonneg.mpr (by linarith)) _)
                      (inv_one_sub_four_a_pow_D_le_exp R hR) P.card
            calc opNorm (K P * (Z (U \ b1ClosedNbhd Λ R P) * (Z (U.erase x))⁻¹))
                ≤ opNorm (K P) * opNorm (Z (U \ b1ClosedNbhd Λ R P) * (Z (U.erase x))⁻¹) :=
                  opNorm_mul_le _ _
              _ ≤ a ^ P.card * (Real.exp 1) ^ P.card :=
                  mul_le_mul (hNorm P hPconn) (le_trans hratio1 hratio2)
                    (opNorm_nonneg _) (pow_nonneg ha_pos.le _)
          -- Group `Ps` by size `s ∈ Finset.Icc 1 Λ.card`.
          have hgroup : ∑ P ∈ Ps, (a ^ P.card * (Real.exp 1) ^ P.card) ≤
              ∑ s ∈ Finset.Icc 1 Λ.card,
                ((4 * (12 * R + 1) ^ 2 : ℕ) : ℝ) ^ (s - 1) * a ^ s * (Real.exp 1) ^ s := by
            have hmap : ∀ P ∈ Ps, P.card ∈ Finset.Icc 1 Λ.card := by
              intro P hP
              simp only [Ps, Finset.mem_filter, Finset.mem_powerset] at hP
              exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hP.2.2.2.1, Finset.card_le_card hP.1⟩
            rw [← Finset.sum_fiberwise_of_maps_to hmap]
            apply Finset.sum_le_sum
            intro s hs
            have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
            have hconst : ∑ P ∈ Ps.filter (fun P => P.card = s), a ^ P.card * (Real.exp 1) ^ P.card =
                ((Ps.filter (fun P => P.card = s)).card : ℝ) * (a ^ s * (Real.exp 1) ^ s) := by
              rw [Finset.sum_congr rfl (fun P hP => by rw [(Finset.mem_filter.mp hP).2])]
              simp
            rw [hconst, mul_assoc]
            have hcard_le : ((Ps.filter (fun P => P.card = s)).card : ℝ) ≤
                ((4 * (12 * R + 1) ^ 2 : ℕ) : ℝ) ^ (s - 1) := by
              have hsub_fib : Ps.filter (fun P => P.card = s) ⊆
                  Λ.powerset.filter (fun P => x ∈ P ∧ P.card = s ∧ IsB1Connected R P) := by
                intro P hP
                simp only [Ps, Finset.mem_filter] at hP ⊢
                exact ⟨hP.1.1, hP.1.2.2.1, hP.2, hP.1.2.2.2⟩
              exact le_trans (by exact_mod_cast Finset.card_le_card hsub_fib)
                (card_connected_rooted_le Λ R s x hR hs1 (hUΛ hxU))
            exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
          exact le_trans htri
            (le_trans (Finset.sum_le_sum hterm_bd)
              (le_trans hgroup (b1_geom_sum_le_four_a R Λ.card hR)))
        -- Pick any `x₀ ∈ U` to establish `(Z U).PosDef`, and apply `deletion_ratio_spectral_step` to every `x ∈ U`.
        obtain ⟨x₀, hx₀⟩ := Finset.ne_empty_iff_nonempty.mp hUempty
        have hstep : ∀ x ∈ U,
            (Z U).PosDef ∧
            opNorm (Z U * (Z (U.erase x))⁻¹ - 1) ≤ 4 * a ∧
            loewnerLe (((1 - 4 * a : ℝ) : ℂ) • Z (U.erase x)) (Z U) ∧
            loewnerLe (Z U) (((1 + 4 * a : ℝ) : ℂ) • Z (U.erase x)) ∧
            opNorm (Z (U.erase x) * (Z U)⁻¹) ≤ (1 - 4 * a)⁻¹ := by
          intro x hxU
          have hUxΛ : U.erase x ⊆ Λ := Finset.Subset.trans (Finset.erase_subset x U) hUΛ
          have hUxlt : (U.erase x).card < n := by
            rw [← hcard]; exact Finset.card_erase_lt_of_mem hxU
          have hUxpos : (Z (U.erase x)).PosDef := (ih (U.erase x).card hUxlt (U.erase x) hUxΛ rfl).1
          have hcl := hclose_all x hxU
          obtain ⟨hpos, hlo, hhi, hinv⟩ :=
            deletion_ratio_spectral_step hUxpos (hZ_herm U) (by linarith) h4a_lt hcl
          exact ⟨hpos, hcl, hlo, hhi, hinv⟩
        exact ⟨(hstep x₀ hx₀).1, fun x hx => (hstep x hx).2⟩
  intro U hUΛ
  exact hmain U.card U hUΛ rfl

end PolymerEngineHelpers

/-- Abstract Section 5.1 positive cluster expansion and deletion-ratio engine:
given any Hermitian polymer activities `K_P` on `Λ` that commute on `6R`-compatible polymers
and satisfy `opNorm (K_P) ≤ (a / 2) ^ P.card` where `a = b1ParamA R`, the polymer partition
operators `Z_U = ∑_{ℱ valid in U} ∏_{P ∈ ℱ} K_P` and shifted operators `B_P = 1 + a^{-|P|} K_P`
satisfy:
1. `(1/2) • 1 ≤ₗ B_P ≤ₗ (3/2) • 1` for every connected `P ⊆ Λ`.
2. Positive mixture identity `(5.1)`: `Z_U = ∑_{ℱ valid in U} z_{U \ N[ℱ]} • ∏_{P ∈ ℱ} a^{|P|} B_P`
   with strictly positive scalar weights `z_W > 0`.
3. Deletion-ratio bound `opNorm (Z_U * Z_{U \ {x}}⁻¹ - 1) ≤ 4 a`, strict positivity `Z_U.PosDef`,
   and `(1 - 4 a) • Z_{U \ {x}} ≤ₗ Z_U ≤ₗ (1 + 4 a) • Z_{U \ {x}}`.
4. Tail inequality `(5.2)`: for any valid family `ℱ₀` in `U` of total size `s = ∑_{P ∈ ℱ₀} |P|`,
   `(∏_{P ∈ ℱ₀} a^{|P|} B_P) * Z_{U \ N[ℱ₀]} ≤ₗ (3 * e * a / 2) ^ s • Z_U`. -/
theorem b1_polymer_expansion_engine_exact
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Λ : Finset Site) (R : ℕ) (hR : 1 ≤ R)
    (K : Finset Site → Matrix ι ι ℂ)
    (hHerm : ∀ P : Finset Site, (K P).IsHermitian)
    (hComm : ∀ P Q : Finset Site, B1Compatible R P Q → K P * K Q = K Q * K P)
    (hNorm : ∀ P : Finset Site, IsB1Connected R P →
      opNorm (K P) ≤ (b1ParamA R / 2) ^ P.card) :
    open Classical in
    let a : ℝ := b1ParamA R
    let ν : ℝ := 3 * Real.exp 1 * a / 2
    let B : Finset Site → Matrix ι ι ℂ := fun P => 1 + ((a ^ P.card : ℝ)⁻¹ : ℂ) • K P
    ∃ (Z : Finset Site → Matrix ι ι ℂ) (z : Finset Site → ℝ),
      (∀ P : Finset Site, IsB1Connected R P →
        loewnerLe (((1 : ℝ) / 2 : ℂ) • (1 : Matrix ι ι ℂ)) (B P) ∧
        loewnerLe (B P) (((3 : ℝ) / 2 : ℂ) • (1 : Matrix ι ι ℂ))) ∧
      (∀ U : Finset Site, U ⊆ Λ → 0 < z U ∧ (Z U).PosDef) ∧
      (∀ U : Finset Site, U ⊆ Λ →
        Z U = ∑ ℱ ∈ Λ.powerset.powerset.filter (IsB1ValidFamily R U),
          (z (U \ b1ClosedNbhd Λ R (ℱ.biUnion id)) : ℂ) •
            (ℱ.toList.foldr (fun P acc => ((a ^ P.card : ℝ) : ℂ) • B P * acc) 1)) ∧
      (∀ (U : Finset Site) (x : Site), U ⊆ Λ → x ∈ U →
        opNorm (Z U * (Z (U.erase x))⁻¹ - 1) ≤ 4 * a ∧
        loewnerLe (((1 - 4 * a : ℝ) : ℂ) • Z (U.erase x)) (Z U) ∧
        loewnerLe (Z U) (((1 + 4 * a : ℝ) : ℂ) • Z (U.erase x))) ∧
      (∀ (U : Finset Site) (ℱ₀ : Finset (Finset Site)),
        U ⊆ Λ → IsB1ValidFamily R U ℱ₀ →
        let s : ℕ := ∑ P ∈ ℱ₀, P.card
        let W : Finset Site := U \ b1ClosedNbhd Λ R (ℱ₀.biUnion id)
        loewnerLe
          ((ℱ₀.toList.foldr (fun P acc => ((a ^ P.card : ℝ) : ℂ) • B P * acc) 1) * Z W)
          (((ν ^ s : ℝ) : ℂ) • Z U)) ∧
      (∀ U : Finset Site, U ⊆ Λ →
        Z U = ∑ ℱ ∈ Λ.powerset.powerset.filter (IsB1ValidFamily R U),
          ℱ.toList.foldr (fun P acc => K P * acc) 1) := by
  classical
  dsimp only
  set a : ℝ := b1ParamA R
  set ν : ℝ := 3 * Real.exp 1 * a / 2
  let B : Finset Site → Matrix ι ι ℂ := fun P => 1 + ((a ^ P.card : ℝ)⁻¹ : ℂ) • K P
  let valid : Finset Site → Finset (Finset (Finset Site)) :=
    fun U => Λ.powerset.powerset.filter (IsB1ValidFamily R U)
  let Z : Finset Site → Matrix ι ι ℂ := fun U =>
    ∑ ℱ ∈ valid U, ℱ.toList.foldr (fun P acc => K P * acc) 1
  let z : Finset Site → ℝ := fun U =>
    ∑ ℱ ∈ valid U, ∏ P ∈ ℱ, (-(a ^ P.card))
  have ha_pos : 0 < a := b1ParamA_pos R
  have h4a_lt : 4 * a < 1 := by
    have hDa := b1ParamA_mul_D R
    have hDge : (1 : ℝ) ≤ ((12 * R + 1 : ℕ) : ℝ) ^ 2 := by
      have : 1 ≤ (12 * R + 1) ^ 2 := by nlinarith
      exact_mod_cast this
    have h1 : ((12 * R + 1 : ℕ) : ℝ) ^ 2 * a ≤ (1 : ℝ) / 100 := by rw [hDa]; norm_num
    nlinarith
  -- Apply `b1_deletion_ratio_general` to `K` (since `(a/2)^|P| ≤ a^|P|`).
  have hK_engine := b1_deletion_ratio_general Λ R hR K hHerm hComm (fun P hP =>
    le_trans (hNorm P hP) (pow_le_pow_left₀ (by positivity) (by linarith) P.card))
  -- Apply `b1_deletion_ratio_general` to `1 × 1` scalar activities `-(a^|P|) • 1` to get `0 < z U`.
  let Kz : Finset Site → Matrix (Fin 1) (Fin 1) ℂ :=
    fun P => ((-(a ^ P.card : ℝ)) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hKz_herm : ∀ P : Finset Site, (Kz P).IsHermitian := by
    intro P
    simp only [Kz, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      RCLike.star_def, map_neg, Complex.conj_ofReal]
  have hKz_comm : ∀ P Q : Finset Site, B1Compatible R P Q → Kz P * Kz Q = Kz Q * Kz P := by
    intro P Q _
    simp only [Kz, Matrix.mul_smul, Matrix.mul_one]
    rw [smul_comm]
  have hKz_norm : ∀ P : Finset Site, IsB1Connected R P → opNorm (Kz P) ≤ a ^ P.card := by
    intro P _
    change ‖((-(a ^ P.card : ℝ)) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)‖ ≤ a ^ P.card
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg ha_pos.le _)]
    have h1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ ≤ 1 := opNorm_one_le
    nlinarith [pow_nonneg ha_pos.le P.card]
  have hz_engine := b1_deletion_ratio_general Λ R hR Kz hKz_herm hKz_comm hKz_norm
  have hz_pos : ∀ U : Finset Site, U ⊆ Λ → 0 < z U := by
    intro U hUΛ
    have hpos : (∑ ℱ ∈ valid U, ℱ.toList.foldr (fun P acc => Kz P * acc) 1).PosDef :=
      (hz_engine U hUΛ).1
    have hZz : (∑ ℱ ∈ valid U, ℱ.toList.foldr (fun P acc => Kz P * acc) 1) =
        (z U : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      simp only [z, Complex.ofReal_sum, Finset.sum_smul]
      apply Finset.sum_congr rfl; intro ℱ _
      have hprod := finset_foldr_smul_one (ι := Fin 1) (fun P => ((-(a ^ P.card : ℝ)) : ℂ)) ℱ
      simpa only [Kz, Complex.ofReal_prod, Complex.ofReal_neg] using hprod
    rw [hZz] at hpos
    let e : Fin 1 → ℂ := fun _ => 1
    have he : e ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have hgt := (Matrix.posDef_iff_dotProduct_mulVec.mp hpos).2 he
    have hval : star e ⬝ᵥ (((z U : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ e) = (z U : ℂ) := by
      simp [e, dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hval, Complex.pos_iff] at hgt
    simpa using hgt.1
  -- Property 1: `(1/2) • 1 ≤ₗ B P ≤ₗ (3/2) • 1` for connected `P`.
  have hB_bounds : ∀ P : Finset Site, IsB1Connected R P →
      loewnerLe (((1 : ℝ) / 2 : ℂ) • (1 : Matrix ι ι ℂ)) (B P) ∧
      loewnerLe (B P) (((3 : ℝ) / 2 : ℂ) • (1 : Matrix ι ι ℂ)) := by
    intro P hP
    let Δ : Matrix ι ι ℂ := ((a ^ P.card : ℝ)⁻¹ : ℂ) • K P
    have hΔherm : Δ.IsHermitian := by
      simp only [Δ, Matrix.IsHermitian, Matrix.conjTranspose_smul, (hHerm P).eq,
        RCLike.star_def, map_inv₀, Complex.conj_ofReal]
    have hΔnorm : opNorm Δ ≤ (1 : ℝ) / 2 := by
      have hcard1 : 1 ≤ P.card := Finset.card_pos.mpr hP.1
      have h1 : opNorm Δ = (a ^ P.card)⁻¹ * opNorm (K P) := by
        change ‖((a ^ P.card : ℝ)⁻¹ : ℂ) • K P‖ = _
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg ha_pos.le _)]
        rfl
      rw [h1]
      have h2 : (a ^ P.card)⁻¹ * opNorm (K P) ≤ (a ^ P.card)⁻¹ * (a / 2) ^ P.card :=
        mul_le_mul_of_nonneg_left (hNorm P hP) (inv_nonneg.mpr (pow_nonneg ha_pos.le _))
      have h3 : (a ^ P.card)⁻¹ * (a / 2) ^ P.card = ((1 : ℝ) / 2) ^ P.card := by
        rw [div_pow]
        have hne : a ^ P.card ≠ 0 := pow_ne_zero P.card ha_pos.ne'
        rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hne, one_mul, one_div, inv_pow]
      have h4 : ((1 : ℝ) / 2) ^ P.card ≤ (1 : ℝ) / 2 := by
        have hpow : P.card = (P.card - 1) + 1 := (Nat.sub_add_cancel hcard1).symm
        rw [hpow, pow_succ]
        have hle1 : ((1 : ℝ) / 2) ^ (P.card - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      linarith
    have hΔb := hermitian_loewner_bounds hΔherm
    constructor
    · unfold loewnerLe
      have hsub : B P - (((1 : ℝ) / 2 : ℂ) • (1 : Matrix ι ι ℂ)) =
          (Δ - ((-opNorm Δ : ℝ) : ℂ) • 1) + (((1 / 2 - opNorm Δ : ℝ) : ℂ) • 1) := by
        have h1 : (1 : Matrix ι ι ℂ) - (((1 : ℝ) / 2 : ℂ) • (1 : Matrix ι ι ℂ)) =
            -((-opNorm Δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
              (((1 / 2 - opNorm Δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
          have hL : (1 : Matrix ι ι ℂ) - (((1 : ℝ) / 2 : ℂ) • (1 : Matrix ι ι ℂ)) =
              ((1 : ℂ) - ((1 : ℝ) / 2 : ℂ)) • (1 : Matrix ι ι ℂ) := by
            rw [sub_smul, one_smul]
          have hR : -((-opNorm Δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
              (((1 / 2 - opNorm Δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) =
              (-((-opNorm Δ : ℝ) : ℂ) + ((1 / 2 - opNorm Δ : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ) := by
            rw [add_smul]
          rw [hL, hR]; congr 1; push_cast; ring
        calc B P - (((1 : ℝ) / 2 : ℂ) • (1 : Matrix ι ι ℂ))
            = Δ + ((1 : Matrix ι ι ℂ) - (((1 : ℝ) / 2 : ℂ) • (1 : Matrix ι ι ℂ))) := by
                simp only [B, Δ]; abel
          _ = Δ + (-((-opNorm Δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
                (((1 / 2 - opNorm Δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))) := by rw [h1]
          _ = (Δ - ((-opNorm Δ : ℝ) : ℂ) • 1) + (((1 / 2 - opNorm Δ : ℝ) : ℂ) • 1) := by
                rw [neg_smul]; abel
      rw [hsub]
      exact hΔb.1.add (Matrix.PosSemidef.one.smul (complex_ofReal_nonneg (by linarith)))
    · unfold loewnerLe
      have hsub : (((3 : ℝ) / 2 : ℂ) • (1 : Matrix ι ι ℂ)) - B P =
          (((opNorm Δ : ℝ) : ℂ) • 1 - Δ) + (((1 / 2 - opNorm Δ : ℝ) : ℂ) • 1) := by
        have h1 : (((3 : ℝ) / 2 : ℂ) • (1 : Matrix ι ι ℂ)) - (1 : Matrix ι ι ℂ) =
            ((opNorm Δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
              (((1 / 2 - opNorm Δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
          have hL : (((3 : ℝ) / 2 : ℂ) • (1 : Matrix ι ι ℂ)) - (1 : Matrix ι ι ℂ) =
              (((3 : ℝ) / 2 : ℂ) - 1) • (1 : Matrix ι ι ℂ) := by
            rw [sub_smul, one_smul]
          have hR : ((opNorm Δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
              (((1 / 2 - opNorm Δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) =
              (((opNorm Δ : ℝ) : ℂ) + ((1 / 2 - opNorm Δ : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ) := by
            rw [add_smul]
          rw [hL, hR]; congr 1; push_cast; ring
        calc (((3 : ℝ) / 2 : ℂ) • (1 : Matrix ι ι ℂ)) - B P
            = ((((3 : ℝ) / 2 : ℂ) • (1 : Matrix ι ι ℂ)) - (1 : Matrix ι ι ℂ)) - Δ := by
                simp only [B, Δ]; abel
          _ = (((opNorm Δ : ℝ) : ℂ) • 1 + (((1 / 2 - opNorm Δ : ℝ) : ℂ) • 1)) - Δ := by rw [h1]
          _ = (((opNorm Δ : ℝ) : ℂ) • 1 - Δ) + (((1 / 2 - opNorm Δ : ℝ) : ℂ) • 1) := by abel
      rw [hsub]
      exact hΔb.2.add (Matrix.PosSemidef.one.smul (complex_ofReal_nonneg (by linarith)))
  -- Helper: `a^|P| • B P = a^|P| • 1 + K P`, so `g P` commutes whenever `K` commutes.
  have hg_eq : ∀ P : Finset Site,
      ((a ^ P.card : ℝ) : ℂ) • B P = ((a ^ P.card : ℝ) : ℂ) • 1 + K P := by
    intro P
    simp only [B, smul_add, smul_smul]
    have hne : (a ^ P.card : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero P.card ha_pos.ne'
    have hmul : ((a ^ P.card : ℝ) : ℂ) * ((a ^ P.card : ℝ)⁻¹ : ℂ) = 1 := by
      push_cast; exact mul_inv_cancel₀ hne
    rw [hmul, one_smul]
  have hg_comm_of_K : ∀ P Q : Finset Site, K P * K Q = K Q * K P →
      (((a ^ P.card : ℝ) : ℂ) • B P) * (((a ^ Q.card : ℝ) : ℂ) • B Q) =
        (((a ^ Q.card : ℝ) : ℂ) • B Q) * (((a ^ P.card : ℝ) : ℂ) • B P) := by
    intro P Q hc
    rw [hg_eq P, hg_eq Q]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_add, hc]
    rw [smul_comm ((a ^ Q.card : ℝ) : ℂ) ((a ^ P.card : ℝ) : ℂ) (1 : Matrix ι ι ℂ)]
    abel
  -- Property 3: Exact mixture identity (5.1).
  have hmix : ∀ U : Finset Site, U ⊆ Λ →
      Z U = ∑ ℱ ∈ valid U,
        (z (U \ b1ClosedNbhd Λ R (ℱ.biUnion id)) : ℂ) •
          (ℱ.toList.foldr (fun P acc => ((a ^ P.card : ℝ) : ℂ) • B P * acc) 1) := by
    intro U hUΛ
    let g : Finset Site → Matrix ι ι ℂ := fun P => ((a ^ P.card : ℝ) : ℂ) • B P
    let h : Finset Site → Matrix ι ι ℂ := fun P => ((-(a ^ P.card : ℝ)) : ℂ) • 1
    have hKeq : ∀ P : Finset Site, K P = g P + h P := by
      intro P
      simp only [g, h, hg_eq P]
      have hcancel : ((a ^ P.card : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
          ((-(a ^ P.card : ℝ)) : ℂ) • (1 : Matrix ι ι ℂ) = 0 := by
        rw [← add_smul]; simp
      calc K P = 0 + K P := (zero_add _).symm
        _ = (((a ^ P.card : ℝ) : ℂ) • 1 + ((-(a ^ P.card : ℝ)) : ℂ) • 1) + K P := by rw [hcancel]
        _ = ((a ^ P.card : ℝ) : ℂ) • 1 + K P + ((-(a ^ P.card : ℝ)) : ℂ) • 1 := by abel
    have hstep1 : Z U = ∑ 𝒢 ∈ valid U, ∑ ℱ ∈ 𝒢.powerset,
        (ℱ.toList.foldr (fun P acc => g P * acc) 1) *
          ((𝒢 \ ℱ).toList.foldr (fun P acc => h P * acc) 1) := by
      simp only [Z]
      apply Finset.sum_congr rfl; intro 𝒢 h𝒢
      have hval := (Finset.mem_filter.mp h𝒢).2
      have hfun : (fun P acc => K P * acc) = (fun P acc => (g P + h P) * acc) := by
        funext P acc; rw [hKeq P]
      rw [hfun]
      apply finset_foldr_add g h 𝒢
      · intro P hP Q hQ
        by_cases hPQ : P = Q
        · subst hPQ; rfl
        · exact hg_comm_of_K P Q (hComm P Q (hval.2 P hP Q hQ hPQ))
      · intro P _ Q _
        simp only [h, Matrix.mul_smul, Matrix.mul_one]
        rw [smul_comm]
      · intro P _ Q _
        simp only [h, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    have hLHS : ∑ 𝒢 ∈ valid U, ∑ ℱ ∈ 𝒢.powerset,
          (ℱ.toList.foldr (fun P acc => g P * acc) 1) *
            ((𝒢 \ ℱ).toList.foldr (fun P acc => h P * acc) 1) =
        ∑ p ∈ (valid U).sigma (fun 𝒢 => 𝒢.powerset),
          (p.2.toList.foldr (fun P acc => g P * acc) 1) *
            ((p.1 \ p.2).toList.foldr (fun P acc => h P * acc) 1) :=
      (Finset.sum_sigma (valid U) (fun 𝒢 => 𝒢.powerset)
        (fun p => (p.2.toList.foldr (fun P acc => g P * acc) 1) *
          ((p.1 \ p.2).toList.foldr (fun P acc => h P * acc) 1))).symm
    rw [hstep1, hLHS]
    have hRHS : ∑ ℱ ∈ valid U, (z (U \ b1ClosedNbhd Λ R (ℱ.biUnion id)) : ℂ) •
          (ℱ.toList.foldr (fun P acc => g P * acc) 1) =
        ∑ p ∈ (valid U).sigma (fun ℱ => valid (U \ b1ClosedNbhd Λ R (ℱ.biUnion id))),
          (p.1.toList.foldr (fun P acc => g P * acc) 1) *
            (p.2.toList.foldr (fun P acc => h P * acc) 1) := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro ℱ _
      simp only [z, Complex.ofReal_sum, Finset.sum_smul]
      apply Finset.sum_congr rfl; intro ℋ _
      rw [finset_foldr_smul_one (fun P => ((-(a ^ P.card : ℝ)) : ℂ)) ℋ,
        Matrix.mul_smul, Matrix.mul_one, Complex.ofReal_prod]
      simp only [Complex.ofReal_neg]
    rw [hRHS]
    -- Bijection `(𝒢, ℱ) ↔ (ℱ, 𝒢 \ ℱ)`
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 \ p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨𝒢, ℱ⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
      obtain ⟨h𝒢, hℱ𝒢⟩ := hp
      have h𝒢val := (Finset.mem_filter.mp h𝒢).2
      have h𝒢subΛ := (Finset.mem_powerset.mp (Finset.mem_filter.mp h𝒢).1)
      simp only [Finset.mem_sigma, valid, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨Finset.Subset.trans hℱ𝒢 h𝒢subΛ,
        ⟨fun P hP => h𝒢val.1 P (hℱ𝒢 hP), fun P hP Q hQ hne => h𝒢val.2 P (hℱ𝒢 hP) Q (hℱ𝒢 hQ) hne⟩⟩,
        ⟨Finset.Subset.trans Finset.sdiff_subset h𝒢subΛ, ?_, ?_⟩⟩
      · intro Q hQ
        obtain ⟨hQ𝒢, hQnotℱ⟩ := Finset.mem_sdiff.mp hQ
        refine ⟨fun y hy => Finset.mem_sdiff.mpr ⟨(h𝒢val.1 Q hQ𝒢).1 hy, ?_⟩, (h𝒢val.1 Q hQ𝒢).2⟩
        intro hyN
        obtain ⟨_, x, hxbi, hdist⟩ := Finset.mem_filter.mp hyN
        obtain ⟨P, hPℱ, hxP⟩ := Finset.mem_biUnion.mp hxbi
        have hPQ : P ≠ Q := fun h => hQnotℱ (h ▸ hPℱ)
        have hlt := h𝒢val.2 P (hℱ𝒢 hPℱ) Q hQ𝒢 hPQ x hxP y hy
        omega
      · intro Q₁ hQ₁ Q₂ hQ₂ hne
        exact h𝒢val.2 Q₁ (Finset.mem_sdiff.mp hQ₁).1 Q₂ (Finset.mem_sdiff.mp hQ₂).1 hne
    · intro ⟨𝒢₁, ℱ₁⟩ hp₁ ⟨𝒢₂, ℱ₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp₁ hp₂
      have hℱeq : ℱ₁ = ℱ₂ := congrArg Sigma.fst heq
      subst hℱeq
      have hdiff : 𝒢₁ \ ℱ₁ = 𝒢₂ \ ℱ₁ := by
        simpa using (Sigma.mk.inj heq).2
      have h𝒢eq : 𝒢₁ = 𝒢₂ := by
        rw [← Finset.sdiff_union_of_subset hp₁.2, ← Finset.sdiff_union_of_subset hp₂.2, hdiff]
      subst h𝒢eq
      rfl
    · intro ⟨ℱ, ℋ⟩ hp
      simp only [Finset.mem_sigma, valid, Finset.mem_filter, Finset.mem_powerset] at hp
      obtain ⟨⟨hℱΛ, hℱsub, hℱcomp⟩, ⟨hℋΛ, hℋsub, hℋcomp⟩⟩ := hp
      have hcompat : ∀ P ∈ ℱ, ∀ Q ∈ ℋ, B1Compatible R P Q ∧ B1Compatible R Q P := by
        intro P hP Q hQ
        have h1 : B1Compatible R P Q := by
          intro x hx y hy
          have hyW := (hℋsub Q hQ).1 hy
          by_contra hle; push_neg at hle
          exact (Finset.mem_sdiff.mp hyW).2
            (Finset.mem_filter.mpr ⟨hUΛ (Finset.mem_sdiff.mp hyW).1,
              x, Finset.mem_biUnion.mpr ⟨P, hP, hx⟩, hle⟩)
        exact ⟨h1, fun y hy x hx => by rw [linfDist_symm]; exact h1 x hx y hy⟩
      have hdisj : Disjoint ℱ ℋ := by
        rw [Finset.disjoint_left]
        intro P hPℱ hPℋ
        obtain ⟨x, hxP⟩ := (hℱsub P hPℱ).2.1
        have hlt := (hcompat P hPℱ P hPℋ).1 x hxP x hxP
        simp [linfDist_self] at hlt
      refine ⟨⟨ℱ ∪ ℋ, ℱ⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, valid, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨⟨Finset.union_subset hℱΛ hℋΛ, ?_, ?_⟩, Finset.subset_union_left⟩
        · intro P hP
          rcases Finset.mem_union.mp hP with hPℱ | hPℋ
          · exact hℱsub P hPℱ
          · exact ⟨Finset.Subset.trans (hℋsub P hPℋ).1 Finset.sdiff_subset, (hℋsub P hPℋ).2⟩
        · intro P hP Q hQ hne
          rcases Finset.mem_union.mp hP with hPℱ | hPℋ <;>
          rcases Finset.mem_union.mp hQ with hQℱ | hQℋ
          · exact hℱcomp P hPℱ Q hQℱ hne
          · exact (hcompat P hPℱ Q hQℋ).1
          · exact (hcompat Q hQℱ P hPℋ).2
          · exact hℋcomp P hPℋ Q hQℋ hne
      · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
        exact Finset.union_sdiff_cancel_left hdisj
    · intro ⟨𝒢, ℱ⟩ _; rfl
  -- Property 5: Tail inequality (5.2).
  have htail : ∀ (U : Finset Site) (ℱ₀ : Finset (Finset Site)),
      U ⊆ Λ → IsB1ValidFamily R U ℱ₀ →
      let s : ℕ := ∑ P ∈ ℱ₀, P.card
      let W : Finset Site := U \ b1ClosedNbhd Λ R (ℱ₀.biUnion id)
      loewnerLe
        ((ℱ₀.toList.foldr (fun P acc => ((a ^ P.card : ℝ) : ℂ) • B P * acc) 1) * Z W)
        (((ν ^ s : ℝ) : ℂ) • Z U) := by
    intro U ℱ₀ hUΛ hℱ₀
    dsimp only
    set s : ℕ := ∑ P ∈ ℱ₀, P.card
    set W : Finset Site := U \ b1ClosedNbhd Λ R (ℱ₀.biUnion id)
    -- Step A: `Z W ≤ₗ (Real.exp 1) ^ s • Z U` by telescoping Loewner deletion ratio.
    have hloewner_tel : ∀ k : ℕ, ∀ (V W' : Finset Site),
        V ⊆ Λ → W' ⊆ V → (V \ W').card = k →
        loewnerLe (Z W') (((((1 - 4 * a)⁻¹) ^ k : ℝ) : ℂ) • Z V) := by
      intro k
      induction k with
      | zero =>
        intro V W' _ hWV hk0
        have hEq : W' = V :=
          Finset.Subset.antisymm hWV (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk0))
        subst hEq
        simpa using loewnerLe_refl (Z W')
      | succ k ihk =>
        intro V W' hVΛ hWV hk1
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (V \ W').card)
        have hyV : y ∈ V := (Finset.mem_sdiff.mp hy).1
        have hynotW' : y ∉ W' := (Finset.mem_sdiff.mp hy).2
        let V' := V.erase y
        have hV'Λ : V' ⊆ Λ := Finset.Subset.trans (Finset.erase_subset y V) hVΛ
        have hW'V' : W' ⊆ V' := fun z hz => Finset.mem_erase.mpr ⟨fun h => hynotW' (h ▸ hz), hWV hz⟩
        have hcard' : (V' \ W').card = k := by
          have heq : V' \ W' = (V \ W').erase y := by
            ext z; simp [V', Finset.mem_sdiff, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem hy, hk1]; rfl
        have h1 := ihk V' W' hV'Λ hW'V' hcard'
        have h2 := ((hK_engine V hVΛ).2 y hyV).2.1
        have h14pos : 0 < 1 - 4 * a := by linarith
        have hstep : loewnerLe (Z V') ((((1 - 4 * a)⁻¹ : ℝ) : ℂ) • Z V) := by
          unfold loewnerLe at h2 ⊢
          have hsc : (((1 - 4 * a)⁻¹ : ℝ) : ℂ) • Z V - Z V' =
              (((1 - 4 * a)⁻¹ : ℝ) : ℂ) • (Z V - ((1 - 4 * a : ℝ) : ℂ) • Z V') := by
            rw [smul_sub, smul_smul]
            have : (((1 - 4 * a)⁻¹ : ℝ) : ℂ) * ((1 - 4 * a : ℝ) : ℂ) = 1 := by
              exact_mod_cast inv_mul_cancel₀ h14pos.ne'
            rw [this, one_smul]
          rw [hsc]
          exact h2.smul (complex_ofReal_nonneg (inv_nonneg.mpr h14pos.le))
        have hstep_scaled : loewnerLe (((((1 - 4 * a)⁻¹) ^ k : ℝ) : ℂ) • Z V')
            (((((1 - 4 * a)⁻¹) ^ (k + 1) : ℝ) : ℂ) • Z V) := by
          unfold loewnerLe at hstep ⊢
          have hsc : (((((1 - 4 * a)⁻¹) ^ (k + 1) : ℝ) : ℂ) • Z V) -
              (((((1 - 4 * a)⁻¹) ^ k : ℝ) : ℂ) • Z V') =
              (((((1 - 4 * a)⁻¹) ^ k : ℝ) : ℂ)) • ((((1 - 4 * a)⁻¹ : ℝ) : ℂ) • Z V - Z V') := by
            rw [smul_sub, smul_smul]
            congr 1; push_cast; rw [pow_succ]
          rw [hsc]
          exact hstep.smul (complex_ofReal_nonneg (pow_nonneg (inv_nonneg.mpr h14pos.le) k))
        exact loewnerLe_trans h1 hstep_scaled
    have hZW_le : loewnerLe (Z W) ((((Real.exp 1) ^ s : ℝ) : ℂ) • Z U) := by
      have h1 := hloewner_tel (U \ W).card U W hUΛ Finset.sdiff_subset rfl
      have hUW_card : (U \ W).card ≤ s * (12 * R + 1) ^ 2 := by
        have hsub : U \ W ⊆ b1ClosedNbhd Λ R (ℱ₀.biUnion id) := by
          intro y hy
          obtain ⟨hyU, hynotW⟩ := Finset.mem_sdiff.mp hy
          by_contra hnot
          exact hynotW (Finset.mem_sdiff.mpr ⟨hyU, hnot⟩)
        have hbi : (ℱ₀.biUnion id).card ≤ s := by
          simpa [s] using (Finset.card_biUnion_le (s := ℱ₀) (t := id))
        exact le_trans (Finset.card_le_card hsub)
          (le_trans (card_b1ClosedNbhd_le Λ R (ℱ₀.biUnion id)) (Nat.mul_le_mul_right _ hbi))
      have hinv_ge1 : (1 : ℝ) ≤ (1 - 4 * a)⁻¹ := by
        rw [one_le_inv₀ (by linarith)]; linarith
      have hpow_le : ((1 - 4 * a)⁻¹) ^ (U \ W).card ≤ (Real.exp 1) ^ s := by
        calc ((1 - 4 * a)⁻¹) ^ (U \ W).card
            ≤ ((1 - 4 * a)⁻¹) ^ (s * (12 * R + 1) ^ 2) := pow_le_pow_right₀ hinv_ge1 hUW_card
          _ = (((1 - 4 * a)⁻¹) ^ ((12 * R + 1) ^ 2)) ^ s := by rw [Nat.mul_comm s, pow_mul]
          _ ≤ (Real.exp 1) ^ s :=
              pow_le_pow_left₀ (pow_nonneg (inv_nonneg.mpr (by linarith)) _)
                (inv_one_sub_four_a_pow_D_le_exp R hR) s
      apply loewnerLe_trans h1
      unfold loewnerLe
      have hsc : (((Real.exp 1) ^ s : ℝ) : ℂ) • Z U -
          (((((1 - 4 * a)⁻¹) ^ (U \ W).card : ℝ) : ℂ) • Z U) =
          ((((Real.exp 1) ^ s - ((1 - 4 * a)⁻¹) ^ (U \ W).card : ℝ) : ℂ)) • Z U := by
        rw [← sub_smul]; congr 1; push_cast; rfl
      rw [hsc]
      exact (hK_engine U hUΛ).1.posSemidef.smul (complex_ofReal_nonneg (by linarith))
    -- Step B: `(∏_{P ∈ ℱ₀} a^|P| B P) * Z W ≤ₗ (3*a/2)^s • Z W`.
    let g : Finset Site → Matrix ι ι ℂ := fun P => ((a ^ P.card : ℝ) : ℂ) • B P
    have hg_comm_ZW : ∀ P ∈ ℱ₀, g P * Z W = Z W * g P := by
      intro P hP
      simp only [Z, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro ℋ hℋ
      have hval := (Finset.mem_filter.mp hℋ).2
      apply finset_foldr_comm_left K ℋ.toList (g P)
      intro Q hQ
      have hQW := (hval.1 Q (Finset.mem_toList.mp hQ)).1
      have hcompPQ : B1Compatible R P Q := by
        intro x hx y hy
        have hyW := hQW hy
        by_contra hle; push Not at hle
        exact (Finset.mem_sdiff.mp hyW).2
          (Finset.mem_filter.mpr ⟨hUΛ (Finset.mem_sdiff.mp hyW).1,
            x, Finset.mem_biUnion.mpr ⟨P, hP, hx⟩, hle⟩)
      have hc := hComm P Q hcompPQ
      simp only [g, B, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, hc]
    have hg_bounds : ∀ P ∈ ℱ₀,
        (g P).PosSemidef ∧ loewnerLe (g P) ((((3 * a / 2) ^ P.card : ℝ) : ℂ) • 1) := by
      intro P hP
      have hPconn := (hℱ₀.1 P hP).2
      have hB := hB_bounds P hPconn
      have hcard1 : 1 ≤ P.card := Finset.card_pos.mpr hPconn.1
      have hBpos : (B P).PosSemidef := by
        have h0 : loewnerLe (0 : Matrix ι ι ℂ) (((1 : ℝ) / 2 : ℂ) • (1 : Matrix ι ι ℂ)) := by
          unfold loewnerLe; rw [sub_zero]
          have hhalf_eq : (((1 : ℝ) / 2 : ℂ)) = (((1 / 2 : ℝ) : ℂ)) := by push_cast; rfl
          rw [hhalf_eq]
          exact Matrix.PosSemidef.one.smul (complex_ofReal_nonneg (by norm_num))
        simpa [loewnerLe] using loewnerLe_trans h0 hB.1
      have hgpos : (g P).PosSemidef :=
        hBpos.smul (complex_ofReal_nonneg (pow_nonneg ha_pos.le _))
      have h32 : (3 : ℝ) / 2 ≤ ((3 : ℝ) / 2) ^ P.card := by
        have h1 : ((3 : ℝ) / 2) ^ 1 ≤ ((3 : ℝ) / 2) ^ P.card :=
          pow_le_pow_right₀ (by norm_num) hcard1
        simpa using h1
      have hgle : loewnerLe (g P) ((((3 * a / 2) ^ P.card : ℝ) : ℂ) • 1) := by
        have h1 : loewnerLe (g P) ((((3 : ℝ) / 2 * a ^ P.card : ℝ) : ℂ) • 1) := by
          unfold loewnerLe
          have hsc : ((((3 : ℝ) / 2 * a ^ P.card : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) - g P =
              ((a ^ P.card : ℝ) : ℂ) • ((((3 : ℝ) / 2 : ℂ) • 1) - B P) := by
            simp only [g, smul_sub, smul_smul]; congr 2; push_cast; ring
          rw [hsc]
          exact hB.2.smul (complex_ofReal_nonneg (pow_nonneg ha_pos.le _))
        apply loewnerLe_trans h1
        unfold loewnerLe
        have hsc : ((((3 * a / 2) ^ P.card : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) -
            ((((3 : ℝ) / 2 * a ^ P.card : ℝ) : ℂ) • 1) =
            ((((3 * a / 2) ^ P.card - (3 : ℝ) / 2 * a ^ P.card : ℝ) : ℂ)) • 1 := by
          rw [← sub_smul]; congr 1; push_cast; rfl
        rw [hsc]
        have hdiff : 0 ≤ (3 * a / 2) ^ P.card - (3 : ℝ) / 2 * a ^ P.card := by
          have : (3 * a / 2) ^ P.card = ((3 : ℝ) / 2) ^ P.card * a ^ P.card := by
            rw [← mul_pow]; congr 1; ring
          rw [this]
          nlinarith [pow_nonneg ha_pos.le P.card]
        exact Matrix.PosSemidef.one.smul (complex_ofReal_nonneg hdiff)
      exact ⟨hgpos, hgle⟩
    have hZW_pos : (Z W).PosSemidef := (hK_engine W (Finset.Subset.trans Finset.sdiff_subset hUΛ)).1.posSemidef
    have hprod_le : ∀ 𝒢 : Finset (Finset Site), 𝒢 ⊆ ℱ₀ →
        (𝒢.toList.foldr (fun P acc => g P * acc) 1 * Z W).PosSemidef ∧
        loewnerLe (𝒢.toList.foldr (fun P acc => g P * acc) 1 * Z W)
          ((((3 * a / 2) ^ (∑ P ∈ 𝒢, P.card) : ℝ) : ℂ) • Z W) := by
      intro 𝒢
      induction 𝒢 using Finset.induction_on with
      | empty =>
        intro _
        simp only [finset_foldr_empty, Matrix.one_mul, Finset.sum_empty, pow_zero,
          Complex.ofReal_one, one_smul]
        exact ⟨hZW_pos, loewnerLe_refl (Z W)⟩
      | @insert P 𝒢' hPnot ih =>
        intro hsub
        have hPℱ₀ : P ∈ ℱ₀ := hsub (Finset.mem_insert_self P 𝒢')
        have h𝒢'sub : 𝒢' ⊆ ℱ₀ := Finset.Subset.trans (Finset.subset_insert P 𝒢') hsub
        obtain ⟨hih_pos, hih_le⟩ := ih h𝒢'sub
        have hgcomm : ∀ Q₁ ∈ insert P 𝒢', ∀ Q₂ ∈ insert P 𝒢', g Q₁ * g Q₂ = g Q₂ * g Q₁ := by
          intro Q₁ hQ₁ Q₂ hQ₂
          by_cases h12 : Q₁ = Q₂
          · subst h12; rfl
          · exact hg_comm_of_K Q₁ Q₂ (hComm Q₁ Q₂ (hℱ₀.2 Q₁ (hsub hQ₁) Q₂ (hsub hQ₂) h12))
        rw [finset_foldr_insert g hPnot hgcomm, Matrix.mul_assoc, Finset.sum_insert hPnot, pow_add]
        let M : Matrix ι ι ℂ := 𝒢'.toList.foldr (fun Q acc => g Q * acc) 1 * Z W
        have hcomm_PM : g P * M = M * g P := by
          simp only [M, ← Matrix.mul_assoc]
          rw [finset_foldr_comm_left g 𝒢'.toList (g P) (fun Q hQ =>
            hgcomm P (Finset.mem_insert_self P 𝒢') Q (Finset.mem_insert_of_mem (Finset.mem_toList.mp hQ))),
            Matrix.mul_assoc, hg_comm_ZW P hPℱ₀, ← Matrix.mul_assoc]
        obtain ⟨hgP_pos, hgP_le⟩ := hg_bounds P hPℱ₀
        have hpos_step : (g P * M).PosSemidef := posSemidef_mul_of_commute hgP_pos hih_pos hcomm_PM
        have hle1 : loewnerLe (g P * M) ((((3 * a / 2) ^ P.card : ℝ) : ℂ) • M) := by
          unfold loewnerLe
          have hfac : ((((3 * a / 2) ^ P.card : ℝ) : ℂ) • M) - g P * M =
              ((((3 * a / 2) ^ P.card : ℝ) : ℂ) • 1 - g P) * M := by
            simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
          rw [hfac]
          apply posSemidef_mul_of_commute hgP_le hih_pos
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, hcomm_PM]
        have hle2 : loewnerLe ((((3 * a / 2) ^ P.card : ℝ) : ℂ) • M)
            (((((3 * a / 2) ^ P.card * (3 * a / 2) ^ (∑ Q ∈ 𝒢', Q.card) : ℝ)) : ℂ) • Z W) := by
          unfold loewnerLe at hih_le ⊢
          have hsc : (((((3 * a / 2) ^ P.card * (3 * a / 2) ^ (∑ Q ∈ 𝒢', Q.card) : ℝ)) : ℂ) • Z W) -
              ((((3 * a / 2) ^ P.card : ℝ) : ℂ) • M) =
              ((((3 * a / 2) ^ P.card : ℝ) : ℂ)) •
                (((((3 * a / 2) ^ (∑ Q ∈ 𝒢', Q.card) : ℝ) : ℂ) • Z W) - M) := by
            rw [smul_sub, smul_smul]; congr 1; push_cast; rfl
          rw [hsc]
          exact hih_le.smul (complex_ofReal_nonneg (pow_nonneg (by positivity) _))
        exact ⟨hpos_step, loewnerLe_trans hle1 hle2⟩
    have hstepB := (hprod_le ℱ₀ (Finset.Subset.refl ℱ₀)).2
    -- Combine Step B and Step A.
    apply loewnerLe_trans hstepB
    unfold loewnerLe at hZW_le ⊢
    have hsc : ((ν ^ s : ℝ) : ℂ) • Z U - ((((3 * a / 2) ^ s : ℝ) : ℂ) • Z W) =
        ((((3 * a / 2) ^ s : ℝ) : ℂ)) • ((((Real.exp 1) ^ s : ℝ) : ℂ) • Z U - Z W) := by
      rw [smul_sub, smul_smul]
      congr 1
      have hνeq : ν ^ s = (3 * a / 2) ^ s * (Real.exp 1) ^ s := by
        rw [← mul_pow]; congr 1; simp only [ν]; ring
      rw [hνeq]; push_cast; rfl
    rw [hsc]
    exact hZW_le.smul (complex_ofReal_nonneg (pow_nonneg (by positivity) _))
  exact ⟨Z, z, hB_bounds, fun U hUΛ => ⟨hz_pos U hUΛ, (hK_engine U hUΛ).1⟩, hmix,
    fun U x hUΛ hxU => ⟨((hK_engine U hUΛ).2 x hxU).1, ((hK_engine U hUΛ).2 x hxU).2.1,
      ((hK_engine U hUΛ).2 x hxU).2.2.1⟩, htail, fun U _ => rfl⟩

theorem b1_polymer_expansion_engine
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Λ : Finset Site) (R : ℕ) (hR : 1 ≤ R)
    (K : Finset Site → Matrix ι ι ℂ)
    (hHerm : ∀ P : Finset Site, (K P).IsHermitian)
    (hComm : ∀ P Q : Finset Site, B1Compatible R P Q → K P * K Q = K Q * K P)
    (hNorm : ∀ P : Finset Site, IsB1Connected R P →
      opNorm (K P) ≤ (b1ParamA R / 2) ^ P.card) :
    open Classical in
    let a : ℝ := b1ParamA R
    let ν : ℝ := 3 * Real.exp 1 * a / 2
    let B : Finset Site → Matrix ι ι ℂ := fun P => 1 + ((a ^ P.card : ℝ)⁻¹ : ℂ) • K P
    ∃ (Z : Finset Site → Matrix ι ι ℂ) (z : Finset Site → ℝ),
      (∀ P : Finset Site, IsB1Connected R P →
        loewnerLe (((1 : ℝ) / 2 : ℂ) • (1 : Matrix ι ι ℂ)) (B P) ∧
        loewnerLe (B P) (((3 : ℝ) / 2 : ℂ) • (1 : Matrix ι ι ℂ))) ∧
      (∀ U : Finset Site, U ⊆ Λ → 0 < z U ∧ (Z U).PosDef) ∧
      (∀ U : Finset Site, U ⊆ Λ →
        Z U = ∑ ℱ ∈ Λ.powerset.powerset.filter (IsB1ValidFamily R U),
          (z (U \ b1ClosedNbhd Λ R (ℱ.biUnion id)) : ℂ) •
            (ℱ.toList.foldr (fun P acc => ((a ^ P.card : ℝ) : ℂ) • B P * acc) 1)) ∧
      (∀ (U : Finset Site) (x : Site), U ⊆ Λ → x ∈ U →
        opNorm (Z U * (Z (U.erase x))⁻¹ - 1) ≤ 4 * a ∧
        loewnerLe (((1 - 4 * a : ℝ) : ℂ) • Z (U.erase x)) (Z U) ∧
        loewnerLe (Z U) (((1 + 4 * a : ℝ) : ℂ) • Z (U.erase x))) ∧
      (∀ (U : Finset Site) (ℱ₀ : Finset (Finset Site)),
        U ⊆ Λ → IsB1ValidFamily R U ℱ₀ →
        let s : ℕ := ∑ P ∈ ℱ₀, P.card
        let W : Finset Site := U \ b1ClosedNbhd Λ R (ℱ₀.biUnion id)
        loewnerLe
          ((ℱ₀.toList.foldr (fun P acc => ((a ^ P.card : ℝ) : ℂ) • B P * acc) 1) * Z W)
          (((ν ^ s : ℝ) : ℂ) • Z U)) := by
  obtain ⟨Z, z, h1, h2, h3, h4, h5, _⟩ :=
    b1_polymer_expansion_engine_exact Λ R hR K hHerm hComm hNorm
  exact ⟨Z, z, h1, h2, h3, h4, h5⟩

/-! ### Helper lemmas for `b1_dyson_polymer_activities` -/

section DysonPolymerHelpers

private lemma linfDist_triangle (x y z : Site) :
    linfDist x z ≤ linfDist x y + linfDist y z := by
  simp only [linfDist]
  have h1 : (x.1 - z.1).natAbs ≤ (x.1 - y.1).natAbs + (y.1 - z.1).natAbs := by omega
  have h2 : (x.2 - z.2).natAbs ≤ (x.2 - y.2).natAbs + (y.2 - z.2).natAbs := by omega
  omega

private lemma spinSupportedOn_mono {Λ : Finset Site} {d : ℕ} {S₁ S₂ : Finset Site}
    {A : SpinOp Λ d} (hsub : S₁ ⊆ S₂) (hA : SpinSupportedOn S₁ A) :
    SpinSupportedOn S₂ A := by
  refine ⟨fun σ τ ⟨x, hx2, hne⟩ => hA.1 σ τ ⟨x, fun hx1 => hx2 (hsub hx1), hne⟩,
    fun σ₁ τ₁ σ₂ τ₂ hS₂ hnotS₂ => ?_⟩
  by_cases hdiag : ∃ x : Λ, (x : Site) ∉ S₁ ∧ σ₁ x ≠ τ₁ x
  · obtain ⟨x, hx1, hne1⟩ := hdiag
    have hx2 : (x : Site) ∈ S₂ := by
      by_contra hnot
      exact hne1 (hnotS₂ x hnot).1
    have hne2 : σ₂ x ≠ τ₂ x := by
      have ⟨hσ, hτ⟩ := hS₂ x hx2
      rw [← hσ, ← hτ]; exact hne1
    rw [hA.1 σ₁ τ₁ ⟨x, hx1, hne1⟩, hA.1 σ₂ τ₂ ⟨x, hx1, hne2⟩]
  · push Not at hdiag
    refine hA.2 σ₁ τ₁ σ₂ τ₂ (fun x hx1 => hS₂ x (hsub hx1)) (fun x hx1 => ?_)
    refine ⟨hdiag x hx1, ?_⟩
    by_cases hx2 : (x : Site) ∈ S₂
    · have ⟨hσ, hτ⟩ := hS₂ x hx2
      rw [← hσ, ← hτ]; exact hdiag x hx1
    · exact (hnotS₂ x hx2).2

private lemma spinSupportedOn_zero {Λ : Finset Site} {d : ℕ} (S : Finset Site) :
    SpinSupportedOn S (0 : SpinOp Λ d) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

private lemma spinSupportedOn_one {Λ : Finset Site} {d : ℕ} (S : Finset Site) :
    SpinSupportedOn S (1 : SpinOp Λ d) := by
  refine ⟨fun σ τ ⟨x, _, hne⟩ => ?_, fun σ₁ τ₁ σ₂ τ₂ hS hnotS => ?_⟩
  · have hσne : σ ≠ τ := fun h => hne (congrFun h x)
    simp [Matrix.one_apply_ne hσne]
  · have hiff : σ₁ = τ₁ ↔ σ₂ = τ₂ := by
      constructor <;> intro heq <;> funext x
      · by_cases hx : (x : Site) ∈ S
        · have ⟨hσ, hτ⟩ := hS x hx; rw [← hσ, ← hτ, heq]
        · exact (hnotS x hx).2
      · by_cases hx : (x : Site) ∈ S
        · have ⟨hσ, hτ⟩ := hS x hx; rw [hσ, hτ, heq]
        · exact (hnotS x hx).1
    by_cases h : σ₁ = τ₁
    · rw [h, hiff.mp h]; simp
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (mt hiff.mpr h)]

private lemma spinSupportedOn_add {Λ : Finset Site} {d : ℕ} {S : Finset Site}
    {A B : SpinOp Λ d} (hA : SpinSupportedOn S A) (hB : SpinSupportedOn S B) :
    SpinSupportedOn S (A + B) := by
  refine ⟨fun σ τ h => by simp [hA.1 σ τ h, hB.1 σ τ h],
    fun σ₁ τ₁ σ₂ τ₂ hS hnotS => by simp [hA.2 σ₁ τ₁ σ₂ τ₂ hS hnotS, hB.2 σ₁ τ₁ σ₂ τ₂ hS hnotS]⟩

private lemma spinSupportedOn_smul {Λ : Finset Site} {d : ℕ} {S : Finset Site}
    {A : SpinOp Λ d} (c : ℂ) (hA : SpinSupportedOn S A) :
    SpinSupportedOn S (c • A) := by
  refine ⟨fun σ τ h => by simp [hA.1 σ τ h],
    fun σ₁ τ₁ σ₂ τ₂ hS hnotS => by simp [hA.2 σ₁ τ₁ σ₂ τ₂ hS hnotS]⟩

private lemma spinSupportedOn_sum {Λ : Finset Site} {d : ℕ} {α : Type*} [DecidableEq α]
    {S : Finset Site} (s : Finset α) (f : α → SpinOp Λ d)
    (hf : ∀ i ∈ s, SpinSupportedOn S (f i)) :
    SpinSupportedOn S (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using spinSupportedOn_zero S
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact spinSupportedOn_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma spinSupportedOn_mul {Λ : Finset Site} {d : ℕ} {S : Finset Site}
    {A B : SpinOp Λ d} (hA : SpinSupportedOn S A) (hB : SpinSupportedOn S B) :
    SpinSupportedOn S (A * B) := by
  classical
  refine ⟨fun σ τ ⟨x, hxS, hne⟩ => ?_, fun σ₁ τ₁ σ₂ τ₂ hS hnotS => ?_⟩
  · simp only [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro μ _
    by_cases h1 : σ x = μ x
    · have h2 : μ x ≠ τ x := fun h => hne (h1.trans h)
      rw [hB.1 μ τ ⟨x, hxS, h2⟩, mul_zero]
    · rw [hA.1 σ μ ⟨x, hxS, h1⟩, zero_mul]
  · simp only [Matrix.mul_apply]
    let swap : SpinBasis Λ d → SpinBasis Λ d := fun μ x =>
      if (x : Site) ∈ S then μ x
      else if μ x = σ₁ x then σ₂ x
      else if μ x = σ₂ x then σ₁ x
      else μ x
    have hswap_inv : Function.Involutive swap := by
      intro μ
      ext x
      by_cases hx : (x : Site) ∈ S
      · simp [swap, hx]
      · by_cases h1 : μ x = σ₁ x
        · by_cases h12 : σ₂ x = σ₁ x
          · simp [swap, hx, h1, h12]
          · simp [swap, hx, h1, h12]
        · by_cases h2 : μ x = σ₂ x
          · simp [swap, hx, h2]
          · simp [swap, hx, h1, h2]
    let e : SpinBasis Λ d ≃ SpinBasis Λ d := hswap_inv.toPerm swap
    conv_rhs => rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro μ _
    by_cases hdiag : ∀ x : Λ, (x : Site) ∉ S → μ x = σ₁ x
    · have hdiag2 : ∀ x : Λ, (x : Site) ∉ S → e μ x = σ₂ x := by
        intro x hx
        change swap μ x = σ₂ x
        simp [swap, hx, hdiag x hx]
      have heS : ∀ x : Λ, (x : Site) ∈ S → e μ x = μ x := by
        intro x hx
        change swap μ x = μ x
        simp [swap, hx]
      have hAeq : A σ₁ μ = A σ₂ (e μ) :=
        hA.2 σ₁ μ σ₂ (e μ)
          (fun x hx => ⟨(hS x hx).1, (heS x hx).symm⟩)
          (fun x hx => ⟨(hdiag x hx).symm, (hdiag2 x hx).symm⟩)
      have hBeq : B μ τ₁ = B (e μ) τ₂ :=
        hB.2 μ τ₁ (e μ) τ₂
          (fun x hx => ⟨(heS x hx).symm, (hS x hx).2⟩)
          (fun x hx => ⟨(hdiag x hx).trans (hnotS x hx).1, (hdiag2 x hx).trans (hnotS x hx).2⟩)
      rw [hAeq, hBeq]
    · push Not at hdiag
      obtain ⟨x, hxS, hne⟩ := hdiag
      have hne2 : e μ x ≠ σ₂ x := by
        change swap μ x ≠ σ₂ x
        simp only [swap, hxS, ↓reduceIte, hne]
        by_cases h2 : μ x = σ₂ x
        · simp only [h2, ↓reduceIte]; exact fun h => hne (h2.trans h.symm)
        · simp only [h2, ↓reduceIte]; exact h2
      rw [hA.1 σ₁ μ ⟨x, hxS, hne.symm⟩, hA.1 σ₂ (e μ) ⟨x, hxS, hne2.symm⟩, zero_mul, zero_mul]

private lemma spinSupportedOn_comm {Λ : Finset Site} {d : ℕ} {S₁ S₂ : Finset Site}
    {A B : SpinOp Λ d} (hA : SpinSupportedOn S₁ A) (hB : SpinSupportedOn S₂ B)
    (hdisj : Disjoint S₁ S₂) : A * B = B * A := by
  classical
  ext σ τ
  simp only [Matrix.mul_apply]
  by_cases hout : ∃ x : Λ, (x : Site) ∉ S₁ ∧ (x : Site) ∉ S₂ ∧ σ x ≠ τ x
  · obtain ⟨x, hx1, hx2, hne⟩ := hout
    have hL : ∑ μ : SpinBasis Λ d, A σ μ * B μ τ = 0 := by
      apply Finset.sum_eq_zero; intro μ _
      by_cases h : σ x = μ x
      · rw [hB.1 μ τ ⟨x, hx2, fun h' => hne (h.trans h')⟩, mul_zero]
      · rw [hA.1 σ μ ⟨x, hx1, h⟩, zero_mul]
    have hR : ∑ μ : SpinBasis Λ d, B σ μ * A μ τ = 0 := by
      apply Finset.sum_eq_zero; intro μ _
      by_cases h : σ x = μ x
      · rw [hA.1 μ τ ⟨x, hx1, fun h' => hne (h.trans h')⟩, mul_zero]
      · rw [hB.1 σ μ ⟨x, hx2, h⟩, zero_mul]
    rw [hL, hR]
  · push Not at hout
    let μ₁ : SpinBasis Λ d := fun x => if (x : Site) ∈ S₁ then τ x else σ x
    let μ₂ : SpinBasis Λ d := fun x => if (x : Site) ∈ S₂ then τ x else σ x
    have hL : ∑ μ : SpinBasis Λ d, A σ μ * B μ τ = A σ μ₁ * B μ₁ τ := by
      rw [Finset.sum_eq_single μ₁]
      · intro μ _ hne
        have hex : ∃ x : Λ, μ x ≠ μ₁ x := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨x, hx⟩ := hex
        by_cases hx1 : (x : Site) ∈ S₁
        · have hx2 : (x : Site) ∉ S₂ := Finset.disjoint_left.mp hdisj hx1
          have hμτ : μ x ≠ τ x := by simpa [μ₁, hx1] using hx
          rw [hB.1 μ τ ⟨x, hx2, hμτ⟩, mul_zero]
        · have hσμ : σ x ≠ μ x := by
            have : μ x ≠ σ x := by simpa [μ₁, hx1] using hx
            exact this.symm
          rw [hA.1 σ μ ⟨x, hx1, hσμ⟩, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hR : ∑ μ : SpinBasis Λ d, B σ μ * A μ τ = B σ μ₂ * A μ₂ τ := by
      rw [Finset.sum_eq_single μ₂]
      · intro μ _ hne
        have hex : ∃ x : Λ, μ x ≠ μ₂ x := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨x, hx⟩ := hex
        by_cases hx2 : (x : Site) ∈ S₂
        · have hx1 : (x : Site) ∉ S₁ := Finset.disjoint_right.mp hdisj hx2
          have hμτ : μ x ≠ τ x := by simpa [μ₂, hx2] using hx
          rw [hA.1 μ τ ⟨x, hx1, hμτ⟩, mul_zero]
        · have hσμ : σ x ≠ μ x := by
            have : μ x ≠ σ x := by simpa [μ₂, hx2] using hx
            exact this.symm
          rw [hB.1 σ μ ⟨x, hx2, hσμ⟩, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hL, hR]
    have hAeq : A σ μ₁ = A μ₂ τ := by
      apply hA.2 σ μ₁ μ₂ τ
      · intro x hx1
        have hx2 : (x : Site) ∉ S₂ := Finset.disjoint_left.mp hdisj hx1
        simp [μ₁, μ₂, hx1, hx2]
      · intro x hx1
        refine ⟨by simp [μ₁, hx1], ?_⟩
        by_cases hx2 : (x : Site) ∈ S₂
        · simp [μ₂, hx2]
        · simp [μ₂, hx2, hout x hx1 hx2]
    have hBeq : B μ₁ τ = B σ μ₂ := by
      apply hB.2 μ₁ τ σ μ₂
      · intro x hx2
        have hx1 : (x : Site) ∉ S₁ := Finset.disjoint_right.mp hdisj hx2
        simp [μ₁, μ₂, hx1, hx2]
      · intro x hx2
        refine ⟨?_, by simp [μ₂, hx2]⟩
        by_cases hx1 : (x : Site) ∈ S₁
        · simp [μ₁, hx1]
        · simp [μ₁, hx1, hout x hx1 hx2]
    rw [hAeq, hBeq, mul_comm]

private lemma spinSupportedOn_pow {Λ : Finset Site} {d : ℕ} {S : Finset Site}
    {A : SpinOp Λ d} (hA : SpinSupportedOn S A) (n : ℕ) :
    SpinSupportedOn S (A ^ n) := by
  induction n with
  | zero => simpa using spinSupportedOn_one S
  | succ n ih =>
    rw [pow_succ]
    exact spinSupportedOn_mul ih hA

private lemma norm_matrix_entry_le_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ≤ opNorm A := by
  let ej : ι → ℂ := Pi.single j 1
  have hej : ‖(WithLp.equiv 2 (ι → ℂ)).symm ej‖ = 1 := by
    have hsq : ‖(WithLp.equiv 2 (ι → ℂ)).symm ej‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      change ∑ k : ι, ‖ej k‖ ^ 2 = 1
      rw [Finset.sum_eq_single j]
      · simp [ej]
      · intro k _ hkj; simp [ej, Pi.single_eq_of_ne hkj]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    nlinarith [norm_nonneg ((WithLp.equiv 2 (ι → ℂ)).symm ej)]
  have hcoord : ‖A i j‖ ≤ ‖(WithLp.equiv 2 (ι → ℂ)).symm (A *ᵥ ej)‖ := by
    have hsq : ‖A i j‖ ^ 2 ≤ ‖(WithLp.equiv 2 (ι → ℂ)).symm (A *ᵥ ej)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      change ‖A i j‖ ^ 2 ≤ ∑ k : ι, ‖(A *ᵥ ej) k‖ ^ 2
      have hAi : (A *ᵥ ej) i = A i j := by
        simp only [Matrix.mulVec, dotProduct, ej]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [← hAi]
      exact Finset.single_le_sum (f := fun k => ‖(A *ᵥ ej) k‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (A i j), norm_nonneg ((WithLp.equiv 2 (ι → ℂ)).symm (A *ᵥ ej))]
  have hbd := euclidean_norm_mulVec_le A ej
  rw [hej, mul_one] at hbd
  exact le_trans hcoord hbd

private lemma continuous_matrix_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Continuous (fun A : Matrix ι ι ℂ => A i j) := by
  rw [Metric.continuous_iff]
  intro A ε hε
  refine ⟨ε, hε, fun B hBA => ?_⟩
  rw [dist_eq_norm] at hBA ⊢
  have h := norm_matrix_entry_le_opNorm (B - A) i j
  simpa [opNorm] using lt_of_le_of_lt h hBA

private lemma spinSupportedOn_of_tendsto {Λ : Finset Site} {d : ℕ} {S : Finset Site}
    {f : ℕ → SpinOp Λ d} {A : SpinOp Λ d}
    (ht : Filter.Tendsto f Filter.atTop (nhds A))
    (hf : ∀ n, SpinSupportedOn S (f n)) :
    SpinSupportedOn S A := by
  refine ⟨fun σ τ h => ?_, fun σ₁ τ₁ σ₂ τ₂ hS hnotS => ?_⟩
  · have h1 : Filter.Tendsto (fun n => f n σ τ) Filter.atTop (nhds (A σ τ)) :=
      ((continuous_matrix_entry σ τ).tendsto A).comp ht
    have h2 : Filter.Tendsto (fun n => f n σ τ) Filter.atTop (nhds 0) := by
      simpa only [fun n => (hf n).1 σ τ h] using tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  · have h1 : Filter.Tendsto (fun n => f n σ₁ τ₁) Filter.atTop (nhds (A σ₁ τ₁)) :=
      ((continuous_matrix_entry σ₁ τ₁).tendsto A).comp ht
    have h2 : Filter.Tendsto (fun n => f n σ₂ τ₂) Filter.atTop (nhds (A σ₂ τ₂)) :=
      ((continuous_matrix_entry σ₂ τ₂).tendsto A).comp ht
    have heq : (fun n => f n σ₁ τ₁) = (fun n => f n σ₂ τ₂) :=
      funext fun n => (hf n).2 σ₁ τ₁ σ₂ τ₂ hS hnotS
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2

private noncomputable local instance matrixNormedAlgebraRat {ι : Type*} [Fintype ι] [DecidableEq ι] :
    NormedAlgebra ℚ (Matrix ι ι ℂ) where
  norm_smul_le q A := by
    rw [← Rat.cast_smul_eq_qsmul ℂ q A, norm_smul, Complex.norm_ratCast]
    exact le_rfl

private lemma matExp_add_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : A * B = B * A) :
    matExp (A + B) = matExp A * matExp B :=
  NormedSpace.exp_add_of_commute h

private lemma matExp_comm_of_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : A * B = B * A) :
    matExp A * matExp B = matExp B * matExp A := by
  rw [← matExp_add_of_commute h, add_comm, matExp_add_of_commute h.symm]

private lemma matExp_smul_comm_of_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (c₁ c₂ : ℂ) (h : A * B = B * A) :
    (c₁ • A) * (c₂ • B) = (c₂ • B) * (c₁ • A) := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, h]
  rw [smul_comm]

private lemma matExp_tendsto_partialSums {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹) • A ^ k)
      Filter.atTop (nhds (matExp A)) := by
  have hsum : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) (matExp A) := by
    have h := (NormedSpace.expSeries_summable' (𝕂 := ℚ) A).hasSum
    have heq_tsum : ∑' k : ℕ, ((k.factorial : ℚ)⁻¹ : ℚ) • A ^ k = matExp A :=
      (congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℚ)) A).symm
    rw [heq_tsum] at h
    have heq : (fun k : ℕ => ((k.factorial : ℚ)⁻¹ : ℚ) • A ^ k) =
        (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) := by
      funext k
      rw [← Rat.cast_smul_eq_qsmul ℂ]
      simp
    rwa [heq] at h
  exact hsum.tendsto_sum_nat

private lemma tendsto_finset_sum' {α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset α) (f : α → ℕ → E) (l : α → E)
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds (l a))) :
    Filter.Tendsto (fun n => ∑ a ∈ s, f a n) Filter.atTop (nhds (∑ a ∈ s, l a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma sum_pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    ∑ k ∈ Finset.range N, x ^ k / (k.factorial : ℝ) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx N

private lemma spinSupportedOn_matExp {Λ : Finset Site} {d : ℕ} {S : Finset Site}
    {A : SpinOp Λ d} (hA : SpinSupportedOn S A) :
    SpinSupportedOn S (matExp A) := by
  apply spinSupportedOn_of_tendsto (matExp_tendsto_partialSums A)
  intro N
  exact spinSupportedOn_sum (Finset.range N) _ fun k _ =>
    spinSupportedOn_smul _ (spinSupportedOn_pow hA k)

private lemma matExp_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : (matExp A)ᴴ = matExp Aᴴ := by
  have hcont : Continuous (fun M : Matrix ι ι ℂ => Mᴴ) := continuous_star
  have h1 : Filter.Tendsto (fun N => (∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹) • A ^ k)ᴴ)
      Filter.atTop (nhds (matExp A)ᴴ) :=
    (hcont.tendsto (matExp A)).comp (matExp_tendsto_partialSums A)
  have h2 := matExp_tendsto_partialSums Aᴴ
  have heq : (fun N => (∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹) • A ^ k)ᴴ) =
      (fun N => ∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹) • Aᴴ ^ k) := by
    funext N
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_pow,
      RCLike.star_def, map_inv₀, map_natCast]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma matExp_isHermitian_of_real_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (r : ℝ) :
    (matExp ((r : ℂ) • A)).IsHermitian := by
  rw [Matrix.IsHermitian, matExp_conjTranspose, Matrix.conjTranspose_smul, hA.eq,
    RCLike.star_def, Complex.conj_ofReal]

private lemma opNorm_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (n : ℕ) : opNorm (A ^ n) ≤ (opNorm A) ^ n := by
  induction n with
  | zero => simpa using opNorm_one_le (ι := ι)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (opNorm_mul_le _ _) (mul_le_mul_of_nonneg_right ih (opNorm_nonneg A))

private lemma opNorm_matExp_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : opNorm (matExp A) ≤ Real.exp (opNorm A) := by
  have h1 : Filter.Tendsto (fun N => opNorm (∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹) • A ^ k))
      Filter.atTop (nhds (opNorm (matExp A))) :=
    (continuous_norm.tendsto (matExp A)).comp (matExp_tendsto_partialSums A)
  refine le_of_tendsto h1 (Filter.Eventually.of_forall fun N => ?_)
  calc opNorm (∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹) • A ^ k)
      ≤ ∑ k ∈ Finset.range N, opNorm (((k.factorial : ℂ)⁻¹) • A ^ k) := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range N, (opNorm A) ^ k / (k.factorial : ℝ) := by
        apply Finset.sum_le_sum; intro k _
        change ‖((k.factorial : ℂ)⁻¹) • A ^ k‖ ≤ _
        rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (opNorm_pow_le A k) (Nat.cast_nonneg _)
    _ ≤ Real.exp (opNorm A) := sum_pow_div_factorial_le_exp (opNorm_nonneg A) N

private lemma opNorm_matExp_sub_one_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    opNorm (matExp A - 1 - A) ≤ (opNorm A) ^ 2 * Real.exp (opNorm A) := by
  have ht1 : Filter.Tendsto
      (fun N => opNorm ((∑ k ∈ Finset.range (N + 2), ((k.factorial : ℂ)⁻¹) • A ^ k) - 1 - A))
      Filter.atTop (nhds (opNorm (matExp A - 1 - A))) := by
    have hshift : Filter.Tendsto
        (fun N => ∑ k ∈ Finset.range (N + 2), ((k.factorial : ℂ)⁻¹) • A ^ k)
        Filter.atTop (nhds (matExp A)) :=
      (matExp_tendsto_partialSums A).comp (Filter.tendsto_add_atTop_nat 2)
    have hsub1 : Filter.Tendsto
        (fun N => (∑ k ∈ Finset.range (N + 2), ((k.factorial : ℂ)⁻¹) • A ^ k) - 1)
        Filter.atTop (nhds (matExp A - 1)) :=
      hshift.sub tendsto_const_nhds
    have hsub2 : Filter.Tendsto
        (fun N => (∑ k ∈ Finset.range (N + 2), ((k.factorial : ℂ)⁻¹) • A ^ k) - 1 - A)
        Filter.atTop (nhds (matExp A - 1 - A)) :=
      hsub1.sub tendsto_const_nhds
    exact (continuous_norm.tendsto _).comp hsub2
  refine le_of_tendsto ht1 (Filter.Eventually.of_forall fun N => ?_)
  have hsplit : (∑ k ∈ Finset.range (N + 2), ((k.factorial : ℂ)⁻¹) • A ^ k) - 1 - A =
      ∑ j ∈ Finset.range N, (((j + 2).factorial : ℂ)⁻¹) • A ^ (j + 2) := by
    rw [Nat.add_comm N 2, Finset.sum_range_add]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, one_smul]
    have hcomm : ∀ j, 2 + j = j + 2 := fun j => Nat.add_comm 2 j
    simp only [hcomm]
    abel
  rw [hsplit]
  calc opNorm (∑ j ∈ Finset.range N, (((j + 2).factorial : ℂ)⁻¹) • A ^ (j + 2))
      ≤ ∑ j ∈ Finset.range N, opNorm ((((j + 2).factorial : ℂ)⁻¹) • A ^ (j + 2)) := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range N, (opNorm A) ^ 2 * ((opNorm A) ^ j / (j.factorial : ℝ)) := by
        apply Finset.sum_le_sum; intro j _
        change ‖(((j + 2).factorial : ℂ)⁻¹) • A ^ (j + 2)‖ ≤ _
        rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
        have hpow : opNorm (A ^ (j + 2)) ≤ (opNorm A) ^ 2 * (opNorm A) ^ j := by
          calc opNorm (A ^ (j + 2)) ≤ (opNorm A) ^ (j + 2) := opNorm_pow_le A (j + 2)
            _ = (opNorm A) ^ 2 * (opNorm A) ^ j := by rw [pow_add, mul_comm]
        have hfac : (j.factorial : ℝ) ≤ ((j + 2).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega : j ≤ j + 2)
        have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by positivity
        calc opNorm (A ^ (j + 2)) / ((j + 2).factorial : ℝ)
            ≤ ((opNorm A) ^ 2 * (opNorm A) ^ j) / ((j + 2).factorial : ℝ) :=
              div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
          _ ≤ ((opNorm A) ^ 2 * (opNorm A) ^ j) / (j.factorial : ℝ) :=
              div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (pow_nonneg (opNorm_nonneg A) j)) hfac_pos hfac
          _ = (opNorm A) ^ 2 * ((opNorm A) ^ j / (j.factorial : ℝ)) := by ring
    _ = (opNorm A) ^ 2 * ∑ j ∈ Finset.range N, (opNorm A) ^ j / (j.factorial : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (opNorm A) ^ 2 * Real.exp (opNorm A) :=
        mul_le_mul_of_nonneg_left (sum_pow_div_factorial_le_exp (opNorm_nonneg A) N) (sq_nonneg _)

private lemma matExp_smul_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (s t : ℂ) :
    matExp ((s + t) • A) = matExp (s • A) * matExp (t • A) := by
  rw [add_smul]
  exact matExp_add_of_commute (matExp_smul_comm_of_comm s t rfl)

private lemma matExp_pow_nat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (n : ℕ) :
    (matExp A) ^ n = matExp ((n : ℂ) • A) := by
  induction n with
  | zero => simp [matExp, NormedSpace.exp_zero]
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, matExp_smul_add, one_smul]

/-- Elementary Trotter-Euler product limit:
`(matExp ((1/N) • A) * (1 + (1/N) • B)) ^ N → matExp (A + B)` as `N → ∞`. -/
private lemma tendsto_trotter_euler {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    Filter.Tendsto
      (fun N : ℕ => (matExp (((N : ℂ)⁻¹) • A) * (1 + ((N : ℂ)⁻¹) • B)) ^ N)
      Filter.atTop (nhds (matExp (A + B))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := opNorm A + opNorm B + 1
  have hMpos : 0 < M := by linarith [opNorm_nonneg A, opNorm_nonneg B]
  let C : ℝ := Real.exp M * (M ^ 2 * Real.exp M * (1 + M) + M ^ 2 + M ^ 2 * Real.exp M)
  have hCnn : 0 ≤ C := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / ε)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hN1)
  let X : Matrix ι ι ℂ := matExp (((N : ℂ)⁻¹) • A) * (1 + ((N : ℂ)⁻¹) • B)
  let Y : Matrix ι ι ℂ := matExp (((N : ℂ)⁻¹) • (A + B))
  have hYN : Y ^ N = matExp (A + B) := by
    rw [matExp_pow_nat, smul_smul, mul_inv_cancel₀ hNne, one_smul]
  rw [dist_eq_norm, ← hYN]
  -- Bound `opNorm X ≤ exp (M / N)` and `opNorm Y ≤ exp (M / N)`.
  have hnorm_smulA : opNorm (((N : ℂ)⁻¹) • A) = opNorm A / (N : ℝ) := by
    change ‖((N : ℂ)⁻¹) • A‖ = _
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]; rfl
  have hnorm_smulB : opNorm (((N : ℂ)⁻¹) • B) = opNorm B / (N : ℝ) := by
    change ‖((N : ℂ)⁻¹) • B‖ = _
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]; rfl
  have hnorm_smulAB : opNorm (((N : ℂ)⁻¹) • (A + B)) ≤ (opNorm A + opNorm B) / (N : ℝ) := by
    change ‖((N : ℂ)⁻¹) • (A + B)‖ ≤ _
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_add_le A B) hNpos.le
  have hXnorm : opNorm X ≤ Real.exp (M / (N : ℝ)) := by
    have h1 : opNorm (matExp (((N : ℂ)⁻¹) • A)) ≤ Real.exp (opNorm A / (N : ℝ)) := by
      rw [← hnorm_smulA]; exact opNorm_matExp_le _
    have h2 : opNorm (1 + ((N : ℂ)⁻¹) • B) ≤ Real.exp (opNorm B / (N : ℝ)) := by
      calc opNorm (1 + ((N : ℂ)⁻¹) • B)
          ≤ opNorm (1 : Matrix ι ι ℂ) + opNorm (((N : ℂ)⁻¹) • B) := norm_add_le _ _
        _ ≤ 1 + opNorm B / (N : ℝ) := by rw [hnorm_smulB]; linarith [opNorm_one_le (ι := ι)]
        _ ≤ Real.exp (opNorm B / (N : ℝ)) := by linarith [Real.add_one_le_exp (opNorm B / (N : ℝ))]
    calc opNorm X ≤ opNorm (matExp (((N : ℂ)⁻¹) • A)) * opNorm (1 + ((N : ℂ)⁻¹) • B) := opNorm_mul_le _ _
      _ ≤ Real.exp (opNorm A / (N : ℝ)) * Real.exp (opNorm B / (N : ℝ)) :=
          mul_le_mul h1 h2 (opNorm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((opNorm A + opNorm B) / (N : ℝ)) := by rw [← Real.exp_add, add_div]
      _ ≤ Real.exp (M / (N : ℝ)) := by
          apply Real.exp_le_exp.mpr
          exact div_le_div_of_nonneg_right (by linarith) hNpos.le
  have hYnorm : opNorm Y ≤ Real.exp (M / (N : ℝ)) := by
    calc opNorm Y ≤ Real.exp (opNorm (((N : ℂ)⁻¹) • (A + B))) := opNorm_matExp_le _
      _ ≤ Real.exp (M / (N : ℝ)) := by
          apply Real.exp_le_exp.mpr
          exact le_trans hnorm_smulAB (div_le_div_of_nonneg_right (by linarith) hNpos.le)
  -- Bound `opNorm (X - Y) ≤ (C / exp M) / N^2`.
  have hXY_diff : opNorm (X - Y) ≤ (M ^ 2 * Real.exp M * (1 + M) + M ^ 2 + M ^ 2 * Real.exp M) / (N : ℝ) ^ 2 := by
    let R₁ : Matrix ι ι ℂ := matExp (((N : ℂ)⁻¹) • A) - 1 - ((N : ℂ)⁻¹) • A
    let R₂ : Matrix ι ι ℂ := Y - 1 - ((N : ℂ)⁻¹) • (A + B)
    have hsplit : X - Y = R₁ * (1 + ((N : ℂ)⁻¹) • B) + (((N : ℂ)⁻¹) • A) * (((N : ℂ)⁻¹) • B) - R₂ := by
      simp only [X, R₁, R₂]
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, smul_add]
      abel
    have hR₁ : opNorm R₁ ≤ M ^ 2 * Real.exp M / (N : ℝ) ^ 2 := by
      have h := opNorm_matExp_sub_one_sub_le (((N : ℂ)⁻¹) • A)
      rw [hnorm_smulA, div_pow] at h
      have hA_le : opNorm A ≤ M := by linarith [opNorm_nonneg B]
      have hAN_le : opNorm A / (N : ℝ) ≤ M := by
        calc opNorm A / (N : ℝ) ≤ opNorm A / 1 := div_le_div_of_nonneg_left (opNorm_nonneg A) zero_lt_one (by exact_mod_cast hN1)
          _ = opNorm A := div_one _
          _ ≤ M := hA_le
      calc opNorm R₁ ≤ (opNorm A) ^ 2 / (N : ℝ) ^ 2 * Real.exp (opNorm A / (N : ℝ)) := h
        _ ≤ M ^ 2 / (N : ℝ) ^ 2 * Real.exp M :=
            mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (opNorm_nonneg A) hA_le 2) (sq_nonneg _))
              (Real.exp_le_exp.mpr hAN_le) (Real.exp_pos _).le (by positivity)
        _ = M ^ 2 * Real.exp M / (N : ℝ) ^ 2 := by ring
    have hR₂ : opNorm R₂ ≤ M ^ 2 * Real.exp M / (N : ℝ) ^ 2 := by
      have h := opNorm_matExp_sub_one_sub_le (((N : ℂ)⁻¹) • (A + B))
      have hAB_le : opNorm (((N : ℂ)⁻¹) • (A + B)) ≤ M / (N : ℝ) :=
        le_trans hnorm_smulAB (div_le_div_of_nonneg_right (by linarith) hNpos.le)
      have hMN_le : M / (N : ℝ) ≤ M := by
        calc M / (N : ℝ) ≤ M / 1 := div_le_div_of_nonneg_left hMpos.le zero_lt_one (by exact_mod_cast hN1)
          _ = M := div_one _
      calc opNorm R₂ ≤ (opNorm (((N : ℂ)⁻¹) • (A + B))) ^ 2 * Real.exp (opNorm (((N : ℂ)⁻¹) • (A + B))) := h
        _ ≤ (M / (N : ℝ)) ^ 2 * Real.exp M :=
            mul_le_mul (pow_le_pow_left₀ (opNorm_nonneg _) hAB_le 2)
              (Real.exp_le_exp.mpr (le_trans hAB_le hMN_le)) (Real.exp_pos _).le (by positivity)
        _ = M ^ 2 * Real.exp M / (N : ℝ) ^ 2 := by rw [div_pow]; ring
    have h1B : opNorm (1 + ((N : ℂ)⁻¹) • B) ≤ 1 + M := by
      calc opNorm (1 + ((N : ℂ)⁻¹) • B) ≤ opNorm (1 : Matrix ι ι ℂ) + opNorm (((N : ℂ)⁻¹) • B) := norm_add_le _ _
        _ ≤ 1 + opNorm B / (N : ℝ) := by rw [hnorm_smulB]; linarith [opNorm_one_le (ι := ι)]
        _ ≤ 1 + opNorm B := by
            have : opNorm B / (N : ℝ) ≤ opNorm B / 1 :=
              div_le_div_of_nonneg_left (opNorm_nonneg B) zero_lt_one (by exact_mod_cast hN1)
            linarith [div_one (opNorm B)]
        _ ≤ 1 + M := by linarith [opNorm_nonneg A]
    have hAB_prod : opNorm ((((N : ℂ)⁻¹) • A) * (((N : ℂ)⁻¹) • B)) ≤ M ^ 2 / (N : ℝ) ^ 2 := by
      calc opNorm ((((N : ℂ)⁻¹) • A) * (((N : ℂ)⁻¹) • B))
          ≤ opNorm (((N : ℂ)⁻¹) • A) * opNorm (((N : ℂ)⁻¹) • B) := opNorm_mul_le _ _
        _ = (opNorm A / (N : ℝ)) * (opNorm B / (N : ℝ)) := by rw [hnorm_smulA, hnorm_smulB]
        _ ≤ (M / (N : ℝ)) * (M / (N : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_right (by linarith [opNorm_nonneg B]) hNpos.le)
              (div_le_div_of_nonneg_right (by linarith [opNorm_nonneg A]) hNpos.le)
              (div_nonneg (opNorm_nonneg B) hNpos.le) (div_nonneg hMpos.le hNpos.le)
        _ = M ^ 2 / (N : ℝ) ^ 2 := by ring
    rw [hsplit]
    have htri : opNorm (R₁ * (1 + ((N : ℂ)⁻¹) • B) + (((N : ℂ)⁻¹) • A) * (((N : ℂ)⁻¹) • B) - R₂) ≤
        opNorm (R₁ * (1 + ((N : ℂ)⁻¹) • B)) + opNorm ((((N : ℂ)⁻¹) • A) * (((N : ℂ)⁻¹) • B)) + opNorm R₂ := by
      have h1 : opNorm (R₁ * (1 + ((N : ℂ)⁻¹) • B) + (((N : ℂ)⁻¹) • A) * (((N : ℂ)⁻¹) • B) - R₂) ≤
          opNorm (R₁ * (1 + ((N : ℂ)⁻¹) • B) + (((N : ℂ)⁻¹) • A) * (((N : ℂ)⁻¹) • B)) + opNorm R₂ :=
        norm_sub_le _ _
      have h2 : opNorm (R₁ * (1 + ((N : ℂ)⁻¹) • B) + (((N : ℂ)⁻¹) • A) * (((N : ℂ)⁻¹) • B)) ≤
          opNorm (R₁ * (1 + ((N : ℂ)⁻¹) • B)) + opNorm ((((N : ℂ)⁻¹) • A) * (((N : ℂ)⁻¹) • B)) :=
        norm_add_le _ _
      linarith
    have hR1B : opNorm (R₁ * (1 + ((N : ℂ)⁻¹) • B)) ≤ M ^ 2 * Real.exp M * (1 + M) / (N : ℝ) ^ 2 := by
      calc opNorm (R₁ * (1 + ((N : ℂ)⁻¹) • B))
          ≤ opNorm R₁ * opNorm (1 + ((N : ℂ)⁻¹) • B) := opNorm_mul_le _ _
        _ ≤ (M ^ 2 * Real.exp M / (N : ℝ) ^ 2) * (1 + M) :=
            mul_le_mul hR₁ h1B (opNorm_nonneg _) (by positivity)
        _ = M ^ 2 * Real.exp M * (1 + M) / (N : ℝ) ^ 2 := by ring
    calc opNorm (R₁ * (1 + ((N : ℂ)⁻¹) • B) + (((N : ℂ)⁻¹) • A) * (((N : ℂ)⁻¹) • B) - R₂)
        ≤ M ^ 2 * Real.exp M * (1 + M) / (N : ℝ) ^ 2 + M ^ 2 / (N : ℝ) ^ 2 + M ^ 2 * Real.exp M / (N : ℝ) ^ 2 := by
          linarith
      _ = (M ^ 2 * Real.exp M * (1 + M) + M ^ 2 + M ^ 2 * Real.exp M) / (N : ℝ) ^ 2 := by ring
  -- Telescope `X^N - Y^N = ∑_{k=0}^{N-1} X^k * (X - Y) * Y^{N - 1 - k}`.
  have htel : ∀ m : ℕ, opNorm (X ^ m - Y ^ m) ≤
      (m : ℝ) * (Real.exp (M / (N : ℝ))) ^ (m - 1) * opNorm (X - Y) := by
    intro m
    induction m with
    | zero => simp [opNorm]
    | succ m ihm =>
      have hsplit : X ^ (m + 1) - Y ^ (m + 1) = (X ^ m - Y ^ m) * X + Y ^ m * (X - Y) := by
        simp only [pow_succ, Matrix.sub_mul, Matrix.mul_sub]
        abel
      rw [hsplit]
      have h1 : opNorm ((X ^ m - Y ^ m) * X) ≤
          (m : ℝ) * (Real.exp (M / (N : ℝ))) ^ m * opNorm (X - Y) := by
        cases m with
        | zero => simp [opNorm]
        | succ m' =>
          calc opNorm ((X ^ (m' + 1) - Y ^ (m' + 1)) * X)
              ≤ opNorm (X ^ (m' + 1) - Y ^ (m' + 1)) * opNorm X := opNorm_mul_le _ _
            _ ≤ ((m' + 1 : ℕ) * (Real.exp (M / (N : ℝ))) ^ m' * opNorm (X - Y)) * Real.exp (M / (N : ℝ)) :=
                mul_le_mul ihm hXnorm (opNorm_nonneg _)
                  (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.exp_pos _).le _)) (opNorm_nonneg _))
            _ = ((m' + 1 : ℕ) : ℝ) * (Real.exp (M / (N : ℝ))) ^ (m' + 1) * opNorm (X - Y) := by
                rw [pow_succ]; ring
      have h2 : opNorm (Y ^ m * (X - Y)) ≤ (Real.exp (M / (N : ℝ))) ^ m * opNorm (X - Y) := by
        calc opNorm (Y ^ m * (X - Y)) ≤ opNorm (Y ^ m) * opNorm (X - Y) := opNorm_mul_le _ _
          _ ≤ (opNorm Y) ^ m * opNorm (X - Y) :=
              mul_le_mul_of_nonneg_right (opNorm_pow_le Y m) (opNorm_nonneg _)
          _ ≤ (Real.exp (M / (N : ℝ))) ^ m * opNorm (X - Y) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (opNorm_nonneg Y) hYnorm m) (opNorm_nonneg _)
      have htri : opNorm ((X ^ m - Y ^ m) * X + Y ^ m * (X - Y)) ≤
          opNorm ((X ^ m - Y ^ m) * X) + opNorm (Y ^ m * (X - Y)) :=
        norm_add_le _ _
      simp only [Nat.add_sub_cancel, Nat.cast_succ]
      linarith
  have hexp_pow : (Real.exp (M / (N : ℝ))) ^ (N - 1) ≤ Real.exp M := by
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have hle : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    calc ((N - 1 : ℕ) : ℝ) * (M / (N : ℝ))
        ≤ (N : ℝ) * (M / (N : ℝ)) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = M := mul_div_cancel₀ M hNpos.ne'
  have hfinal : opNorm (X ^ N - Y ^ N) ≤ C / (N : ℝ) := by
    calc opNorm (X ^ N - Y ^ N)
        ≤ (N : ℝ) * (Real.exp (M / (N : ℝ))) ^ (N - 1) * opNorm (X - Y) := htel N
      _ ≤ (N : ℝ) * Real.exp M * ((M ^ 2 * Real.exp M * (1 + M) + M ^ 2 + M ^ 2 * Real.exp M) / (N : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_pow hNpos.le) hXY_diff (opNorm_nonneg _) (by positivity)
      _ = C / (N : ℝ) := by simp only [C]; field_simp [hNpos.ne']
  have hCN : C / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hNpos]
    have h1 : C / ε < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
    rwa [div_lt_iff₀ hε, mul_comm] at h1
  exact lt_of_le_of_lt hfinal hCN

private lemma one_sub_mul_le_pow_bernoulli {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) (N : ℕ) :
    1 - (N : ℝ) * t ≤ (1 - t) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : (1 - (N : ℝ) * t) * (1 - t) ≤ (1 - t) ^ N * (1 - t) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg N) (sq_nonneg t)]

private lemma tendsto_one_plus_div_pow_exp' (x : ℝ) :
    Filter.Tendsto (fun N : ℕ => (1 + x / (N : ℝ)) ^ N) Filter.atTop (nhds (Real.exp x)) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * |x|)
  have hlow : Filter.Tendsto (fun N : ℕ => (1 - x ^ 2 / (N : ℝ)) * Real.exp x)
      Filter.atTop (nhds (Real.exp x)) := by
    have hdiv : Filter.Tendsto (fun N : ℕ => x ^ 2 / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Filter.Tendsto (fun N : ℕ => 1 - x ^ 2 / (N : ℝ)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hdiv
    simpa using h1.mul_const (Real.exp x)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with N hN
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have h2x : 2 * |x| < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
    set u : ℝ := x / (N : ℝ)
    have hu_abs : |u| ≤ (1 : ℝ) / 2 := by
      rw [abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
      linarith
    have hu_lo : -(1 / 2 : ℝ) ≤ u := (abs_le.mp hu_abs).1
    have hu_hi : u ≤ (1 / 2 : ℝ) := (abs_le.mp hu_abs).2
    have h1mu : 0 < 1 - u := by linarith
    have hexp_neg : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have hexp_u : Real.exp u ≤ (1 - u)⁻¹ := by
      rw [Real.exp_neg] at hexp_neg
      exact (le_inv_comm₀ (Real.exp_pos u) h1mu).mpr hexp_neg
    have hu2_le : u ^ 2 ≤ 1 := by nlinarith
    have hstep : (1 - u ^ 2) * Real.exp u ≤ 1 + u := by
      have h1 : (1 - u ^ 2) * Real.exp u ≤ (1 - u ^ 2) * (1 - u)⁻¹ :=
        mul_le_mul_of_nonneg_left hexp_u (by linarith)
      have h2 : (1 - u ^ 2) * (1 - u)⁻¹ = 1 + u := by
        have hfac : 1 - u ^ 2 = (1 + u) * (1 - u) := by ring
        rw [hfac, mul_assoc, mul_inv_cancel₀ h1mu.ne', mul_one]
      linarith
    have hpow := pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.exp_pos u).le) hstep N
    rw [mul_pow, ← Real.exp_natCast_mul] at hpow
    have hNu : (N : ℝ) * u = x := mul_div_cancel₀ x hNpos.ne'
    have hNu2 : (N : ℝ) * u ^ 2 = x ^ 2 / (N : ℝ) := by
      simp only [u, div_pow]; field_simp [hNpos.ne']
    rw [hNu] at hpow
    have hbern := one_sub_mul_le_pow_bernoulli (sq_nonneg u) hu2_le N
    rw [hNu2] at hbern
    exact le_trans (mul_le_mul_of_nonneg_right hbern (Real.exp_pos x).le) hpow
  · filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with N hN
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have h2x : 2 * |x| < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
    have h1pu : 0 ≤ 1 + x / (N : ℝ) := by
      have hle : |x / (N : ℝ)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]; linarith
      linarith [(abs_le.mp hle).1]
    have h1 : (1 + x / (N : ℝ)) ^ N ≤ (Real.exp (x / (N : ℝ))) ^ N :=
      pow_le_pow_left₀ h1pu (by linarith [Real.add_one_le_exp (x / (N : ℝ))]) N
    rw [← Real.exp_natCast_mul, mul_div_cancel₀ x hNpos.ne'] at h1
    exact h1

private lemma matExp_real_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) :
    matExp ((r : ℂ) • (1 : Matrix ι ι ℂ)) = (Real.exp r : ℂ) • (1 : Matrix ι ι ℂ) := by
  have h1 := tendsto_trotter_euler (0 : Matrix ι ι ℂ) ((r : ℂ) • (1 : Matrix ι ι ℂ))
  rw [zero_add] at h1
  have h2 : Filter.Tendsto (fun N : ℕ => (((1 + r / (N : ℝ)) ^ N : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
      Filter.atTop (nhds ((Real.exp r : ℂ) • (1 : Matrix ι ι ℂ))) :=
    ((Complex.continuous_ofReal.tendsto (Real.exp r)).comp
      (tendsto_one_plus_div_pow_exp' r)).smul_const (1 : Matrix ι ι ℂ)
  have heq : (fun N : ℕ => (matExp (((N : ℂ)⁻¹) • (0 : Matrix ι ι ℂ)) *
        (1 + ((N : ℂ)⁻¹) • ((r : ℂ) • (1 : Matrix ι ι ℂ)))) ^ N) =
      (fun N : ℕ => (((1 + r / (N : ℝ)) ^ N : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
    funext N
    simp only [smul_zero, matExp, NormedSpace.exp_zero, Matrix.one_mul, smul_smul]
    have hbase : (1 : Matrix ι ι ℂ) + ((N : ℂ)⁻¹ * (r : ℂ)) • (1 : Matrix ι ι ℂ) =
        (((1 + r / (N : ℝ) : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ) := by
      nth_rw 1 [← one_smul ℂ (1 : Matrix ι ι ℂ)]
      rw [← add_smul]
      congr 1; push_cast; ring
    rw [hbase, smul_pow, one_pow]
    push_cast; rfl
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Inclusion-exclusion indicator sum: for `S ⊆ P`, `∑_{S ⊆ Q ⊆ P} (-1)^{|P| - |Q|}` is `1`
if `S = P` and `0` otherwise. -/
private lemma sum_powerset_filter_superset_neg_one_pow {α : Type*} [DecidableEq α]
    {R : Type*} [CommRing R] {P S : Finset α} (hSP : S ⊆ P) :
    ∑ Q ∈ P.powerset.filter (fun Q => S ⊆ Q), (-1 : R) ^ (P.card - Q.card) =
      if S = P then 1 else 0 := by
  have hbij : ∑ Q ∈ P.powerset.filter (fun Q => S ⊆ Q), (-1 : R) ^ (P.card - Q.card) =
      ∑ T ∈ (P \ S).powerset, (-1 : R) ^ ((P \ S).card - T.card) := by
    refine Finset.sum_bij (fun Q _ => Q \ S) ?_ ?_ ?_ ?_
    · intro Q hQ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hQ ⊢
      exact Finset.sdiff_subset_sdiff hQ.1 (Finset.Subset.refl S)
    · intro Q₁ hQ₁ Q₂ hQ₂ heq
      simp only [Finset.mem_filter, Finset.mem_powerset] at hQ₁ hQ₂
      rw [← Finset.sdiff_union_of_subset hQ₁.2, ← Finset.sdiff_union_of_subset hQ₂.2, heq]
    · intro T hT
      have hTsub : T ⊆ P \ S := Finset.mem_powerset.mp hT
      refine ⟨T ∪ S, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset (Finset.Subset.trans hTsub Finset.sdiff_subset) hSP,
          Finset.subset_union_right⟩
      · exact Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left hTsub Finset.sdiff_disjoint)
    · intro Q hQ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hQ
      have h1 := Finset.card_sdiff_add_card_eq_card hSP
      have h2 := Finset.card_sdiff_add_card_eq_card hQ.2
      congr 1; omega
  rw [hbij]
  have hbin : ∑ T ∈ (P \ S).powerset, (-1 : R) ^ ((P \ S).card - T.card) =
      (1 + (-1 : R)) ^ (P \ S).card := by
    have h := Finset.sum_powerset_apply_card (x := P \ S)
      (fun k => (1 : R) ^ k * (-1 : R) ^ ((P \ S).card - k))
    have h2 := add_pow (1 : R) (-1 : R) (P \ S).card
    rw [h2]
    simpa [one_pow, one_mul, mul_comm, nsmul_eq_mul] using h
  rw [hbin, add_neg_cancel]
  by_cases hEq : S = P
  · subst hEq; simp
  · have hne : (P \ S).card ≠ 0 := by
      intro h0
      exact hEq (Finset.Subset.antisymm hSP (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)))
    simp [hEq, zero_pow hne]

/-- Möbius inversion on `U.powerset`: if `K' P = ∑_{Q ⊆ P} (-1)^{|P| - |Q|} • Z Q`,
then `∑_{P ⊆ U} K' P = Z U`. -/
private lemma mobius_inversion_powerset {α M : Type*} [DecidableEq α] [AddCommGroup M] [Module ℂ M]
    (Z : Finset α → M) (U : Finset α) :
    ∑ P ∈ U.powerset, (∑ Q ∈ P.powerset, (-1 : ℂ) ^ (P.card - Q.card) • Z Q) = Z U := by
  classical
  have hLHS : ∑ P ∈ U.powerset, (∑ Q ∈ P.powerset, (-1 : ℂ) ^ (P.card - Q.card) • Z Q) =
      ∑ Q ∈ U.powerset, (∑ P ∈ U.powerset.filter (fun P => Q ⊆ P), (-1 : ℂ) ^ (P.card - Q.card)) • Z Q := by
    have h1 : ∀ P ∈ U.powerset,
        ∑ Q ∈ P.powerset, (-1 : ℂ) ^ (P.card - Q.card) • Z Q =
          ∑ Q ∈ U.powerset, if Q ⊆ P then (-1 : ℂ) ^ (P.card - Q.card) • Z Q else 0 := by
      intro P hP
      have hPU : P ⊆ U := Finset.mem_powerset.mp hP
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext Q; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hQP => ⟨Finset.Subset.trans hQP hPU, hQP⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro Q _
    rw [Finset.sum_smul, ← Finset.sum_filter]
  rw [hLHS]
  have hterm : ∀ Q ∈ U.powerset,
      (∑ P ∈ U.powerset.filter (fun P => Q ⊆ P), (-1 : ℂ) ^ (P.card - Q.card)) • Z Q =
        if Q = U then Z U else 0 := by
    intro Q hQ
    have hQU : Q ⊆ U := Finset.mem_powerset.mp hQ
    have hsum : ∑ P ∈ U.powerset.filter (fun P => Q ⊆ P), (-1 : ℂ) ^ (P.card - Q.card) =
        if Q = U then 1 else 0 := by
      have hbij : ∑ P ∈ U.powerset.filter (fun P => Q ⊆ P), (-1 : ℂ) ^ (P.card - Q.card) =
          ∑ P ∈ U.powerset.filter (fun P => Q ⊆ P), (-1 : ℂ) ^ (U.card - P.card) := by
        refine Finset.sum_bij (fun P _ => Q ∪ (U \ P)) ?_ ?_ ?_ ?_
        · intro P hP
          simp only [Finset.mem_filter, Finset.mem_powerset] at hP ⊢
          exact ⟨Finset.union_subset hQU Finset.sdiff_subset, Finset.subset_union_left⟩
        · intro P₁ hP₁ P₂ hP₂ heq
          simp only [Finset.mem_filter, Finset.mem_powerset] at hP₁ hP₂
          ext x
          have hx := Finset.ext_iff.mp heq x
          simp only [Finset.mem_union, Finset.mem_sdiff] at hx
          by_cases hxQ : x ∈ Q
          · exact ⟨fun _ => hP₂.2 hxQ, fun _ => hP₁.2 hxQ⟩
          · by_cases hxU : x ∈ U
            · tauto
            · exact ⟨fun h => False.elim (hxU (hP₁.1 h)), fun h => False.elim (hxU (hP₂.1 h))⟩
        · intro P hP
          simp only [Finset.mem_filter, Finset.mem_powerset] at hP
          refine ⟨Q ∪ (U \ P), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨Finset.union_subset hQU Finset.sdiff_subset, Finset.subset_union_left⟩
          · ext x
            simp only [Finset.mem_union, Finset.mem_sdiff]
            by_cases hxQ : x ∈ Q
            · exact ⟨fun _ => hP.2 hxQ, fun _ => Or.inl hxQ⟩
            · by_cases hxU : x ∈ U
              · tauto
              · exact ⟨fun h => by rcases h with h | ⟨h, _⟩ <;> [exact False.elim (hxQ h); exact False.elim (hxU h)],
                  fun h => False.elim (hxU (hP.1 h))⟩
        · intro P hP
          simp only [Finset.mem_filter, Finset.mem_powerset] at hP
          have hdisj : Disjoint Q (U \ P) := by
            rw [Finset.disjoint_left]
            intro x hxQ hxUP
            exact (Finset.mem_sdiff.mp hxUP).2 (hP.2 hxQ)
          have hcard1 : (Q ∪ (U \ P)).card = Q.card + (U \ P).card := Finset.card_union_of_disjoint hdisj
          have hcard2 := Finset.card_sdiff_add_card_eq_card hP.1
          have hcard3 := Finset.card_le_card hP.2
          congr 1; omega
      rw [hbij]
      exact sum_powerset_filter_superset_neg_one_pow hQU
    rw [hsum]
    split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl hterm]
  simp

/-- Binomial expansion over `P.powerset`:
`∑ Q ∈ P.powerset, (-1)^{|P| - |Q|} * x^{|Q|} = (x - 1)^{|P|}`. -/
private lemma sum_powerset_neg_one_pow_mul_pow {α : Type*} [DecidableEq α]
    (P : Finset α) (x : ℝ) :
    ∑ Q ∈ P.powerset, (-1 : ℝ) ^ (P.card - Q.card) * x ^ Q.card = (x - 1) ^ P.card := by
  have h1 := Finset.sum_powerset_apply_card (x := P) (fun k => x ^ k * (-1 : ℝ) ^ (P.card - k))
  have h2 := add_pow x (-1 : ℝ) P.card
  rw [sub_eq_add_neg, h2]
  simpa [mul_comm, nsmul_eq_mul] using h1

private lemma finset_sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ b ∈ t a ∪ s.biUnion t, f b + ∑ b ∈ t a ∩ s.biUnion t, f b =
        ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := Finset.sum_union_inter
    have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith

/-- Modular Trotter-Euler inclusion-exclusion norm bound:
for any `H0`, site perturbations `Vx`, dressed operators `Wx x t = e^{t H0} Vx x e^{-t H0}`
bounded by `opNorm (Wx x t) ≤ M` on `|t| ≤ β / 2`, the inclusion-exclusion activity
`K' P = ∑_{Q ⊆ P} (-1)^{|P|-|Q|} Z Q` satisfies `opNorm (K' P) ≤ (Real.exp (β * M) - 1) ^ P.card`. -/
private lemma b1_trotter_ie_norm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H0 : Matrix ι ι ℂ) (Vx : Site → Matrix ι ι ℂ) (β M : ℝ)
    (hβ : 0 < β) (hM_nn : 0 ≤ M)
    (hWx_norm : ∀ (x : Site) (t : ℝ), |t| ≤ β / 2 →
      opNorm (matExp ((t : ℂ) • H0) * Vx x * matExp ((-t : ℂ) • H0)) ≤ M)
    (P : Finset Site) :
    let Z : Finset Site → Matrix ι ι ℂ := fun Q =>
      matExp (((β / 2 : ℝ) : ℂ) • H0) *
        matExp ((-β : ℂ) • (H0 + ∑ x ∈ Q, Vx x)) *
        matExp (((β / 2 : ℝ) : ℂ) • H0)
    opNorm (∑ Q ∈ P.powerset, (-1 : ℂ) ^ (P.card - Q.card) • Z Q) ≤
      (Real.exp (β * M) - 1) ^ P.card := by
  classical
  dsimp only
  let VU : Finset Site → Matrix ι ι ℂ := fun Q => ∑ x ∈ Q, Vx x
  let Wx : Site → ℝ → Matrix ι ι ℂ := fun x t =>
    matExp ((t : ℂ) • H0) * Vx x * matExp ((-t : ℂ) • H0)
  let Z : Finset Site → Matrix ι ι ℂ := fun Q =>
    matExp (((β / 2 : ℝ) : ℂ) • H0) *
      matExp ((-β : ℂ) • (H0 + VU Q)) *
      matExp (((β / 2 : ℝ) : ℂ) • H0)
  let T : ℕ → Finset Site → Matrix ι ι ℂ := fun N Q =>
    let δ : ℝ := β / (N : ℝ)
    (List.finRange N).foldr
      (fun j acc => (1 - (δ : ℂ) • ∑ x ∈ Q, Wx x (β / 2 - ((j.1 + 1 : ℕ) : ℝ) * δ)) * acc) 1
  have hT_eq_trotter : ∀ (N : ℕ) (Q : Finset Site), 1 ≤ N →
      T N Q = matExp (((β / 2 : ℝ) : ℂ) • H0) *
        (matExp ((((N : ℂ)⁻¹) • ((-β : ℂ) • H0))) *
          (1 + ((N : ℂ)⁻¹) • ((-β : ℂ) • VU Q))) ^ N *
        matExp (((β / 2 : ℝ) : ℂ) • H0) := by
    intro N Q hN1
    set δ : ℝ := β / (N : ℝ)
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hN1)
    have hNδ : (N : ℝ) * δ = β := mul_div_cancel₀ β hNne
    have hδC : ((N : ℂ)⁻¹) • ((-β : ℂ) • H0) = ((-δ : ℝ) : ℂ) • H0 := by
      rw [smul_smul]; congr 1; simp only [δ]; push_cast; ring
    have hδV : (1 : Matrix ι ι ℂ) + ((N : ℂ)⁻¹) • ((-β : ℂ) • VU Q) = 1 - (δ : ℂ) • VU Q := by
      rw [smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 2; simp only [δ]; push_cast; ring
    rw [hδC, hδV]
    have hind : ∀ (k : ℕ) (s : ℝ),
        (List.finRange k).foldr
          (fun j acc => (1 - (δ : ℂ) • ∑ x ∈ Q, Wx x (s - ((j.1 + 1 : ℕ) : ℝ) * δ)) * acc) 1 =
        matExp ((s : ℂ) • H0) *
          (matExp (((-δ : ℝ) : ℂ) • H0) * (1 - (δ : ℂ) • VU Q)) ^ k *
          matExp (((-(s - (k : ℝ) * δ) : ℝ) : ℂ) • H0) := by
      intro k
      induction k with
      | zero =>
        intro s
        simp only [List.finRange_zero, List.foldr_nil, pow_zero, Matrix.mul_one, Nat.cast_zero,
          zero_mul, sub_zero]
        rw [← matExp_smul_add]; simp [matExp, NormedSpace.exp_zero]
      | succ k ihk =>
        intro s
        rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
        have hstep_rhs : (List.finRange k).foldr
            (fun (j : Fin k) acc =>
              (1 - (δ : ℂ) • ∑ x ∈ Q, Wx x (s - (((j.succ).1 + 1 : ℕ) : ℝ) * δ)) * acc) 1 =
            (List.finRange k).foldr
              (fun (j : Fin k) acc =>
                (1 - (δ : ℂ) • ∑ x ∈ Q, Wx x ((s - δ) - ((j.1 + 1 : ℕ) : ℝ) * δ)) * acc) 1 := by
          congr 1; funext j acc
          have hs_eq : s - (((j.succ).1 + 1 : ℕ) : ℝ) * δ = (s - δ) - ((j.1 + 1 : ℕ) : ℝ) * δ := by
            simp only [Fin.val_succ]; push_cast; ring
          rw [hs_eq]
        rw [hstep_rhs, ihk (s - δ)]
        have hW_conj : 1 - (δ : ℂ) • ∑ x ∈ Q, Wx x (s - ((0 + 1 : ℕ) : ℝ) * δ) =
            matExp (((s - δ : ℝ) : ℂ) • H0) * (1 - (δ : ℂ) • VU Q) *
              matExp (((-(s - δ) : ℝ) : ℂ) • H0) := by
          have h01 : s - ((0 + 1 : ℕ) : ℝ) * δ = s - δ := by push_cast; ring
          rw [h01]
          simp only [Wx, VU, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
          have h1 : matExp (((s - δ : ℝ) : ℂ) • H0) * matExp (((-(s - δ) : ℝ) : ℂ) • H0) = 1 := by
            rw [← matExp_smul_add]; simp [matExp, NormedSpace.exp_zero]
          rw [h1]
          congr 2
          apply Finset.sum_congr rfl; intro x _
          simp only [Complex.ofReal_neg, Matrix.mul_assoc]
        have h0_eq : ((0 : Fin (k + 1)).1) = 0 := rfl
        rw [h0_eq, hW_conj]
        have hmid : matExp (((-(s - δ) : ℝ) : ℂ) • H0) * matExp (((s - δ : ℝ) : ℂ) • H0) = 1 := by
          rw [← matExp_smul_add]; simp [matExp, NormedSpace.exp_zero]
        have hhead : matExp (((s - δ : ℝ) : ℂ) • H0) =
            matExp ((s : ℂ) • H0) * matExp (((-δ : ℝ) : ℂ) • H0) := by
          rw [← matExp_smul_add]; congr 1; push_cast; ring_nf
        have htail : -((s - δ) - (k : ℝ) * δ) = -(s - ((k + 1 : ℕ) : ℝ) * δ) := by
          push_cast; ring
        rw [htail, pow_succ']
        nth_rw 1 [hhead]
        calc matExp ((s : ℂ) • H0) * matExp (((-δ : ℝ) : ℂ) • H0) *
              (1 - (δ : ℂ) • VU Q) * matExp (((-(s - δ) : ℝ) : ℂ) • H0) *
              (matExp (((s - δ : ℝ) : ℂ) • H0) *
                (matExp (((-δ : ℝ) : ℂ) • H0) * (1 - (δ : ℂ) • VU Q)) ^ k *
                matExp (((-(s - ((k + 1 : ℕ) : ℝ) * δ) : ℝ) : ℂ) • H0))
            = matExp ((s : ℂ) • H0) * (matExp (((-δ : ℝ) : ℂ) • H0) * (1 - (δ : ℂ) • VU Q)) *
                (matExp (((-(s - δ) : ℝ) : ℂ) • H0) * matExp (((s - δ : ℝ) : ℂ) • H0)) *
                (matExp (((-δ : ℝ) : ℂ) • H0) * (1 - (δ : ℂ) • VU Q)) ^ k *
                matExp (((-(s - ((k + 1 : ℕ) : ℝ) * δ) : ℝ) : ℂ) • H0) := by
              simp only [Matrix.mul_assoc]
          _ = matExp ((s : ℂ) • H0) *
                (matExp (((-δ : ℝ) : ℂ) • H0) * (1 - (δ : ℂ) • VU Q) *
                  (matExp (((-δ : ℝ) : ℂ) • H0) * (1 - (δ : ℂ) • VU Q)) ^ k) *
                matExp (((-(s - ((k + 1 : ℕ) : ℝ) * δ) : ℝ) : ℂ) • H0) := by
              rw [hmid, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hspec := hind N (β / 2)
    have hshift : -(β / 2 - (N : ℝ) * δ) = β / 2 := by rw [hNδ]; ring
    rw [hshift] at hspec
    exact hspec
  have hT_tendsto : ∀ Q : Finset Site, Filter.Tendsto (fun N => T N Q) Filter.atTop (nhds (Z Q)) := by
    intro Q
    have ht := tendsto_trotter_euler ((-β : ℂ) • H0) ((-β : ℂ) • VU Q)
    have ht2 : Filter.Tendsto
        (fun N : ℕ => matExp (((β / 2 : ℝ) : ℂ) • H0) *
          (matExp (((N : ℂ)⁻¹) • ((-β : ℂ) • H0)) * (1 + ((N : ℂ)⁻¹) • ((-β : ℂ) • VU Q))) ^ N *
          matExp (((β / 2 : ℝ) : ℂ) • H0))
        Filter.atTop (nhds (Z Q)) := by
      have h1 := ((continuous_const_mul (matExp (((β / 2 : ℝ) : ℂ) • H0))).tendsto _).comp ht
      have h2 := ((continuous_mul_const (matExp (((β / 2 : ℝ) : ℂ) • H0))).tendsto _).comp h1
      simpa only [Z, smul_add, Function.comp_def] using h2
    refine ht2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (hT_eq_trotter N Q hN).symm
  have hLHS_tendsto : Filter.Tendsto
      (fun N => opNorm (∑ Q ∈ P.powerset, (-1 : ℂ) ^ (P.card - Q.card) • T N Q))
      Filter.atTop (nhds (opNorm (∑ Q ∈ P.powerset, (-1 : ℂ) ^ (P.card - Q.card) • Z Q))) := by
    have hsum : Filter.Tendsto
        (fun N => ∑ Q ∈ P.powerset, (-1 : ℂ) ^ (P.card - Q.card) • T N Q)
        Filter.atTop (nhds (∑ Q ∈ P.powerset, (-1 : ℂ) ^ (P.card - Q.card) • Z Q)) :=
      tendsto_finset_sum' P.powerset _ _ fun Q _ => (hT_tendsto Q).const_smul _
    exact (continuous_norm.tendsto _).comp hsum
  have hRHS_tendsto : Filter.Tendsto
      (fun N : ℕ => ∑ Q ∈ P.powerset, (-1 : ℝ) ^ (P.card - Q.card) *
        (1 + ((Q.card : ℝ) * (β * M)) / (N : ℝ)) ^ N)
      Filter.atTop (nhds ((Real.exp (β * M) - 1) ^ P.card)) := by
    have hlim : Filter.Tendsto
        (fun N : ℕ => ∑ Q ∈ P.powerset, (-1 : ℝ) ^ (P.card - Q.card) *
          (1 + ((Q.card : ℝ) * (β * M)) / (N : ℝ)) ^ N)
        Filter.atTop
        (nhds (∑ Q ∈ P.powerset, (-1 : ℝ) ^ (P.card - Q.card) *
          Real.exp ((Q.card : ℝ) * (β * M)))) :=
      tendsto_finset_sum' P.powerset _ _ fun Q _ =>
        tendsto_const_nhds.mul (tendsto_one_plus_div_pow_exp' ((Q.card : ℝ) * (β * M)))
    have hsimp : ∑ Q ∈ P.powerset, (-1 : ℝ) ^ (P.card - Q.card) *
          Real.exp ((Q.card : ℝ) * (β * M)) = (Real.exp (β * M) - 1) ^ P.card := by
      have hpow : ∀ Q : Finset Site, Real.exp ((Q.card : ℝ) * (β * M)) = (Real.exp (β * M)) ^ Q.card :=
        fun Q => Real.exp_natCast_mul Q.card (β * M)
      simp only [hpow]
      exact sum_powerset_neg_one_pow_mul_pow P (Real.exp (β * M))
    rwa [hsimp] at hlim
  have hbound_N : ∀ N : ℕ, 1 ≤ N →
      opNorm (∑ Q ∈ P.powerset, (-1 : ℂ) ^ (P.card - Q.card) • T N Q) ≤
        ∑ Q ∈ P.powerset, (-1 : ℝ) ^ (P.card - Q.card) *
          (1 + ((Q.card : ℝ) * (β * M)) / (N : ℝ)) ^ N := by
    intro N hN1
    set δ : ℝ := β / (N : ℝ)
    let step : Fin N → Option Site → Matrix ι ι ℂ := fun j o =>
      match o with
      | none => 1
      | some x => (-(δ : ℂ)) • Wx x (β / 2 - ((j.1 + 1 : ℕ) : ℝ) * δ)
    let term : (Fin N → Option Site) → Matrix ι ι ℂ := fun f =>
      (List.finRange N).foldr (fun j acc => step j (f j) * acc) 1
    let optSet : Finset Site → Finset (Option Site) := fun Q => insert none (Q.image some)
    have hT_expand : ∀ Q : Finset Site,
        T N Q = ∑ f ∈ Fintype.piFinset (fun _ : Fin N => optSet Q), term f := by
      intro Q
      have hstep_sum : ∀ j : Fin N,
          1 - (δ : ℂ) • ∑ x ∈ Q, Wx x (β / 2 - ((j.1 + 1 : ℕ) : ℝ) * δ) =
            ∑ o ∈ optSet Q, step j o := by
        intro j
        have hnot : (none : Option Site) ∉ Q.image some := by simp
        rw [Finset.sum_insert hnot, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
        simp only [step, sub_eq_add_neg, Finset.smul_sum, ← Finset.sum_neg_distrib, neg_smul]
      have hfold_expand : ∀ (l : List (Fin N)), l.Nodup →
          l.foldr (fun j acc => (∑ o ∈ optSet Q, step j o) * acc) 1 =
            ∑ f ∈ Fintype.piFinset (fun j : Fin N => if j ∈ l then optSet Q else {none}),
              l.foldr (fun j acc => step j (f j) * acc) 1 := by
        intro l
        induction l with
        | nil =>
          intro _
          simp only [List.foldr_nil, List.not_mem_nil, ↓reduceIte]
          have hcard1 : (Fintype.piFinset (fun _ : Fin N => ({none} : Finset (Option Site)))) = {fun _ => none} := by
            ext f; simp [Fintype.mem_piFinset, funext_iff]
          rw [hcard1, Finset.sum_singleton]
        | cons j js ih =>
          intro hnd
          obtain ⟨hjnot, hjsnd⟩ := List.nodup_cons.mp hnd
          simp only [List.foldr_cons]
          rw [ih hjsnd, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun p _ => Function.update p.2 j p.1) ?_ ?_ ?_ ?_
          · intro ⟨o, f⟩ hp
            simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
            intro k
            by_cases hkj : k = j
            · subst hkj; simp [hp.1]
            · simp only [Function.update_of_ne hkj, List.mem_cons, hkj, false_or]
              exact hp.2 k
          · intro ⟨o₁, f₁⟩ hp₁ ⟨o₂, f₂⟩ hp₂ heq
            simp only [Finset.mem_product, Fintype.mem_piFinset] at hp₁ hp₂
            have ho : o₁ = o₂ := by
              have := congrFun heq j
              simpa using this
            have hf : f₁ = f₂ := by
              funext k
              by_cases hkj : k = j
              · subst hkj
                have h1 := hp₁.2 k; have h2 := hp₂.2 k
                simp only [hjnot, ↓reduceIte, Finset.mem_singleton] at h1 h2
                exact h1.trans h2.symm
              · have := congrFun heq k
                simpa [Function.update_of_ne hkj] using this
            exact Prod.ext ho hf
          · intro f hf
            simp only [Fintype.mem_piFinset] at hf
            refine ⟨⟨f j, Function.update f j none⟩, ?_, ?_⟩
            · simp only [Finset.mem_product, Fintype.mem_piFinset]
              refine ⟨by simpa using hf j, fun k => ?_⟩
              by_cases hkj : k = j
              · subst hkj; simp [hjnot]
              · simp only [Function.update_of_ne hkj]
                have := hf k
                simpa [List.mem_cons, hkj] using this
            · funext k
              by_cases hkj : k = j
              · subst hkj; simp
              · simp [Function.update_of_ne hkj]
          · intro ⟨o, f⟩ _
            simp only [Function.update_self]
            congr 1
            have hcongr : ∀ l' : List (Fin N), j ∉ l' →
                l'.foldr (fun k acc => step k (Function.update f j o k) * acc) 1 =
                  l'.foldr (fun k acc => step k (f k) * acc) 1 := by
              intro l'
              induction l' with
              | nil => intro _; rfl
              | cons a as iha =>
                intro hnot
                have hne : a ≠ j := fun h => hnot (h ▸ List.mem_cons_self ..)
                simp only [List.foldr_cons, Function.update_of_ne hne,
                  iha (fun h => hnot (List.mem_cons_of_mem a h))]
            exact (hcongr js hjnot).symm
      have hmain_exp := hfold_expand (List.finRange N) (List.nodup_finRange N)
      have hfin : (fun j : Fin N => if j ∈ List.finRange N then optSet Q else {none}) =
          (fun _ : Fin N => optSet Q) := by
        funext j; simp [List.mem_finRange]
      rw [hfin] at hmain_exp
      simp only [T]
      have hcongr : (List.finRange N).foldr
          (fun j acc => (1 - (δ : ℂ) • ∑ x ∈ Q, Wx x (β / 2 - ((j.1 + 1 : ℕ) : ℝ) * δ)) * acc) 1 =
          (List.finRange N).foldr (fun j acc => (∑ o ∈ optSet Q, step j o) * acc) 1 := by
        congr 1; funext j acc; rw [hstep_sum j]
      rw [hcongr]
      exact hmain_exp
    let supp : (Fin N → Option Site) → Finset Site :=
      fun f => Finset.univ.biUnion fun j => (f j).toFinset
    have hmem_pi_iff : ∀ (Q : Finset Site) (f : Fin N → Option Site),
        f ∈ Fintype.piFinset (fun _ : Fin N => optSet Q) ↔ supp f ⊆ Q := by
      intro Q f
      simp only [Fintype.mem_piFinset, optSet, Finset.mem_insert, Finset.mem_image,
        supp, Finset.biUnion_subset_iff_forall_subset]
      constructor
      · intro hf j _ x hx
        rcases hf j with hnone | ⟨y, hyQ, hsome⟩
        · rw [hnone] at hx; simp at hx
        · have hxy : x = y := by simpa [← hsome] using hx
          exact hxy ▸ hyQ
      · intro hsub j
        cases hfj : f j with
        | none => exact Or.inl rfl
        | some x => exact Or.inr ⟨x, hsub j (Finset.mem_univ j) (by simp [hfj]), rfl⟩
    have hie_op : ∑ Q ∈ P.powerset, (-1 : ℂ) ^ (P.card - Q.card) • T N Q =
        ∑ f ∈ (Fintype.piFinset (fun _ : Fin N => optSet P)).filter (fun f => supp f = P),
          term f := by
      have h1 : ∑ Q ∈ P.powerset, (-1 : ℂ) ^ (P.card - Q.card) • T N Q =
          ∑ Q ∈ P.powerset, ∑ f ∈ Fintype.piFinset (fun _ : Fin N => optSet P),
            if supp f ⊆ Q then (-1 : ℂ) ^ (P.card - Q.card) • term f else 0 := by
        apply Finset.sum_congr rfl; intro Q hQ
        have hQP : Q ⊆ P := Finset.mem_powerset.mp hQ
        rw [hT_expand Q, Finset.smul_sum, ← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext f
        simp only [Finset.mem_filter, hmem_pi_iff]
        exact ⟨fun h => ⟨Finset.Subset.trans h hQP, h⟩, fun h => h.2⟩
      rw [h1, Finset.sum_comm]
      have h2 : ∀ f ∈ Fintype.piFinset (fun _ : Fin N => optSet P),
          (∑ Q ∈ P.powerset, if supp f ⊆ Q then (-1 : ℂ) ^ (P.card - Q.card) • term f else 0) =
            if supp f = P then term f else 0 := by
        intro f hf
        have hsubP : supp f ⊆ P := (hmem_pi_iff P f).mp hf
        rw [← Finset.sum_filter, ← Finset.sum_smul,
          sum_powerset_filter_superset_neg_one_pow hsubP]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
    let wgt : (Fin N → Option Site) → ℝ :=
      fun f => ∏ j : Fin N, if (f j).isSome then δ * M else 1
    have hterm_norm : ∀ f : Fin N → Option Site, opNorm (term f) ≤ wgt f := by
      intro f
      have hstep_norm : ∀ j : Fin N, opNorm (step j (f j)) ≤ if (f j).isSome then δ * M else 1 := by
        intro j
        cases hfj : f j with
        | none =>
          simp only [step, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          exact opNorm_one_le
        | some x =>
          simp only [step, Option.isSome_some, ↓reduceIte]
          change ‖(-(δ : ℂ)) • Wx x (β / 2 - ((j.1 + 1 : ℕ) : ℝ) * δ)‖ ≤ δ * M
          have hδnn : 0 ≤ δ := div_nonneg hβ.le (Nat.cast_nonneg N)
          rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδnn]
          have ht : |β / 2 - ((j.1 + 1 : ℕ) : ℝ) * δ| ≤ β / 2 := by
            have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
            have hj1 : (0 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by positivity
            have hj2 : ((j.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.2
            have hprod1 : 0 ≤ ((j.1 + 1 : ℕ) : ℝ) * δ := mul_nonneg hj1 hδnn
            have hprod2 : ((j.1 + 1 : ℕ) : ℝ) * δ ≤ β := by
              calc ((j.1 + 1 : ℕ) : ℝ) * δ ≤ (N : ℝ) * (β / (N : ℝ)) :=
                    mul_le_mul_of_nonneg_right hj2 hδnn
                _ = β := mul_div_cancel₀ β hNpos.ne'
            rw [abs_le]; constructor <;> linarith
          exact mul_le_mul_of_nonneg_left (hWx_norm x _ ht) hδnn
      have hfold_norm : ∀ l : List (Fin N),
          opNorm (l.foldr (fun j acc => step j (f j) * acc) 1) ≤
            (l.map fun j => if (f j).isSome then δ * M else 1).prod := by
        intro l
        induction l with
        | nil => simpa using opNorm_one_le (ι := ι)
        | cons j js ih =>
          simp only [List.foldr_cons, List.map_cons, List.prod_cons]
          have hnn : 0 ≤ if (f j).isSome then δ * M else 1 := by
            split_ifs
            · exact mul_nonneg (div_nonneg hβ.le (Nat.cast_nonneg _)) hM_nn
            · exact zero_le_one
          exact le_trans (opNorm_mul_le _ _) (mul_le_mul (hstep_norm j) ih (opNorm_nonneg _) hnn)
      have hprod_eq : ((List.finRange N).map fun j => if (f j).isSome then δ * M else 1).prod = wgt f := by
        have hperm : (List.finRange N).Perm (Finset.univ : Finset (Fin N)).toList := by
          rw [List.perm_ext_iff_of_nodup (List.nodup_finRange N) (Finset.nodup_toList _)]
          intro j; simp [List.mem_finRange]
        have h1 := (hperm.map (fun j => if (f j).isSome then δ * M else 1)).prod_eq
        rw [h1]
        change ((Finset.univ : Finset (Fin N)).toList.map (fun j => if (f j).isSome then δ * M else 1)).prod =
          ∏ j : Fin N, if (f j).isSome then δ * M else 1
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
      rw [← hprod_eq]
      exact hfold_norm (List.finRange N)
    have hie_scalar : ∑ f ∈ (Fintype.piFinset (fun _ : Fin N => optSet P)).filter (fun f => supp f = P), wgt f =
        ∑ Q ∈ P.powerset, (-1 : ℝ) ^ (P.card - Q.card) *
          (1 + ((Q.card : ℝ) * (β * M)) / (N : ℝ)) ^ N := by
      have hQ_sum : ∀ Q : Finset Site,
          ∑ f ∈ Fintype.piFinset (fun _ : Fin N => optSet Q), wgt f =
            (1 + ((Q.card : ℝ) * (β * M)) / (N : ℝ)) ^ N := by
        intro Q
        have hbij : ∑ f ∈ Fintype.piFinset (fun _ : Fin N => optSet Q), wgt f =
            ∑ g : Fin N → {o : Option Site // o ∈ optSet Q},
              ∏ j : Fin N, if ((g j).1).isSome then δ * M else 1 := by
          symm
          refine Finset.sum_bij (fun g _ => fun j => (g j).1) ?_ ?_ ?_ ?_
          · intro g _
            exact Fintype.mem_piFinset.mpr fun j => (g j).2
          · intro g₁ _ g₂ _ heq
            funext j; exact Subtype.ext (congrFun heq j)
          · intro f hf
            exact ⟨fun j => ⟨f j, Fintype.mem_piFinset.mp hf j⟩, Finset.mem_univ _, rfl⟩
          · intro g _; rfl
        rw [hbij, ← Fintype.prod_sum (fun (_ : Fin N) (o : {o : Option Site // o ∈ optSet Q}) =>
          if o.1.isSome then δ * M else 1)]
        have hfactor :
            (∑ o : {o : Option Site // o ∈ optSet Q}, if o.1.isSome then δ * M else 1) =
              1 + ((Q.card : ℝ) * (β * M)) / (N : ℝ) := by
          rw [Finset.univ_eq_attach, Finset.sum_attach (optSet Q) (fun o => if o.isSome then δ * M else 1)]
          have hnot : (none : Option Site) ∉ Q.image some := by simp
          rw [Finset.sum_insert hnot, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.isSome_some,
            Finset.sum_const, nsmul_eq_mul, δ]
          ring
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hfactor]
      symm
      have h1 : ∑ Q ∈ P.powerset, (-1 : ℝ) ^ (P.card - Q.card) *
            (1 + ((Q.card : ℝ) * (β * M)) / (N : ℝ)) ^ N =
          ∑ Q ∈ P.powerset, ∑ f ∈ Fintype.piFinset (fun _ : Fin N => optSet P),
            if supp f ⊆ Q then (-1 : ℝ) ^ (P.card - Q.card) * wgt f else 0 := by
        apply Finset.sum_congr rfl; intro Q hQ
        have hQP : Q ⊆ P := Finset.mem_powerset.mp hQ
        rw [← hQ_sum Q, Finset.mul_sum, ← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext f
        simp only [Finset.mem_filter, hmem_pi_iff]
        exact ⟨fun h => ⟨Finset.Subset.trans h hQP, h⟩, fun h => h.2⟩
      rw [h1, Finset.sum_comm]
      have h2 : ∀ f ∈ Fintype.piFinset (fun _ : Fin N => optSet P),
          (∑ Q ∈ P.powerset, if supp f ⊆ Q then (-1 : ℝ) ^ (P.card - Q.card) * wgt f else 0) =
            if supp f = P then wgt f else 0 := by
        intro f hf
        have hsubP : supp f ⊆ P := (hmem_pi_iff P f).mp hf
        rw [← Finset.sum_filter, ← Finset.sum_mul,
          sum_powerset_filter_superset_neg_one_pow hsubP]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
    rw [hie_op, ← hie_scalar]
    exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun f _ => hterm_norm f)
  exact le_of_tendsto_of_tendsto hLHS_tendsto hRHS_tendsto
    (Filter.eventually_ge_atTop 1 |>.mono hbound_N)

/-- Connected-component decomposition of a finite set `S` in the `6R`-graph. -/
private noncomputable def b1Components (R : ℕ) (S : Finset Site) : Finset (Finset Site) :=
  open Classical in
  let adj : Site → Site → Prop := fun u v => u ∈ S ∧ v ∈ S ∧ linfDist u v ≤ 6 * R
  S.image fun x => S.filter fun y => Relation.ReflTransGen adj x y

private lemma b1Components_spec (R : ℕ) (S : Finset Site) :
    IsB1ValidFamily R S (b1Components R S) ∧ (b1Components R S).biUnion id = S := by
  classical
  let adj : Site → Site → Prop := fun u v => u ∈ S ∧ v ∈ S ∧ linfDist u v ≤ 6 * R
  have hadj_symm : ∀ u v, adj u v → adj v u := fun u v ⟨hu, hv, hd⟩ =>
    ⟨hv, hu, by rw [linfDist_symm]; exact hd⟩
  have hreach_symm : ∀ u v, Relation.ReflTransGen adj u v → Relation.ReflTransGen adj v u := by
    intro u v hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (hadj_symm _ _ hbc)).trans ih
  let comp : Site → Finset Site := fun x => S.filter fun y => Relation.ReflTransGen adj x y
  have hcomp_eq : ∀ x ∈ S, ∀ y ∈ comp x, comp x = comp y := by
    intro x _ y hy
    have hxy : Relation.ReflTransGen adj x y := (Finset.mem_filter.mp hy).2
    ext z
    simp only [comp, Finset.mem_filter]
    exact ⟨fun ⟨hz, hxz⟩ => ⟨hz, (hreach_symm x y hxy).trans hxz⟩,
      fun ⟨hz, hyz⟩ => ⟨hz, hxy.trans hyz⟩⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro P hP
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hP
    have hsub : comp x ⊆ S := Finset.filter_subset _ _
    have hxC : x ∈ comp x := Finset.mem_filter.mpr ⟨hxS, Relation.ReflTransGen.refl⟩
    refine ⟨hsub, ⟨x, hxC⟩, fun A B hAne hBne hAB hdisj => ?_⟩
    change comp x = A ∪ B at hAB
    suffices hstep : ∀ (A' B' : Finset Site), comp x = A' ∪ B' → Disjoint A' B' →
        x ∈ A' → B'.Nonempty → ∃ u ∈ A', ∃ v ∈ B', linfDist u v ≤ 6 * R by
      rcases Finset.mem_union.mp (hAB ▸ hxC) with hxA | hxB
      · exact hstep A B hAB hdisj hxA hBne
      · obtain ⟨u, huB, v, hvA, huv⟩ := hstep B A (by rw [hAB, Finset.union_comm]) hdisj.symm hxB hAne
        exact ⟨v, hvA, u, huB, by rw [linfDist_symm]; exact huv⟩
    intro A' B' hEq hD hxA' ⟨w, hwB'⟩
    have hwC : w ∈ comp x := hEq ▸ Finset.mem_union_right A' hwB'
    have hreach : Relation.ReflTransGen adj x w := (Finset.mem_filter.mp hwC).2
    have hind : ∀ {w' : Site}, Relation.ReflTransGen adj x w' → w' ∈ B' →
        ∃ u ∈ A', ∃ v ∈ B', linfDist u v ≤ 6 * R := by
      intro w' hr
      induction hr with
      | refl => intro hxB'; exact False.elim ((Finset.disjoint_left.mp hD) hxA' hxB')
      | @tail b c hrab hbc ih =>
        intro hcB'
        have hbC : b ∈ comp x := Finset.mem_filter.mpr ⟨hbc.1, hrab⟩
        rcases Finset.mem_union.mp (hEq ▸ hbC) with hbA' | hbB'
        · exact ⟨b, hbA', c, hcB', hbc.2.2⟩
        · exact ih hbB'
    exact hind hreach hwB'
  · intro P hP Q hQ hne
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hQ
    intro u hu v hv
    by_contra hle; push Not at hle
    have huS : u ∈ S := (Finset.mem_filter.mp hu).1
    have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
    have hxu : Relation.ReflTransGen adj x u := (Finset.mem_filter.mp hu).2
    have hyv : Relation.ReflTransGen adj y v := (Finset.mem_filter.mp hv).2
    have hxy : Relation.ReflTransGen adj x y :=
      (hxu.tail ⟨huS, hvS, hle⟩).trans (hreach_symm y v hyv)
    exact hne (hcomp_eq x hxS y (Finset.mem_filter.mpr ⟨hyS, hxy⟩))
  · ext z
    simp only [b1Components, Finset.mem_biUnion, Finset.mem_image, id]
    constructor
    · rintro ⟨_, ⟨x, _, rfl⟩, hz⟩
      exact (Finset.mem_filter.mp hz).1
    · intro hz
      exact ⟨comp z, ⟨z, hz, rfl⟩, Finset.mem_filter.mpr ⟨hz, Relation.ReflTransGen.refl⟩⟩

private lemma b1Components_of_valid {R : ℕ} {U : Finset Site} {ℱ : Finset (Finset Site)}
    (hℱ : IsB1ValidFamily R U ℱ) :
    b1Components R (ℱ.biUnion id) = ℱ := by
  classical
  let S := ℱ.biUnion id
  let adj : Site → Site → Prop := fun u v => u ∈ S ∧ v ∈ S ∧ linfDist u v ≤ 6 * R
  let comp : Site → Finset Site := fun x => S.filter fun y => Relation.ReflTransGen adj x y
  have hcomp_eq_P : ∀ P ∈ ℱ, ∀ x ∈ P, comp x = P := by
    intro P hP x hxP
    have hPsubS : P ⊆ S := fun y hy => Finset.mem_biUnion.mpr ⟨P, hP, hy⟩
    have hPclosed : ∀ u ∈ P, ∀ v ∈ S, linfDist u v ≤ 6 * R → v ∈ P := by
      intro u huP v hvS huv
      obtain ⟨Q, hQℱ, hvQ⟩ := Finset.mem_biUnion.mp hvS
      by_cases hPQ : P = Q
      · exact hPQ ▸ hvQ
      · have hlt := hℱ.2 P hP Q hQℱ hPQ u huP v hvQ
        omega
    ext y
    constructor
    · intro hy
      have hr : Relation.ReflTransGen adj x y := (Finset.mem_filter.mp hy).2
      clear hy
      induction hr with
      | refl => exact hxP
      | tail _ hbc ih => exact hPclosed _ ih _ hbc.2.1 hbc.2.2
    · intro hyP
      refine Finset.mem_filter.mpr ⟨hPsubS hyP, ?_⟩
      -- Every `y ∈ P` is reachable from `x ∈ P` inside `P` because `IsB1Connected R P`.
      by_contra hnot
      let A := P.filter fun w => Relation.ReflTransGen adj x w
      let B := P.filter fun w => ¬ Relation.ReflTransGen adj x w
      have hAne : A.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxP, Relation.ReflTransGen.refl⟩⟩
      have hBne : B.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hyP, hnot⟩⟩
      have hAB : P = A ∪ B := by
        ext w; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro w hwA hwB
        exact (Finset.mem_filter.mp hwB).2 (Finset.mem_filter.mp hwA).2
      obtain ⟨u, huA, v, hvB, huv⟩ := (hℱ.1 P hP).2.2 A B hAne hBne hAB hdisj
      have huP : u ∈ P := (Finset.mem_filter.mp huA).1
      have hvP : v ∈ P := (Finset.mem_filter.mp hvB).1
      have hru : Relation.ReflTransGen adj x u := (Finset.mem_filter.mp huA).2
      exact (Finset.mem_filter.mp hvB).2 (hru.tail ⟨hPsubS huP, hPsubS hvP, huv⟩)
  ext P
  simp only [b1Components, Finset.mem_image]
  constructor
  · rintro ⟨x, hxS, rfl⟩
    obtain ⟨Q, hQℱ, hxQ⟩ := Finset.mem_biUnion.mp hxS
    change comp x ∈ ℱ
    rw [hcomp_eq_P Q hQℱ x hxQ]
    exact hQℱ
  · intro hPℱ
    obtain ⟨x, hxP⟩ := (hℱ.1 P hPℱ).2.1
    exact ⟨x, Finset.mem_biUnion.mpr ⟨P, hPℱ, hxP⟩, hcomp_eq_P P hPℱ x hxP⟩

end DysonPolymerHelpers

/-- Symmetric Dyson expansion of `Z_U = e^{β H₀/2} e^{-β(H₀ + ∑_{x ∈ U} V_x)} e^{β H₀/2}`
for a `CommutingPerturbedSpinHam` with `lam ≤ b1Lambda0 β J R`, producing Hermitian
`2R`-supported polymer activities `K_P` satisfying all hypotheses of `b1_polymer_expansion_engine`. -/
theorem b1_dyson_polymer_activities
    {Λ : Finset Site} {d R : ℕ} {β J lam : ℝ}
    (sys : CommutingPerturbedSpinHam Λ d R J lam)
    (hβ : 0 < β) (hlam : lam ≤ b1Lambda0 β J R) :
    open Classical in
    ∃ K : Finset Site → SpinOp Λ d,
      (∀ P : Finset Site, (K P).IsHermitian) ∧
      (∀ P : Finset Site, SpinSupportedOn (P.biUnion fun x => linfBall Λ (2 * R) x) (K P)) ∧
      (∀ P : Finset Site, IsB1Connected R P →
        opNorm (K P) ≤ (b1ParamA R / 2) ^ P.card) ∧
      (∀ U : Finset Site, U ⊆ Λ →
        ∃ (Z_U : SpinOp Λ d),
          Z_U = ∑ ℱ ∈ Λ.powerset.powerset.filter (IsB1ValidFamily R U),
            (ℱ.toList.foldr (fun P acc => K P * acc) 1) ∧
          (U = Λ →
            ∃ c_scalar : ℝ, 0 < c_scalar ∧
              gibbsUnnorm β sys.H =
                (c_scalar : ℂ) •
                  (matExp (((-β / 2 : ℝ) : ℂ) • sys.H0) * Z_U *
                    matExp (((-β / 2 : ℝ) : ℂ) • sys.H0)))) := by
  classical
  -- Step 1: Extract scalar part `sys.v ∅ = c_empty • 1`.
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one sys.hd
  let σ₀ : SpinBasis Λ d := fun _ => ⟨0, hd_pos⟩
  let c_empty : ℝ := (sys.v ∅ σ₀ σ₀).re
  have hv_empty : sys.v ∅ = (c_empty : ℂ) • (1 : SpinOp Λ d) := by
    have hdiag_im : (sys.v ∅ σ₀ σ₀).im = 0 := by
      have hconj : star (sys.v ∅ σ₀ σ₀) = sys.v ∅ σ₀ σ₀ :=
        congrFun (congrFun (sys.v_herm ∅).eq σ₀) σ₀
      exact Complex.conj_eq_iff_im.mp hconj
    have hc_eq : sys.v ∅ σ₀ σ₀ = (c_empty : ℂ) := by
      apply Complex.ext
      · simp [c_empty]
      · simp [hdiag_im]
    ext σ τ
    by_cases hστ : σ = τ
    · subst hστ
      have heq := (sys.v_supp ∅).2 σ σ σ₀ σ₀
        (fun x hx => False.elim (Finset.notMem_empty _ hx))
        (fun _ _ => ⟨rfl, rfl⟩)
      simp [heq, hc_eq]
    · have hex : ∃ x : Λ, σ x ≠ τ x := by
        by_contra h; push Not at h; exact hστ (funext h)
      obtain ⟨x, hx⟩ := hex
      have h0 := (sys.v_supp ∅).1 σ τ ⟨x, Finset.notMem_empty _, hx⟩
      simp [h0, Matrix.one_apply_ne hστ]
  -- Step 2: Site-assigned perturbations `Vx x` for every `x : Site`.
  let Vx : Site → SpinOp Λ d := fun x =>
    ∑ Y ∈ Λ.powerset.filter (fun Y => ∃ hY : Y.Nonempty, Classical.choose hY = x), sys.v Y
  have hVx_herm : ∀ x : Site, (Vx x).IsHermitian := by
    intro x
    simp only [Vx, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun Y _ => (sys.v_herm Y).eq
  have hVx_supp : ∀ x : Site, SpinSupportedOn (linfBall Λ R x) (Vx x) := by
    intro x
    apply spinSupportedOn_sum
    intro Y hY
    by_cases hv0 : sys.v Y = 0
    · rw [hv0]; exact spinSupportedOn_zero _
    · apply spinSupportedOn_mono _ (sys.v_supp Y)
      obtain ⟨_, hYne, hch⟩ := Finset.mem_filter.mp hY
      have hxY : x ∈ Y := hch ▸ Classical.choose_spec hYne
      have hYsub : Y ⊆ Λ := sys.v_sub Y hv0
      have hYdiam : linfDiam Y ≤ R := sys.v_diam Y hv0
      intro y hyY
      refine Finset.mem_filter.mpr ⟨hYsub hyY, ?_⟩
      have h1 : linfDist x y ≤ Y.sup (fun z => linfDist x z) :=
        Finset.le_sup (f := fun z => linfDist x z) hyY
      have h2 : Y.sup (fun z => linfDist x z) ≤ linfDiam Y :=
        Finset.le_sup (f := fun w => Y.sup (fun z => linfDist w z)) hxY
      exact le_trans (le_trans h1 h2) hYdiam
  have hVx_norm : ∀ x : Site, opNorm (Vx x) ≤ lam := by
    intro x
    by_cases hxΛ : x ∈ Λ
    · have hsub : Λ.powerset.filter (fun Y => ∃ hY : Y.Nonempty, Classical.choose hY = x) ⊆
          Λ.powerset.filter (fun Y => x ∈ Y) := by
        intro Y hY
        obtain ⟨hYpow, hYne, hch⟩ := Finset.mem_filter.mp hY
        exact Finset.mem_filter.mpr ⟨hYpow, hch ▸ Classical.choose_spec hYne⟩
      calc opNorm (Vx x)
          ≤ ∑ Y ∈ Λ.powerset.filter (fun Y => ∃ hY : Y.Nonempty, Classical.choose hY = x), opNorm (sys.v Y) :=
            norm_sum_le _ _
        _ ≤ ∑ Y ∈ Λ.powerset.filter (fun Y => x ∈ Y), opNorm (sys.v Y) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => opNorm_nonneg _
        _ ≤ lam := sys.v_bound x hxΛ
    · have hempty : Λ.powerset.filter (fun Y => ∃ hY : Y.Nonempty, Classical.choose hY = x) = ∅ := by
        ext Y
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false]
        rintro ⟨hYsub, hYne, hch⟩
        exact hxΛ (hYsub (hch ▸ Classical.choose_spec hYne))
      simp only [Vx, hempty, Finset.sum_empty, opNorm, norm_zero]
      exact sys.hlam
  have hV_sum : sys.V = (c_empty : ℂ) • (1 : SpinOp Λ d) + ∑ x ∈ Λ, Vx x := by
    unfold CommutingPerturbedSpinHam.V
    have hsplit : Λ.powerset = insert ∅ (Λ.powerset.filter Finset.Nonempty) := by
      ext Y
      simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro hY
        by_cases hne : Y.Nonempty
        · exact Or.inr ⟨hY, hne⟩
        · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)
      · rintro (rfl | ⟨hY, _⟩)
        · exact Finset.empty_subset _
        · exact hY
    have hnot : (∅ : Finset Site) ∉ Λ.powerset.filter Finset.Nonempty := by
      simp
    rw [hsplit, Finset.sum_insert hnot, hv_empty]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := Λ.powerset.filter Finset.Nonempty) (t := Λ)
      (g := fun Y => if hY : Y.Nonempty then Classical.choose hY else (0, 0))
      (fun Y hY => by
        obtain ⟨hYsub, hYne⟩ := Finset.mem_filter.mp hY
        simp only [dif_pos hYne]
        exact (Finset.mem_powerset.mp hYsub) (Classical.choose_spec hYne))]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext Y
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hYsub, hYne⟩, hEq⟩
      simp only [dif_pos hYne] at hEq
      exact ⟨hYsub, hYne, hEq⟩
    · rintro ⟨hYsub, hYne, hEq⟩
      exact ⟨⟨hYsub, hYne⟩, by simp only [dif_pos hYne]; exact hEq⟩
  -- Step 3: Local decomposition of `sys.H0` around any subset `A : Finset Site`.
  let VU : Finset Site → SpinOp Λ d := fun A => ∑ x ∈ A, Vx x
  let H0_loc : Finset Site → SpinOp Λ d := fun A =>
    ∑ Y ∈ Λ.powerset.filter (fun Y => ¬ Disjoint Y (A.biUnion fun x => linfBall Λ R x)), sys.h Y
  let H0_far : Finset Site → SpinOp Λ d := fun A =>
    ∑ Y ∈ Λ.powerset.filter (fun Y => Disjoint Y (A.biUnion fun x => linfBall Λ R x)), sys.h Y
  have hH0_herm : sys.H0.IsHermitian := by
    simp only [CommutingPerturbedSpinHam.H0, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun Y _ => (sys.h_herm Y).eq
  have hVU_herm : ∀ A : Finset Site, (VU A).IsHermitian := by
    intro A
    simp only [VU, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun x _ => (hVx_herm x).eq
  have hH0_split : ∀ A : Finset Site, sys.H0 = H0_loc A + H0_far A := by
    intro A
    simp only [CommutingPerturbedSpinHam.H0, H0_loc, H0_far]
    exact (Finset.sum_filter_add_sum_filter_not Λ.powerset _ sys.h).symm.trans (add_comm _ _)
  have hH0_loc_far_comm : ∀ A : Finset Site, H0_loc A * H0_far A = H0_far A * H0_loc A := by
    intro A
    simp only [H0_loc, H0_far, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro Y₁ _
    apply Finset.sum_congr rfl; intro Y₂ _
    exact sys.h_comm Y₁ Y₂
  have hVU_supp1 : ∀ A : Finset Site,
      SpinSupportedOn (A.biUnion fun x => linfBall Λ R x) (VU A) := by
    intro A
    apply spinSupportedOn_sum
    intro x hxA
    exact spinSupportedOn_mono (Finset.subset_biUnion_of_mem _ hxA) (hVx_supp x)
  have hH0_far_comm_VU : ∀ A : Finset Site, H0_far A * VU A = VU A * H0_far A := by
    intro A
    simp only [H0_far, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro Y hY
    exact spinSupportedOn_comm (sys.h_supp Y) (hVU_supp1 A) (Finset.mem_filter.mp hY).2
  have hH0_loc_supp : ∀ A : Finset Site,
      SpinSupportedOn (A.biUnion fun x => linfBall Λ (2 * R) x) (H0_loc A) := by
    intro A
    apply spinSupportedOn_sum
    intro Y hY
    by_cases hh0 : sys.h Y = 0
    · rw [hh0]; exact spinSupportedOn_zero _
    · apply spinSupportedOn_mono _ (sys.h_supp Y)
      have hnd := (Finset.mem_filter.mp hY).2
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨z, hzY, hzbi⟩ := hnd
      obtain ⟨x, hxA, hzball⟩ := Finset.mem_biUnion.mp hzbi
      have hxz : linfDist x z ≤ R := (Finset.mem_filter.mp hzball).2
      have hYsub : Y ⊆ Λ := sys.h_sub Y hh0
      have hYdiam : linfDiam Y ≤ R := sys.h_diam Y hh0
      intro y hyY
      refine Finset.mem_biUnion.mpr ⟨x, hxA, Finset.mem_filter.mpr ⟨hYsub hyY, ?_⟩⟩
      have hzy : linfDist z y ≤ R := by
        have h1 : linfDist z y ≤ Y.sup (fun w => linfDist z w) := Finset.le_sup (f := fun w => linfDist z w) hyY
        have h2 : Y.sup (fun w => linfDist z w) ≤ linfDiam Y :=
          Finset.le_sup (f := fun u => Y.sup (fun w => linfDist u w)) hzY
        exact le_trans (le_trans h1 h2) hYdiam
      have htri := linfDist_triangle x z y
      omega
  have hVU_supp2 : ∀ A : Finset Site,
      SpinSupportedOn (A.biUnion fun x => linfBall Λ (2 * R) x) (VU A) := by
    intro A
    apply spinSupportedOn_mono _ (hVU_supp1 A)
    intro y hy
    obtain ⟨x, hxA, hyball⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨hyΛ, hxy⟩ := Finset.mem_filter.mp hyball
    exact Finset.mem_biUnion.mpr ⟨x, hxA, Finset.mem_filter.mpr ⟨hyΛ, by omega⟩⟩
  -- Step 4: Dressed single-site perturbations `Wx x t` and norm bound `M`.
  let Wx : Site → ℝ → SpinOp Λ d := fun x t =>
    matExp ((t : ℂ) • sys.H0) * Vx x * matExp ((-t : ℂ) • sys.H0)
  have hWx_loc : ∀ (x : Site) (t : ℝ),
      Wx x t = matExp ((t : ℂ) • H0_loc {x}) * Vx x * matExp ((-t : ℂ) • H0_loc {x}) := by
    intro x t
    have hcomm_f : H0_loc {x} * H0_far {x} = H0_far {x} * H0_loc {x} := hH0_loc_far_comm {x}
    have hexp_t : matExp ((t : ℂ) • sys.H0) =
        matExp ((t : ℂ) • H0_loc {x}) * matExp ((t : ℂ) • H0_far {x}) := by
      rw [hH0_split {x}, smul_add]
      exact matExp_add_of_commute (matExp_smul_comm_of_comm _ _ hcomm_f)
    have hexp_nt : matExp ((-t : ℂ) • sys.H0) =
        matExp ((-t : ℂ) • H0_far {x}) * matExp ((-t : ℂ) • H0_loc {x}) := by
      rw [hH0_split {x}, smul_add, add_comm]
      exact matExp_add_of_commute (matExp_smul_comm_of_comm _ _ hcomm_f.symm)
    have hfar_Vx : H0_far {x} * Vx x = Vx x * H0_far {x} := by
      simpa [VU] using hH0_far_comm_VU {x}
    have hexp_far_Vx : matExp ((t : ℂ) • H0_far {x}) * Vx x = Vx x * matExp ((t : ℂ) • H0_far {x}) := by
      have hpow : ∀ k : ℕ, (((t : ℂ) • H0_far {x}) ^ k) * Vx x = Vx x * (((t : ℂ) • H0_far {x}) ^ k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Matrix.mul_assoc, Matrix.smul_mul, hfar_Vx, ← Matrix.mul_smul,
            ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
      have h1 := (continuous_mul_const (Vx x)).tendsto _ |>.comp (matExp_tendsto_partialSums ((t : ℂ) • H0_far {x}))
      have h2 := (continuous_const_mul (Vx x)).tendsto _ |>.comp (matExp_tendsto_partialSums ((t : ℂ) • H0_far {x}))
      have heq : (fun N => (∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹) • ((t : ℂ) • H0_far {x}) ^ k) * Vx x) =
          (fun N => Vx x * ∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹) • ((t : ℂ) • H0_far {x}) ^ k) := by
        funext N
        simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hpow]
      change Filter.Tendsto (fun N => (∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹) • ((t : ℂ) • H0_far {x}) ^ k) * Vx x) _ _ at h1
      change Filter.Tendsto (fun N => Vx x * ∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹) • ((t : ℂ) • H0_far {x}) ^ k) _ _ at h2
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    have hcancel : matExp ((t : ℂ) • H0_far {x}) * matExp ((-t : ℂ) • H0_far {x}) = 1 := by
      rw [← matExp_smul_add]; simp [matExp, NormedSpace.exp_zero]
    simp only [Wx, hexp_t, hexp_nt, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (matExp ((t : ℂ) • H0_far {x})) (Vx x), hexp_far_Vx,
      Matrix.mul_assoc (Vx x), ← Matrix.mul_assoc (matExp ((t : ℂ) • H0_far {x})), hcancel,
      Matrix.one_mul]
  have hH0_loc_singleton_norm : ∀ x : Site,
      opNorm (H0_loc {x}) ≤ ((2 * R + 1 : ℕ) : ℝ) ^ 2 * J := by
    intro x
    let F := Λ.powerset.filter (fun Y => ¬ Disjoint Y (({x} : Finset Site).biUnion fun u => linfBall Λ R u))
    have hFsub : F ⊆ (linfBall Λ R x).biUnion (fun z => Λ.powerset.filter (fun Y => z ∈ Y)) := by
      intro Y hY
      obtain ⟨hYpow, hnd⟩ := Finset.mem_filter.mp hY
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨z, hzY, hzbi⟩ := hnd
      have hzball : z ∈ linfBall Λ R x := by simpa using hzbi
      exact Finset.mem_biUnion.mpr ⟨z, hzball, Finset.mem_filter.mpr ⟨hYpow, hzY⟩⟩
    calc opNorm (H0_loc {x})
        ≤ ∑ Y ∈ F, opNorm (sys.h Y) := norm_sum_le _ _
      _ ≤ ∑ Y ∈ (linfBall Λ R x).biUnion (fun z => Λ.powerset.filter (fun Y => z ∈ Y)), opNorm (sys.h Y) :=
          Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ => opNorm_nonneg _
      _ ≤ ∑ z ∈ linfBall Λ R x, ∑ Y ∈ Λ.powerset.filter (fun Y => z ∈ Y), opNorm (sys.h Y) :=
          finset_sum_biUnion_le_of_nonneg _ _ _ fun _ => opNorm_nonneg _
      _ ≤ ∑ _z ∈ linfBall Λ R x, J := by
          apply Finset.sum_le_sum; intro z hz
          exact sys.h_bound z (Finset.mem_filter.mp hz).1
      _ = ((linfBall Λ R x).card : ℝ) * J := by simp
      _ ≤ ((2 * R + 1 : ℕ) : ℝ) ^ 2 * J :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_linfBall_le Λ R x) sys.hJ
  let M : ℝ := lam * Real.exp (β * J * ((2 * R + 1 : ℕ) : ℝ) ^ 2)
  have hM_nn : 0 ≤ M := by
    have := sys.hlam; positivity
  have hWx_norm : ∀ (x : Site) (t : ℝ), |t| ≤ β / 2 → opNorm (Wx x t) ≤ M := by
    intro x t ht
    rw [hWx_loc x t]
    have hnorm_t : opNorm ((t : ℂ) • H0_loc {x}) ≤ (β / 2) * (((2 * R + 1 : ℕ) : ℝ) ^ 2 * J) := by
      change ‖(t : ℂ) • H0_loc {x}‖ ≤ _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul ht (hH0_loc_singleton_norm x) (opNorm_nonneg _) (by linarith)
    have hnorm_nt : opNorm ((-t : ℂ) • H0_loc {x}) ≤ (β / 2) * (((2 * R + 1 : ℕ) : ℝ) ^ 2 * J) := by
      change ‖-(t : ℂ) • H0_loc {x}‖ ≤ _
      rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul ht (hH0_loc_singleton_norm x) (opNorm_nonneg _) (by linarith)
    calc opNorm (matExp ((t : ℂ) • H0_loc {x}) * Vx x * matExp ((-t : ℂ) • H0_loc {x}))
        ≤ opNorm (matExp ((t : ℂ) • H0_loc {x}) * Vx x) * opNorm (matExp ((-t : ℂ) • H0_loc {x})) :=
          opNorm_mul_le _ _
      _ ≤ (opNorm (matExp ((t : ℂ) • H0_loc {x})) * opNorm (Vx x)) * opNorm (matExp ((-t : ℂ) • H0_loc {x})) :=
          mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
      _ ≤ (Real.exp ((β / 2) * (((2 * R + 1 : ℕ) : ℝ) ^ 2 * J)) * lam) *
            Real.exp ((β / 2) * (((2 * R + 1 : ℕ) : ℝ) ^ 2 * J)) := by
          apply mul_le_mul
          · exact mul_le_mul (le_trans (opNorm_matExp_le _) (Real.exp_le_exp.mpr hnorm_t))
              (hVx_norm x) (opNorm_nonneg _) (Real.exp_pos _).le
          · exact le_trans (opNorm_matExp_le _) (Real.exp_le_exp.mpr hnorm_nt)
          · exact opNorm_nonneg _
          · exact mul_nonneg (Real.exp_pos _).le sys.hlam
      _ = M := by
          simp only [M]
          have hexp2 : Real.exp ((β / 2) * (((2 * R + 1 : ℕ) : ℝ) ^ 2 * J)) *
              Real.exp ((β / 2) * (((2 * R + 1 : ℕ) : ℝ) ^ 2 * J)) =
              Real.exp (β * J * ((2 * R + 1 : ℕ) : ℝ) ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [mul_right_comm, hexp2, mul_comm]
  have hMβ_exp : Real.exp (β * M) - 1 ≤ b1ParamA R / 2 := by
    have h1 : β * M ≤ Real.log (1 + b1ParamA R / 2) := by
      have hlam' : lam ≤ β⁻¹ * Real.exp (-β * J * ((2 * R + 1 : ℕ) : ℝ) ^ 2) *
          Real.log (1 + b1ParamA R / 2) := hlam
      have hmul := mul_le_mul_of_nonneg_left hlam'
        (mul_nonneg hβ.le (Real.exp_pos (β * J * ((2 * R + 1 : ℕ) : ℝ) ^ 2)).le)
      have hL : β * Real.exp (β * J * ((2 * R + 1 : ℕ) : ℝ) ^ 2) * lam = β * M := by
        simp only [M]; ring
      have hR : β * Real.exp (β * J * ((2 * R + 1 : ℕ) : ℝ) ^ 2) *
          (β⁻¹ * Real.exp (-β * J * ((2 * R + 1 : ℕ) : ℝ) ^ 2) * Real.log (1 + b1ParamA R / 2)) =
          Real.log (1 + b1ParamA R / 2) := by
        have hβne : β ≠ 0 := hβ.ne'
        have hexp_c : Real.exp (β * J * ((2 * R + 1 : ℕ) : ℝ) ^ 2) *
            Real.exp (-β * J * ((2 * R + 1 : ℕ) : ℝ) ^ 2) = 1 := by
          rw [← Real.exp_add]; simp
        calc β * Real.exp (β * J * ((2 * R + 1 : ℕ) : ℝ) ^ 2) *
              (β⁻¹ * Real.exp (-β * J * ((2 * R + 1 : ℕ) : ℝ) ^ 2) * Real.log (1 + b1ParamA R / 2))
            = (β * β⁻¹) * (Real.exp (β * J * ((2 * R + 1 : ℕ) : ℝ) ^ 2) *
                Real.exp (-β * J * ((2 * R + 1 : ℕ) : ℝ) ^ 2)) * Real.log (1 + b1ParamA R / 2) := by ring
          _ = Real.log (1 + b1ParamA R / 2) := by rw [mul_inv_cancel₀ hβne, hexp_c, one_mul, one_mul]
      linarith
    have ha_pos := b1ParamA_pos R
    have h2 : Real.exp (β * M) ≤ 1 + b1ParamA R / 2 := by
      calc Real.exp (β * M) ≤ Real.exp (Real.log (1 + b1ParamA R / 2)) := Real.exp_le_exp.mpr h1
        _ = 1 + b1ParamA R / 2 := Real.exp_log (by linarith)
    linarith
  -- Step 5: Symmetric Dyson operator `Z U` and its locality, Hermiticity, and `6R`-factorization.
  let Z : Finset Site → SpinOp Λ d := fun U =>
    matExp (((β / 2 : ℝ) : ℂ) • sys.H0) *
      matExp ((-β : ℂ) • (sys.H0 + VU U)) *
      matExp (((β / 2 : ℝ) : ℂ) • sys.H0)
  have hZ_loc : ∀ U : Finset Site,
      Z U = matExp (((β / 2 : ℝ) : ℂ) • H0_loc U) *
        matExp ((-β : ℂ) • (H0_loc U + VU U)) *
        matExp (((β / 2 : ℝ) : ℂ) • H0_loc U) := by
    intro U
    have hcf1 : H0_loc U * H0_far U = H0_far U * H0_loc U := hH0_loc_far_comm U
    have hcf2 : H0_far U * VU U = VU U * H0_far U := hH0_far_comm_VU U
    have hcf3 : (H0_loc U + VU U) * H0_far U = H0_far U * (H0_loc U + VU U) := by
      rw [Matrix.add_mul, Matrix.mul_add, hcf1, hcf2]
    have hE1 : matExp (((β / 2 : ℝ) : ℂ) • sys.H0) =
        matExp (((β / 2 : ℝ) : ℂ) • H0_loc U) * matExp (((β / 2 : ℝ) : ℂ) • H0_far U) := by
      rw [hH0_split U, smul_add]
      exact matExp_add_of_commute (matExp_smul_comm_of_comm _ _ hcf1)
    have hE2 : matExp (((β / 2 : ℝ) : ℂ) • sys.H0) =
        matExp (((β / 2 : ℝ) : ℂ) • H0_far U) * matExp (((β / 2 : ℝ) : ℂ) • H0_loc U) := by
      rw [hH0_split U, smul_add, add_comm]
      exact matExp_add_of_commute (matExp_smul_comm_of_comm _ _ hcf1.symm)
    have hE3 : matExp ((-β : ℂ) • (sys.H0 + VU U)) =
        matExp ((-β : ℂ) • H0_far U) * matExp ((-β : ℂ) • (H0_loc U + VU U)) := by
      have heq : sys.H0 + VU U = H0_far U + (H0_loc U + VU U) := by rw [hH0_split U]; abel
      rw [heq, smul_add]
      exact matExp_add_of_commute (matExp_smul_comm_of_comm _ _ hcf3.symm)
    have hcomm_exp : matExp (((β / 2 : ℝ) : ℂ) • H0_far U) * matExp ((-β : ℂ) • (H0_loc U + VU U)) =
        matExp ((-β : ℂ) • (H0_loc U + VU U)) * matExp (((β / 2 : ℝ) : ℂ) • H0_far U) :=
      matExp_comm_of_comm (matExp_smul_comm_of_comm _ _ hcf3.symm)
    have hcancel : matExp (((β / 2 : ℝ) : ℂ) • H0_far U) * matExp ((-β : ℂ) • H0_far U) *
        matExp (((β / 2 : ℝ) : ℂ) • H0_far U) = 1 := by
      rw [← matExp_smul_add, ← matExp_smul_add]
      have h0 : (((β / 2 : ℝ) : ℂ) + (-β : ℂ) + ((β / 2 : ℝ) : ℂ)) = 0 := by push_cast; ring
      rw [h0, zero_smul]; exact NormedSpace.exp_zero
    calc Z U
        = matExp (((β / 2 : ℝ) : ℂ) • H0_loc U) * matExp (((β / 2 : ℝ) : ℂ) • H0_far U) *
          (matExp ((-β : ℂ) • H0_far U) * matExp ((-β : ℂ) • (H0_loc U + VU U))) *
          (matExp (((β / 2 : ℝ) : ℂ) • H0_far U) * matExp (((β / 2 : ℝ) : ℂ) • H0_loc U)) := by
            simp only [Z]; rw [← hE1, ← hE3, ← hE2]
      _ = matExp (((β / 2 : ℝ) : ℂ) • H0_loc U) *
            ((matExp (((β / 2 : ℝ) : ℂ) • H0_far U) * matExp ((-β : ℂ) • H0_far U)) *
              (matExp ((-β : ℂ) • (H0_loc U + VU U)) * matExp (((β / 2 : ℝ) : ℂ) • H0_far U))) *
            matExp (((β / 2 : ℝ) : ℂ) • H0_loc U) := by simp only [Matrix.mul_assoc]
      _ = matExp (((β / 2 : ℝ) : ℂ) • H0_loc U) *
            ((matExp (((β / 2 : ℝ) : ℂ) • H0_far U) * matExp ((-β : ℂ) • H0_far U) *
              matExp (((β / 2 : ℝ) : ℂ) • H0_far U)) * matExp ((-β : ℂ) • (H0_loc U + VU U))) *
            matExp (((β / 2 : ℝ) : ℂ) • H0_loc U) := by
          rw [← hcomm_exp]; simp only [Matrix.mul_assoc]
      _ = matExp (((β / 2 : ℝ) : ℂ) • H0_loc U) * matExp ((-β : ℂ) • (H0_loc U + VU U)) *
            matExp (((β / 2 : ℝ) : ℂ) • H0_loc U) := by
          rw [hcancel, Matrix.one_mul]
  have hZ_herm : ∀ U : Finset Site, (Z U).IsHermitian := by
    intro U
    have h1 := matExp_isHermitian_of_real_smul hH0_herm (β / 2)
    have h2 : (matExp ((-β : ℂ) • (sys.H0 + VU U))).IsHermitian := by
      have := matExp_isHermitian_of_real_smul (hH0_herm.add (hVU_herm U)) (-β)
      simpa using this
    simp only [Z, Matrix.IsHermitian, Matrix.conjTranspose_mul, h1.eq, h2.eq, Matrix.mul_assoc]
  have hZ_supp : ∀ U : Finset Site,
      SpinSupportedOn (U.biUnion fun x => linfBall Λ (2 * R) x) (Z U) := by
    intro U
    rw [hZ_loc U]
    exact spinSupportedOn_mul
      (spinSupportedOn_mul (spinSupportedOn_matExp (spinSupportedOn_smul _ (hH0_loc_supp U)))
        (spinSupportedOn_matExp (spinSupportedOn_smul _ (spinSupportedOn_add (hH0_loc_supp U) (hVU_supp2 U)))))
      (spinSupportedOn_matExp (spinSupportedOn_smul _ (hH0_loc_supp U)))
  have hZ_factor : ∀ A B : Finset Site, B1Compatible R A B → Z (A ∪ B) = Z A * Z B := by
    intro A B hcomp
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      have h := hcomp x hxA x hxB
      simp [linfDist_self] at h
    have hdisj_S : Disjoint (A.biUnion fun x => linfBall Λ (2 * R) x)
        (B.biUnion fun x => linfBall Λ (2 * R) x) := by
      rw [Finset.disjoint_left]
      intro w hwA hwB
      obtain ⟨x, hxA, hwx⟩ := Finset.mem_biUnion.mp hwA
      obtain ⟨y, hyB, hwy⟩ := Finset.mem_biUnion.mp hwB
      have h1 : linfDist x w ≤ 2 * R := (Finset.mem_filter.mp hwx).2
      have h2 : linfDist y w ≤ 2 * R := (Finset.mem_filter.mp hwy).2
      have h3 : linfDist x y ≤ linfDist x w + linfDist w y := linfDist_triangle x w y
      rw [linfDist_symm w y] at h3
      have h4 := hcomp x hxA y hyB
      omega
    have hVU_union : VU (A ∪ B) = VU A + VU B := Finset.sum_union hdisjAB
    have hH0_loc_union : H0_loc (A ∪ B) = H0_loc A + H0_loc B := by
      let FA := Λ.powerset.filter (fun Y => ¬ Disjoint Y (A.biUnion fun x => linfBall Λ R x))
      let FB := Λ.powerset.filter (fun Y => ¬ Disjoint Y (B.biUnion fun x => linfBall Λ R x))
      have hFAB : Λ.powerset.filter (fun Y => ¬ Disjoint Y ((A ∪ B).biUnion fun x => linfBall Λ R x)) = FA ∪ FB := by
        ext Y
        simp only [FA, FB, Finset.mem_union, Finset.mem_filter]
        rw [Finset.union_biUnion, Finset.disjoint_union_right, not_and_or]
        tauto
      have hinter_zero : ∑ Y ∈ FA ∩ FB, sys.h Y = 0 := by
        apply Finset.sum_eq_zero
        intro Y hY
        by_contra hh0
        obtain ⟨hYA, hYB⟩ := Finset.mem_inter.mp hY
        have hndA := (Finset.mem_filter.mp hYA).2
        have hndB := (Finset.mem_filter.mp hYB).2
        rw [Finset.not_disjoint_iff] at hndA hndB
        obtain ⟨u, huY, huA⟩ := hndA
        obtain ⟨v, hvY, hvB⟩ := hndB
        obtain ⟨x, hxA, hux⟩ := Finset.mem_biUnion.mp huA
        obtain ⟨y, hyB, hvy⟩ := Finset.mem_biUnion.mp hvB
        have h1 : linfDist x u ≤ R := (Finset.mem_filter.mp hux).2
        have h2 : linfDist y v ≤ R := (Finset.mem_filter.mp hvy).2
        have hYdiam : linfDiam Y ≤ R := sys.h_diam Y hh0
        have h3 : linfDist u v ≤ R := by
          have ha : linfDist u v ≤ Y.sup (fun w => linfDist u w) := Finset.le_sup (f := fun w => linfDist u w) hvY
          have hb : Y.sup (fun w => linfDist u w) ≤ linfDiam Y :=
            Finset.le_sup (f := fun t => Y.sup (fun w => linfDist t w)) huY
          exact le_trans (le_trans ha hb) hYdiam
        have ht1 := linfDist_triangle x u v
        have ht2 := linfDist_triangle x v y
        rw [linfDist_symm v y] at ht2
        have h4 := hcomp x hxA y hyB
        omega
      have hunion := Finset.sum_union_inter (s₁ := FA) (s₂ := FB) (f := sys.h)
      rw [hinter_zero, add_zero] at hunion
      simpa only [H0_loc, hFAB] using hunion
    have hcomm_AB : ∀ (X Y : SpinOp Λ d),
        SpinSupportedOn (A.biUnion fun x => linfBall Λ (2 * R) x) X →
        SpinSupportedOn (B.biUnion fun x => linfBall Λ (2 * R) x) Y →
        X * Y = Y * X :=
      fun X Y hX hY => spinSupportedOn_comm hX hY hdisj_S
    have hEA := spinSupportedOn_matExp (spinSupportedOn_smul (((β / 2 : ℝ) : ℂ)) (hH0_loc_supp A))
    have hEB := spinSupportedOn_matExp (spinSupportedOn_smul (((β / 2 : ℝ) : ℂ)) (hH0_loc_supp B))
    have hMA := spinSupportedOn_matExp (spinSupportedOn_smul (-β : ℂ) (spinSupportedOn_add (hH0_loc_supp A) (hVU_supp2 A)))
    have hMB := spinSupportedOn_matExp (spinSupportedOn_smul (-β : ℂ) (spinSupportedOn_add (hH0_loc_supp B) (hVU_supp2 B)))
    have hH0_exp : matExp (((β / 2 : ℝ) : ℂ) • H0_loc (A ∪ B)) =
        matExp (((β / 2 : ℝ) : ℂ) • H0_loc A) * matExp (((β / 2 : ℝ) : ℂ) • H0_loc B) := by
      rw [hH0_loc_union, smul_add]
      exact matExp_add_of_commute (hcomm_AB _ _
        (spinSupportedOn_smul _ (hH0_loc_supp A)) (spinSupportedOn_smul _ (hH0_loc_supp B)))
    have hM_exp : matExp ((-β : ℂ) • (H0_loc (A ∪ B) + VU (A ∪ B))) =
        matExp ((-β : ℂ) • (H0_loc A + VU A)) * matExp ((-β : ℂ) • (H0_loc B + VU B)) := by
      have heq : H0_loc (A ∪ B) + VU (A ∪ B) = (H0_loc A + VU A) + (H0_loc B + VU B) := by
        rw [hH0_loc_union, hVU_union]; abel
      rw [heq, smul_add]
      exact matExp_add_of_commute (hcomm_AB _ _
        (spinSupportedOn_smul _ (spinSupportedOn_add (hH0_loc_supp A) (hVU_supp2 A)))
        (spinSupportedOn_smul _ (spinSupportedOn_add (hH0_loc_supp B) (hVU_supp2 B))))
    rw [hZ_loc (A ∪ B), hZ_loc A, hZ_loc B, hH0_exp, hM_exp]
    have hc1 := hcomm_AB _ _ hMA hEB
    have hc2 := hcomm_AB _ _ hEA hEB
    have hc3 := hcomm_AB _ _ hEA hMB
    calc matExp (((β / 2 : ℝ) : ℂ) • H0_loc A) * matExp (((β / 2 : ℝ) : ℂ) • H0_loc B) *
          (matExp ((-β : ℂ) • (H0_loc A + VU A)) * matExp ((-β : ℂ) • (H0_loc B + VU B))) *
          (matExp (((β / 2 : ℝ) : ℂ) • H0_loc A) * matExp (((β / 2 : ℝ) : ℂ) • H0_loc B))
        = matExp (((β / 2 : ℝ) : ℂ) • H0_loc A) *
            (matExp (((β / 2 : ℝ) : ℂ) • H0_loc B) * matExp ((-β : ℂ) • (H0_loc A + VU A))) *
            (matExp ((-β : ℂ) • (H0_loc B + VU B)) * matExp (((β / 2 : ℝ) : ℂ) • H0_loc A)) *
            matExp (((β / 2 : ℝ) : ℂ) • H0_loc B) := by simp only [Matrix.mul_assoc]
      _ = matExp (((β / 2 : ℝ) : ℂ) • H0_loc A) *
            (matExp ((-β : ℂ) • (H0_loc A + VU A)) * matExp (((β / 2 : ℝ) : ℂ) • H0_loc B)) *
            (matExp (((β / 2 : ℝ) : ℂ) • H0_loc A) * matExp ((-β : ℂ) • (H0_loc B + VU B))) *
            matExp (((β / 2 : ℝ) : ℂ) • H0_loc B) := by rw [← hc1, ← hc3]
      _ = matExp (((β / 2 : ℝ) : ℂ) • H0_loc A) * matExp ((-β : ℂ) • (H0_loc A + VU A)) *
            (matExp (((β / 2 : ℝ) : ℂ) • H0_loc B) * matExp (((β / 2 : ℝ) : ℂ) • H0_loc A)) *
            matExp ((-β : ℂ) • (H0_loc B + VU B)) * matExp (((β / 2 : ℝ) : ℂ) • H0_loc B) := by
          simp only [Matrix.mul_assoc]
      _ = matExp (((β / 2 : ℝ) : ℂ) • H0_loc A) * matExp ((-β : ℂ) • (H0_loc A + VU A)) *
            matExp (((β / 2 : ℝ) : ℂ) • H0_loc A) *
            (matExp (((β / 2 : ℝ) : ℂ) • H0_loc B) * matExp ((-β : ℂ) • (H0_loc B + VU B)) *
              matExp (((β / 2 : ℝ) : ℂ) • H0_loc B)) := by
          rw [← hc2]; simp only [Matrix.mul_assoc]
  -- Step 6: Inclusion-exclusion activities `K' P` and `K P`.
  let K' : Finset Site → SpinOp Λ d := fun P =>
    ∑ Q ∈ P.powerset, (-1 : ℂ) ^ (P.card - Q.card) • Z Q
  let K : Finset Site → SpinOp Λ d := fun P => if P.Nonempty then K' P else 0
  have hK_herm : ∀ P : Finset Site, (K P).IsHermitian := by
    intro P
    by_cases hP : P.Nonempty
    · simp only [K, if_pos hP, K', Matrix.IsHermitian, Matrix.conjTranspose_sum,
        Matrix.conjTranspose_smul]
      apply Finset.sum_congr rfl; intro Q _
      rw [(hZ_herm Q).eq]
      congr 1
      simp only [RCLike.star_def, map_pow, map_neg, map_one]
    · simp [K, if_neg hP, Matrix.isHermitian_zero]
  have hK_supp : ∀ P : Finset Site,
      SpinSupportedOn (P.biUnion fun x => linfBall Λ (2 * R) x) (K P) := by
    intro P
    by_cases hP : P.Nonempty
    · simp only [K, if_pos hP, K']
      apply spinSupportedOn_sum
      intro Q hQ
      apply spinSupportedOn_smul
      exact spinSupportedOn_mono (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.mem_powerset.mp hQ))
        (hZ_supp Q)
    · simp [K, if_neg hP, spinSupportedOn_zero]
  -- Step 7: Norm bound via modular Trotter-Euler approximation.
  have hK_norm : ∀ P : Finset Site, IsB1Connected R P →
      opNorm (K P) ≤ (b1ParamA R / 2) ^ P.card := by
    intro P hP
    simp only [K, ite_eq_left, hP.1, K']
    have hK'_le : opNorm (∑ Q ∈ P.powerset, (-1 : ℂ) ^ (P.card - Q.card) • Z Q) ≤
        (Real.exp (β * M) - 1) ^ P.card :=
      b1_trotter_ie_norm_bound sys.H0 Vx β M hβ hM_nn hWx_norm P
    have hsub_nn : 0 ≤ Real.exp (β * M) - 1 := by
      have : (1 : ℝ) ≤ Real.exp (β * M) := by
        simpa using Real.exp_le_exp.mpr (mul_nonneg hβ.le hM_nn)
      linarith
    exact le_trans hK'_le (pow_le_pow_left₀ hsub_nn hMβ_exp P.card)
  -- Step 8: Factorization of `K'` on `6R`-compatible sets and polymer expansion of `Z U`.
  have hK'_factor : ∀ A B : Finset Site, B1Compatible R A B → K' (A ∪ B) = K' A * K' B := by
    intro A B hcomp
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      have h := hcomp x hxA x hxB
      simp [linfDist_self] at h
    simp only [K']
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro ⟨Q₁, Q₂⟩ hp
      simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
      exact Finset.union_subset_union hp.1 hp.2
    · intro ⟨Q₁, Q₂⟩ hp₁ ⟨R₁, R₂⟩ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_powerset] at hp₁ hp₂
      have h1 : Q₁ = R₁ := by
        ext x
        have hx := Finset.ext_iff.mp heq x
        simp only [Finset.mem_union] at hx
        constructor
        · intro hxQ1
          rcases hx.mp (Or.inl hxQ1) with hxR1 | hxR2
          · exact hxR1
          · exact False.elim ((Finset.disjoint_left.mp hdisjAB) (hp₁.1 hxQ1) (hp₂.2 hxR2))
        · intro hxR1
          rcases hx.mpr (Or.inl hxR1) with hxQ1 | hxQ2
          · exact hxQ1
          · exact False.elim ((Finset.disjoint_left.mp hdisjAB) (hp₂.1 hxR1) (hp₁.2 hxQ2))
      have h2 : Q₂ = R₂ := by
        ext x
        have hx := Finset.ext_iff.mp heq x
        simp only [Finset.mem_union] at hx
        constructor
        · intro hxQ2
          rcases hx.mp (Or.inr hxQ2) with hxR1 | hxR2
          · exact False.elim ((Finset.disjoint_left.mp hdisjAB) (hp₂.1 hxR1) (hp₁.2 hxQ2))
          · exact hxR2
        · intro hxR2
          rcases hx.mpr (Or.inr hxR2) with hxQ1 | hxQ2
          · exact False.elim ((Finset.disjoint_left.mp hdisjAB) (hp₁.1 hxQ1) (hp₂.2 hxR2))
          · exact hxQ2
      exact Prod.ext h1 h2
    · intro Q hQ
      have hQsub : Q ⊆ A ∪ B := Finset.mem_powerset.mp hQ
      refine ⟨⟨Q ∩ A, Q ∩ B⟩, ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_powerset]
        exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
      · ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h,
          fun hxQ => by rcases Finset.mem_union.mp (hQsub hxQ) with hA | hB <;> [exact Or.inl ⟨hxQ, hA⟩; exact Or.inr ⟨hxQ, hB⟩]⟩
    · intro ⟨Q₁, Q₂⟩ hp
      simp only [Finset.mem_product, Finset.mem_powerset] at hp
      have hdisjQ : Disjoint Q₁ Q₂ := Disjoint.mono hp.1 hp.2 hdisjAB
      have hcompQ : B1Compatible R Q₁ Q₂ := fun x hx y hy => hcomp x (hp.1 hx) y (hp.2 hy)
      rw [hZ_factor Q₁ Q₂ hcompQ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add]
      have hcardAB : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisjAB
      have hcardQ : (Q₁ ∪ Q₂).card = Q₁.card + Q₂.card := Finset.card_union_of_disjoint hdisjQ
      have h1 := Finset.card_le_card hp.1
      have h2 := Finset.card_le_card hp.2
      dsimp only
      congr 2; omega
  have hK_comm : ∀ P Q : Finset Site, B1Compatible R P Q → K P * K Q = K Q * K P := by
    intro P Q hcomp
    apply spinSupportedOn_comm (hK_supp P) (hK_supp Q)
    rw [Finset.disjoint_left]
    intro w hwP hwQ
    obtain ⟨x, hxP, hwx⟩ := Finset.mem_biUnion.mp hwP
    obtain ⟨y, hyQ, hwy⟩ := Finset.mem_biUnion.mp hwQ
    have h1 : linfDist x w ≤ 2 * R := (Finset.mem_filter.mp hwx).2
    have h2 : linfDist y w ≤ 2 * R := (Finset.mem_filter.mp hwy).2
    have h3 : linfDist x y ≤ linfDist x w + linfDist w y := linfDist_triangle x w y
    rw [linfDist_symm w y] at h3
    have h4 := hcomp x hxP y hyQ
    omega
  have hK'_eq_prod : ∀ (U : Finset Site) (ℱ : Finset (Finset Site)),
      IsB1ValidFamily R U ℱ →
      K' (ℱ.biUnion id) = ℱ.toList.foldr (fun P acc => K P * acc) 1 := by
    intro U ℱ
    induction ℱ using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.biUnion_empty, finset_foldr_empty, K', Finset.powerset_empty,
        Finset.sum_singleton, Finset.card_empty, tsub_self, pow_zero, one_smul]
      simp only [Z, VU, Finset.sum_empty, add_zero]
      rw [← matExp_smul_add, ← matExp_smul_add]
      have h0 : (((β / 2 : ℝ) : ℂ) + (-β : ℂ) + ((β / 2 : ℝ) : ℂ)) = 0 := by push_cast; ring
      rw [h0, zero_smul]; exact NormedSpace.exp_zero
    | @insert P ℱ' hPnot ih =>
      intro hval
      have hval' : IsB1ValidFamily R U ℱ' :=
        ⟨fun Q hQ => hval.1 Q (Finset.mem_insert_of_mem hQ),
          fun Q₁ hQ₁ Q₂ hQ₂ hne => hval.2 Q₁ (Finset.mem_insert_of_mem hQ₁) Q₂ (Finset.mem_insert_of_mem hQ₂) hne⟩
      have hcomp_bi : B1Compatible R P (ℱ'.biUnion id) := by
        intro x hxP y hybi
        obtain ⟨Q, hQℱ', hyQ⟩ := Finset.mem_biUnion.mp hybi
        have hPQ : P ≠ Q := fun h => hPnot (h ▸ hQℱ')
        exact hval.2 P (Finset.mem_insert_self P ℱ') Q (Finset.mem_insert_of_mem hQℱ') hPQ x hxP y hyQ
      rw [Finset.biUnion_insert, id, hK'_factor P (ℱ'.biUnion id) hcomp_bi, ih hval']
      rw [finset_foldr_insert K hPnot]
      · have hPne : P.Nonempty := (hval.1 P (Finset.mem_insert_self P ℱ')).2.1
        simp only [K, if_pos hPne]
      · intro Q₁ hQ₁ Q₂ hQ₂
        by_cases h12 : Q₁ = Q₂
        · subst h12; rfl
        · exact hK_comm Q₁ Q₂ (hval.2 Q₁ hQ₁ Q₂ hQ₂ h12)
  refine ⟨K, hK_herm, hK_supp, hK_norm, ?_⟩
  intro U hUΛ
  refine ⟨Z U, ?_, ?_⟩
  · -- `Z U = ∑ S ∈ U.powerset, K' S = ∑ ℱ ∈ valid U, ∏_{P ∈ ℱ} K P`.
    rw [← mobius_inversion_powerset Z U]
    refine Finset.sum_bij (fun S _ => b1Components R S) ?_ ?_ ?_ ?_
    · intro S hS
      have hSU : S ⊆ U := Finset.mem_powerset.mp hS
      have hcomp := b1Components_spec R S
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun P hP => Finset.mem_powerset.mpr (Finset.Subset.trans (hcomp.1.1 P hP).1 (Finset.Subset.trans hSU hUΛ)),
        ⟨fun P hP => ⟨Finset.Subset.trans (hcomp.1.1 P hP).1 hSU, (hcomp.1.1 P hP).2⟩, hcomp.1.2⟩⟩
    · intro S₁ _ S₂ _ heq
      have h1 := (b1Components_spec R S₁).2
      have h2 := (b1Components_spec R S₂).2
      rw [← h1, ← h2, heq]
    · intro ℱ hℱ
      have hval := (Finset.mem_filter.mp hℱ).2
      refine ⟨ℱ.biUnion id, Finset.mem_powerset.mpr (Finset.biUnion_subset.mpr fun P hP => (hval.1 P hP).1),
        b1Components_of_valid hval⟩
    · intro S hS
      have hSU : S ⊆ U := Finset.mem_powerset.mp hS
      have hcomp := b1Components_spec R S
      have hval : IsB1ValidFamily R U (b1Components R S) :=
        ⟨fun P hP => ⟨Finset.Subset.trans (hcomp.1.1 P hP).1 hSU, (hcomp.1.1 P hP).2⟩, hcomp.1.2⟩
      have hprod := hK'_eq_prod U (b1Components R S) hval
      rw [hcomp.2] at hprod
      exact hprod
  · intro hUeq
    rw [hUeq]
    refine ⟨Real.exp (-β * c_empty), Real.exp_pos _, ?_⟩
    have hH_eq : sys.H = (c_empty : ℂ) • (1 : SpinOp Λ d) + (sys.H0 + VU Λ) := by
      simp only [CommutingPerturbedSpinHam.H, hV_sum, VU]
      abel
    have hgibbs : gibbsUnnorm β sys.H =
        (Real.exp (-β * c_empty) : ℂ) • matExp ((-β : ℂ) • (sys.H0 + VU Λ)) := by
      rw [gibbsUnnorm, hH_eq, smul_add]
      have hcomm1 : ((-β : ℂ) • ((c_empty : ℂ) • (1 : SpinOp Λ d))) * ((-β : ℂ) • (sys.H0 + VU Λ)) =
          ((-β : ℂ) • (sys.H0 + VU Λ)) * ((-β : ℂ) • ((c_empty : ℂ) • (1 : SpinOp Λ d))) := by
        simp only [smul_smul]
        exact matExp_smul_comm_of_comm _ _ (by simp)
      rw [matExp_add_of_commute hcomm1]
      have hsc : (-β : ℂ) • ((c_empty : ℂ) • (1 : SpinOp Λ d)) = ((-β * c_empty : ℝ) : ℂ) • (1 : SpinOp Λ d) := by
        rw [smul_smul]; congr 1; push_cast; ring
      rw [hsc, matExp_real_smul_one, Matrix.smul_mul, Matrix.one_mul]
    rw [hgibbs]
    congr 1
    simp only [Z]
    have hcancel1 : matExp (((-β / 2 : ℝ) : ℂ) • sys.H0) * matExp (((β / 2 : ℝ) : ℂ) • sys.H0) = 1 := by
      rw [← matExp_smul_add]
      have h0 : (((-β / 2 : ℝ) : ℂ) + ((β / 2 : ℝ) : ℂ)) = 0 := by push_cast; ring
      rw [h0, zero_smul]; exact NormedSpace.exp_zero
    have hcancel2 : matExp (((β / 2 : ℝ) : ℂ) • sys.H0) * matExp (((-β / 2 : ℝ) : ℂ) • sys.H0) = 1 := by
      rw [← matExp_smul_add]
      have h0 : (((β / 2 : ℝ) : ℂ) + ((-β / 2 : ℝ) : ℂ)) = 0 := by push_cast; ring
      rw [h0, zero_smul]; exact NormedSpace.exp_zero
    calc matExp ((-β : ℂ) • (sys.H0 + VU Λ))
        = 1 * matExp ((-β : ℂ) • (sys.H0 + VU Λ)) * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (matExp (((-β / 2 : ℝ) : ℂ) • sys.H0) * matExp (((β / 2 : ℝ) : ℂ) • sys.H0)) *
            matExp ((-β : ℂ) • (sys.H0 + VU Λ)) *
            (matExp (((β / 2 : ℝ) : ℂ) • sys.H0) * matExp (((-β / 2 : ℝ) : ℂ) • sys.H0)) := by
          rw [hcancel1, hcancel2]
      _ = matExp (((-β / 2 : ℝ) : ℂ) • sys.H0) *
            (matExp (((β / 2 : ℝ) : ℂ) • sys.H0) * matExp ((-β : ℂ) • (sys.H0 + VU Λ)) *
              matExp (((β / 2 : ℝ) : ℂ) • sys.H0)) *
            matExp (((-β / 2 : ℝ) : ℂ) • sys.H0) := by simp only [Matrix.mul_assoc]

end PerturbedThermalTriviality
