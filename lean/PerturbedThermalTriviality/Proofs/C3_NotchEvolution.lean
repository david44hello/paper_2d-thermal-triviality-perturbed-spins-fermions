-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_NotchLines
public import PerturbedThermalTriviality.Proofs.C3_RestrictedHam

/-!
# Evolution across the notches of a tile

Keep the tile inside the ambient algebra when comparing two
evolutions. An incident pair can have its other end outside the
tile. Only the Hamiltonian is restricted to the tile.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace LocalEvenFermHam

variable {Λ : Finset Site} {k r : ℕ} {J : ℝ} (K : LocalEvenFermHam Λ k r J)
  (T : Finset Site)

noncomputable def withinTile :=
  restoredHam K (Λ.powerset \ T.powerset) 0 ⟨le_rfl,zero_le_one⟩

lemma within_term (X : Finset Site) : (K.withinTile T).h X = if X ⊆ T then K.h X else 0 := by
  change restoreTerm K _ X 0 = _
  by_cases h : K.h X = 0
  · simp [restoreTerm,h]
  simp only [restoreTerm,Finset.mem_sdiff,Finset.mem_powerset,K.h_sub X h,true_and,
    Complex.ofReal_zero,zero_smul,ite_not]

lemma within_isolated : ActiveRegion.Isolated (K.withinTile T) T := by
  intro X hx
  exact Or.inl (by by_contra h; exact hx (by rw [within_term,ite_eq_right h]))

lemma within_sum (hT : T ⊆ Λ) : (K.withinTile T).H = ∑ X ∈ T.powerset, K.h X := by
  rw [H]
  simp_rw [within_term]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext X
  simp only [Finset.mem_filter,Finset.mem_powerset]
  exact ⟨And.right,fun h => ⟨h.trans hT,h⟩⟩

end LocalEvenFermHam

namespace TileGeometry.Layout

open AxisCut LegProduct Classical ActiveRegion

variable {Λ : Finset Site} {Lx Ly t g p k r N : ℕ} {J H : ℝ}
  (P : Layout Lx Ly t g p H) (u : Site) (K : LocalEvenFermHam Λ k r J)
  (hi : Isolated K (shiftedRect u Lx Ly))

noncomputable def exactFlow (z : ℝ) := timeOrderedExp ((P.path u K).generator z) 0 1

noncomputable def shortFlow (z : ℝ) (N : ℕ) := timeOrderedExp ((P.path u K).truncated z N) 0 1

lemma seed_inside (X) (hx : X ∈ (P.path u K).seeds) :
    IsFermSupportedOn (shiftedRect u Lx Ly) ((P.path u K).V X) :=
  isFermSupportedOn_mono (Finset.mem_powerset.mp (P.crossing_sub u K hx)) (K.h_supp X)

include hi in
lemma exact_inside (z : ℝ) : IsFermSupportedOn (shiftedRect u Lx Ly) (P.exactFlow u K z) ∧
    IsParityEven (P.exactFlow u K z) :=
  exact_local K (P.crossings u K) (P.path u K) (fun _ => rfl) hi (P.seed_inside u K) z 0 1

noncomputable def seedTerm (z : ℝ) (N : ℕ) (X : Finset Site) (s : ℝ) :=
  carCondExp (qbpBall Λ (center X) r N) (qbpGenerator z ((P.path u K).H s) (K.h X))

include hi in
lemma seed_local (z : ℝ) (N : ℕ) {X : Finset Site} (hx : X ∈ P.crossings u K) (s : ℝ) :
    IsFermSupportedOn (qbpBall (shiftedRect u Lx Ly) (center X) r N) (P.seedTerm u K z N X s) ∧
      IsParityEven (P.seedTerm u K z N X s) := by
  let A := P.path u K
  have he := qbpGenerator_isParityEven z (A.herm s) (A.even s) (K.h_even X)
  have hs := seed_support K (P.crossings u K) hi s z (P.seed_inside u K X hx) (K.h_even X)
  refine ⟨isFermSupportedOn_mono ?_ (EvenExpectation.localized hs he
    (qbpBall Λ (center X) r N)),(lemma_C_2_part2_carCondExp _ Λ Λ _ he).2.1⟩
  intro y hy
  obtain ⟨hb,ht⟩ := Finset.mem_inter.mp hy
  exact Finset.mem_filter.mpr ⟨ht,(Finset.mem_filter.mp hb).2⟩

include hi in
lemma short_free (hf : r + VerticalSeam.radius r N ≤ t) (z : ℝ) :
    IsFermSupportedOn (shiftedRect u Lx Ly \ P.inputs u) (P.shortFlow u K z N) := by
  refine timeOrderedExp_isFermSupportedOn ((P.path u K).continuous_truncated z N) ?_
    ((P.path u K).truncated_even z N) 0 1
  intro s
  refine Submodule.sum_mem _ fun X hx => isFermSupportedOn_mono ?_
    (P.seed_local u K hi z N hx s).1
  exact fun _ hy => Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hy).1,
    Finset.disjoint_left.mp (P.seed_free u K hf hx) hy⟩

noncomputable def assigned (X : Finset Site) : Fin p :=
  if h : ∃ i, P.interface u i X then h.choose else ⟨0,P.hp⟩

lemma assigned_crosses {X : Finset Site} (hx : X ∈ P.crossings u K) :
    P.interface u (P.assigned u X) X := by
  have h := (Finset.mem_filter.mp hx).2.2
  rw [assigned,dite_eq_left h]
  exact h.choose_spec

noncomputable def group (i : Fin p) := (P.crossings u K).filter fun X => P.assigned u X = i

noncomputable def armGenerator (z : ℝ) (N : ℕ) (i : Fin p) (s : ℝ) :=
  ∑ X ∈ P.group u K i, P.seedTerm u K z N X s

lemma arm_cont (z : ℝ) (N : ℕ) (i : Fin p) : Continuous (P.armGenerator u K z N i) := by
  refine continuous_finsetSum _ fun X _ =>
    (carCondExpCLM Λ k (qbpBall Λ (center X) r N)).continuous.comp ?_
  exact (continuous_qbpAverage z (P.path u K).cont (P.path u K).herm (K.h X)).const_smul Complex.I

include hi in
lemma arm_generator_local (hf : r + VerticalSeam.radius r N ≤ t) (z s : ℝ) :
    Local (P.arm u) (fun i => P.armGenerator u K z N i s) := by
  intro i
  have hseed (X) (hx : X ∈ P.group u K i) :
      IsFermSupportedOn (P.arm u i) (P.seedTerm u K z N X s) ∧
        IsParityEven (P.seedTerm u K z N X s) := by
    have hX : X ∈ P.crossings u K := (Finset.mem_filter.mp hx).1
    have hei : P.assigned u X = i := (Finset.mem_filter.mp hx).2
    have hcross := P.assigned_crosses u K hX
    rw [hei] at hcross
    have hs := P.seed_local u K hi z N hX s
    exact ⟨isFermSupportedOn_mono (P.seed_arm u K hf hX hcross) hs.1,hs.2⟩
  exact ⟨Submodule.sum_mem _ (fun X hx => (hseed X hx).1),
    isParityEven_sum _ _ (fun X hx => (hseed X hx).2)⟩

noncomputable def armFlow (z : ℝ) (N : ℕ) (i : Fin p) :=
  timeOrderedExp (P.armGenerator u K z N i) 0 1

include hi in
lemma arm_flow_local (hf : r + VerticalSeam.radius r N ≤ t) (z : ℝ) :
    Local (P.arm u) (P.armFlow u K z N) := by
  intro i
  have h := fun s => P.arm_generator_local u K hi hf z s i
  have hc := P.arm_cont u K z N i
  exact ⟨timeOrderedExp_isFermSupportedOn hc (fun s => (h s).1) (fun s => (h s).2) 0 1,
    timeOrderedExp_isParityEven hc (fun s => (h s).2) 0 1⟩

include hi in
theorem by_arm (hf : r + VerticalSeam.radius r N ≤ t) (z : ℝ) :
    P.shortFlow u K z N = prod (P.armFlow u K z N) (List.finRange p) := by
  let F := P.armGenerator u K z N
  have hp : (List.finRange p).Perm (Finset.univ : Finset (Fin p)).toList := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (Finset.nodup_toList _)).mpr
    simp
  have hsum : (P.path u K).truncated z N = fun s => ((List.finRange p).map (fun i => F i s)).sum := by
    funext s
    rw [(hp.map (fun i => F i s)).sum_eq,← Multiset.sum_coe,← Multiset.map_coe,Finset.coe_toList]
    exact (Finset.sum_fiberwise_of_maps_to (s := P.crossings u K) (t := Finset.univ)
      (g := P.assigned u) (fun _ _ => Finset.mem_univ _) (fun X => P.seedTerm u K z N X s)).symm
  rw [shortFlow,hsum]
  refine timeOrderedExp_list_sum_of_commute _ (List.nodup_finRange _) F
    (fun i _ => P.arm_cont u K z N i) ?_ 0 1
  intro i _ j _ hne a b
  obtain ⟨hs,he⟩ := P.arm_generator_local u K hi hf z a i
  obtain ⟨hs',he'⟩ := P.arm_generator_local u K hi hf z b j
  exact lemma_C_2_part1_disjoint_even_comm _ _ _ _ (P.arm_disjoint u i j hne) hs he hs' he'

end TileGeometry.Layout

end PerturbedThermalTriviality
