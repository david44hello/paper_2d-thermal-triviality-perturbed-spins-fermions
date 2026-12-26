-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_RowResources

/-!
# Extracting a clean neighborhood

Move exactly the incident vertical weights to the front. The remaining
vertical factors and all completed horizontal factors are spectators.
Success retains the vertical factors. Failure replaces the incident
group by one positive operator with its scalar mass.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace Staggered

variable {L H n w m k : ℕ} {J ℓ : ℝ} {P : Scale}

lemma free_insert (e : Edge n w) (F : Finset (Edge n w)) :
    (used (insert e F))ᶜ = (used F)ᶜ \ neighbors e := by
  ext u
  simp only [used,Finset.biUnion_insert,Finset.mem_compl,Finset.mem_union,Finset.mem_sdiff]
  tauto

namespace Schedule

open LegProduct

variable (S : Schedule P J ℓ L H n w m) (h : Edge n w → Fin m)
  (K : LocalEvenFermHam (openSquare L) k P.r J) (s f : Finset (Label n w m))
  (b : Large P H ℓ) (hs : Disjoint s f) (hh : Paired s h)
  (D : Finset (PairIndex n w))

noncomputable def vprod (I : Finset (PairIndex n w)) :=
  prod ((S.verticalPairs h K s f b hs hh).leaf D) I.toList

lemma vprod_local (I : Finset (PairIndex n w)) :
    LocalWeight (I.biUnion (S.region h K)) (S.vprod h K s f b hs hh D I) := by
  let T := S.verticalPairs h K s f b hs hh
  have hz := ThinScale.z_small b.lower
  exact LocalWeight.product (S.region_disjoint h K) (T.leaf_local D) I
    (fun i _ => T.leaf_pos hz.1.le (by linarith [hz.2]) D i)

lemma vprod_incident {e : Edge n w} (hd : Disjoint (neighbors e) D) :
    S.vprod h K s f b hs hh D (neighbors e) =
      (keepScalar ℓ e : ℂ) • S.touching h K s f b.lower e := by
  let T := S.verticalPairs h K s f b hs hh
  let c := 1 - (ℓ^4)⁻¹
  have he : prod (T.leaf D) (neighbors e).toList =
      prod (fun u => (c:ℂ) • S.thinPair h K s f b.lower u) (neighbors e).toList := by
    refine foldr_mul_congr_b1 _ _ _ fun u hu => ?_
    have hnot := Finset.disjoint_left.mp hd (Finset.mem_toList.mp hu)
    rw [PhysicalCuts.Pairs.leaf,ite_eq_right hnot];rfl
  change prod (T.leaf D) _ = _
  rw [he,scalar (S.thinPair h K s f b.lower) (fun _ => c)]
  simp [touching,keepScalar,c,List.map_const']

lemma vprod_split {e : Edge n w} {F : Finset (Edge n w)} (hc : Clean D F e) :
    S.vprod h K s f b hs hh D (used F)ᶜ =
      ((keepScalar ℓ e : ℂ) • S.touching h K s f b.lower e) *
      S.vprod h K s f b hs hh D (used (insert e F))ᶜ := by
  rw [← S.vprod_incident h K s f b hs hh D hc.1,free_insert]
  exact split_prod (S.region_disjoint h K)
    ((S.verticalPairs h K s f b hs hh).leaf_local D) hc.available

lemma pass_commutes {e : Edge n w} (he : e ∈ windows n w) (I : Finset (PairIndex n w)) :
    S.pass h K e * S.vprod h K s f b hs hh D I =
      S.vprod h K s f b hs hh D I * S.pass h K e := by
  apply (S.pass_local h K b e).commute (S.vprod_local h K s f b hs hh D I)
  rw [Finset.disjoint_biUnion_right]
  exact fun u _ => S.short_disjoint h K b he u

lemma unused_disjoint (e : Edge n w) (F : Finset (Edge n w)) :
    Disjoint (S.footprint h K e) ((used (insert e F))ᶜ.biUnion (S.region h K)) := by
  rw [Finset.disjoint_biUnion_right,free_insert]
  exact fun u hu => S.remote_pair h K (Finset.mem_sdiff.mp hu).2

theorem attempt {A F : Finset (Edge n w)} {Z : ClOp (openSquare L) k}
    (hz : S.Carried h K s f b D A F Z) {e : Edge n w} (he : e ∈ windows n w)
    (hne : e ∉ A) (hc : Clean D F e) :
    let V := S.vprod h K s f b hs hh D (used F)ᶜ
    let U := S.vprod h K s f b hs hh D (used (insert e F))ᶜ
    ∃ T : S.RowTest h K (ℓ^4)⁻¹ (V*Z) e,
      T.yes = V * (S.pass h K e * Z) ∧ T.no = U * (S.fail h K s f b e * Z) := by
  intro V U
  let c := keepScalar ℓ e
  have hpos : 0 ≤ c := pow_nonneg (positive_scalar b) _
  obtain ⟨ha,hf,hz'⟩ := S.carried_props h K s f b hs hh hz
  have hd := S.carried_next h K b ha hf hne hc.2
  have hu := S.vprod_local h K s f b hs hh D (used (insert e F))ᶜ
  have hsep : Disjoint (S.carried h K A F) ((used (insert e F))ᶜ.biUnion (S.region h K)) := by
    rw [Finset.disjoint_biUnion_right,free_insert]
    intro u hu
    exact S.carried_free h K b ha (Finset.mem_compl.mp (Finset.mem_sdiff.mp hu).1)
  have hdu := S.unused_disjoint h K e F
  have hx := ((hu.mul hz' hsep.symm).scale hpos).spectator
    (Finset.disjoint_union_right.mpr ⟨hdu,hd⟩)
  have heq : V * Z = S.touching h K s f b.lower e * ((c:ℂ) • (U * Z)) := by
    unfold V U c
    rw [S.vprod_split h K s f b hs hh D hc]
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨T,hy,hn⟩ := S.concrete_test h K s f b hs hh he hx heq
  refine ⟨T,?_,?_⟩
  · have hcomm : S.pass h K e * V = V * S.pass h K e := S.pass_commutes h K s f b hs hh D he _
    rw [hy,← Matrix.mul_assoc V,← hcomm,Matrix.mul_assoc,pass,Matrix.smul_mul]
  · have hcomm : S.fail h K s f b e * U = U * S.fail h K s f b e :=
      (S.fail_local h K s f b hs hh he).commute hu hdu
    rw [hn,← Matrix.mul_assoc U,← hcomm,Matrix.mul_assoc,fail,Matrix.smul_mul,Matrix.mul_smul]

/-- During the sweep, a pending window is either unvisited or was
already blocked by a genuine failure. The latter condition is monotone. -/
def RowState (l : List (Edge n w)) (I F : Finset (Edge n w)) (X : ClOp (openSquare L) k) : Prop :=
  l.Nodup ∧ l.toFinset ⊆ I ∧ I ⊆ windows n w ∧
    (∀ e ∈ I, e ∉ l → ¬Clean D F e) ∧
    ∃ Z, S.Carried h K s f b D (windows n w \ I) F Z ∧
      X = S.vprod h K s f b hs hh D (used F)ᶜ * Z

lemma first_state :
    S.RowState h K s f b hs hh D (windows n w).toList (windows n w) ∅
      (S.afterVertical h K s f b hs hh D) := by
  refine ⟨Finset.nodup_toList _, by simp, Finset.Subset.refl _,
    fun _ he hn => False.elim (hn (Finset.mem_toList.mpr he)), 1, ?_, ?_⟩
  · rw [Finset.sdiff_self]
    exact .empty
  · simp [afterVertical,vprod,used]

lemma next_state (e : Edge n w) (l : List (Edge n w)) (I F : Finset (Edge n w))
    (X : ClOp (openSquare L) k) (hX : S.RowState h K s f b hs hh D (e::l) I F X)
    (he : e ∈ windows n w) :
    S.RowState h K s f b hs hh D l I F X ∨
      ∃ T : S.RowTest h K (ℓ^4)⁻¹ X e,
        S.RowState h K s f b hs hh D l (I.erase e) F T.yes ∧
        S.RowState h K s f b hs hh D l (I.erase e) (insert e F) T.no := by
  classical
  obtain ⟨hn,hi,hwin,hskip,Z,hz,rfl⟩ := hX
  obtain ⟨hne,hn⟩ := List.nodup_cons.mp hn
  rw [List.toFinset_cons,Finset.insert_subset_iff] at hi
  obtain ⟨hei,hi⟩ := hi
  by_cases hc : Clean D F e
  · have hnew : e ∉ windows n w \ I := fun h => (Finset.mem_sdiff.mp h).2 hei
    obtain ⟨T,hy,hno⟩ := S.attempt h K s f b hs hh D hz he hnew hc
    have hsub : l.toFinset ⊆ I.erase e := by
      intro d hd
      exact Finset.mem_erase.mpr ⟨fun heq => hne (heq ▸ List.mem_toFinset.mp hd),hi hd⟩
    have hw := (Finset.erase_subset e I).trans hwin
    have heq : windows n w \ I.erase e = insert e (windows n w \ I) := by
      ext d
      simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert]
      by_cases hd : d = e
      · subst d; simp [he]
      · simp [hd]
    have hj (d) (hd : d ∈ I.erase e) (hl : d ∉ l) : ¬Clean D F d := by
      obtain ⟨hne,hd⟩ := Finset.mem_erase.mp hd
      exact hskip _ hd (by simp [hne,hl])
    refine Or.inr ⟨T,⟨hn,hsub,hw,hj,_,?_,hy⟩,⟨hn,hsub,hw,?_,_,?_,hno⟩⟩
    · rw [heq]; exact .good hz he hnew hc
    · exact fun d hd hl hcl => hj d hd hl (hcl.mono (Finset.subset_insert _ _))
    · rw [heq]; exact .bad hz he hnew hc
  · refine Or.inl ⟨hn,hi,hwin,?_,Z,hz,rfl⟩
    intro d hd hn
    by_cases he : d = e
    · exact he.symm ▸ hc
    exact hskip d hd (by simp [he,hn])

open PhysicalCuts

/-- All clean rows run the actual two-sided test. The other rows
remain in the pending product for the tile stage. -/
theorem run_rows {tiles : Finset Site} {p B : ℝ} {E : Finset Site → Prop}
    (hp : 2*(ℓ^4)⁻¹ ≤ p)
    (hend : ∀ I F Z, I ⊆ windows n w → (∀ e ∈ I, ¬Clean D F e) →
      S.Carried h K s f b D (windows n w \ I) F Z →
      Thinning tiles p B (fun _ => 5) (fun U => E (F.image rowCharge ∪ U))
        (S.pending h K s f I (S.vprod h K s f b hs hh D (used F)ᶜ * Z))) :
    Thinning tiles p B (fun _ => 6) E
      (S.downstream h K s f (S.afterVertical h K s f b hs hh D)) := by
  have hz := ThinScale.z_small b.lower
  refine S.sweep h K s f hz.1.le (by linarith [hz.2]) hp (S.RowState h K s f b hs hh D)
    (S.next_state h K s f b hs hh D) ?_ (S.first_state h K s f b hs hh D)
  rintro I F X ⟨_,_,hw,hskip,Z,hz,rfl⟩
  exact hend I F Z hw (fun e he => hskip e he (by simp)) hz

/-- The remaining work on the tile interiors, for every admissible
outcome of the two thinning stages already performed. -/
def Interiors (ε p B : ℝ) : Prop :=
  ∀ s f : Finset (Label n w m), ∀ hs : Disjoint s f, s ∪ f = Finset.univ →
    ∀ h : Edge n w → Fin m, ∀ hh : Paired s h,
    ∀ (D : Finset (PairIndex n w)) (I F : Finset (Edge n w)) (Z : ClOp (openSquare L) k),
    I ⊆ windows n w → (∀ e ∈ I, ¬Clean D F e) →
    S.Carried h K s f b D (windows n w \ I) F Z →
    Thinning (sites n w) p B (fun _ => 5)
      (fun U => ¬DefectTree.largeCluster (sites n w) 4 (DefectTree.cutoff (openSquare L).card ε)
        (D.image charge ∪ (F.image rowCharge ∪ U)))
      (S.pending h K s f I (S.vprod h K s f b hs hh D (used F)ᶜ * Z))

theorem of_interiors {ε p B : ℝ} (hp : 2*(ℓ^4)⁻¹ ≤ p)
    (ht : S.Interiors K b ε p B) : S.Later K b ε p B := by
  intro s f hs hf h hh D
  exact S.run_rows h K s f b hs hh D hp (ht s f hs hf h hh D)

end Schedule
end Staggered

open Staggered in
/-- Uniform remaining input after both families of pair trials.
The tile interior operations and the local circuit realizations are open. -/
def InteriorConstruction : Prop :=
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
            ∀ b : Schedule.Large P ⌈ℓ ^ P.degree⌉₊ ℓ,
              S.Interiors (StripCuts.scaled sys hβ) b ε (2 * max q (ℓ ^ 4)⁻¹) (C * ℓ ^ e)

open Staggered in
theorem remaining_of_interior (h : InteriorConstruction) : RemainingTrials := by
  intro k r β J hk hβ hJ
  obtain ⟨a₀,cMax,qMax,ha₀,hc,hq,h⟩ := h k r β J hk hβ hJ
  refine ⟨a₀,cMax,qMax,ha₀,hc,hq,?_⟩
  intro a c₀ q ha hc₀ hc' hq₀ hq' hqsmall hA P
  obtain ⟨e,C,ℓ₀,hC,hwork⟩ := h a c₀ q ha hc₀ hc' hq₀ hq' hqsmall hA
  refine ⟨e,C,ℓ₀,hC,?_⟩
  intro L ε sys hL hε hε' ht ℓ hℓ hbig n w m S b
  exact S.of_interiors (StripCuts.scaled sys hβ) b
    (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
    (hwork L ε sys hL hε hε' ht hℓ hbig S b)

end PerturbedThermalTriviality
