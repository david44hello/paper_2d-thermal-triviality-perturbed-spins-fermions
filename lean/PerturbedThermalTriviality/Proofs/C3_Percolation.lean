-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C3_ParallelSplit
public import PerturbedThermalTriviality.Proofs.C3_Amplitude

/-!
# Conditional defect estimates

A leaf carries a real weight and a label. Validity requires nonnegative weights.
At a trial, only the second child incurs a charge. A mixture makes no charge.
Subtrees can differ, so a skipped trial needs no artificial independent coin.
All mass comparisons refer to the tree before any component cutoff.
-/

@[expose] public section

namespace PerturbedThermalTriviality

inductive DefectTree (α : Type*) where
  | leaf (label : α) (weight : ℝ)
  | mix (left right : DefectTree α)
  | trial (x : Site) (good bad : DefectTree α)

namespace DefectTree

variable {α β : Type*}

def mass : DefectTree α → ℝ
  | .leaf _ w => w
  | .mix a b => a.mass + b.mass
  | .trial _ a b => a.mass + b.mass

def Valid (p : ℝ) : DefectTree α → Prop
  | .leaf _ w => 0 ≤ w
  | .mix a b => Valid p a ∧ Valid p b
  | .trial _ a b => Valid p a ∧ Valid p b ∧ b.mass ≤ p * (a.mass + b.mass)

/-- Upper bound on the number of possible attempts at x along any history. -/
def attempts : DefectTree α → Site → ℕ
  | .leaf _ _, _ => 0
  | .mix a b, x => max (a.attempts x) (b.attempts x)
  | .trial y a b, x => max (a.attempts x) (b.attempts x) + if x = y then 1 else 0

def integrate (t : DefectTree α) (f : Finset Site → α → ℝ) : ℝ :=
  match t with
  | .leaf label w => w * f ∅ label
  | .mix a b => a.integrate f + b.integrate f
  | .trial x a b => a.integrate f + b.integrate (fun U => f (insert x U))

noncomputable def event (t : DefectTree α) (E : Finset Site → Prop) : ℝ := by
  classical
  exact t.integrate (fun U _ => if E U then 1 else 0)

lemma mass_nonneg {t : DefectTree α} {p : ℝ} (h : Valid p t) : 0 ≤ t.mass := by
  induction t with
  | leaf => exact h
  | mix a b ha hb => exact add_nonneg (ha h.1) (hb h.2)
  | trial x a b ha hb => exact add_nonneg (ha h.1) (hb h.2.1)

lemma integrate_mono {t : DefectTree α} {p : ℝ} (h : Valid p t)
    {f g : Finset Site → α → ℝ} (hfg : ∀ S a, f S a ≤ g S a) :
    t.integrate f ≤ t.integrate g := by
  induction t generalizing f g with
  | leaf u w => exact mul_le_mul_of_nonneg_left (hfg _ _) h
  | mix a b ha hb => exact add_le_add (ha h.1 hfg) (hb h.2 hfg)
  | trial x a b ha hb =>
    rw [integrate, integrate]
    exact add_le_add (ha h.1 hfg) (hb h.2.1 (fun S u => hfg (insert x S) u))

lemma integrate_sum (t : DefectTree α) (s : Finset β) (f : β → Finset Site → α → ℝ) :
    t.integrate (fun S u => ∑ i ∈ s, f i S u) = ∑ i ∈ s, t.integrate (f i) := by
  induction t generalizing f with
  | leaf a w => simp only [integrate, Finset.mul_sum]
  | mix a b ha hb => simp only [integrate, ha, hb, Finset.sum_add_distrib]
  | trial x a b ha hb =>
    simp only [integrate, Finset.sum_add_distrib, ha]
    rw [hb (fun i S u => f i (insert x S) u)]

lemma event_union {t : DefectTree α} {p : ℝ} (h : Valid p t)
    (s : Finset β) (E : β → Finset Site → Prop) :
    t.event (fun U => ∃ i ∈ s, E i U) ≤ ∑ i ∈ s, t.event (E i) := by
  classical
  let f := fun i U (_ : α) => if E i U then (1 : ℝ) else 0
  unfold event
  rw [← integrate_sum t s f]
  apply integrate_mono h
  intro U u
  have hnn : ∀ i ∈ s, 0 ≤ f i U u := by intros; unfold f; split <;> simp
  split
  · next hex =>
      obtain ⟨i, hi, he⟩ := hex
      exact le_trans (show 1 ≤ f i U u by simp [f, he]) (Finset.single_le_sum hnn hi)
  · exact Finset.sum_nonneg hnn

/-- A prescribed set of charged tiles. The factor for each tile counts its
possible witness positions, even if earlier branches skip some of them. -/
def allowance (t : DefectTree α) (p : ℝ) (S : Finset Site) : ℝ :=
  ∏ x ∈ S, ((t.attempts x : ℝ) * p)

lemma allowance_nonneg (t : DefectTree α) {p : ℝ} (hp : 0 ≤ p) (S : Finset Site) :
    0 ≤ t.allowance p S := Finset.prod_nonneg fun _ _ => by positivity

lemma allowance_mono {a b : DefectTree α} {p : ℝ} (hp : 0 ≤ p) (S : Finset Site)
    (h : ∀ x ∈ S, a.attempts x ≤ b.attempts x) :
    a.allowance p S ≤ b.allowance p S :=
  Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun x hx => mul_le_mul_of_nonneg_right (by exact_mod_cast h x hx) hp)

private lemma combine {a b t : DefectTree α} {p : ℝ} (hp : 0 ≤ p)
    (ha : Valid p a) (hb : Valid p b) (S : Finset Site)
    (hu : ∀ x ∈ S, a.attempts x ≤ t.attempts x)
    (hv : ∀ x ∈ S, b.attempts x ≤ t.attempts x) :
    a.allowance p S * a.mass + b.allowance p S * b.mass ≤
      t.allowance p S * (a.mass + b.mass) := by
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (allowance_mono hp S hu) (mass_nonneg ha))
    (mul_le_mul_of_nonneg_right (allowance_mono hp S hv) (mass_nonneg hb))

private lemma charge {a b : DefectTree α} {p : ℝ} (hp : 0 ≤ p)
    (ha : Valid p a) (hb : Valid p b) (hbad : b.mass ≤ p * (a.mass + b.mass))
    {S : Finset Site} {x : Site} (hx : x ∈ S) :
    a.allowance p S * a.mass + b.allowance p (S.erase x) * b.mass ≤
      (trial x a b).allowance p S * (a.mass + b.mass) := by
  let T := trial x a b
  let R := T.allowance p (S.erase x)
  let m := max (a.attempts x) (b.attempts x)
  have hra : a.allowance p (S.erase x) ≤ R :=
    allowance_mono hp _ fun y _ => (le_max_left _ _).trans (Nat.le_add_right _ _)
  have hrb : b.allowance p (S.erase x) ≤ R :=
    allowance_mono hp _ fun y _ => (le_max_right _ _).trans (Nat.le_add_right _ _)
  have hr : 0 ≤ R := allowance_nonneg _ hp _
  have hma := mass_nonneg ha
  have hmb := mass_nonneg hb
  have hmul (u : DefectTree α) : u.allowance p S =
      ((u.attempts x : ℝ) * p) * u.allowance p (S.erase x) :=
    (Finset.mul_prod_erase S (fun y => (u.attempts y : ℝ) * p) hx).symm
  have hm : (a.attempts x : ℝ) ≤ m := by exact_mod_cast (le_max_left _ _ : a.attempts x ≤ m)
  have he : (T.attempts x : ℝ) = (m : ℝ) + 1 := by simp [T, attempts, m]
  change _ ≤ T.allowance p S * _
  rw [hmul a, hmul T, he]
  calc
    _ ≤ ((m : ℝ) * p * R) * (a.mass + b.mass) + R * (p * (a.mass + b.mass)) :=
      add_le_add (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hm hp) hra
        (allowance_nonneg _ hp _) (by positivity)) (le_add_of_nonneg_right hmb) hma (by positivity))
        (mul_le_mul hrb hbad hmb hr)
    _ = _ := by unfold R; ring

theorem prescribed_charges {t : DefectTree α} {p : ℝ} (h : Valid p t) (hp : 0 ≤ p)
    (S : Finset Site) :
    t.event (fun U => S ⊆ U) ≤ t.allowance p S * t.mass := by
  classical
  induction t generalizing S with
  | leaf a w =>
    by_cases hs : S = ∅
    · subst S; simp [event, integrate, allowance, mass]
    · have hne : ¬ S ⊆ ∅ := fun he => hs (Finset.subset_empty.mp he)
      simpa [event, integrate, hne, mass] using
        mul_nonneg (allowance_nonneg (leaf a w) hp S) (show 0 ≤ w from h)
  | mix a b ha hb =>
    exact (add_le_add (ha h.1 S) (hb h.2 S)).trans
      (combine (t := mix a b) hp h.1 h.2 S (fun _ _ => le_max_left _ _)
        (fun _ _ => le_max_right _ _))
  | trial x a b ha hb =>
    have he : (trial x a b).event (fun U => S ⊆ U) =
        a.event (fun U => S ⊆ U) + b.event (fun U => S.erase x ⊆ U) := by
      unfold event
      rw [integrate]; congr 2
      funext U _
      by_cases h : S.erase x ⊆ U <;> simp [Finset.subset_insert_iff, h]
    rw [he, mass]
    refine (add_le_add (ha h.1 S) (hb h.2.1 (S.erase x))).trans ?_
    by_cases hx : x ∈ S
    · exact charge hp h.1 h.2.1 h.2.2 hx
    · rw [Finset.erase_eq_of_notMem hx]
      exact combine (t := trial x a b) hp h.1 h.2.1 S
        (fun _ _ => (le_max_left _ _).trans (Nat.le_add_right _ _))
        (fun _ _ => (le_max_right _ _).trans (Nat.le_add_right _ _))

end DefectTree
namespace DefectTree

variable {α : Type*}

lemma charged_set_bound {t : DefectTree α} {p : ℝ} (h : Valid p t) (hp : 0 ≤ p)
    (S : Finset Site) {m : ℕ} (hm : ∀ x ∈ S, t.attempts x ≤ m) :
    t.event (fun U => S ⊆ U) ≤ ((m : ℝ) * p) ^ S.card * t.mass := by
  refine (prescribed_charges h hp S).trans (mul_le_mul_of_nonneg_right ?_ (mass_nonneg h))
  have hmul : t.allowance p S ≤ ∏ _x ∈ S, ((m : ℝ) * p) :=
    Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun x hx => mul_le_mul_of_nonneg_right (by exact_mod_cast hm x hx) hp)
  simpa using hmul

lemma connected_insert {R : ℕ} {P : Finset Site} (hP : IsB1Connected R P)
    {x y : Site} (hx : x ∈ P) (hd : linfDist x y ≤ 6 * R) :
    IsB1Connected R (insert y P) := by
  classical
  refine ⟨Finset.insert_nonempty _ _, ?_⟩
  intro A B ha hb he hdj
  have ha' : A ⊆ insert y P := he.symm ▸ Finset.subset_union_left
  have hb' : B ⊆ insert y P := he.symm ▸ Finset.subset_union_right
  have hcov (z : Site) (hz : z ∈ P) : z ∈ A ∨ z ∈ B :=
    Finset.mem_union.mp (he ▸ Finset.mem_insert_of_mem hz)
  have hxy : y ∈ A ∨ y ∈ B := Finset.mem_union.mp (he ▸ Finset.mem_insert_self ..)
  have hcase : (A ∩ P).Nonempty → (B ∩ P).Nonempty →
      ∃ a ∈ A, ∃ b ∈ B, linfDist a b ≤ 6 * R := by
    intro h1 h2
    have hsplit : P = (A ∩ P) ∪ (B ∩ P) := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hz => (hcov z hz).imp (fun h => ⟨h, hz⟩) (fun h => ⟨h, hz⟩),
        fun h => h.elim And.right And.right⟩
    obtain ⟨a, a1, b, b1, h⟩ := hP.2 _ _ h1 h2 hsplit
      (hdj.mono Finset.inter_subset_left Finset.inter_subset_left)
    exact ⟨a, (Finset.mem_inter.mp a1).1, b, (Finset.mem_inter.mp b1).1, h⟩
  by_cases h1 : (A ∩ P).Nonempty
  · by_cases h2 : (B ∩ P).Nonempty
    · exact hcase h1 h2
    have hn : ∀ z ∈ P, z ∉ B := fun z hz hz' => h2 ⟨z, Finset.mem_inter.mpr ⟨hz', hz⟩⟩
    obtain ⟨b, hB⟩ := hb
    have hby := (Finset.mem_insert.mp (hb' hB)).resolve_right (fun h => hn b h hB)
    exact ⟨x, (hcov x hx).resolve_right (hn x hx), y, hby ▸ hB, hd⟩
  · have hn : ∀ z ∈ P, z ∉ A := fun z hz hz' => h1 ⟨z, Finset.mem_inter.mpr ⟨hz', hz⟩⟩
    obtain ⟨a, hA⟩ := ha
    have hay := (Finset.mem_insert.mp (ha' hA)).resolve_right (fun h => hn a h hA)
    exact ⟨y, hay ▸ hA, x, (hcov x hx).resolve_left (hn x hx), by rwa [linfDist_symm_b1]⟩

/-- Every sufficiently large connected set contains a connected witness of
exactly the desired size, obtained by growing a set one neighbor at a time. -/
lemma connected_witness {R : ℕ} {P : Finset Site} (hP : IsB1Connected R P)
    (s : ℕ) (hs : 1 ≤ s) (hsize : s ≤ P.card) :
    ∃ S ⊆ P, S.card = s ∧ IsB1Connected R S := by
  induction s, hs using Nat.le_induction with
  | base =>
    obtain ⟨x, hx⟩ := hP.1
    refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, Finset.card_singleton _, ⟨by simp, ?_⟩⟩
    intro A B ha hb h _
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    have ha' := Finset.mem_singleton.mp (show a ∈ ({x} : Finset Site) by
      rw [h]; exact Finset.mem_union_left _ ha)
    have hb' := Finset.mem_singleton.mp (show b ∈ ({x} : Finset Site) by
      rw [h]; exact Finset.mem_union_right _ hb)
    exact ⟨a, ha, b, hb, by simp [ha', hb', linfDist_self_b1]⟩
  | succ s hs ih =>
    obtain ⟨S, hsub, hcard, hconn⟩ := ih (by omega)
    have hdiff : (P \ S).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff_of_subset hsub]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := hP.2 S (P \ S) hconn.1 hdiff
      (Finset.union_sdiff_of_subset hsub).symm Finset.disjoint_sdiff
    obtain ⟨hyP, hyS⟩ := Finset.mem_sdiff.mp hy
    exact ⟨insert y S, Finset.insert_subset hyP hsub,
      by rw [Finset.card_insert_of_notMem hyS, hcard], connected_insert hconn hx hxy⟩

noncomputable def witnesses (Λ : Finset Site) (R s : ℕ) : Finset (Finset Site) := by
  classical
  exact Λ.powerset.filter fun S => S.card = s ∧ IsB1Connected R S

lemma witnesses_mem {Λ S : Finset Site} {R s : ℕ} :
    S ∈ witnesses Λ R s ↔ S ⊆ Λ ∧ S.card = s ∧ IsB1Connected R S := by
  classical
  simp only [witnesses, Finset.mem_filter, Finset.mem_powerset]

def branching (R : ℕ) := 4 * (12 * R + 1) ^ 2

lemma witnesses_card (Λ : Finset Site) {R s : ℕ} (hR : 1 ≤ R) (hs : 1 ≤ s) :
    ((witnesses Λ R s).card : ℝ) ≤ (Λ.card : ℝ) * (branching R : ℝ) ^ (s - 1) := by
  classical
  let rooted := fun x => Λ.powerset.filter fun P =>
    x ∈ P ∧ P.card = s ∧ IsB1Connected R P
  have hsub : witnesses Λ R s ⊆ Λ.biUnion rooted := by
    intro S hS
    obtain ⟨hS, hcard, hc⟩ := witnesses_mem.mp hS
    obtain ⟨x, hx⟩ := hc.1
    exact Finset.mem_biUnion.mpr ⟨x, hS hx, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hS, hx, hcard, hc⟩⟩
  have hc : (witnesses Λ R s).card ≤ ∑ x ∈ Λ, (rooted x).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ x ∈ Λ, ((rooted x).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _x ∈ Λ, (branching R : ℝ) ^ (s - 1) :=
      Finset.sum_le_sum fun x hx => card_connected_rooted_le Λ R s x hR hs hx
    _ = _ := by simp

end DefectTree

namespace DefectTree

variable {α : Type*}

def largeCluster (Λ : Finset Site) (R s : ℕ) (U : Finset Site) : Prop :=
  ∃ P ⊆ Λ, P ⊆ U ∧ s ≤ P.card ∧ IsB1Connected R P

lemma largeCluster_iff {Λ U : Finset Site} {R s : ℕ} (hs : 1 ≤ s) :
    largeCluster Λ R s U ↔ ∃ S ∈ witnesses Λ R s, S ⊆ U := by
  constructor
  · rintro ⟨P, hp, hu, hsize, hc⟩
    obtain ⟨S, hsub, hcard, hconn⟩ := connected_witness hc s hs hsize
    exact ⟨S, witnesses_mem.mpr ⟨hsub.trans hp, hcard, hconn⟩, hsub.trans hu⟩
  · rintro ⟨S, hS, hu⟩
    obtain ⟨hp, hcard, hc⟩ := witnesses_mem.mp hS
    exact ⟨S, hp, hu, hcard.ge, hc⟩

theorem component_tail {t : DefectTree α} {p : ℝ} (h : Valid p t) (hp : 0 ≤ p)
    (Λ : Finset Site) {R m s : ℕ} (hR : 1 ≤ R) (hs : 1 ≤ s)
    (hm : ∀ x ∈ Λ, t.attempts x ≤ m) :
    t.event (largeCluster Λ R s) ≤
      (Λ.card : ℝ) * ((branching R : ℝ) * ((m : ℝ) * p)) ^ s * t.mass := by
  let D : ℝ := (branching R : ℝ)
  have hd : 1 ≤ D := by
    have h1 : 1 ≤ branching R := by
      unfold branching
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    unfold D; exact_mod_cast h1
  have hc := (witnesses_card Λ hR hs).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (Nat.sub_le s 1)) (Nat.cast_nonneg Λ.card))
  have ht := mass_nonneg h
  have heq : largeCluster Λ R s = fun U => ∃ S ∈ witnesses Λ R s, S ⊆ U :=
    funext fun _ => propext (largeCluster_iff hs)
  rw [heq]
  refine (event_union h (witnesses Λ R s) (fun S U => S ⊆ U)).trans ?_
  calc
    _ ≤ ∑ _S ∈ witnesses Λ R s, ((m : ℝ) * p) ^ s * t.mass := by
      apply Finset.sum_le_sum; intro S hS
      obtain ⟨hsub, hcard, _⟩ := witnesses_mem.mp hS
      have hh := charged_set_bound h hp S (m := m) (fun x hx => hm x (hsub hx))
      rwa [hcard] at hh
    _ = ((witnesses Λ R s).card : ℝ) * (((m : ℝ) * p) ^ s * t.mass) := by simp
    _ ≤ (Λ.card : ℝ) * D ^ s * (((m : ℝ) * p) ^ s * t.mass) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by unfold D; rw [mul_pow (branching R : ℝ)]; ring

noncomputable def cutoff (n : ℕ) (ε : ℝ) : ℕ :=
  ⌈Real.log (100 * (n : ℝ) / ε) / Real.log 2⌉₊

lemma cutoff_estimate {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hε' : ε ≤ 1) :
    1 ≤ cutoff n ε ∧ (n : ℝ) * (1 / 2 : ℝ) ^ cutoff n ε ≤ ε / 100 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hratio : 1 < 100 * (n : ℝ) / ε := by rw [lt_div_iff₀ hε]; linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_pos hratio
  have hs : Real.log (100 * (n : ℝ) / ε) / Real.log 2 ≤ (cutoff n ε : ℝ) := Nat.le_ceil _
  have hs' : 0 < (cutoff n ε : ℝ) := lt_of_lt_of_le (div_pos hlog h2) hs
  have he := Real.exp_le_exp.mpr ((div_le_iff₀ h2).mp hs)
  rw [Real.exp_log (by linarith : 0 < 100 * (n : ℝ) / ε), Real.exp_natCast_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at he
  refine ⟨by exact_mod_cast hs', ?_⟩
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
  rw [div_le_iff₀ hε] at he
  linarith

/-- Before conditioning on retention, bad connected components have total
mass at most ε/100 of the original mass at the logarithmic cutoff. -/
theorem cutoff_mass {t : DefectTree α} {p : ℝ} (h : Valid p t) (hp : 0 ≤ p)
    (Λ : Finset Site) {R m n : ℕ} (hR : 1 ≤ R) (hn : 1 ≤ n) (hcard : Λ.card ≤ n)
    (hm : ∀ x ∈ Λ, t.attempts x ≤ m)
    (hsmall : (branching R : ℝ) * ((m : ℝ) * p) ≤ 1 / 2)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    t.event (largeCluster Λ R (cutoff n ε)) ≤ ε / 100 * t.mass := by
  obtain ⟨hs, he⟩ := cutoff_estimate hn hε hε'
  refine (component_tail h hp Λ hR hs hm).trans (mul_le_mul_of_nonneg_right
    (le_trans ?_ he) (mass_nonneg h))
  exact mul_le_mul (by exact_mod_cast hcard) (pow_le_pow_left₀ (by positivity) hsmall _)
    (by positivity) (Nat.cast_nonneg _)

/-- A retained connected set of charges and its fixed-radius neighborhood
occupy linearly many sites and have linearly bounded diameter. -/
theorem retained_size {Λ U : Finset Site} {R s : ℕ} (h : ¬ largeCluster Λ R s U)
    {P : Finset Site} (hP : P ⊆ Λ) (hu : P ⊆ U) (hc : IsB1Connected R P) :
    P.card < s ∧ linfDiam (P.biUnion (fun x => linfBall Λ (3 * R) x)) ≤ 6 * R * s ∧
    (P.biUnion (fun x => linfBall Λ (3 * R) x)).card ≤ s * (2 * (3 * R) + 1) ^ 2 := by
  have hlt : P.card < s := lt_of_not_ge fun hle => h ⟨P, hP, hu, hle, hc⟩
  refine ⟨hlt, (linfDiam_ball3_le Λ hc).trans (Nat.mul_le_mul_left _ hlt.le), ?_⟩
  calc
    _ ≤ ∑ x ∈ P, (linfBall Λ (3 * R) x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ P, (2 * (3 * R) + 1) ^ 2 :=
      Finset.sum_le_sum fun x _ => card_linfBall_le Λ (3 * R) x
    _ = P.card * (2 * (3 * R) + 1) ^ 2 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hlt.le

end DefectTree

namespace DefectTree

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A split is charged by its trace after summing all continuations.
Thinning gives this estimate by positive order, and an instrument
gives it by testing its effects on the input resource. -/
inductive Resolves (p : ℝ) : DefectTree (Matrix ι ι ℂ) → Matrix ι ι ℂ → Prop where
  | leaf {X : Matrix ι ι ℂ} (hx : X.PosSemidef) : Resolves p (.leaf X X.trace.re) X
  | mix {a b X Y} (ha : Resolves p a X) (hb : Resolves p b Y) :
      Resolves p (.mix a b) (X + Y)
  | test {a b} {X Y : Matrix ι ι ℂ} (x : Site) (hle : Y.trace.re ≤ p * (X + Y).trace.re)
      (ha : Resolves p a X) (hb : Resolves p b Y) :
      Resolves p (.trial x a b) (X + Y)

variable {p : ℝ} {t : DefectTree (Matrix ι ι ℂ)} {X : Matrix ι ι ℂ}

lemma Resolves.valid_mass (h : Resolves p t X) :
    Valid p t ∧ t.mass = X.trace.re ∧ X.PosSemidef := by
  induction h with
  | leaf hx => exact ⟨posSemidef_trace_re_nonneg hx, rfl, hx⟩
  | mix ha hb ia ib =>
    refine ⟨⟨ia.1, ib.1⟩, ?_, ia.2.2.add ib.2.2⟩
    rw [mass, ia.2.1, ib.2.1, Matrix.trace_add, Complex.add_re]
  | test x hle ha hb ia ib =>
    refine ⟨⟨ia.1, ib.1, ?_⟩, ?_, ia.2.2.add ib.2.2⟩
    · rwa [ia.2.1, ib.2.1, ← Complex.add_re, ← Matrix.trace_add]
    · rw [mass, ia.2.1, ib.2.1, Matrix.trace_add, Complex.add_re]

/-- Order comparison of the split inputs is sufficient when the two
outcomes have a common positive linear continuation. -/
lemma Resolves.split {κ : Type} [Fintype κ] [DecidableEq κ] {a b} (x : Site)
    (L : Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hL : ∀ Z, Z.PosSemidef → (L Z).PosSemidef)
    {Y N : Matrix κ κ ℂ} (hN : loewnerLe N ((p : ℂ) • (Y + N)))
    (ha : Resolves p a (L Y)) (hb : Resolves p b (L N)) :
    Resolves p (.trial x a b) (L (Y + N)) := by
  have hle : loewnerLe (L N) ((p : ℂ) • L (Y+N)) := by
    have hpos := hL _ hN
    rw [map_sub, map_smul] at hpos
    exact hpos
  rw [map_add]
  refine .test x ?_ ha hb
  have h := loewnerLe_trace_re hle
  rwa [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, map_add] at h

/-- An attempted thinning uses a relative order test. Its two continuations
may be different trees, provided both sum to the stated linear operation. -/
theorem resolves_thinning {κ : Type} [Fintype κ] [DecidableEq κ]
    {Y Y₀ : Matrix κ κ ℂ} (hy : Y.PosSemidef) (hy₀ : Y₀.PosSemidef)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hp : 2 * z ≤ p)
    (hl : loewnerLe (((1 - z : ℝ) : ℂ) • Y) Y₀)
    (hu : loewnerLe Y₀ (((1 + z : ℝ) : ℂ) • Y))
    (L : Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hL : ∀ Z, Z.PosSemidef → (L Z).PosSemidef) (x : Site)
    {a b : DefectTree (Matrix ι ι ℂ)}
    (ha : Resolves p a (L (((1 - z : ℝ) : ℂ) • Y₀)))
    (hb : Resolves p b (L (Y - ((1 - z : ℝ) : ℂ) • Y₀))) :
    Resolves p (.trial x a b) (L Y) := by
  obtain ⟨N, _, heq, hbad, _⟩ := GapTrial.local_thinning hy hy₀ hz hz' hl hu
  have hn : Y - ((1 - z : ℝ) : ℂ) • Y₀ = N := by rw [heq, add_sub_cancel_left]
  rw [hn] at hb
  have hle := loewnerLe_trans hbad (loewnerLe_smul_mono hy hp)
  rw [heq] at hle ⊢
  exact Resolves.split x L hL hle ha hb

/-- Sum of unnormalized outputs selected by their sets of charged tiles. -/
noncomputable def output : DefectTree (Matrix ι ι ℂ) → (Finset Site → Prop) → Matrix ι ι ℂ := by
  classical
  exact fun tree => DefectTree.rec
    (motive := fun _ => (Finset Site → Prop) → Matrix ι ι ℂ)
    (fun Y _ E => if E ∅ then Y else 0)
    (fun _ _ a b E => a E + b E)
    (fun x _ _ a b E => a E + b (fun S => E (insert x S))) tree

omit [DecidableEq ι] in
theorem Resolves.output_split (h : Resolves p t X) (E : Finset Site → Prop) :
    (t.output E).PosSemidef ∧ (t.output (fun S => ¬ E S)).PosSemidef ∧
    X = t.output (fun S => ¬ E S) + t.output E ∧ (t.output E).trace.re = t.event E := by
  classical
  induction h generalizing E with
  | leaf hx =>
    by_cases he : E ∅ <;> simp [output, event, integrate, he, hx, Matrix.PosSemidef.zero]
  | mix ha hb ia ib =>
    obtain ⟨ha1, ha2, ha3, ha4⟩ := ia E
    obtain ⟨hb1, hb2, hb3, hb4⟩ := ib E
    refine ⟨ha1.add hb1, ha2.add hb2, ?_, ?_⟩
    · rw [ha3, hb3]
      unfold output; dsimp only; abel
    · unfold output event at *
      simp only [integrate, Matrix.trace_add, Complex.add_re, ha4, hb4]
  | test x _ ha hb ia ib =>
    obtain ⟨ha1, ha2, ha3, ha4⟩ := ia E
    obtain ⟨hb1, hb2, hb3, hb4⟩ := ib (fun S => E (insert x S))
    refine ⟨ha1.add hb1, ha2.add hb2, ?_, ?_⟩
    · rw [ha3, hb3]
      unfold output; dsimp only; abel
    · unfold output event at *
      simp only [integrate, Matrix.trace_add, Complex.add_re, ha4, hb4]

/-- Cut off large connected components before normalizing the retained output.
The total input need only have positive trace and may be singular. -/
theorem Resolves.normalized_cutoff (h : Resolves p t X) (hp : 0 ≤ p) (ht : 0 < X.trace.re)
    (Λ : Finset Site) {R m n : ℕ} (hR : 1 ≤ R) (hn : 1 ≤ n) (hcard : Λ.card ≤ n)
    (hm : ∀ x ∈ Λ, t.attempts x ≤ m)
    (hsmall : (branching R : ℝ) * ((m : ℝ) * p) ≤ 1 / 2)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    let Y := t.output (fun U => ¬ largeCluster Λ R (cutoff n ε) U)
    0 < Y.trace.re ∧ traceNorm (Y.trace⁻¹ • Y - X.trace⁻¹ • X) ≤ ε / 50 := by
  let E := largeCluster Λ R (cutoff n ε)
  intro Y
  obtain ⟨hv, hmass, hx⟩ := h.valid_mass
  obtain ⟨hbad, hgood, heq, htr⟩ := h.output_split E
  have hloss := cutoff_mass hv hp Λ hR hn hcard hm hsmall hε hε'
  have hdiff : Y - X = -t.output E := by rw [heq]; unfold Y E; abel
  have he : traceNorm (Y - X) ≤ ε / 100 * X.trace.re := by
    rw [hdiff, CutAmplitude.traceNorm_neg, CutAmplitude.traceNorm_psd hbad, htr, ← hmass]
    exact hloss
  obtain ⟨hy, hdist⟩ := CutAmplitude.normalize_error hx hgood ht (by linarith : ε / 100 < 1) he
  exact ⟨hy, hdist.trans_eq (by ring)⟩

end DefectTree

namespace DefectTree

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

/-- A trial with two positive outcomes and a nonzero charge probability. -/
theorem split_example (x : Site) :
    ∃ (t : DefectTree (Matrix (Fin 1) (Fin 1) ℂ)) (X : Matrix (Fin 1) (Fin 1) ℂ),
      Resolves (1 / 10) t X ∧ t.mass = 10 ∧ t.event (fun U => x ∈ U) = 1 := by
  let N := (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let Y := ((9 : ℝ) : ℂ) • N
  have hn : N.PosSemidef := Matrix.PosSemidef.one
  have hy : Y.PosSemidef := hn.smul (complex_ofReal_nonneg_b1 (by norm_num))
  have hsum : Y + N = ((10 : ℝ) : ℂ) • N := by
    calc Y + N = ((9 : ℝ) : ℂ) • N + ((1 : ℝ) : ℂ) • N := by rw [Complex.ofReal_one, one_smul]
      _ = _ := by rw [← add_smul]; norm_num
  have hle : loewnerLe N (((1 / 10 : ℝ) : ℂ) • (Y + N)) := by
    rw [hsum, smul_smul, ← Complex.ofReal_mul, show (1 / 10 : ℝ) * 10 = 1 by norm_num,
      Complex.ofReal_one, one_smul]
    exact loewnerLe_refl _
  refine ⟨trial x (leaf Y Y.trace.re) (leaf N N.trace.re), Y + N, ?_, ?_, ?_⟩
  · exact Resolves.split x (LinearMap.id : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] _)
      (fun _ h => h) hle (.leaf hy) (.leaf hn)
  · norm_num [mass, N, Y, Matrix.trace_smul]
  · simp [event, integrate, N]

end DefectTree

end PerturbedThermalTriviality
