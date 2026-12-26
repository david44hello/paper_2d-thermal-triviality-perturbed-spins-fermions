-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PerturbedThermalTriviality.Proofs.C4_GradedKraus

/-!
# Appending a block of fermionic modes

Create an input basis vector on B after creating the core vector on D.
Anticommutation puts the parity of B on each odd Majorana action on D.
No restriction is imposed on a single leg or on its local parity.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace PerturbedThermalTriviality

namespace BlockColumns

variable {B D T : Finset Site} {k : ℕ}

def vacuum : FockBasis B k := fun _ => false

def create (x : FockBasis B k) : ClOp B k := Matrix.single x vacuum 1

def sign (x : FockBasis B k) : ℂ := parityOp x x

lemma diagonal : (parityOp : ClOp B k) = Matrix.diagonal sign := by
  ext x y
  by_cases h : x = y <;> simp [sign, parityOp, h]

lemma sign_vacuum : sign (vacuum : FockBasis B k) = 1 := by
  simp [sign, parityOp, vacuum]

lemma create_parity (x : FockBasis B k) :
    parityOp * create x * parityOp = sign x • create x := by
  ext y z
  rw [diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply]
  simp only [create, Matrix.single_apply, smul_eq_mul]
  split
  · next h =>
    obtain ⟨rfl, rfl⟩ := h
    rw [sign_vacuum, mul_one]
  · simp

lemma create_mul (X : ClOp B k) (x : FockBasis B k) :
    X * create x = ∑ y, X y x • create y := by
  ext i j
  by_cases hj : j = vacuum
  · subst j
    simp [create, Matrix.sum_apply, Matrix.single_apply]
  · simp [create, Matrix.sum_apply, Ne.symm hj, hj]

lemma move (hB : B ⊆ T) (W : ClOp T k)
    (hw : ∀ i : MajoranaIdx B k,
      W * majorana (liftMode hB i) = -(majorana (liftMode hB i) * W)) (X : ClOp B k) :
    W * embedFerm hB X = embedFerm hB (parityOp * X * parityOp) * W := by
  have hlist (l : List (MajoranaIdx B k)) :
      let Y := l.foldr (fun i R => majorana i * R) 1
      W * embedFerm hB Y = embedFerm hB (parityOp * Y * parityOp) * W := by
    induction l with
    | nil => simp [parityOp_sq_local, embedFerm_one]
    | cons i l ih =>
      let Y := l.foldr (fun j R => majorana j * R) 1
      have he : parityOp * (majorana i * Y) * parityOp =
          (-1 : ℂ) • (majorana i * (parityOp * Y * parityOp)) := by
        rw [← Matrix.mul_assoc, (parityOp_props i).2.2]
        simp only [Matrix.mul_assoc, Matrix.neg_mul, neg_one_smul]
      change W * embedFerm hB (majorana i * Y) =
        embedFerm hB (parityOp * (majorana i * Y) * parityOp) * W
      rw [he, embedFerm_smul, embedFerm_mul, embedFerm_majorana, ← Matrix.mul_assoc, hw,
        Matrix.neg_mul, Matrix.mul_assoc, ih, embedFerm_mul hB (majorana i) (parityOp * Y * parityOp), embedFerm_majorana, neg_one_smul,
        Matrix.neg_mul]
      simp only [Matrix.mul_assoc, Y]
  rw [clOp_monomial_expansion X]
  simp only [embedFerm_smul, embedFerm_sum, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  apply Finset.sum_congr rfl; intro I _
  exact congrArg (fun Z : ClOp T k => ((majoranaMonomial I)ᴴ * X).trace • Z)
    (hlist (majoranaOrderedList I))

lemma move_create (hB : B ⊆ T) (W : ClOp T k)
    (hw : ∀ i : MajoranaIdx B k,
      W * majorana (liftMode hB i) = -(majorana (liftMode hB i) * W)) (x : FockBasis B k) :
    W * embedFerm hB (create x) = sign x • (embedFerm hB (create x) * W) := by
  rw [move hB W hw, create_parity, embedFerm_smul, Matrix.smul_mul]

lemma anticomm (hB : B ⊆ T) (hD : D ⊆ T) (hd : Disjoint B D)
    (i : MajoranaIdx D k) (j : MajoranaIdx B k) :
    majorana (liftMode hD i) * majorana (liftMode hB j) =
      -(majorana (liftMode hB j) * majorana (liftMode hD i)) := by
  have hne : liftMode hD i ≠ liftMode hB j := by
    intro h
    have he : i.1.1.1 = j.1.1.1 := congrArg (fun a => a.1.1.1) h
    exact Finset.disjoint_left.mp hd j.1.1.2 (he ▸ i.1.1.2)
  have h := majorana_anticomm (liftMode hD i) (liftMode hB j)
  simp only [hne, ↓reduceIte] at h
  exact eq_neg_of_add_eq_zero_left h

noncomputable def joint (hB : B ⊆ T) (hD : D ⊆ T)
    (x : FockBasis B k) (a : FockBasis D k) :=
  embedFerm hB (create x) * embedFerm hD (create a)

noncomputable def column (hB : B ⊆ T) (hD : D ⊆ T) (a : FockBasis D k) :
    Matrix (FockBasis T k) (FockBasis B k) ℂ := fun u x => joint hB hD x a u vacuum

lemma left_action (hB : B ⊆ T) (hD : D ⊆ T) (X : ClOp B k) (a : FockBasis D k) :
    embedFerm hB X * column hB hD a = column hB hD a * X := by
  ext u x
  change (embedFerm hB X * joint hB hD x a) u vacuum = _
  rw [joint, ← Matrix.mul_assoc, ← embedFerm_mul, create_mul, embedFerm_sum, Matrix.sum_mul,
    Matrix.sum_apply]
  conv_rhs => rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro y _
  rw [embedFerm_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rfl

lemma right_action (hB : B ⊆ T) (hD : D ⊆ T) (hd : Disjoint B D)
    (i : MajoranaIdx D k) (a : FockBasis D k) :
    majorana (liftMode hD i) * column hB hD a =
      ∑ b, majorana i b a • (column hB hD b * parityOp) := by
  ext u x
  change (majorana (liftMode hD i) * joint hB hD x a) u vacuum = _
  rw [joint, ← Matrix.mul_assoc, move_create hB _ (anticomm hB hD hd i),
    Matrix.smul_mul, Matrix.mul_assoc, ← embedFerm_majorana hD i,
    ← embedFerm_mul, create_mul, embedFerm_sum, Matrix.mul_sum, Finset.smul_sum,
    Matrix.sum_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro b _
  rw [embedFerm_smul, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
    diagonal, Matrix.mul_diagonal]
  simp only [column, joint, smul_eq_mul]
  ring

lemma column_parity (hB : B ⊆ T) (hD : D ⊆ T) (a : FockBasis D k) :
    parityOp * column hB hD a = sign a • (column hB hD a * parityOp) := by
  ext u x
  change ((parityOp : ClOp T k) * joint hB hD x a) u vacuum = _
  have hp (X : ClOp T k) : (X * (parityOp : ClOp T k) : ClOp T k) u vacuum = X u vacuum := by
    rw [diagonal, Matrix.mul_diagonal, sign_vacuum, mul_one]
  rw [joint, ← Matrix.mul_assoc, move_create hB _ (fun i => (parityOp_props _).2.2),
    Matrix.smul_mul, Matrix.mul_assoc, move_create hD _ (fun i => (parityOp_props _).2.2),
    Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.smul_apply, Matrix.smul_apply, hp,
    Matrix.smul_apply, diagonal, Matrix.mul_diagonal]
  simp only [column, joint, smul_eq_mul]
  ring

lemma proj_even : IsParityEven (create (vacuum : FockBasis B k)) := by
  have hp := create_parity (vacuum : FockBasis B k)
  rw [sign_vacuum, one_smul] at hp
  have he := congrArg (fun X => X * parityOp) hp
  rwa [Matrix.mul_assoc _ parityOp, parityOp_sq_local, Matrix.mul_one] at he

lemma proj_commute (hB : B ⊆ T) (hD : D ⊆ T) (hd : Disjoint B D) (Y : ClOp D k) :
    embedFerm hB (create vacuum) * embedFerm hD Y = embedFerm hD Y * embedFerm hB (create vacuum) := by
  rw [clOp_monomial_expansion Y]
  simp only [embedFerm_smul, embedFerm_sum, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl; intro I _
  rw [embedFerm_majoranaMonomial]
  have hh (i : MajoranaIdx T k) (hi : i ∈ liftModes hD I) : i.1.1.1 ∉ B := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    exact fun h => Finset.disjoint_left.mp hd h a.1.1.2
  rw [even_supp_comm_monomial (embedFerm_isFermSupportedOn hB _)
    (embedFerm_isParityEven hB proj_even) hh]

lemma create_gram (x y : FockBasis B k) :
    (create x)ᴴ * create y = if x = y then create vacuum else 0 := by
  by_cases h : x = y
  · subst y; simp [create]
  · simp only [create, Matrix.conjTranspose_single, star_one, h, ↓reduceIte]
    exact Matrix.single_mul_single_of_ne _ _ _ _ h _

lemma vac_proj :
    create (vacuum : FockBasis B k) = ketBra (Pi.single vacuum 1) (Pi.single vacuum 1) := by
  ext x y
  by_cases hx : x = vacuum <;> by_cases hy : y = vacuum <;>
    simp [create, ketBra, hx, hy, eq_comm]

lemma gram_entry (hB : B ⊆ T) (hD : D ⊆ T) (a b : FockBasis D k) (x y : FockBasis B k) :
    ((column hB hD a)ᴴ * column hB hD b) x y =
      ((joint hB hD x a)ᴴ * joint hB hD y b) vacuum vacuum := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, column]

lemma joint_gram (hB : B ⊆ T) (hD : D ⊆ T) (hd : Disjoint B D)
    (a b : FockBasis D k) (x y : FockBasis B k) :
    (joint hB hD x a)ᴴ * joint hB hD y b =
      if x = y ∧ a = b then
        embedFerm hB (create (vacuum : FockBasis B k)) * embedFerm hD (create vacuum) else 0 := by
  rw [joint, joint, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (embedFerm hB (create x))ᴴ, ← embedFerm_conjTranspose_ba,
    ← embedFerm_conjTranspose_ba, ← embedFerm_mul hB, create_gram]
  by_cases hx : x = y
  · simp only [hx, ↓reduceIte]
    rw [← Matrix.mul_assoc, ← proj_commute hB hD hd,
      Matrix.mul_assoc, ← embedFerm_mul, create_gram]
    by_cases ha : a = b
    · simp [ha]
    · simp [ha, embedFerm]
  · simp [hx, embedFerm]

lemma gram (hB : B ⊆ T) (hD : D ⊆ T) (hd : Disjoint B D)
    (a b : FockBasis D k) :
    (column hB hD a)ᴴ * column hB hD b = if a = b then 1 else 0 := by
  ext x y
  rw [gram_entry, joint_gram hB hD hd]
  by_cases hab : a = b
  · by_cases hxy : x = y
    · subst y
      simp only [hab, and_self, ↓reduceIte, Matrix.one_apply_eq]
      rw [vac_proj, vac_proj, Matrix.mul_apply, Finset.sum_eq_single vacuum]
      · simp [embedFerm_ketBra_single_apply, vacuum]
      · intro j _ hj
        rw [embedFerm_ketBra_single_apply]
        simp [Ne.symm hj]
      · simp
    · simp [hab, hxy]
  · simp [hab]

lemma graded (hB : B ⊆ T) (hD : D ⊆ T) :
    TileKraus.GradedColumns (column (k := k) hB hD) := column_parity hB hD

/-- For fixed input indices x,y this is an operator on D. -/
noncomputable def block (hB : B ⊆ T) (hD : D ⊆ T) (X : ClOp T k)
    (x y : FockBasis B k) : ClOp D k :=
  fun a b => ((column hB hD a)ᴴ * X * column hB hD b) x y

lemma block_one (hB : B ⊆ T) (hD : D ⊆ T) (hd : Disjoint B D)
    (x y : FockBasis B k) :
    block hB hD 1 x y = ((1 : ClOp B k) x y) • (1 : ClOp D k) := by
  ext a b
  simp only [block, Matrix.mul_one, gram hB hD hd, Matrix.smul_apply, smul_eq_mul]
  by_cases h : a = b <;> simp [h, Matrix.one_apply]

lemma block_left (hB : B ⊆ T) (hD : D ⊆ T) (X : ClOp T k) (Y : ClOp B k)
    (x y : FockBasis B k) :
    block hB hD (X * embedFerm hB Y) x y = ∑ z, Y z y • block hB hD X x z := by
  ext a b
  simp only [block, Matrix.mul_assoc, left_action, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro z _
  rw [mul_comm, Matrix.mul_assoc]

lemma block_right (hB : B ⊆ T) (hD : D ⊆ T) (hd : Disjoint B D)
    (X : ClOp T k) (i : MajoranaIdx D k) (x y : FockBasis B k) :
    block hB hD (X * majorana (liftMode hD i)) x y =
      sign y • (block hB hD X x y * majorana i) := by
  ext a b
  simp only [block, Matrix.mul_assoc, right_action hB hD hd, Matrix.mul_sum,
    Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  conv_rhs => rw [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro z _
  rw [← Matrix.mul_assoc X, ← Matrix.mul_assoc, diagonal, Matrix.mul_diagonal]
  simp only [block, Matrix.mul_assoc]
  ring

lemma gamma_support {K : Finset Site} (i : MajoranaIdx D k) (hi : i.1.1.1 ∈ K) :
    IsFermSupportedOn K (majorana i) := by
  rw [show majorana i = majoranaMonomial {i} by simp [majoranaMonomial, majoranaOrderedList]]
  exact Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr
    (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))))

lemma block_word (hB : B ⊆ T) (hD : D ⊆ T) (hd : Disjoint B D)
    {K : Finset Site} (hk : K ⊆ D)
    (l : List (MajoranaIdx T k)) (hl : ∀ i ∈ l, i.1.1.1 ∈ B ∪ K)
    (X : ClOp T k) (hx : ∀ x y, IsFermSupportedOn K (block hB hD X x y)) :
    ∀ x y, IsFermSupportedOn K (block hB hD (X * l.foldr (fun i R => majorana i * R) 1) x y) := by
  induction l generalizing X with
  | nil => simpa using hx
  | cons i l ih =>
    rw [List.foldr_cons, ← Matrix.mul_assoc]
    apply ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    intro x y
    rcases Finset.mem_union.mp (hl i List.mem_cons_self) with hi | hi
    · let j : MajoranaIdx B k := ((⟨i.1.1.1, hi⟩, i.1.2), i.2)
      rw [show majorana i = embedFerm hB (majorana j) from (embedFerm_majorana hB j).symm,
        block_left]
      exact Submodule.sum_mem _ fun z _ => isFermSupportedOn_smul _ (hx x z)
    · let j : MajoranaIdx D k := ((⟨i.1.1.1, hk hi⟩, i.1.2), i.2)
      rw [show i = liftMode hD j from rfl, block_right hB hD hd]
      exact isFermSupportedOn_smul _ (isFermSupportedOn_mul_cg (hx x y) (gamma_support j hi))

/-- An operator supported on the input block plus K has every core
matrix block supported on K, including off-diagonal input indices. -/
theorem block_support (hB : B ⊆ T) (hD : D ⊆ T) (hd : Disjoint B D)
    {K : Finset Site} (hk : K ⊆ D)
    {X : ClOp T k} (hX : IsFermSupportedOn (B ∪ K) X) (x y : FockBasis B k) :
    IsFermSupportedOn K (block hB hD X x y) := by
  induction hX using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hY)
    have h (i : MajoranaIdx T k) (hi : i ∈ majoranaOrderedList I) : i.1.1.1 ∈ B ∪ K :=
      (Finset.mem_filter.mp (Finset.mem_powerset.mp hI (mol_mem.mp hi))).2
    have h1 (v w : FockBasis B k) : IsFermSupportedOn K (block hB hD 1 v w) := by
      rw [block_one hB hD hd]
      exact isFermSupportedOn_smul _ (isFermSupportedOn_one K)
    simpa only [majoranaMonomial, Matrix.one_mul] using
      block_word hB hD hd hk _ h 1 h1 x y
  | zero =>
    have hz : block hB hD 0 x y = 0 := by ext; simp [block]
    rw [hz]; exact Submodule.zero_mem _
  | add A B' _ _ ha hb =>
    have hadd : block hB hD (A + B') x y = block hB hD A x y + block hB hD B' x y := by
      ext; simp [block, Matrix.mul_add, Matrix.add_mul]
    rw [hadd]; exact isFermSupportedOn_add ha hb
  | smul c A _ ha =>
    have hc : block hB hD (c • A) x y = c • block hB hD A x y := by
      ext; simp [block, Matrix.mul_smul, Matrix.smul_mul]
    rw [hc]; exact isFermSupportedOn_smul _ ha

theorem contact_tests (hB : B ⊆ T) (hD : D ⊆ T) (hd : Disjoint B D)
    {K : Finset Site} (hk : K ⊆ D) {F₀ : ClOp T k}
    (hs : IsFermSupportedOn (B ∪ K) F₀) :
    TileKraus.TestsOn K (column hB hD) F₀ :=
  fun x y => block_support hB hD hd hk
    (isFermSupportedOn_mul_cg (isFermSupportedOn_conjTranspose hs) hs) x y

end BlockColumns

end PerturbedThermalTriviality
