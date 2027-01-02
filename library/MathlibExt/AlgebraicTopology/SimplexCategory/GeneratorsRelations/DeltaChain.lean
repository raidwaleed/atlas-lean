/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.EpiMono

@[expose] public section

/-! # Indexed face chains for the `P_δ` normal form

`DeltaChain n m` stores a composite of `m - n` face maps `δ` with `Fin`
indices and target degrees carried definitionally in the type. `Admissible`
selects the strictly increasing normal form and `normalize` sorts an arbitrary
chain by insertion, preserving evaluation. Indexing the endpoints keeps all
`eqToHom` transports at the boundary and avoids internal `Fin.ofNat`
reconstructions. -/

namespace SimplexCategoryGenRel

open CategoryTheory

/--
Indexed face chain for the `P_δ` normal form.

`DeltaChain n m` represents a composite of `m - n` face maps `δ` from `mk n` to `mk m`. The
constructors store `Fin` indices and target degrees definitionally, eliminating internal `eqToHom`
and `Fin.ofNat`.

Insertion-sort normalization gives an admissible strictly increasing face chain.
-/
inductive DeltaChain (n : ℕ) : ℕ → Type
  | nil : DeltaChain n n
  | snoc {m : ℕ} : DeltaChain n m → Fin (m + 2) → DeltaChain n (m + 1)

namespace DeltaChain

variable {n : ℕ}

/--
Evaluation of a `DeltaChain` as a morphism `mk n ⟶ mk m` in
`SimplexCategoryGenRel`. `nil` is the identity and `snoc` composes by
the delta generator `δ`.
-/
def eval : {m : ℕ} → DeltaChain n m → (mk n ⟶ mk m)
  | _, .nil => 𝟙 (mk n)
  | _, .snoc c i => c.eval ≫ δ i

@[simp]
theorem eval_nil : (nil (n := n)).eval = 𝟙 (mk n) := rfl
@[simp, reassoc]
theorem eval_snoc {m : ℕ} (c : DeltaChain n m) (i : Fin (m + 2)) :
    (c.snoc i).eval = c.eval ≫ δ i :=
  rfl

/-- Every `DeltaChain` evaluates to a `P_δ` morphism (composite of `δ`s). -/
theorem eval_mem_P_delta {n : ℕ} {m : ℕ} (c : DeltaChain n m) : P_δ c.eval := by
  induction c with
  | nil => simpa [eval] using P_δ.id_mem (mk n)
  | snoc c i ih => simpa [eval] using P_δ.comp_mem _ _ ih (P_δ.δ i)

/--
Structural monotonicity: `n ≤ m` for any `DeltaChain n m`.
The indexed type already encodes this definitionally via construction,
but the inequality is convenient for downstream lemmas.
-/
theorem le {n m : ℕ} (c : DeltaChain n m) : n ≤ m := by
  induction c with
  | nil => exact Nat.le_refl _
  | snoc _ _ ih => exact Nat.le_succ_of_le ih

/--
Append two indexed face chains. This concatenates the underlying
composites of face maps. The equations for `nil` and `snoc` are
transparent by definition.
-/
def append {m k : ℕ} (c₁ : DeltaChain n m) (c₂ : DeltaChain m k) :
    DeltaChain n k :=
  match c₂ with
  | .nil => c₁
  | .snoc c₂' i => (c₁.append c₂').snoc i

@[simp]
theorem append_nil {m : ℕ} (c : DeltaChain n m) :
    c.append (DeltaChain.nil (n := m)) = c := rfl

@[simp]
theorem append_snoc {m k : ℕ} (c₁ : DeltaChain n m) (c₂ : DeltaChain m k)
    (i : Fin (k + 2)) :
    c₁.append (c₂.snoc i) = (c₁.append c₂).snoc i := rfl

/-- Evaluation of `append` is composition of evaluations. -/
@[reassoc]
theorem eval_append {m k : ℕ} (c₁ : DeltaChain n m) (c₂ : DeltaChain m k) :
    (c₁.append c₂).eval = c₁.eval ≫ c₂.eval := by
  induction c₂ with
  | nil => simp [append, eval]
  | snoc c₂' i ih => simp [append, eval, ih]

/--
Evaluated order-preserving map of a face chain in `SimplexCategory`.

For `c : DeltaChain n m`, this is `(toSimplexCategory.map c.eval).toOrderHom`,
viewed as an order-homomorphism `Fin (n+1) →o Fin (m+1)`.
-/
def evalOrderHom {n₁ m₁ : ℕ} (c : DeltaChain n₁ m₁) :
    Fin (n₁ + 1) →o Fin (m₁ + 1) :=
  (toSimplexCategory.map c.eval).toOrderHom

@[simp]
theorem evalOrderHom_nil {n : ℕ} :
    evalOrderHom (DeltaChain.nil (n := n)) = OrderHom.id := by
  unfold evalOrderHom
  simp [eval]

@[simp]
theorem evalOrderHom_snoc {m : ℕ} (c : DeltaChain n m) (i : Fin (m + 2)) :
    evalOrderHom (c.snoc i) =
      (Fin.succAboveOrderEmb i).toOrderHom.comp (evalOrderHom c) := by
  unfold evalOrderHom
  rw [eval_snoc, Functor.map_comp, toSimplexCategory_map_δ]
  rfl

theorem evalOrderHom_snoc_apply {m : ℕ} (c : DeltaChain n m) (i : Fin (m + 2))
    (a : Fin (n + 1)) :
    evalOrderHom (c.snoc i) a = i.succAbove (evalOrderHom c a) := by
  rw [evalOrderHom_snoc]
  rfl

theorem mem_range_evalOrderHom_snoc_iff {m : ℕ} (c : DeltaChain n m)
    (i : Fin (m + 2)) (y : Fin (m + 2)) :
    y ∈ Set.range (evalOrderHom (c.snoc i)) ↔
      ∃ x ∈ Set.range (evalOrderHom c), i.succAbove x = y := by
  simp only [Set.mem_range, evalOrderHom_snoc_apply, exists_exists_eq_and]

theorem not_mem_range_evalOrderHom_snoc {m : ℕ} (c : DeltaChain n m)
    (i : Fin (m + 2)) : i ∉ Set.range (evalOrderHom (c.snoc i)) := by
  rintro ⟨a, ha⟩
  rw [evalOrderHom_snoc_apply] at ha
  exact Fin.succAbove_ne i _ ha

/-- If `i.succAbove x = j`, then `j` lies in the range of `evalOrderHom (c.snoc i)` iff `x` lies
in the range of `evalOrderHom c`. -/
private theorem mem_range_evalOrderHom_snoc_iff_of_succAbove_eq {m : ℕ} (c : DeltaChain n m)
    (i j : Fin (m + 2)) {x : Fin (m + 1)} (hx : i.succAbove x = j) :
    j ∈ Set.range (evalOrderHom (c.snoc i)) ↔ x ∈ Set.range (evalOrderHom c) := by
  subst hx
  rw [mem_range_evalOrderHom_snoc_iff]
  exact Fin.succAbove_right_injective.mem_set_image

theorem mem_range_evalOrderHom_snoc_of_lt {m : ℕ} (c : DeltaChain n m)
    (i : Fin (m + 2)) (j : Fin (m + 2)) (h : j < i) :
    j ∈ Set.range (evalOrderHom (c.snoc i)) ↔
      (j.castPred (Fin.ne_last_of_lt (Fin.lt_of_lt_of_le h i.le_last))) ∈
        Set.range (evalOrderHom c) :=
  mem_range_evalOrderHom_snoc_iff_of_succAbove_eq c i j (Fin.succAbove_castPred_of_lt i j h)

theorem mem_range_evalOrderHom_snoc_of_gt {m : ℕ} (c : DeltaChain n m)
    (i : Fin (m + 2)) (j : Fin (m + 2)) (h : i < j) :
    j ∈ Set.range (evalOrderHom (c.snoc i)) ↔
      (j.pred (Fin.ne_zero_of_lt h)) ∈ Set.range (evalOrderHom c) :=
  mem_range_evalOrderHom_snoc_iff_of_succAbove_eq c i j (Fin.succAbove_pred_of_lt i j h)

/--
Homogeneous natural-number list of the stored face indices, in stored order.
`nil` maps to `[]` and `snoc c i` maps to `c.toNatList ++ [i.val]`.
-/
def toNatList : {m : ℕ} → DeltaChain n m → List ℕ
  | _, .nil => []
  | _, .snoc c i => c.toNatList ++ [i.val]

@[simp]
theorem toNatList_nil : (nil (n := n)).toNatList = [] :=
  rfl

@[simp]
theorem toNatList_snoc {m : ℕ} (c : DeltaChain n m) (i : Fin (m + 2)) :
    (c.snoc i).toNatList = c.toNatList ++ [i.val] :=
  rfl

/-- Length statement: `n + |toNatList c| = m`. -/
theorem toNatList_length {m : ℕ} (c : DeltaChain n m) :
    n + c.toNatList.length = m := by
  induction c with
  | nil =>
    simp [toNatList]
  | snoc c _ ih =>
    simp only [toNatList, List.length_append, List.length_singleton] at *
    omega

/-- Subtraction corollary: `|toNatList c| = m - n`. -/
theorem toNatList_length_eq {m : ℕ} (c : DeltaChain n m) :
    c.toNatList.length = m - n := by
  have h := toNatList_length c
  omega

/--
Fixed-endpoint injectivity of `toNatList`: equality of the stored natural-number lists
implies equality of the chains.
-/
theorem eq_of_toNatList_eq {m : ℕ} {c d : DeltaChain n m}
    (h : c.toNatList = d.toNatList) : c = d := by
  induction c with
  | nil =>
    cases d with
    | nil => rfl
    | snoc d' j => simpa using congrArg List.length h
  | snoc c' i ih =>
    cases d with
    | nil => simpa using congrArg List.length h
    | snoc d' j =>
      obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      obtain rfl : i = j := Fin.ext (by simpa using h2)
      rw [ih h1]

/--
Source-general existence: a `P_δ` morphism from an arbitrary source
that is known to be `mk n` is represented by a `DeltaChain n m` up to
outer `eqToHom` transports. The proof is by direct induction on the
`multiplicativeClosure` witness for `P_δ`, using `snoc` for the face
step and keeping all transports at the boundary.
-/
theorem exists_chain_of_P_delta {x y : SimplexCategoryGenRel}
    (f : x ⟶ y) (hf : P_δ f) {n : ℕ} (hx : x = mk n) :
    ∃ m, ∃ (hy : y = mk m), ∃ (c : DeltaChain n m),
      c.eval = eqToHom hx.symm ≫ f ≫ eqToHom hy := by
  induction hf generalizing n with
  | of _ hf =>
    cases hf with
    | @δ n₀ i =>
      cases hx
      refine ⟨n + 1, rfl, (DeltaChain.nil (n := n)).snoc i, ?_⟩
      simp [eval]
  | id x =>
    cases hx
    refine ⟨n, rfl, DeltaChain.nil, ?_⟩
    simp [eval]
  | comp_of f g _ hg ih =>
    cases hg with
    | @δ a i =>
      obtain ⟨m₁, hy₁, c₁, hc₁⟩ := ih hx
      cases hy₁
      simp at hc₁
      refine ⟨a + 1, rfl, c₁.snoc i, ?_⟩
      simp [eval, hc₁]

/--
Source-fixed corollary: `f : mk n ⟶ y` with `P_δ f` is a chain up to
a final target transport.
-/
theorem exists_chain_mk_of_P_delta {n : ℕ} {y : SimplexCategoryGenRel}
    (f : mk n ⟶ y) (hf : P_δ f) :
    ∃ m, ∃ (hy : y = mk m), ∃ (c : DeltaChain n m),
      c.eval = f ≫ eqToHom hy := by
  obtain ⟨m, hy, c, hc⟩ := exists_chain_of_P_delta f hf rfl
  refine ⟨m, hy, c, ?_⟩
  simpa [eqToHom_refl] using hc

/--
Canonical-target corollary: a `P_δ` morphism between canonical
simplices is exactly a chain evaluation.
-/
theorem exists_chain_mk_mk_of_P_delta {n m : ℕ}
    (f : mk n ⟶ mk m) (hf : P_δ f) :
    ∃ c : DeltaChain n m, c.eval = f := by
  obtain ⟨m', hy, c, hc⟩ := exists_chain_mk_of_P_delta f hf
  have hm : m' = m := by
    have := congrArg len hy
    simpa [mk_len] using this.symm
  subst hm
  cases hy
  exact ⟨c, by simpa [eqToHom_refl] using hc⟩

/-- Admissible face chain: indices are strictly increasing. -/
inductive Admissible {n : ℕ} : {m : ℕ} → DeltaChain n m → Prop
  | nil : Admissible (n := n) (m := n) DeltaChain.nil
  | singleton {i : Fin (n + 2)} :
      Admissible ((DeltaChain.nil (n := n)).snoc i)
  | cons {m : ℕ} {c : DeltaChain n m} {j : Fin (m + 2)} {i : Fin (m + 3)}
      (h : Admissible (c.snoc j)) (hlt : j.val < i.val) :
      Admissible ((c.snoc j).snoc i)

/-- The underlying chain of an admissible `snoc` is admissible. -/
theorem Admissible.of_snoc {n m : ℕ} {c : DeltaChain n m} {j : Fin (m + 2)}
    (h : Admissible (c.snoc j)) : Admissible c := by
  cases h with
  | singleton => exact .nil
  | cons h _ => exact h

/-- All face indices of the chain are `< b`. -/
def AllValsLt {n : ℕ} : {m : ℕ} → DeltaChain n m → ℕ → Prop
  | _, .nil, _ => True
  | _, .snoc c i, b => AllValsLt c b ∧ i.val < b

/-- All face indices of the chain are `≤ b`. -/
def AllValsLe {n : ℕ} : {m : ℕ} → DeltaChain n m → ℕ → Prop
  | _, .nil, _ => True
  | _, .snoc c i, b => AllValsLe c b ∧ i.val ≤ b

/-- Monotonicity of `AllValsLt` in the bound. -/
theorem AllValsLt_mono {n : ℕ} {m : ℕ} (c : DeltaChain n m) {b b' : ℕ}
    (h : AllValsLt c b) (hle : b ≤ b') : AllValsLt c b' := by
  induction c with
  | nil => trivial
  | snoc c₀ j ih => exact ⟨ih h.1, h.2.trans_le hle⟩

/-- Monotonicity of `AllValsLe` in the bound. -/
theorem AllValsLe_mono {n : ℕ} {m : ℕ} (c : DeltaChain n m) {b b' : ℕ}
    (h : AllValsLe c b) (hle : b ≤ b') : AllValsLe c b' := by
  induction c with
  | nil => trivial
  | snoc c₀ j ih => exact ⟨ih h.1, h.2.trans hle⟩

/-- `AllValsLt` implies `AllValsLe`. -/
theorem AllValsLt_le {n : ℕ} {m : ℕ} (c : DeltaChain n m) {b : ℕ}
    (h : AllValsLt c b) : AllValsLe c b := by
  induction c with
  | nil => trivial
  | snoc c₀ j ih => exact ⟨ih h.1, h.2.le⟩

/-- `AllValsLt` iff every member of `toNatList` is `< b`. -/
theorem AllValsLt_iff_forall_mem_lt {n : ℕ} {m : ℕ} {c : DeltaChain n m} {b : ℕ} :
    AllValsLt c b ↔ ∀ x ∈ c.toNatList, x < b := by
  induction c generalizing b with
  | nil =>
    simp [toNatList, AllValsLt]
  | snoc c i ih =>
    simp only [AllValsLt, toNatList, List.forall_mem_append, List.forall_mem_singleton, ih]

/-- `AllValsLe` iff every member of `toNatList` is `≤ b`. -/
theorem AllValsLe_iff_forall_mem_le {n : ℕ} {m : ℕ} {c : DeltaChain n m} {b : ℕ} :
    AllValsLe c b ↔ ∀ x ∈ c.toNatList, x ≤ b := by
  induction c generalizing b with
  | nil =>
    simp [toNatList, AllValsLe]
  | snoc c i ih =>
    simp only [AllValsLe, toNatList, List.forall_mem_append, List.forall_mem_singleton, ih]

/-- Forward corollary: `AllValsLt` implies all `toNatList` members `< b`. -/
theorem AllValsLt_forall_mem_lt {n : ℕ} {m : ℕ} {c : DeltaChain n m} {b : ℕ}
    (h : AllValsLt c b) : ∀ x ∈ c.toNatList, x < b :=
  (AllValsLt_iff_forall_mem_lt.mp h)

/-- Forward corollary: `AllValsLe` implies all `toNatList` members `≤ b`. -/
theorem AllValsLe_forall_mem_le {n : ℕ} {m : ℕ} {c : DeltaChain n m} {b : ℕ}
    (h : AllValsLe c b) : ∀ x ∈ c.toNatList, x ≤ b :=
  (AllValsLe_iff_forall_mem_le.mp h)

/-- Every stored index of a chain is `< m + 1`. In particular `AllValsLt c (m + 1)`. -/
theorem toNatList_allValsLt {n m : ℕ} (c : DeltaChain n m) :
    AllValsLt c (m + 1) := by
  induction c with
  | nil =>
    trivial
  | snoc c₀ j ih =>
    refine ⟨AllValsLt_mono c₀ ih (Nat.le_succ _), j.is_lt⟩

/-- Membership in `toNatList` implies `< m + 1`. -/
theorem mem_toNatList_lt {n m : ℕ} {c : DeltaChain n m} {x : ℕ}
    (hx : x ∈ c.toNatList) : x < m + 1 := by
  exact (AllValsLt_iff_forall_mem_lt.mp (toNatList_allValsLt c) x hx)

/-- An admissible `snoc` has all earlier indices `<` its last index. -/
theorem Admissible.allValsLt_of_snoc {n : ℕ} {m : ℕ} {c : DeltaChain n m}
    {j : Fin (m + 2)} (h : Admissible (c.snoc j)) :
    AllValsLt c j.val := by
  induction c with
  | nil => trivial
  | @snoc k c₀ k' ih =>
    cases h with
    | cons h₀ hlt => exact ⟨AllValsLt_mono c₀ (ih h₀) hlt.le, hlt⟩

/-- Extend an admissible chain by an index larger than a `≤` bound on its values. -/
theorem Admissible.snoc_of_le_lt {n : ℕ} {m : ℕ} {c : DeltaChain n m}
    (hc : Admissible c) {B : ℕ} (hB : AllValsLe c B) {i : Fin (m + 2)}
    (hi : B < i.val) : Admissible (c.snoc i) := by
  cases c with
  | nil => exact .singleton
  | snoc c' j => exact .cons hc (hB.2.trans_lt hi)

/-- Insert a face index into a chain, preserving semantics via the simplicial `δ` commutation. -/
def insert {n : ℕ} : {m : ℕ} → DeltaChain n m → Fin (m + 2) → DeltaChain n (m + 1)
  | _, .nil, i => DeltaChain.snoc (DeltaChain.nil (n := n)) i
  | _, .snoc (m := k) c₀ j, i =>
    if h : j.val < i.val then
      DeltaChain.snoc (DeltaChain.snoc c₀ j) i
    else
      have hi : i.val < k + 2 := by
        have hj : j.val < k + 2 := j.is_lt
        omega
      DeltaChain.snoc (insert c₀ (Fin.mk i.val hi)) (Fin.succ j)

/-- `insert` evaluates as appending `δ i` to the chain. -/
theorem insert_eval {n m : ℕ} (c : DeltaChain n m) (i : Fin (m + 2)) :
    (insert c i).eval = c.eval ≫ δ i := by
  induction c with
  | nil => rfl
  | @snoc k c₀ j ih =>
    rw [insert]
    split_ifs with hlt
    · rfl
    · rw [eval_snoc, ih, eval_snoc, Category.assoc, Category.assoc,
        δ_comp_δ (Fin.le_def.2 (not_lt.1 hlt))]
      rfl

/--
`insert` preserves a `≤` bound when the inserted index
is `≤` a strict upper bound of the chain.
-/
theorem insert_allValsLe {n : ℕ} {m : ℕ} {c : DeltaChain n m}
    (hc : Admissible c) {B : ℕ} (hB : AllValsLt c B)
    (i : Fin (m + 2)) (hi : i.val ≤ B) :
    AllValsLe (insert c i) B := by
  induction c generalizing B with
  | nil => exact ⟨trivial, hi⟩
  | @snoc k c₀ j ih =>
    rw [insert]
    split_ifs with hlt
    · exact ⟨AllValsLt_le _ hB, hi⟩
    · exact ⟨AllValsLe_mono _ (ih hc.of_snoc hc.allValsLt_of_snoc _ (not_lt.1 hlt)) hB.2.le,
        by simpa using Nat.succ_le_of_lt hB.2⟩

/-- Insertion preserves admissibility. -/
theorem insert_admissible {n : ℕ} {m : ℕ} {c : DeltaChain n m}
    (hc : Admissible c) (i : Fin (m + 2)) :
    Admissible (insert c i) := by
  induction c with
  | nil => exact .singleton
  | @snoc k c₀ j ih =>
    rw [insert]
    split_ifs with hlt
    · exact .cons hc hlt
    · exact (ih hc.of_snoc _).snoc_of_le_lt
        (insert_allValsLe hc.of_snoc hc.allValsLt_of_snoc _ (not_lt.1 hlt)) (by simp)

/-- Normalize a face chain to strictly increasing order via iterated insertion sort. -/
def normalize {n : ℕ} : {m : ℕ} → DeltaChain n m → DeltaChain n m
  | _, .nil => DeltaChain.nil
  | _, .snoc c i => (normalize c).insert i

/-- Normalization preserves evaluation. -/
theorem normalize_eval {n m : ℕ} (c : DeltaChain n m) :
    (normalize c).eval = c.eval := by
  induction c with
  | nil => rfl
  | snoc c₀ j ih =>
    simp [normalize, insert_eval, ih]

/-- Normalization produces an admissible chain. -/
theorem normalize_admissible {n m : ℕ} (c : DeltaChain n m) :
    Admissible (normalize c) := by
  induction c with
  | nil => exact .nil
  | snoc c₀ j ih => exact insert_admissible ih _

/-- Admissible chains have strictly increasing `toNatList` (pairwise `<`). -/
theorem Admissible.toNatList_pairwise_lt {n : ℕ} {m : ℕ} {c : DeltaChain n m}
    (h : Admissible c) : c.toNatList.Pairwise (· < ·) := by
  induction c with
  | nil => exact .nil
  | snoc c i ih =>
    simpa [List.pairwise_append, ih h.of_snoc] using
      AllValsLt_iff_forall_mem_lt.1 h.allValsLt_of_snoc

/--
Admissible chains: their stored indices are exactly the missing values of
the evaluated order embedding.
-/
theorem Admissible.mem_toNatList_iff_not_mem_range_evalOrderHom
    {n m : ℕ} {c : DeltaChain n m} (hc : Admissible c) (j : Fin (m + 1)) :
    j.val ∈ c.toNatList ↔ j ∉ Set.range (evalOrderHom c) := by
  induction c with
  | nil => simp
  | snoc c i ih =>
    have hlt := AllValsLt_iff_forall_mem_lt.1 hc.allValsLt_of_snoc
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · simp
    · rw [mem_range_evalOrderHom_snoc_iff_of_succAbove_eq c i _ rfl, ← ih hc.of_snoc]
      have hne : (i.succAbove k).val ≠ i.val := Fin.val_ne_of_ne (Fin.succAbove_ne i k)
      simp only [toNatList_snoc, List.mem_append, List.mem_singleton, hne, or_false]
      rcases lt_or_ge k.castSucc i with h | h
      · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc]
      · have h' : i.val ≤ k.val := h
        rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.val_succ]
        exact ⟨fun hk => absurd (hlt _ hk) (by omega), fun hk => absurd (hlt _ hk) (by omega)⟩

/-- Every `P_δ` morphism is represented by an admissible (strictly increasing) chain. -/
theorem exists_admissible_chain_of_P_delta {n m : ℕ}
    (f : mk n ⟶ mk m) (hf : P_δ f) :
    ∃ c : DeltaChain n m, Admissible c ∧ c.eval = f := by
  obtain ⟨c, hc⟩ := exists_chain_mk_mk_of_P_delta f hf
  refine ⟨normalize c, normalize_admissible c, ?_⟩
  rw [normalize_eval, hc]

/--
Fixed-endpoint uniqueness of admissible chains from equality of evaluated
order homomorphisms. This is the primary uniqueness theorem; the range/list
argument occurs only here and is reused by the weaker corollaries below.
-/
theorem Admissible.eq_of_evalOrderHom_eq {n m : ℕ} {c d : DeltaChain n m}
    (hc : Admissible c) (hd : Admissible d)
    (h : evalOrderHom c = evalOrderHom d) : c = d := by
  refine eq_of_toNatList_eq (List.Pairwise.eq_of_mem_iff hc.toNatList_pairwise_lt
    hd.toNatList_pairwise_lt fun a => ?_)
  by_cases ha : a < m + 1
  · rw [hc.mem_toNatList_iff_not_mem_range_evalOrderHom ⟨a, ha⟩, h,
      ← hd.mem_toNatList_iff_not_mem_range_evalOrderHom ⟨a, ha⟩]
  · exact iff_of_false (fun hm => ha (mem_toNatList_lt hm)) fun hm => ha (mem_toNatList_lt hm)

/--
Fixed-endpoint uniqueness from equality of the images under
`toSimplexCategory.map`. Thin corollary of `eq_of_evalOrderHom_eq` usable
for faithfulness.
-/
theorem Admissible.eq_of_toSimplexCategory_map_eq {n m : ℕ} {c d : DeltaChain n m}
    (hc : Admissible c) (hd : Admissible d)
    (h : toSimplexCategory.map c.eval = toSimplexCategory.map d.eval) : c = d :=
  hc.eq_of_evalOrderHom_eq hd (congrArg (·.toOrderHom) h)

/-- Fixed-endpoint uniqueness of admissible chains from equality of evaluations. -/
theorem Admissible.eq_of_eval_eq {n m : ℕ} {c d : DeltaChain n m}
    (hc : Admissible c) (hd : Admissible d) (h : c.eval = d.eval) : c = d :=
  hc.eq_of_toSimplexCategory_map_eq hd (by rw [h])

end DeltaChain

end SimplexCategoryGenRel
