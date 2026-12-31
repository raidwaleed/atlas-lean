/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Finmap
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Sort

/-!
# Two unary functions in separation logic

A heap stores a record at each allocated address. The first two fields can represent the
graphs of two unary functions. The translation below concerns the syntax of the resulting
Bernays–Schönfinkel–Ramsey sentence, not the separate satisfiability reduction.
-/

@[expose] public section

namespace Cslib.SeparationLogic.TwoSelectors

variable {V U : Type*} {k : ℕ}

/-- Quantifier-free separation formulas on variables `V` with `k` fields per record. -/
inductive Formula (V : Type*) (k : ℕ) where
  | top | bot
  | eq (x y : V)
  | point (x : V) (ys : Fin k → V)
  | neg (p : Formula V k)
  | conj (p q : Formula V k)
  | star (p q : Formula V k)
  | wand (p q : Formula V k)

/-- The self-pointing cell separating-implies falsity. -/
def dom (x : V) : Formula V k := .wand (.point x fun _ => x) .bot

/-- The specified cell separated from an arbitrary remainder. -/
def cell (x : V) (ys : Fin k → V) : Formula V k := .star (.point x ys) .top

/-- A finite partial map from addresses to records of `k` addresses. -/
abbrev Heap (U : Type*) (k : ℕ) := Finmap (fun _ : U => Fin k → U)

section Semantics

open Classical in
/-- Satisfaction at a store and a finite heap. Points-to requires a singleton heap.
Separating conjunction splits the heap; the wand tests all disjoint extensions. Neither
changes the store. -/
def Formula.Holds (s : V → U) (h : Heap U k) : Formula V k → Prop
  | .top => True
  | .bot => False
  | .eq x y => s x = s y
  | .point x ys => h = Finmap.singleton (s x) (s ∘ ys)
  | .neg p => ¬ p.Holds s h
  | .conj p q => p.Holds s h ∧ q.Holds s h
  | .star p q => ∃ l r, Finmap.Disjoint l r ∧ h = l ∪ r ∧ p.Holds s l ∧ q.Holds s r
  | .wand p q => ∀ r, Finmap.Disjoint h r → p.Holds s r → q.Holds s (h ∪ r)

/-- **Domain test.** In a countable universe with at least one field, for every store and
finite heap the domain formula at `u` holds exactly when the address of `u` is allocated.
The test does not need countability or positivity of the record length.

Source: proved here. -/
theorem holds_dom_iff [_hU : Countable U] (_hk : 1 ≤ k) (s : V → U) (h : Heap U k) (u : V) :
    (dom u).Holds s h ↔ s u ∈ h.keys := by
  classical
  simp only [dom, Formula.Holds, Finmap.mem_keys]
  constructor
  · intro hw
    by_contra hu
    refine hw (Finmap.singleton (s u) (fun _ => s u)) ?_ rfl
    intro a ha he
    exact hu ((Finmap.mem_singleton _ _ _).mp he ▸ ha)
  · rintro hu _ hd rfl
    exact hd _ hu ((Finmap.mem_singleton _ _ _).mpr rfl)

open Classical in
/-- **Cell test.** In a countable universe with at least one field, for every store, finite
heap, variable `x` and tuple `ys`, the singleton assertion separated from truth holds exactly
when the address of `x` is allocated with the entire record of values of `ys`. Countability
and the lower bound on the field count are unnecessary for this equivalence.

Source: proved here. -/
theorem holds_cell_iff [_hU : Countable U] (_hk : 1 ≤ k) (s : V → U) (h : Heap U k)
    (x : V) (ys : Fin k → V) :
    (cell x ys).Holds s h ↔ s x ∈ h.keys ∧ h.lookup (s x) = some (s ∘ ys) := by
  -- Compare ZeroSuccessor.lean's `holds_pointsTo_iff_star` for natural-number cells.
  simp only [cell, Formula.Holds, Finmap.mem_keys]
  constructor
  · rintro ⟨l, r, _, rfl, rfl, _⟩
    have hx : s x ∈ (Finmap.singleton (s x) (s ∘ ys) : Heap U k) := by simp
    have hv := (Finmap.lookup_union_left (s₂ := r) hx).trans Finmap.lookup_singleton_eq
    exact ⟨Finmap.mem_of_lookup_eq_some hv, hv⟩
  · rintro ⟨_, hv⟩
    have hd : Finmap.Disjoint (Finmap.singleton (s x) (s ∘ ys)) (h.erase (s x)) := by
      simp [Finmap.Disjoint]
    exact ⟨_, _, hd, (Finmap.union_comm_of_disjoint hd).trans
      (Finmap.erase_union_singleton _ _ _ hv) |>.symm, rfl, trivial⟩

end Semantics

/-- Every variable of a formula belongs to the given list. -/
def Formula.Scoped (xs : List V) : Formula V k → Prop
  | .top | .bot => True
  | .eq x y => x ∈ xs ∧ y ∈ xs
  | .point x ys => x ∈ xs ∧ ∀ j, ys j ∈ xs
  | .neg p => p.Scoped xs
  | .conj p q | .star p q | .wand p q => p.Scoped xs ∧ q.Scoped xs

/-- The unary symbols, corresponding to the first and second record fields. -/
inductive Symbol where
  | f | g
  deriving DecidableEq

/-- Terms are words from the outermost symbol inward. The empty word is the variable `x`. -/
abbrev Term := List Symbol

/-- A nonvariable term as a symbol and its argument. -/
abbrev Call := Symbol × Term

/-- A source sentence `∀ x, φ` is specified by its equality matrix, using negation and
conjunction as a complete Boolean basis. -/
inductive Matrix where
  | eq (a b : Term)
  | neg (p : Matrix)
  | conj (p q : Matrix)

/-- Both operands of every equality, in traversal order. -/
def Matrix.operands : Matrix → List Term
  | .eq a b => [a, b]
  | .neg p => p.operands
  | .conj p q => p.operands ++ q.operands

/-- A listing contains every nonvariable subterm exactly once and after its argument.
Subterms of an operand are exactly its suffixes. -/
structure Listing (φ : Matrix) (ts : List Call) : Prop where
  nodup : ts.Nodup
  mem : ∀ p, p ∈ ts ↔ ∃ t ∈ φ.operands, p.1 :: p.2 <:+ t
  before : ∀ a b t, (a, b :: t) ∈ ts → ts.idxOf (b, t) < ts.idxOf (a, b :: t)

/-- Tags separate the witness, the original variable, the fields of its cell, the results
of applications and the remaining fields of those applications. -/
inductive Var (k : ℕ) where
  | witness | x
  | field (j : Fin k)
  | result (p : Call)
  | aux (p : Call) (j : Fin k)
  deriving DecidableEq

/-- Collect the nonempty suffixes of all equality operands, deduplicate, and order by the
length of the argument. This is a finite computation on the source matrix. -/
def Matrix.calls (φ : Matrix) : List Call :=
  let ps := (φ.operands.flatMap List.tails).filterMap fun t => match t with
    | [] => none
    | a :: u => some (a, u)
  ps.dedup.mergeSort fun p q => p.2.length ≤ q.2.length

/-- The computed list contains exactly the nonvariable subterms without repetition. Every
application with a nonvariable argument has the argument at a strictly earlier position. -/
theorem Matrix.listing_calls (φ : Matrix) : Listing φ φ.calls := by
  have mem (p : Call) : p ∈ φ.calls ↔ ∃ t ∈ φ.operands, p.1 :: p.2 <:+ t := by
    simp only [calls, List.mem_mergeSort, List.mem_dedup, List.mem_filterMap,
      List.mem_flatMap, List.mem_tails]
    constructor
    · rintro ⟨_ | ⟨a, u⟩, ht, he⟩
      · contradiction
      · change some (a, u) = some p at he
        cases Option.some.inj he
        exact ht
    · exact fun h => ⟨p.1 :: p.2, h, rfl⟩
  have sorted : φ.calls.Pairwise (fun a b => a.2.length ≤ b.2.length) := by
    unfold calls
    simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
      (le := fun a b : Call => decide (a.2.length ≤ b.2.length))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun a b => le_total _ _) _
  refine ⟨(List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _), mem, ?_⟩
  intro a b t hp
  obtain ⟨u, hu, hs⟩ := (mem _).mp hp
  have hq : (b, t) ∈ φ.calls := (mem _).mpr ⟨u, hu, (List.suffix_cons _ _).trans hs⟩
  have hi := List.idxOf_lt_length_of_mem hp
  have hj := List.idxOf_lt_length_of_mem hq
  by_contra! hle
  rcases hle.eq_or_lt with he | hlt
  · have heq := congrArg φ.calls.get (Fin.ext he : (⟨_, hi⟩ : Fin φ.calls.length) = ⟨_, hj⟩)
    have h := (List.getElem_idxOf hi).symm.trans (heq.trans (List.getElem_idxOf hj))
    have bad := congrArg (fun p : Call => p.2.length) h
    exact Nat.succ_ne_self _ bad
  · have bad := List.pairwise_iff_getElem.mp sorted _ _ hi hj hlt
    rw [List.getElem_idxOf hi, List.getElem_idxOf hj] at bad
    exact Nat.not_succ_le_self _ bad

/-- With at least two fields, select the first for `f` and the second for `g`. Their field
variables are `y` and `z`, respectively. -/
def slot (hk : 2 ≤ k) : Symbol → Fin k
  | .f => ⟨0, by omega⟩
  | .g => ⟨1, hk⟩

section Structures

/-- A finite nonempty subset of `U` with two self-maps `op .f` and `op .g`. -/
structure TwoFunctions (U : Type*) where
  carrier : Finset U
  nonempty : carrier.Nonempty
  op : Symbol → carrier → carrier

open Classical in
/-- A heap with at least two fields is closed when its domain is nonempty and the two
selected entries of every stored record are allocated addresses. -/
def Closed (hk : 2 ≤ k) (h : Heap U k) : Prop :=
  h.keys.Nonempty ∧ ∀ a v, h.lookup a = some v → ∀ i, v (slot hk i) ∈ h.keys

open Classical in
/-- Interpret a closed heap on its domain. Naming the domain `D` explicitly lets us recover
a given finite carrier without changing the types of its operations. -/
noncomputable def read (hk : 2 ≤ k) (h : Heap U k) (hc : Closed hk h) (D : Finset U)
    (hD : h.keys = D) : TwoFunctions U where
  carrier := D
  nonempty := hD ▸ hc.1
  op i a :=
    let ha : (h.lookup a.val).isSome := Finmap.lookup_isSome.mpr
      (Finmap.mem_keys.mp (hD.symm ▸ a.property))
    ⟨(h.lookup a.val).get ha (slot hk i), hD ▸ hc.2 _ _ (Option.some_get ha).symm i⟩

open Classical in
/-- **Reading two fields.** For any universe and any closed finite heap with at least two
fields, the induced structure has the heap domain as its carrier. For every address in the
domain, its record exists and the two functions take exactly the first and second entries.

Source: proved here. -/
theorem read_fields (hk : 2 ≤ k) (h : Heap U k) (hc : Closed hk h) :
    let A := read hk h hc h.keys rfl
    A.carrier = h.keys ∧ ∀ a : h.keys, ∃ v, h.lookup a.val = some v ∧
      (A.op .f a).val = v (slot hk .f) ∧ (A.op .g a).val = v (slot hk .g) := by
  refine ⟨rfl, fun a => ?_⟩
  have ha := Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp a.property)
  exact ⟨_, (Option.some_get ha).symm, rfl, rfl⟩

open Classical in
/-- Store the two function values at each address of the carrier and repeat the address in
all remaining fields. Locations outside the carrier are unallocated. -/
noncomputable def TwoFunctions.encode (A : TwoFunctions U) (hk : 2 ≤ k) : Heap U k :=
  Finmap.keysLookupEquiv.symm ⟨(A.carrier, fun a => if ha : a ∈ A.carrier then
    some (fun j => if j = slot hk .f then (A.op .f ⟨a, ha⟩).val
      else if j = slot hk .g then (A.op .g ⟨a, ha⟩).val else a)
    else none), by intro i; dsimp; split <;> simp_all⟩

open Classical in
/-- **Writing the structure.** For any finite nonempty carrier included in `U`, its two
unary functions, and at least two fields, the encoded heap has exactly that domain and the
record at each `a` is the two function values followed by copies of `a`.

Source: proved here. -/
theorem encode_spec (A : TwoFunctions U) (hk : 2 ≤ k) :
    (A.encode hk).keys = A.carrier ∧ ∀ a : A.carrier,
      (A.encode hk).lookup a.val = some (fun j => if j = slot hk .f then (A.op .f a).val
        else if j = slot hk .g then (A.op .g a).val else a.val) := by
  constructor
  · exact Finmap.keysLookupEquiv_symm_apply_keys _
  · intro a
    simp [TwoFunctions.encode, a.property]

/-- For every finite nonempty two-function structure in `U` and at least two fields, the
encoded heap is closed under its first two fields. -/
theorem encode_closed (A : TwoFunctions U) (hk : 2 ≤ k) : Closed hk (A.encode hk) := by
  classical
  obtain ⟨hd, hv⟩ := encode_spec A hk
  refine ⟨hd.symm ▸ A.nonempty, ?_⟩
  intro a v ha i
  have ham : a ∈ A.carrier := hd ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some ha)
  rw [hv ⟨a, ham⟩] at ha
  cases Option.some.inj ha
  rw [hd]
  cases i <;> simp [slot]

/-- **Exact recovery.** Reading the heap of a finite nonempty structure with two unary
functions on a subset of `U` recovers that very structure, for every record length at least two.

Source: proved here. -/
theorem read_encode (A : TwoFunctions U) (hk : 2 ≤ k) :
    read hk (A.encode hk) (encode_closed A hk) A.carrier (encode_spec A hk).1 = A := by
  classical
  have he (i : Symbol) (a : A.carrier) :
      (read hk (A.encode hk) (encode_closed A hk) A.carrier (encode_spec A hk).1).op i a =
        A.op i a := by
    apply Subtype.ext
    have ha := Finmap.lookup_isSome.mpr (Finmap.mem_of_lookup_eq_some ((encode_spec A hk).2 a))
    have hv := Option.some.inj ((Option.some_get ha).trans ((encode_spec A hk).2 a))
    change (Finmap.lookup a.val (A.encode hk)).get ha (slot hk i) = _
    rw [hv]
    cases i <;> simp [slot]
  exact congrArg (TwoFunctions.mk A.carrier A.nonempty) (funext fun i => funext (he i))

end Structures

/-- The name of a term, with the empty word retaining `x`. -/
def name : Term → Var k
  | [] => .x
  | a :: t => .result (a, t)

/-- Replace each operand of each equality by its name. -/
def Matrix.rename : Matrix → Formula (Var k) k
  | .eq a b => .eq (name a) (name b)
  | .neg p => .neg p.rename
  | .conj p q => .conj p.rename q.rename

/-- A call stores its result in the selected field and fresh names in all other fields. -/
def record (hk : 2 ≤ k) (p : Call) (j : Fin k) : Var k :=
  if j = slot hk p.1 then .result p else .aux p j

/-- The auxiliary variables actually used for this call, in field order. -/
def extras (hk : 2 ≤ k) (p : Call) : List (Var k) :=
  ((List.finRange k).filter fun j => j ≠ slot hk p.1).map (.aux p)

/-- Conjoin the cell tests for the applications, with truth for the empty list. -/
def tests (hk : 2 ≤ k) : List Call → Formula (Var k) k
  | [] => .top
  | p :: ps => .conj (cell (name p.2) (record hk p)) (tests hk ps)

/-- A prefix `∃ witness, ∀ universals` and a quantifier-free separation formula. -/
structure BSR (k : ℕ) where
  witness : Var k
  universals : List (Var k)
  body : Formula (Var k) k

/-- Translation of `∀ x, φ` for a chosen list of applications. The matrix requires a domain
witness, closure of the first two fields, and the renamed source matrix whenever `x` is
allocated and all the application tests hold. Implication is written as `¬(P ∧ ¬Q)`.

Source: defined here. -/
def translateWith (hk : 2 ≤ k) (φ : Matrix) (ts : List Call) : BSR k where
  witness := .witness
  universals := .x ::
    ((List.finRange k).map Var.field ++ ts.map Var.result ++ ts.flatMap (extras hk))
  body := .conj (dom .witness) (.conj
    (.neg (.conj (cell .x Var.field)
      (.neg (.conj (dom (.field (slot hk .f))) (dom (.field (slot hk .g)))))))
    (.neg (.conj (.conj (dom .x) (tests hk ts)) (.neg φ.rename))))

open Classical in
/-- **The three conjuncts of the translation.** For any source matrix and application list,
with at least two fields, at every store and finite heap over a countable universe the body
requires an allocated witness, allocation of `y` and `z` if the cell of `x` matches, and the
renamed matrix if `x` is allocated and all the listed records match.

Source: proved here. -/
theorem holds_translateWith_body_iff [Countable U] (hk : 2 ≤ k) (φ : Matrix) (ts : List Call)
    (s : Var k → U) (h : Heap U k) :
    (translateWith hk φ ts).body.Holds s h ↔
      s .witness ∈ h.keys ∧
      (h.lookup (s .x) = some (s ∘ Var.field) →
        s (.field (slot hk .f)) ∈ h.keys ∧ s (.field (slot hk .g)) ∈ h.keys) ∧
      (s .x ∈ h.keys ∧ (∀ p ∈ ts, h.lookup (s (name p.2)) = some (s ∘ record hk p)) →
        φ.rename.Holds s h) := by
  have h₁ : 1 ≤ k := by omega
  have hc (u : Var k) (ys : Fin k → Var k) :
      (cell u ys).Holds s h ↔ h.lookup (s u) = some (s ∘ ys) := by
    rw [holds_cell_iff h₁]
    exact and_iff_right_of_imp fun he => Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some he)
  have ht : (tests hk ts).Holds s h ↔
      ∀ p ∈ ts, h.lookup (s (name p.2)) = some (s ∘ record hk p) := by
    induction ts with
    | nil => simp [tests, Formula.Holds]
    | cons p ps ih => simp only [tests, Formula.Holds, hc, ih, List.forall_mem_cons]
  simp only [translateWith, Formula.Holds, holds_dom_iff h₁, hc, ht, not_and, not_not, not_imp]

/-- For any listing of the nonvariable subterms and at least two fields, the witness and
all universal variables in the translation are pairwise distinct, including `x`. -/
theorem translateWith_fresh (hk : 2 ≤ k) (φ : Matrix) (ts : List Call) (h : Listing φ ts) :
    let b := translateWith hk φ ts
    (b.witness :: b.universals).Nodup := by
  have hw : (ts.flatMap (extras hk)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun p _ => ?_, h.nodup.pairwise_of_forall_ne ?_⟩
    · exact ((List.nodup_finRange _).filter _).map (by intro i j he; exact (Var.aux.inj he).2)
    · intro p _ q _ hpq
      apply List.disjoint_left.mpr
      intro v hv hv'
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
      obtain ⟨j, _, he⟩ := List.mem_map.mp hv'
      exact hpq (Var.aux.inj he).1.symm
  have hy : (ts.map (@Var.result k)).Nodup :=
    h.nodup.map (by intros a b he; exact Var.result.inj he)
  have hv : ((List.finRange k).map Var.field).Nodup :=
    (List.nodup_finRange _).map (by intros a b he; exact Var.field.inj he)
  simp only [translateWith, List.nodup_cons, List.nodup_append', hw, hy, hv, List.disjoint_left]
  simp [extras]
  grind

/-- For every equality matrix and every listing of its applications, with at least two
fields, the displayed existential–universal prefix binds every variable of the translation. -/
theorem translateWith_closed (hk : 2 ≤ k) (φ : Matrix) (ts : List Call) (h : Listing φ ts) :
    let b := translateWith hk φ ts
    b.body.Scoped (b.witness :: b.universals) := by
  let xs := (translateWith hk φ ts).witness :: (translateWith hk φ ts).universals
  have hx : Var.x ∈ xs := by simp [xs, translateWith]
  have hf (j : Fin k) : Var.field j ∈ xs := by simp [xs, translateWith]
  have hr (p : Call) (hp : p ∈ ts) : Var.result p ∈ xs := by simp [xs, translateWith, hp]
  have hn (t : Term) (ht : ∃ u ∈ φ.operands, t <:+ u) : name t ∈ xs := by
    cases t with
    | nil => exact hx
    | cons a t => exact hr (a, t) ((h.mem _).mpr ht)
  have hm (ψ : Matrix) (hs : ψ.operands ⊆ φ.operands) : ψ.rename.Scoped xs := by
    induction ψ with
    | eq a b =>
      exact ⟨hn a ⟨a, hs (by simp [Matrix.operands]), List.suffix_refl _⟩,
        hn b ⟨b, hs (by simp [Matrix.operands]), List.suffix_refl _⟩⟩
    | neg _ ih => exact ih hs
    | conj p q ih jh =>
      exact ⟨ih (List.Subset.trans (List.subset_append_left _ _) hs),
        jh (List.Subset.trans (List.subset_append_right _ _) hs)⟩
  have hc (ps : List Call) (hs : ps ⊆ ts) : (tests hk ps).Scoped xs := by
    induction ps with
    | nil => trivial
    | cons p ps ih =>
      have hp : p ∈ ts := hs List.mem_cons_self
      obtain ⟨u, hu, ht⟩ := (h.mem _).mp hp
      refine ⟨⟨⟨hn p.2 ⟨u, hu, (List.suffix_cons _ _).trans ht⟩, ?_⟩, trivial⟩,
        ih (fun _ hm => hs (List.mem_cons_of_mem _ hm))⟩
      intro j
      unfold record
      split
      · exact hr _ hp
      · rename_i hj
        have hw : Var.aux p j ∈ ts.flatMap (extras hk) :=
          List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨j, by simp [hj], rfl⟩⟩
        simp [xs, translateWith, hw]
  have hd (v : Var k) (hv : v ∈ xs) : (dom (k := k) v).Scoped xs :=
    ⟨⟨hv, fun _ => hv⟩, trivial⟩
  have hw : Var.witness ∈ xs := by simp [xs, translateWith]
  exact ⟨hd _ hw, ⟨⟨⟨⟨hx, hf⟩, trivial⟩, hd _ (hf _), hd _ (hf _)⟩,
    ⟨⟨hd _ hx, hc ts (List.Subset.refl _)⟩, hm φ (List.Subset.refl _)⟩⟩⟩

/-- Compute the BSR translation of the universal sentence with matrix `φ` using the
argument-first list `φ.calls`. -/
def translate (hk : 2 ≤ k) (φ : Matrix) : BSR k := translateWith hk φ φ.calls

/-- For every source matrix and at least two fields the computed prefix is fresh, closes the
matrix and binds an auxiliary name precisely for each unselected field of each application. -/
theorem translate_sentence (hk : 2 ≤ k) (φ : Matrix) :
    let b := translate hk φ
    (b.witness :: b.universals).Nodup ∧ b.body.Scoped (b.witness :: b.universals) ∧
      ∀ p j, Var.aux p j ∈ b.universals ↔ p ∈ φ.calls ∧ j ≠ slot hk p.1 := by
  refine ⟨translateWith_fresh hk φ _ φ.listing_calls, translateWith_closed hk φ _ φ.listing_calls,
    ?_⟩
  rintro ⟨a, t⟩ j
  simp [translate, translateWith, extras]

/-- With two fields there are only `y` and `z` in the cell of `x`. Each application uses
one result and exactly one auxiliary, in opposite positions for the two symbols. -/
theorem two_fields (t : Term) :
    (List.finRange 2).map Var.field = [.field 0, .field 1] ∧
    List.ofFn (record le_rfl (.f, t) : Fin 2 → Var 2) = [.result (.f, t), .aux (.f, t) 1] ∧
    List.ofFn (record le_rfl (.g, t) : Fin 2 → Var 2) = [.aux (.g, t) 0, .result (.g, t)] ∧
    extras (k := 2) le_rfl (.f, t) = [.aux (.f, t) 1] ∧
    extras (k := 2) le_rfl (.g, t) = [.aux (.g, t) 0] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- If there are no applications, the universal prefix quantifies only `x` and the fields of
its cell, and the empty conjunction of application tests is truth. -/
theorem translate_no_calls (hk : 2 ≤ k) (φ : Matrix) (h : φ.calls = []) :
    (translate hk φ).universals = .x :: (List.finRange k).map Var.field ∧
      tests hk φ.calls = .top := by
  simp [translate, translateWith, h, tests]

end Cslib.SeparationLogic.TwoSelectors
