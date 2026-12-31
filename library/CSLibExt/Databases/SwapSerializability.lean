/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.TwoPhaseLocking

/-!
# Conflict serializability by adjacent swaps, on occurrence histories

Connects the swap formulation of conflict serializability to the order-based definitions of
`CSLibExt.Databases.Serializability` and `CSLibExt.Databases.TwoPhaseLocking`, used unchanged.
There are no commit or abort actions.

* `conflictEquiv_iff_reflTransGen_adjSwap`: without repeated operations, conflict equivalence
  is reachability by adjacent swaps (`AdjSwap`).
* Histories are lists of `RawOp n X` and may repeat values. `label` numbers each transaction's
  operations by occurrence; it has no repetition, erasure inverts it, and it transfers swaps,
  seriality and precedence edges. `relabel` does the same for the reads and writes of a locked
  schedule, keeping lock actions, positions and the lock predicates.
* `swapSerializable_iff_conflictSerializable_label`, `swapSerializable_iff_isAcyclic`, a serial
  witness from a topological order, and both two-phase locking theorems for erased histories.
  They take lock coverage (`LocksCover`) as a premise; for a well-formed schedule it is the
  first component of `WellFormed`.

On raw `[a, b, a, b]` (writes of one item by two transactions) native `IsSerial` and
`ConflictSerializable` hold, yet the occurrence history is not swap-serializable.

Without the no-repetition hypothesis of `conflictEquiv_iff_reflTransGen_adjSwap` the two notions
differ: the tests check that `[a, b, a, b]` and `[b, a, b, a]`, for reads of two different items
by one transaction, are conflict-equivalent, yet the second is not reachable from the first by
swaps.

## References

* A. Silberschatz, H. F. Korth and S. Sudarshan, *Database System Concepts*, 7th edition,
  McGraw-Hill, 2019, §17.6 (Serializability); companion slides for Chapter 17, slides 17.11 and
  17.17–17.19 (schedules, conflicting instructions, swaps, conflict equivalence and
  serializability), and for Chapter 18, slides 18.3–18.4 and 18.9–18.10 (locks and two-phase
  locking).
* P. A. Bernstein, V. Hadzilacos and N. Goodman, *Concurrency Control and Recovery in Database
  Systems*, Addison-Wesley, 1987, Chapter 3 (two-phase locking and the 2PL theorem).
* K. P. Eswaran, J. N. Gray, R. A. Lorie and I. L. Traiger, *The notions of consistency and
  predicate locks in a database system*, Communications of the ACM 19(11), 1976.
-/

@[expose] public section

namespace Cslib.Databases

open Cslib.Algorithms.Lean

/-! ### Adjacent swaps -/

/-- **Adjacent swap step.** `SwapStep r l l'`: the list `l'` is `l` with two adjacent entries
`a, b` (in this order in `l`) exchanged, where `r a b` holds. -/
inductive SwapStep {α : Type*} (r : α → α → Prop) : List α → List α → Prop
  /-- Exchange the adjacent entries `a, b` of `l ++ a :: b :: t`, provided `r a b`. -/
  | swap (l t : List α) (a b : α) (h : r a b) : SwapStep r (l ++ a :: b :: t) (l ++ b :: a :: t)

variable {n : ℕ} {X : Type*}

/-- **Swappable operations.** Two schedule operations are swappable when they belong to
different transactions and do not conflict. -/
def Op.Swappable (a b : Op n X) : Prop := a.txn ≠ b.txn ∧ ¬ a.Conflicts b

/-- **Swappable means order-irrelevant**: neither the same transaction nor a conflict. -/
theorem Op.swappable_iff_not_orderMatters {a b : Op n X} :
    a.Swappable b ↔ ¬ a.OrderMatters b := by
  simp [Op.Swappable, Op.OrderMatters]

/-- **Adjacent swap of a schedule.** `AdjSwap s s'`: the schedule `s'` is `s` with two adjacent
operations exchanged that belong to different transactions and do not conflict. -/
abbrev AdjSwap : List (Op n X) → List (Op n X) → Prop := SwapStep Op.Swappable

/-- **Swappability is symmetric.** If `a` and `b` are swappable, so are `b` and `a`. -/
theorem Op.Swappable.symm {a b : Op n X} (h : a.Swappable b) :
    b.Swappable a :=
  ⟨fun h' => h.1 h'.symm, fun hc => h.2 (Op.Conflicts.symm hc)⟩

/-- **A swap step is a permutation**, for any relation `r`. -/
theorem SwapStep.perm {α : Type*} {r : α → α → Prop} {l l' : List α}
    (h : SwapStep r l l') : l.Perm l' := by
  obtain ⟨l, t, a, b, -⟩ := h
  exact List.Perm.append_left l (List.Perm.swap b a t)

/-- An adjacent swap reverses. -/
private theorem adjSwap_symm {s s' : List (Op n X)} (h : AdjSwap s s') :
    AdjSwap s' s := by
  obtain ⟨l, t, a, b, hswap⟩ := h
  exact SwapStep.swap l t b a (Op.Swappable.symm hswap)

/-- **Swap reachability reverses.** If `s'` is reachable from `s` by adjacent swaps, then `s` is
reachable from `s'`. -/
theorem reflTransGen_adjSwap_symm {s s' : List (Op n X)}
    (h : Relation.ReflTransGen AdjSwap s s') :
    Relation.ReflTransGen AdjSwap s' s := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (adjSwap_symm hstep) ih

/-- **Conflict equivalence is reflexive.** -/
theorem ConflictEquiv.refl (s : List (Op n X)) : ConflictEquiv s s :=
  ⟨List.Perm.refl _, fun _ _ _ => Iff.rfl⟩

/-- **Conflict equivalence is transitive.** -/
theorem ConflictEquiv.trans {s s' s'' : List (Op n X)}
    (h1 : ConflictEquiv s s') (h2 : ConflictEquiv s' s'') : ConflictEquiv s s'' :=
  ⟨h1.1.trans h2.1, fun a b hab => (h1.2 a b hab).trans (h2.2 a b hab)⟩

/-- A pair is a sublist exactly at increasing positions. -/
private theorem pair_sublist_iff_getElem? {α : Type*} {x y : α} {m : List α} :
    List.Sublist [x, y] m ↔ ∃ (p q : ℕ), p < q ∧ m[p]? = some x ∧ m[q]? = some y := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp h
    exact ⟨f 0, f 1, f.strictMono Nat.zero_lt_one, by simpa using (hf 0).symm,
      by simpa using (hf 1).symm⟩
  · rintro ⟨p, q, hpq, hpx, hqy⟩
    have hx : x ∈ m.take q :=
      List.mem_of_getElem? (i := p) (by rw [List.getElem?_take_of_lt hpq, hpx])
    have hy : y ∈ m.drop q := List.mem_of_getElem? (i := 0) (by simpa using hqy)
    rw [← List.take_append_drop q m]
    exact (List.singleton_sublist.mpr hx).append (List.singleton_sublist.mpr hy)

/-- A swap preserves the order of every pair except the swapped one. The swapped pair is not
order-relevant, so the order condition of conflict equivalence is unaffected. -/
private theorem adjSwap_order_iff {l t : List (Op n X)} {a b x y : Op n X}
    (hnom : ¬ a.OrderMatters b) (hom : x.OrderMatters y) :
    List.Sublist [x, y] (l ++ a :: b :: t) ↔
      List.Sublist [x, y] (l ++ b :: a :: t) := by
  have step (z : Op n X) (s : List (Op n X)) :
      List.Sublist [x, y] (z :: s) ↔ List.Sublist [x, y] s ∨ x = z ∧ y ∈ s := by
    rw [List.cons_sublist_cons', List.singleton_sublist]
  induction l with
  | nil =>
    have hyx := hom.symm
    simp only [List.nil_append, step, List.mem_cons]
    grind
  | cons z l ih =>
    simp only [List.cons_append, step]
    exact or_congr ih (and_congr Iff.rfl (List.Perm.append_left l (.swap b a t)).mem_iff)

/-- One adjacent swap is a conflict equivalence. -/
private theorem adjSwap_conflictEquiv {m m' : List (Op n X)} (h : AdjSwap m m') :
    ConflictEquiv m m' := by
  obtain ⟨l, t, a, b, hswap⟩ := h
  exact ⟨SwapStep.perm (SwapStep.swap l t a b hswap),
    fun x y hom => adjSwap_order_iff (Op.swappable_iff_not_orderMatters.mp hswap) hom⟩

/-- **Swap reachability implies conflict equivalence.** If `s'` is reachable from `s` by adjacent
swaps, then `s'` is conflict-equivalent to `s`; no hypothesis on repeated operations is needed. -/
theorem conflictEquiv_of_reflTransGen_adjSwap {s s' : List (Op n X)}
    (h : Relation.ReflTransGen AdjSwap s s') : ConflictEquiv s s' := by
  induction h with
  | refl => exact ConflictEquiv.refl _
  | tail _ hstep ih => exact ConflictEquiv.trans ih (adjSwap_conflictEquiv hstep)

/-- If every operation in the prefix `l₁` can swap with `x`, adjacent swaps can move `x`
to the front of `l₁ ++ x :: l₂` without changing the order of the other operations. -/
private theorem bubble_front {x : Op n X} {l₁ l₂ : List (Op n X)}
    (h : ∀ y ∈ l₁, y.Swappable x) :
    Relation.ReflTransGen AdjSwap (l₁ ++ x :: l₂) (x :: l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact .refl
  | cons y l₁ ih =>
    obtain ⟨hy, htail⟩ := List.forall_mem_cons.mp h
    refine Relation.ReflTransGen.tail ?_ (SwapStep.swap [] (l₁ ++ l₂) y x hy)
    exact (ih htail).lift (y :: ·) fun _ _ ⟨l, t, a, b, hab⟩ => SwapStep.swap (y :: l) t a b hab

/-- **Conflict equivalence is swap reachability.** For a schedule `s` in which no operation
occurs twice, a schedule `s'` is conflict-equivalent to `s` exactly when `s'` is reachable from
`s` by zero or more adjacent swaps of operations of different transactions that do not
conflict. -/
theorem conflictEquiv_iff_reflTransGen_adjSwap {s s' : List (Op n X)} (hs : s.Nodup) :
    ConflictEquiv s s' ↔ Relation.ReflTransGen AdjSwap s s' := by
  refine ⟨fun hce => ?_, conflictEquiv_of_reflTransGen_adjSwap⟩
  induction s generalizing s' with
  | nil => exact hce.1.nil_eq ▸ .refl
  | cons x t ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hs
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (hce.1.subset List.mem_cons_self)
    have hbub : Relation.ReflTransGen AdjSwap (l₁ ++ x :: l₂) (x :: l₁ ++ l₂) := by
      refine bubble_front fun y hy => Op.swappable_iff_not_orderMatters.mpr fun hom => ?_
      have hyx : List.Sublist [y, x] (l₁ ++ x :: l₂) :=
        (List.singleton_sublist.mpr hy).append (List.singleton_sublist.mpr List.mem_cons_self)
      -- Preserving this order would put a second occurrence of `x` in the original schedule.
      have hpair := (hce.2 y x hom).mpr hyx
      exact hx (List.singleton_sublist.mp hpair.tail)
    have hmid := hce.trans (conflictEquiv_of_reflTransGen_adjSwap hbub)
    have hperm : t.Perm (l₁ ++ l₂) := hmid.1.cons_inv
    have pair_in_tail (m : List (Op n X)) (hm : x ∉ m) (a b : Op n X) :
        List.Sublist [a, b] m ↔ a ≠ x ∧ List.Sublist [a, b] (x :: m) := by
      by_cases ha : a = x
      · subst a
        exact iff_of_false (fun h => hm (h.subset List.mem_cons_self)) (fun h => h.1 rfl)
      · simp [List.cons_sublist_cons', ha]
    have htail : ConflictEquiv t (l₁ ++ l₂) := by
      refine ⟨hperm, fun a b hab => ?_⟩
      rw [pair_in_tail _ hx, pair_in_tail _ (hperm.mem_iff.not.mp hx), hmid.2 a b hab,
        List.cons_append]
    refine Relation.ReflTransGen.trans ?_ (reflTransGen_adjSwap_symm hbub)
    exact (ih ht htail).lift (x :: ·) fun _ _ ⟨l, t, a, b, h⟩ => SwapStep.swap (x :: l) t a b h

/-! ### Occurrence histories and their labeling -/

/-- **Operation of an occurrence history.** A transaction among $0, \dots, n - 1$, a read or
write access, and a data item of type $X$, with no occurrence identifier. A history may repeat
an operation value; each occurrence is a separate operation. -/
structure RawOp (n : ℕ) (X : Type*) where
  /-- The transaction performing the operation. -/
  txn : Fin n
  /-- Read or write. -/
  access : Access
  /-- The data item accessed. -/
  item : X
deriving DecidableEq

/-- **Conflicting history operations.** Two history operations conflict when they belong to
different transactions, access the same item, and at least one of them is a write. -/
def RawOp.Conflicts (a b : RawOp n X) : Prop :=
  a.txn ≠ b.txn ∧ a.item = b.item ∧ (a.access = .write ∨ b.access = .write)

/-- **Swappable history operations.** Two history operations are swappable when they belong to
different transactions and do not conflict. -/
def RawOp.Swappable (a b : RawOp n X) : Prop := a.txn ≠ b.txn ∧ ¬ a.Conflicts b

/-- **Labeling one operation.** The schedule operation with the transaction, access and item of
`o` and occurrence identifier `k`. -/
def RawOp.withStep (o : RawOp n X) (k : ℕ) : Op n X := ⟨o.txn, k, o.access, o.item⟩

/-- **Erasing the occurrence identifier.** The history operation with the transaction, access
and item of the schedule operation `o`. -/
def Op.erase (o : Op n X) : RawOp n X := ⟨o.txn, o.access, o.item⟩

/-- **Conflicts ignore identifiers**: they are decided on the erasures. -/
theorem Op.conflicts_iff_erase {a b : Op n X} : a.Conflicts b ↔ a.erase.Conflicts b.erase :=
  Iff.rfl

/-- **Swappability ignores identifiers**: it is decided on the erasures. -/
theorem Op.swappable_iff_erase {a b : Op n X} : a.Swappable b ↔ a.erase.Swappable b.erase :=
  Iff.rfl

/-- **Labeling from counters.** Gives each operation of a history the current value of its
transaction's counter in `c` as identifier, then increments that counter only. -/
def labelFrom (c : Fin n → ℕ) : List (RawOp n X) → List (Op n X)
  | [] => []
  | o :: h => o.withStep (c o.txn) :: labelFrom (Function.update c o.txn (c o.txn + 1)) h

/-- **Occurrence labeling.** The schedule giving the `k`-th operation (from `0`) of each
transaction in the history `h` the identifier `k`, keeping positions, transactions, accesses
and items. -/
def label (h : List (RawOp n X)) : List (Op n X) := labelFrom (fun _ => 0) h

/-- Positions in a labeling from counters: the counter plus earlier same-transaction operations. -/
private theorem getElem?_labelFrom (c : Fin n → ℕ) (h : List (RawOp n X)) (i : ℕ) :
    (labelFrom c h)[i]? = h[i]?.map fun o =>
      o.withStep (c o.txn + (h.take i).countP fun o' => decide (o'.txn = o.txn)) := by
  induction h generalizing c i with
  | nil => simp [labelFrom]
  | cons o h ih =>
    cases i with
    | zero => simp [labelFrom]
    | succ i =>
      simp only [labelFrom, List.getElem?_cons_succ, List.take_succ_cons, List.countP_cons, ih]
      refine Option.map_congr fun o' _ => ?_
      by_cases heq : o'.txn = o.txn
      · simp [heq, Nat.add_assoc, Nat.add_comm 1]
      · simp [heq, Ne.symm heq]

/-- Steps in a labeling from counters are at least the counters. -/
private theorem le_step_of_mem_labelFrom {c : Fin n → ℕ} {h : List (RawOp n X)}
    {o' : Op n X} (hmem : o' ∈ labelFrom c h) : c o'.txn ≤ o'.step := by
  induction h generalizing c with
  | nil => simp [labelFrom] at hmem
  | cons o h ih =>
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact le_rfl
    · refine Nat.le_trans ?_ (ih hmem)
      by_cases heq : o'.txn = o.txn
      · rw [heq, Function.update_self]
        exact Nat.le_succ _
      · rw [Function.update_of_ne heq]

/-- Labelings from counters have no repetition. -/
private theorem nodup_labelFrom (c : Fin n → ℕ) (h : List (RawOp n X)) :
    (labelFrom c h).Nodup := by
  induction h generalizing c with
  | nil => simp [labelFrom]
  | cons o h ih =>
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih _⟩
    apply Nat.not_succ_le_self (c o.txn)
    simpa only [RawOp.withStep, Function.update_self] using le_step_of_mem_labelFrom hmem

/-- Erasure inverts labeling from any counters. -/
private theorem map_erase_labelFrom (c : Fin n → ℕ) (h : List (RawOp n X)) :
    (labelFrom c h).map Op.erase = h := by
  induction h generalizing c with
  | nil => rfl
  | cons o h ih => exact congrArg (o :: ·) (ih _)

/-- **The labeling by position.** At each position `i`, the labeling of `h` holds the operation
of `h` at `i` with identifier the number of earlier operations of the same transaction; both
sides are `none` past the end. -/
theorem getElem?_label (h : List (RawOp n X)) (i : ℕ) :
    (label h)[i]? =
      h[i]?.map fun o => o.withStep ((h.take i).countP fun o' => decide (o'.txn = o.txn)) := by
  simpa [label] using getElem?_labelFrom (fun _ => 0) h i

/-- **Labelings have no repetition.** The occurrence labeling of any history, even one with
repeated values, lists each operation at most once. -/
theorem nodup_label (h : List (RawOp n X)) : (label h).Nodup :=
  nodup_labelFrom _ h

/-- **Erasure inverts labeling.** Erasing the identifiers of the occurrence labeling of `h`
gives `h`. -/
theorem map_erase_label (h : List (RawOp n X)) : (label h).map Op.erase = h :=
  map_erase_labelFrom _ h

/-- Final counters after labeling a history. -/
private def counterAfter (c : Fin n → ℕ) : List (RawOp n X) → Fin n → ℕ
  | [] => c
  | o :: h => counterAfter (Function.update c o.txn (c o.txn + 1)) h

/-- Labeling splits over append. -/
private theorem labelFrom_append (c : Fin n → ℕ) (h₁ h₂ : List (RawOp n X)) :
    labelFrom c (h₁ ++ h₂) =
      labelFrom c h₁ ++ labelFrom (counterAfter c h₁) h₂ := by
  induction h₁ generalizing c with
  | nil => rfl
  | cons o h₁ ih => exact congrArg (List.cons _) (ih _)

/-- Labeling a swapped adjacent pair gives the swapped labeled pair, with the same tail
counters: operations of different transactions do not share counters. -/
private theorem labelFrom_swap_pair (c : Fin n → ℕ) {a b : RawOp n X}
    (hne : a.txn ≠ b.txn) (t : List (RawOp n X)) :
    ∃ c₂, labelFrom c (a :: b :: t) = a.withStep (c a.txn) :: b.withStep (c b.txn) ::
        labelFrom c₂ t ∧
      labelFrom c (b :: a :: t) = b.withStep (c b.txn) :: a.withStep (c a.txn) ::
        labelFrom c₂ t := by
  refine ⟨Function.update (Function.update c a.txn (c a.txn + 1)) b.txn (c b.txn + 1), ?_, ?_⟩
  · simp [labelFrom, hne.symm]
  · rw [Function.update_comm hne]
    simp [labelFrom, hne]

/-- **Labeling commutes with swaps.** If the history `h'` is `h` with two adjacent swappable
operations exchanged, then the labeling of `h'` is obtained from the labeling of `h` by an
adjacent swap of two swappable operations. -/
theorem adjSwap_label {h h' : List (RawOp n X)} (hs : SwapStep RawOp.Swappable h h') :
    AdjSwap (label h) (label h') := by
  obtain ⟨l, t, a, b, hswap⟩ := hs
  obtain ⟨c₂, hab, hba⟩ := labelFrom_swap_pair (counterAfter (fun _ => 0) l) hswap.1 t
  rw [label, label, labelFrom_append, labelFrom_append, hab, hba]
  exact SwapStep.swap _ _ _ _ (Op.swappable_iff_erase.mpr hswap)

/-- **Swap equivalence of histories.** `h'` is reachable from `h` by zero or more exchanges of
two adjacent history operations of different transactions that do not conflict. -/
def SwapEquiv (h h' : List (RawOp n X)) : Prop :=
  Relation.ReflTransGen (SwapStep RawOp.Swappable) h h'

/-- One adjacent swap out of a labeling comes from a history swap. -/
private theorem exists_swap_of_adjSwap_label {h : List (RawOp n X)}
    {s' : List (Op n X)} (hstep : AdjSwap (label h) s') :
    ∃ h'', s' = label h'' ∧ SwapStep RawOp.Swappable h h'' := by
  revert hstep
  generalize hlabel : label h = m
  intro hstep
  obtain ⟨L, T, A, B, hswap⟩ := hstep
  have hh := map_erase_label h
  rw [hlabel, List.map_append, List.map_cons, List.map_cons] at hh
  subst h
  have hab := Op.swappable_iff_erase.mp hswap
  refine ⟨L.map Op.erase ++ B.erase :: A.erase :: T.map Op.erase, ?_,
    SwapStep.swap _ _ _ _ hab⟩
  obtain ⟨c₂, hAB, hBA⟩ :=
    labelFrom_swap_pair (counterAfter (fun _ => 0) (L.map Op.erase)) hab.1 (T.map Op.erase)
  rw [label, labelFrom_append, hAB] at hlabel
  obtain ⟨hL, htail⟩ := List.append_inj hlabel
    (by simpa using congrArg List.length (map_erase_labelFrom (fun _ => 0) (L.map Op.erase)))
  simp only [List.cons.injEq] at htail
  obtain ⟨hA, hB, hT⟩ := htail
  rw [label, labelFrom_append, hBA, hL, hB, hA, hT]

/-- Adjacent swaps out of a labeling come from history swaps. -/
private theorem exists_swap_of_reflTransGen_label {h : List (RawOp n X)}
    {s' : List (Op n X)} (hpath : Relation.ReflTransGen AdjSwap (label h) s') :
    ∃ h'', s' = label h'' ∧ SwapEquiv h h'' := by
  induction hpath with
  | refl => exact ⟨h, rfl, Relation.ReflTransGen.refl⟩
  | tail _ hstep ih =>
    obtain ⟨h'', rfl, hss⟩ := ih
    obtain ⟨h''', rfl, hstep'⟩ := exists_swap_of_adjSwap_label hstep
    exact ⟨h''', rfl, Relation.ReflTransGen.tail hss hstep'⟩

/-- **Swap reachability through the labeling.** The history `h'` is swap-equivalent to `h`
exactly when the labeling of `h'` is reachable from that of `h` by adjacent swaps. -/
theorem swapEquiv_iff_reflTransGen_label {h h' : List (RawOp n X)} :
    SwapEquiv h h' ↔ Relation.ReflTransGen AdjSwap (label h) (label h') := by
  refine ⟨fun hs => hs.lift label fun _ _ => adjSwap_label, fun hrtg => ?_⟩
  obtain ⟨h'', hs', hss⟩ := exists_swap_of_reflTransGen_label hrtg
  have heq := congrArg (List.map Op.erase) hs'
  rw [map_erase_label, map_erase_label] at heq
  exact heq ▸ hss

/-- **Swap equivalence of histories is symmetric.** If `h'` is swap-equivalent to `h`, then `h`
is swap-equivalent to `h'`. -/
theorem SwapEquiv.symm {h h' : List (RawOp n X)} (hs : SwapEquiv h h') : SwapEquiv h' h :=
  swapEquiv_iff_reflTransGen_label.mpr
    (reflTransGen_adjSwap_symm (swapEquiv_iff_reflTransGen_label.mp hs))

/-- **Transaction order in a history.** Transaction `i` precedes transaction `j` in `h` when
every position of `h` holding an operation of `i` is smaller than every position holding an
operation of `j`. -/
def HistoryTxnBefore (h : List (RawOp n X)) (i j : Fin n) : Prop :=
  ∀ (p q : ℕ) (a b : RawOp n X), h[p]? = some a → h[q]? = some b → a.txn = i → b.txn = j →
    p < q

/-- **Serial history.** For any two distinct transactions, all occurrences of operations of one
precede all occurrences of operations of the other in `h`. -/
def IsSerialHistory (h : List (RawOp n X)) : Prop :=
  ∀ i j, i ≠ j → HistoryTxnBefore h i j ∨ HistoryTxnBefore h j i

/-- If the labeling of `h` has operation `A` at position `p`, then `h` has the erasure of `A`
at `p`. -/
private theorem getElem?_erase_of_label {h : List (RawOp n X)} {A : Op n X} {p : ℕ}
    (hp : (label h)[p]? = some A) : h[p]? = some A.erase := by
  rw [getElem?_label] at hp
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hp
  exact ha

/-- If history `h` has operation `a` at position `p`, its labeling has `a` with some occurrence
identifier at `p`. -/
private theorem exists_getElem?_label {h : List (RawOp n X)} {a : RawOp n X} {p : ℕ}
    (hp : h[p]? = some a) : ∃ k, (label h)[p]? = some (a.withStep k) :=
  ⟨_, by rw [getElem?_label, hp]; rfl⟩

/-- Transaction order transfers through the labeling. -/
private theorem txnBefore_label_iff (h : List (RawOp n X)) (i j : Fin n) :
    TxnBefore (label h) i j ↔ HistoryTxnBefore h i j := by
  constructor
  · intro htb p q a b hpa hqb hai hbj
    obtain ⟨_, hA⟩ := exists_getElem?_label hpa
    obtain ⟨_, hB⟩ := exists_getElem?_label hqb
    obtain ⟨p', q', hpq, hp', hq'⟩ := pair_sublist_iff_getElem?.mp
      (htb _ (List.mem_of_getElem? hA) _ (List.mem_of_getElem? hB) hai hbj)
    have hp : p = p' := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hA).1
      (nodup_label h)).mp (hA.trans hp'.symm)
    have hq : q = q' := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hB).1
      (nodup_label h)).mp (hB.trans hq'.symm)
    rwa [hp, hq]
  · intro htb A hAm B hBm hAi hBj
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hAm
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hBm
    have hpq := htb p q A.erase B.erase (getElem?_erase_of_label hp)
      (getElem?_erase_of_label hq) hAi hBj
    exact pair_sublist_iff_getElem?.mpr ⟨p, q, hpq, hp, hq⟩

/-- **Seriality through the labeling**: `label h` is serial iff `h` is a serial history. -/
theorem isSerial_label_iff (h : List (RawOp n X)) : IsSerial (label h) ↔ IsSerialHistory h := by
  simp only [IsSerial, IsSerialHistory, txnBefore_label_iff]

/-- **Precedence edge of a history.** Some position of `h` holds an operation of `i` and a later
position holds an operation of `j` that conflicts with it. -/
def HistoryPrecedenceEdge (h : List (RawOp n X)) (i j : Fin n) : Prop :=
  ∃ (p q : ℕ) (a b : RawOp n X), p < q ∧ h[p]? = some a ∧ h[q]? = some b ∧ a.txn = i ∧
    b.txn = j ∧ a.Conflicts b

/-- **Precedence edges through the labeling**: `label h` and `h` have the same edges. -/
theorem precedenceEdge_label_iff (h : List (RawOp n X)) (i j : Fin n) :
    PrecedenceEdge (label h) i j ↔ HistoryPrecedenceEdge h i j := by
  constructor
  · rintro ⟨A, _, B, _, hAi, hBj, hAB, hsub⟩
    obtain ⟨p, q, hpq, hpA, hqB⟩ := pair_sublist_iff_getElem?.mp hsub
    exact ⟨p, q, A.erase, B.erase, hpq, getElem?_erase_of_label hpA, getElem?_erase_of_label hqB,
      hAi, hBj, Op.conflicts_iff_erase.mp hAB⟩
  · rintro ⟨p, q, a, b, hpq, hpa, hqb, hai, hbj, hab⟩
    obtain ⟨_, hA⟩ := exists_getElem?_label hpa
    obtain ⟨_, hB⟩ := exists_getElem?_label hqb
    exact ⟨_, List.mem_of_getElem? hA, _, List.mem_of_getElem? hB, hai, hbj,
      Op.conflicts_iff_erase.mpr hab, pair_sublist_iff_getElem?.mpr ⟨p, q, hpq, hA, hB⟩⟩

/-! ### Locked schedules -/

/-- **Relabeling from counters.** Gives each read or write of a locked schedule the current
value of its transaction's counter in `c` as identifier, then increments that counter; lock
requests and releases are kept and leave the counters unchanged. -/
def relabelFrom (c : Fin n → ℕ) : List (Action n X) → List (Action n X)
  | [] => []
  | .op o :: s =>
    .op (o.erase.withStep (c o.txn)) :: relabelFrom (Function.update c o.txn (c o.txn + 1)) s
  | .lock t x m :: s => .lock t x m :: relabelFrom c s
  | .unlock t x :: s => .unlock t x :: relabelFrom c s

/-- **Occurrence relabeling of a locked schedule.** Gives the `k`-th read or write (from `0`,
counting reads and writes only) of each transaction the identifier `k`; every lock request,
release and position is unchanged. -/
def relabel (s : List (Action n X)) : List (Action n X) := relabelFrom (fun _ => 0) s

/-- **Forgetting an identifier**: a read or write gets identifier `0`; lock actions stay. -/
def Action.forgetStep : Action n X → Action n X
  | .op o => .op { o with step := 0 }
  | .lock t x m => .lock t x m
  | .unlock t x => .unlock t x

/-- Forgetting identifiers after relabeling from any counters gives the same result as
forgetting them alone. -/
private theorem map_forgetStep_relabelFrom (c : Fin n → ℕ) (s : List (Action n X)) :
    (relabelFrom c s).map Action.forgetStep = s.map Action.forgetStep := by
  induction s generalizing c with
  | nil => rfl
  | cons a s ih => cases a <;> exact congrArg (List.cons _) (ih _)

/-- Relabeling preserves positions up to forgotten identifiers. -/
private theorem getElem?_forgetStep_relabelFrom (c : Fin n → ℕ) (s : List (Action n X))
    (i : ℕ) :
    ((relabelFrom c s)[i]?.map Action.forgetStep) = (s[i]?.map Action.forgetStep) := by
  rw [← List.getElem?_map, map_forgetStep_relabelFrom, List.getElem?_map]

/-- Relabeled reads and writes come from original ones. -/
private theorem exists_op_of_getElem?_relabelFrom {c : Fin n → ℕ} {s : List (Action n X)}
    {i : ℕ} {o : Op n X} (h : (relabelFrom c s)[i]? = some (.op o)) :
    ∃ o', s[i]? = some (.op o') ∧ o'.txn = o.txn ∧ o'.access = o.access ∧
      o'.item = o.item := by
  have hmap := getElem?_forgetStep_relabelFrom c s i
  rw [h] at hmap
  obtain ⟨a, hs, ha⟩ := Option.map_eq_some_iff.mp hmap.symm
  cases a <;> simp_all [Action.forgetStep]

/-- Original reads and writes come from relabeled ones. -/
private theorem exists_op_of_getElem?_relabelFrom' {c : Fin n → ℕ} {s : List (Action n X)}
    {i : ℕ} {o' : Op n X} (h : s[i]? = some (.op o')) :
    ∃ o, (relabelFrom c s)[i]? = some (.op o) ∧ o.txn = o'.txn ∧ o.access = o'.access ∧
      o.item = o'.item := by
  have hmap := getElem?_forgetStep_relabelFrom c s i
  rw [h] at hmap
  obtain ⟨b, hs, hb⟩ := Option.map_eq_some_iff.mp hmap
  cases b <;> simp_all [Action.forgetStep]

/-- Relabeling keeps every action that is not a read or write in place: for such an action `a`,
`relabelFrom c s` has `a` at position `i` iff `s` does. -/
private theorem getElem?_relabelFrom_iff_of_ne_op {c : Fin n → ℕ} {s : List (Action n X)}
    {i : ℕ} {a : Action n X} (ha : ∀ o, a ≠ .op o) :
    (relabelFrom c s)[i]? = some a ↔ s[i]? = some a := by
  have hforget : ∀ b : Action n X, b.forgetStep = a.forgetStep → b = a := by
    intro b hb
    cases a <;> cases b <;> simp_all [Action.forgetStep]
  have hmap := getElem?_forgetStep_relabelFrom c s i
  constructor
  · intro h
    rw [h] at hmap
    obtain ⟨b, hs, hb⟩ := Option.map_eq_some_iff.mp hmap.symm
    rwa [← hforget b hb]
  · intro h
    rw [h] at hmap
    obtain ⟨b, hs, hb⟩ := Option.map_eq_some_iff.mp hmap
    rwa [← hforget b hb]

/-- Relabeled lock requests are the same requests. -/
private theorem getElem?_lock_relabelFrom_iff {c : Fin n → ℕ} {s : List (Action n X)}
    {i : ℕ} {t : Fin n} {x : X} {m : LockMode} :
    (relabelFrom c s)[i]? = some (.lock t x m) ↔ s[i]? = some (.lock t x m) :=
  getElem?_relabelFrom_iff_of_ne_op (by simp)

/-- Relabeled releases are the same releases. -/
private theorem getElem?_unlock_relabelFrom_iff {c : Fin n → ℕ} {s : List (Action n X)}
    {i : ℕ} {t : Fin n} {x : X} :
    (relabelFrom c s)[i]? = some (.unlock t x) ↔ s[i]? = some (.unlock t x) :=
  getElem?_relabelFrom_iff_of_ne_op (by simp)

/-- Relabeling preserves holding a lock. -/
private theorem holdsBefore_relabelFrom_iff {c : Fin n → ℕ} {s : List (Action n X)}
    {t : Fin n} {x : X} {m : LockMode} {p : ℕ} :
    HoldsBefore (relabelFrom c s) t x m p ↔ HoldsBefore s t x m p := by
  simp only [HoldsBefore, getElem?_lock_relabelFrom_iff, getElem?_unlock_relabelFrom_iff,
    ne_eq]

/-- Reads and writes of a relabeling from counters. -/
private theorem ops_relabelFrom (c : Fin n → ℕ) (s : List (Action n X)) :
    ops (relabelFrom c s) = labelFrom c ((ops s).map Op.erase) := by
  induction s generalizing c with
  | nil => rfl
  | cons a s ih =>
    cases a with
    | op o => exact congrArg (List.cons _) (ih _)
    | lock t x m => exact ih c
    | unlock t x => exact ih c

/-- **Relabeling changes only identifiers.** With identifiers forgotten, the relabeling of `s`
equals `s` position by position. -/
theorem map_forgetStep_relabel (s : List (Action n X)) :
    (relabel s).map Action.forgetStep = s.map Action.forgetStep :=
  map_forgetStep_relabelFrom _ s

/-- **Reads and writes of the relabeling.** They are the occurrence labeling of the erased
reads and writes of `s`. -/
theorem ops_relabel (s : List (Action n X)) :
    ops (relabel s) = label ((ops s).map Op.erase) :=
  ops_relabelFrom _ s

/-- **The relabeling has distinct reads and writes**, for every locked schedule `s`. -/
theorem nodup_ops_relabel (s : List (Action n X)) : (ops (relabel s)).Nodup := by
  rw [ops_relabel]
  exact nodup_label _

/-- **Lock coverage holds for `relabel s` iff it holds for `s`.** -/
theorem locksCover_relabel_iff (s : List (Action n X)) :
    LocksCover (relabel s) ↔ LocksCover s := by
  constructor
  · intro hwf p o' hpos'
    obtain ⟨o, hpos, htxn, hacc, hitem⟩ := exists_op_of_getElem?_relabelFrom' hpos'
    simpa only [relabel, holdsBefore_relabelFrom_iff, htxn, hacc, hitem] using hwf p o hpos
  · intro hwf p o hpos
    obtain ⟨o', hpos', htxn, hacc, hitem⟩ := exists_op_of_getElem?_relabelFrom hpos
    simpa only [relabel, holdsBefore_relabelFrom_iff, htxn, hacc, hitem] using hwf p o' hpos'

/-- **Legality holds for `relabel s` iff it holds for `s`.** -/
theorem legal_relabel_iff (s : List (Action n X)) : Legal (relabel s) ↔ Legal s := by
  have hlen : (relabel s).length = s.length := by
    simpa using congrArg List.length (map_forgetStep_relabel s)
  simp only [Legal, LegalAt, hlen]
  simp only [relabel, holdsBefore_relabelFrom_iff]

/-- **The two-phase property holds for `relabel s` iff it holds for `s`.** -/
theorem twoPhase_relabel_iff (s : List (Action n X)) : TwoPhase (relabel s) ↔ TwoPhase s := by
  simp only [TwoPhase, relabel, getElem?_unlock_relabelFrom_iff, getElem?_lock_relabelFrom_iff]

/-- **The strict two-phase property holds for `relabel s` iff it holds for `s`.** -/
theorem strictTwoPhase_relabel_iff (s : List (Action n X)) :
    StrictTwoPhase (relabel s) ↔ StrictTwoPhase s := by
  refine and_congr (twoPhase_relabel_iff s) ?_
  simp only [relabel, getElem?_unlock_relabelFrom_iff, holdsBefore_relabelFrom_iff]
  constructor <;> intro h t x p hp hx q o hq ho
  · obtain ⟨o', hq', hotxn, -, -⟩ := exists_op_of_getElem?_relabelFrom' hq
    exact h t x p hp hx q o' hq' (hotxn.trans ho)
  · obtain ⟨o', hq', hotxn, -, -⟩ := exists_op_of_getElem?_relabelFrom hq
    exact h t x p hp hx q o' hq' (hotxn.trans ho)

/-! ### Serializability of histories -/

/-- **Swap-serializable history.** Some serial history is reachable from `h` by zero or more
exchanges of adjacent operations of different transactions that do not conflict. -/
def SwapSerializable (h : List (RawOp n X)) : Prop := ∃ h', SwapEquiv h h' ∧ IsSerialHistory h'

/-- **Swap serializability is conflict serializability of the labeling.** A history is
swap-serializable exactly when its occurrence labeling is conflict-serializable. -/
theorem swapSerializable_iff_conflictSerializable_label (h : List (RawOp n X)) :
    SwapSerializable h ↔ ConflictSerializable (label h) := by
  simp only [ConflictSerializable, conflictEquiv_iff_reflTransGen_adjSwap (nodup_label h)]
  constructor
  · rintro ⟨h', hss, hser⟩
    exact ⟨label h', (isSerial_label_iff h').mpr hser, swapEquiv_iff_reflTransGen_label.mp hss⟩
  · rintro ⟨s', hser, hpath⟩
    obtain ⟨h'', rfl, hss⟩ := exists_swap_of_reflTransGen_label hpath
    exact ⟨h'', hss, (isSerial_label_iff h'').mp hser⟩

/-- **Precedence graph of the labeling.** It has an edge from `i` to `j` exactly when the history
`h` has a precedence edge from `i` to `j`. -/
theorem edge_precedenceGraph_label_iff [DecidableEq X] (h : List (RawOp n X)) (i j : Fin n) :
    (precedenceGraph (label h)).Edge i j ↔ HistoryPrecedenceEdge h i j :=
  edge_precedenceGraph.trans (precedenceEdge_label_iff h i j)

/-- **Serializability theorem for histories.** A history, possibly with repeated values, is
swap-serializable exactly when the precedence graph of its occurrence labeling is acyclic. -/
theorem swapSerializable_iff_isAcyclic [DecidableEq X] (h : List (RawOp n X)) :
    SwapSerializable h ↔ TopologicalSort.IsAcyclic (precedenceGraph (label h)) := by
  rw [swapSerializable_iff_conflictSerializable_label,
    conflictSerializable_iff_isAcyclic (nodup_label h)]

/-- **Serial witness.** If `order` is a topological order of the precedence graph of the
labeling of `h` (for instance one computed by `TopologicalSort.sort`), then stably sorting the
labeling by the position of each transaction in `order` and erasing the identifiers gives a
serial history reachable from `h` by swaps. -/
theorem isSerialHistory_and_swapEquiv_serialize [DecidableEq X] {h : List (RawOp n X)}
    {order : List (Fin n)}
    (horder : TopologicalSort.IsTopologicalOrder (precedenceGraph (label h)) order) :
    IsSerialHistory ((serialize order (label h)).map Op.erase) ∧
      SwapEquiv h ((serialize order (label h)).map Op.erase) := by
  have hce := conflictEquiv_serialize (nodup_label h) horder
  have hpath := (conflictEquiv_iff_reflTransGen_adjSwap (nodup_label h)).mp hce
  obtain ⟨h'', hs', hss⟩ := exists_swap_of_reflTransGen_label hpath
  have hser : IsSerial (serialize order (label h)) :=
    isSerial_serialize (label h) (fun i => (horder.2.1 i).mpr (List.mem_finRange i))
  rw [hs'] at hser ⊢
  rw [map_erase_label]
  exact ⟨(isSerial_label_iff h'').mp hser, hss⟩

/-- **Two-phase locking theorem for histories.** If a locked schedule is covered by locks, legal
and two-phase, its erased reads and writes form a swap-serializable history. No hypothesis on
repeated operations is needed. -/
theorem TwoPhase.swapSerializable_map_erase_ops {s : List (Action n X)} (hwf : LocksCover s)
    (hl : Legal s) (h2 : TwoPhase s) : SwapSerializable ((ops s).map Op.erase) := by
  have hcs := TwoPhase.conflictSerializable (nodup_ops_relabel s)
    ((locksCover_relabel_iff s).mpr hwf) ((legal_relabel_iff s).mpr hl)
    ((twoPhase_relabel_iff s).mpr h2)
  rw [ops_relabel] at hcs
  exact (swapSerializable_iff_conflictSerializable_label _).mpr hcs

/-- **Strict two-phase locking theorem for histories.** If a locked schedule is covered by
locks, legal and strict two-phase (exclusive locks released only after the transaction's last
read or write; there are no commit or abort actions), its erased reads and writes form a
swap-serializable history, with no hypothesis on repeated operations. -/
theorem StrictTwoPhase.swapSerializable_map_erase_ops {s : List (Action n X)}
    (hwf : LocksCover s) (hl : Legal s) (h : StrictTwoPhase s) :
    SwapSerializable ((ops s).map Op.erase) := by
  have hcs := StrictTwoPhase.conflictSerializable (nodup_ops_relabel s)
    ((locksCover_relabel_iff s).mpr hwf) ((legal_relabel_iff s).mpr hl)
    ((strictTwoPhase_relabel_iff s).mpr h)
  rw [ops_relabel] at hcs
  exact (swapSerializable_iff_conflictSerializable_label _).mpr hcs

end Cslib.Databases
