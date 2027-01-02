/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.PhysicalJoins
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Physical join operators: output multiplicities

The physical join operators of `CSLibExt.Databases.PhysicalJoins` (nested-loop, block
nested-loop, merge, sort-merge and hash join) keep every input occurrence. This file proves that
they compute the natural join under bag semantics: each compatible pair of an occurrence in the
left input and an occurrence in the right input yields exactly one output occurrence, and
nothing is deduplicated.

The specification `occurrenceJoin` is the natural join of multisets of tuples (a function on
multisets of untyped tuples, not a type of bag relations). Its multiplicities are counts of
producing pairs (`count_occurrenceJoin`); for inputs over `S` and `S'` they are products of the
multiplicities of the restrictions (`count_occurrenceJoin_of_isOver`), and zero off `S ∪ S'`
(`count_occurrenceJoin_of_not_isOver`). Each operator's output, as a multiset, equals
`occurrenceJoin` of its inputs under the hypotheses of its set-semantics theorem. For
nested-loop, block nested-loop, sort-merge and hash join, the `count_*_of_isOver` theorems
state the product law on lists; merge join has `coe_mergeJoin` only.

## References

* A. Silberschatz, H. F. Korth and S. Sudarshan, *Database System Concepts*, 7th edition,
  McGraw-Hill, 2019, Chapter 15 (Query Processing): nested-loop join, block nested-loop join,
  merge join and hash join.
* T. J. Green, G. Karvounarakis and V. Tannen, *Provenance semirings*, Proceedings of the 26th
  ACM SIGMOD-SIGACT-SIGART Symposium on Principles of Database Systems (PODS), 2007, 31–40,
  doi:10.1145/1265530.1265535, Definition 3.2: the natural join of K-relations, which over the
  natural numbers is the bag natural join that `occurrenceJoin` specifies.

The Lean definitions and proofs here are original.
-/

@[expose] public section

namespace Cslib.Databases

open Tuple

/-! ### Occurrence semantics of the natural join -/

/-- **Natural join of multisets of tuples (occurrence semantics).** For multisets `r` and `s`
of tuples, every pair of an occurrence of `t` in `r` and an occurrence of `u` in `s` with `t`
and `u` compatible contributes one occurrence of `merge t u`; nothing is deduplicated. This is
the multiplicity specification of the physical join operators on untyped tuples, not a type
of bag relations. Deciding compatibility needs `[Fintype A]` and `[DecidableEq D]`. -/
def occurrenceJoin {A D : Type*} [Fintype A] [DecidableEq D] (r s : Multiset (Tuple A D)) :
    Multiset (Tuple A D) :=
  ((r ×ˢ s).filter fun p => Compatible p.1 p.2).map fun p => merge p.1 p.2

/-- **Multiplicities in the occurrence join, untyped tuples.** For all multisets `r` and `s`
of tuples and every tuple `w`, the multiplicity of `w` in `occurrenceJoin r s` is the number of
pairs of occurrences `(t, u)` in `r ×ˢ s` with `t` and `u` compatible and `merge t u = w`. No
schema hypothesis is needed. Needs `[Fintype A]` and `[DecidableEq D]`. -/
theorem count_occurrenceJoin {A D : Type*} [Fintype A] [DecidableEq D]
    (r s : Multiset (Tuple A D)) (w : Tuple A D) :
    (occurrenceJoin r s).count w =
      Multiset.card ((r ×ˢ s).filter fun p => Compatible p.1 p.2 ∧ merge p.1 p.2 = w) := by
  rw [occurrenceJoin, Multiset.count_map, Multiset.filter_filter]
  exact congrArg _ (Multiset.filter_congr fun p _ => by rw [and_comm, eq_comm])

/-- **The occurrence join refines the natural join.** For all multisets `r` and `s` of tuples,
the set of tuples of `occurrenceJoin r s` is the natural join of the sets of tuples of `r` and
`s`. Needs `[Fintype A]` and `[DecidableEq D]`. -/
theorem occurrenceJoin_toFinset {A D : Type*} [Fintype A] [DecidableEq D]
    (r s : Multiset (Tuple A D)) :
    (occurrenceJoin r s).toFinset = join r.toFinset s.toFinset := by
  ext x
  simp [occurrenceJoin, mem_join, and_assoc]

/-- **Multiplicities in a product of multisets.** For multisets `r` and `s`, the multiplicity
of the pair `(a, b)` in `r ×ˢ s` is the product of the multiplicity of `a` in `r` and the
multiplicity of `b` in `s`. Needs `[DecidableEq α]` and `[DecidableEq β]`. -/
private theorem count_product {α β : Type*} [DecidableEq α] [DecidableEq β]
    (r : Multiset α) (s : Multiset β) (a : α) (b : β) :
    (r ×ˢ s).count (a, b) = r.count a * s.count b := by
  induction r using Multiset.induction_on with
  | empty => simp
  | cons x r ih =>
    rw [Multiset.cons_product, Multiset.count_add, ih, Multiset.count_cons, Nat.add_mul,
      Nat.add_comm]
    by_cases hxa : a = x
    · subst hxa
      simp [Multiset.count_map_eq_count' _ _ (Prod.mk_right_injective a)]
    · simp [hxa, Ne.symm hxa]

/-- **Product law for exact-schema inputs.** If every tuple of `r` is over the schema `S`, every
tuple of `s` is over the schema `S'`, and the tuple `w` is over `S ∪ S'`, then the multiplicity
of `w` in `occurrenceJoin r s` is the multiplicity of `w.restrict S` in `r` times the
multiplicity of `w.restrict S'` in `s`. Needs `[Fintype A]`, `[DecidableEq A]` and
`[DecidableEq D]`. -/
theorem count_occurrenceJoin_of_isOver {A D : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq D] {S S' : Finset A} {r s : Multiset (Tuple A D)} (hr : ∀ t ∈ r, t.IsOver S)
    (hs : ∀ u ∈ s, u.IsOver S') {w : Tuple A D} (hw : w.IsOver (S ∪ S')) :
    (occurrenceJoin r s).count w = r.count (w.restrict S) * s.count (w.restrict S') := by
  have hfil : ((r ×ˢ s).filter fun p => Compatible p.1 p.2 ∧ merge p.1 p.2 = w) =
      (r ×ˢ s).filter fun p => (w.restrict S, w.restrict S') = p := by
    apply Multiset.filter_congr
    rintro ⟨t, u⟩ hp
    obtain ⟨ht, hu⟩ := Multiset.mem_product.mp hp
    have h₁ : IsOver S {t} := by simpa [IsOver] using hr t ht
    have h₂ : IsOver S' {u} := by simpa [IsOver] using hs u hu
    simpa [mem_join, hw] using (mem_join_iff h₁ h₂ (t := w))
  rw [count_occurrenceJoin, hfil, ← Multiset.count_eq_card_filter_eq, count_product]

/-- **No malformed output tuples.** If every tuple of `r` is over the schema `S` and every tuple
of `s` is over the schema `S'`, then a tuple `w` that is not over `S ∪ S'` has multiplicity
zero in `occurrenceJoin r s`. Needs `[Fintype A]`, `[DecidableEq A]` and `[DecidableEq D]`. -/
theorem count_occurrenceJoin_of_not_isOver {A D : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq D] {S S' : Finset A} {r s : Multiset (Tuple A D)} (hr : ∀ t ∈ r, t.IsOver S)
    (hs : ∀ u ∈ s, u.IsOver S') {w : Tuple A D} (hw : ¬ w.IsOver (S ∪ S')) :
    (occurrenceJoin r s).count w = 0 := by
  rw [count_occurrenceJoin, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro p hp hcon
  rw [Multiset.mem_product] at hp
  obtain ⟨ht, hu⟩ := hp
  obtain ⟨-, hmer⟩ := hcon
  apply hw
  rw [← hmer]
  exact Tuple.isOver_merge (hr p.1 ht) (hs p.2 hu)

/-- **The occurrence join distributes over sums on the left.** For multisets `r`, `r'` and
`s` of tuples, joining `r + r'` with `s` is the sum of the separate joins. Needs `[Fintype A]`
and `[DecidableEq D]`. -/
private theorem occurrenceJoin_add_left {A D : Type*} [Fintype A] [DecidableEq D]
    (r r' s : Multiset (Tuple A D)) :
    occurrenceJoin (r + r') s = occurrenceJoin r s + occurrenceJoin r' s := by
  unfold occurrenceJoin
  rw [Multiset.add_product, Multiset.filter_add, Multiset.map_add]

/-- **The occurrence join distributes over sums on the right.** For multisets `r`, `s` and `s'`
of tuples, joining `r` with `s + s'` is the sum of the separate joins. Needs `[Fintype A]` and
`[DecidableEq D]`. -/
private theorem occurrenceJoin_add_right {A D : Type*} [Fintype A] [DecidableEq D]
    (r s s' : Multiset (Tuple A D)) :
    occurrenceJoin r (s + s') = occurrenceJoin r s + occurrenceJoin r s' := by
  unfold occurrenceJoin
  rw [Multiset.product_add, Multiset.filter_add, Multiset.map_add]

/-- **The occurrence join vanishes when no pair is compatible.** If no tuple of `r` is
compatible with any tuple of `s`, the occurrence join is empty. Needs `[Fintype A]` and
`[DecidableEq D]`. -/
private theorem occurrenceJoin_eq_zero {A D : Type*} [Fintype A] [DecidableEq D]
    {r s : Multiset (Tuple A D)} (h : ∀ t ∈ r, ∀ u ∈ s, ¬ Compatible t u) :
    occurrenceJoin r s = 0 := by
  unfold occurrenceJoin
  have hempty : ((r ×ˢ s).filter fun p => Compatible p.1 p.2) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro p hp hcomp
    rw [Multiset.mem_product] at hp
    exact h p.1 hp.1 p.2 hp.2 hcomp
  rw [hempty, Multiset.map_zero]

/-! ### The physical operators compute the occurrence join -/

/-- **Nested-loop join computes the occurrence join (bag semantics).** For all lists `r` and
`s` of tuples, the multiset of output tuples of `nestedLoopJoin r s` is `occurrenceJoin r s`:
one output occurrence per compatible pair of input occurrences. Needs `[Fintype A]` and
`[DecidableEq D]`. -/
theorem coe_nestedLoopJoin {A D : Type*} [Fintype A] [DecidableEq D] (r s : List (Tuple A D)) :
    (nestedLoopJoin r s : Multiset (Tuple A D)) = occurrenceJoin r s := by
  induction r with
  | nil => simp [nestedLoopJoin, occurrenceJoin]
  | cons t r ih =>
    rw [nestedLoopJoin, List.flatMap_cons, ← Multiset.coe_add, ← nestedLoopJoin, ih,
      ← Multiset.cons_coe]
    simp only [occurrenceJoin, Multiset.cons_product, Multiset.filter_add, Multiset.map_add,
      Multiset.filter_map, Multiset.map_map]
    rfl

/-- **Block nested-loop join over a single outer block.** For a block `rb` and a list `ss`
of inner blocks, the multiset of output tuples of joining `rb` with each block of `ss` is the
occurrence join of `rb` with the concatenated inner input `ss.flatten`. Needs `[Fintype A]`
and `[DecidableEq D]`. -/
private theorem coe_blockNestedLoopJoin_single {A D : Type*} [Fintype A] [DecidableEq D]
    (rb : List (Tuple A D)) (ss : List (List (Tuple A D))) :
    ((ss.flatMap fun sb => nestedLoopJoin rb sb : List (Tuple A D)) :
      Multiset (Tuple A D)) = occurrenceJoin rb ss.flatten := by
  induction ss with
  | nil => simp [occurrenceJoin]
  | cons sb ss ih =>
    rw [List.flatMap_cons, ← Multiset.coe_add, coe_nestedLoopJoin, ih, List.flatten_cons,
      ← Multiset.coe_add, occurrenceJoin_add_right]

/-- **Block nested-loop join computes the occurrence join (bag semantics), for every partition
of the inputs into blocks.** For all lists of blocks `rs` and `ss`, the multiset of output
tuples is the occurrence join of the concatenated inputs `rs.flatten` and `ss.flatten`. No
hypothesis on block sizes is needed. Needs `[Fintype A]` and `[DecidableEq D]`. -/
theorem coe_blockNestedLoopJoin {A D : Type*} [Fintype A] [DecidableEq D]
    (rs ss : List (List (Tuple A D))) :
    (blockNestedLoopJoin rs ss : Multiset (Tuple A D)) = occurrenceJoin rs.flatten ss.flatten := by
  induction rs with
  | nil => simp [blockNestedLoopJoin, occurrenceJoin]
  | cons rb rs ih =>
    rw [blockNestedLoopJoin, List.flatMap_cons, ← Multiset.coe_add, ← blockNestedLoopJoin, ih,
      List.flatten_cons, ← Multiset.coe_add, occurrenceJoin_add_left,
      coe_blockNestedLoopJoin_single]

/-- **Merge join computes the occurrence join (bag semantics).** Hypotheses: a linear order on
the key type `κ`; both inputs sorted by `key` (`hr`, `hs`, as `List.Pairwise` of `≤` on keys);
and `key` is a join key for these inputs (`hkey`): compatible tuples of `r` and `s` have equal
keys. Every compatible pair of input occurrences, duplicates within equal-key groups included,
yields exactly one output occurrence. Needs `[Fintype A]` and `[DecidableEq D]`. -/
theorem coe_mergeJoin {A D κ : Type*} [Fintype A] [DecidableEq D] [LinearOrder κ]
    {key : Tuple A D → κ} {r s : List (Tuple A D)}
    (hr : r.Pairwise fun t t' => key t ≤ key t') (hs : s.Pairwise fun u u' => key u ≤ key u')
    (hkey : ∀ t ∈ r, ∀ u ∈ s, Compatible t u → key t = key u) :
    (mergeJoin key r s : Multiset (Tuple A D)) = occurrenceJoin r s := by
  unfold mergeJoin
  rw [mergeJoinAux_eq_nestedLoopJoin _ le_rfl hr hs hkey, coe_nestedLoopJoin]

/-- **Sort-merge join computes the occurrence join (bag semantics).** Hypotheses: a linear
order on the key type `κ`, and `key` is a join key for the inputs (`hkey`): compatible tuples
of `r` and `s` have equal keys. The inputs need not be sorted. Needs `[Fintype A]` and
`[DecidableEq D]`. -/
theorem coe_sortMergeJoin {A D κ : Type*} [Fintype A] [DecidableEq D] [LinearOrder κ]
    {key : Tuple A D → κ} {r s : List (Tuple A D)}
    (hkey : ∀ t ∈ r, ∀ u ∈ s, Compatible t u → key t = key u) :
    (sortMergeJoin key r s : Multiset (Tuple A D)) = occurrenceJoin r s := by
  have hr := List.mergeSort_perm r fun t t' => decide (key t ≤ key t')
  have hs := List.mergeSort_perm s fun u u' => decide (key u ≤ key u')
  unfold sortMergeJoin
  refine (coe_mergeJoin ?_ ?_ ?_).trans ?_
  · exact List.pairwise_mergeSort' (key ⁻¹'o (· ≤ ·)) r
  · exact List.pairwise_mergeSort' (key ⁻¹'o (· ≤ ·)) s
  · exact fun t ht u hu => hkey t (hr.mem_iff.mp ht) u (hs.mem_iff.mp hu)
  · rw [Multiset.coe_eq_coe.mpr hr, Multiset.coe_eq_coe.mpr hs]

/-- **The restriction to the common attributes is a join key.** If every tuple of the list `r`
is over the schema `S` and every tuple of the list `s` is over the schema `S'`, then for every
map `enc`, compatible tuples `t ∈ r` and `u ∈ s` have equal keys `enc (t.restrict (S ∩ S'))`
and `enc (u.restrict (S ∩ S'))`. Needs `[Fintype A]`, `[DecidableEq A]` and
`[DecidableEq D]`. -/
private theorem restrict_inter_key_eq_of_compatible {A D κ : Type*} [Fintype A]
    [DecidableEq A] [DecidableEq D] {S S' : Finset A} (enc : Tuple A D → κ)
    {r s : List (Tuple A D)} (hr : IsOver S r.toFinset) (hs : IsOver S' s.toFinset) :
    ∀ t ∈ r, ∀ u ∈ s, Compatible t u →
      enc (t.restrict (S ∩ S')) = enc (u.restrict (S ∩ S')) :=
  fun t ht u hu hcomp => congrArg enc (Tuple.restrict_inter_eq_of_compatible
    (hr t (List.mem_toFinset.mpr ht)) (hs u (List.mem_toFinset.mpr hu)) hcomp)

/-- **Sort-merge join of relations on their common attributes (bag semantics).** If every
tuple of the list `r` is over the schema `S` and every tuple of the list `s` is over the schema
`S'`, then sort-merge join with the key `enc (t.restrict (S ∩ S'))`, for any map `enc` into a
linear order `κ`, computes the occurrence join. Needs `[Fintype A]`, `[DecidableEq A]` and
`[DecidableEq D]`. -/
theorem coe_sortMergeJoin_of_isOver {A D κ : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq D] [LinearOrder κ] {S S' : Finset A} (enc : Tuple A D → κ)
    {r s : List (Tuple A D)} (hr : IsOver S r.toFinset) (hs : IsOver S' s.toFinset) :
    (sortMergeJoin (fun t => enc (t.restrict (S ∩ S'))) r s : Multiset (Tuple A D)) =
      occurrenceJoin r s := by
  exact coe_sortMergeJoin (restrict_inter_key_eq_of_compatible enc hr hs)

/-- **Hash join computes the occurrence join (bag semantics), for every partitioning
function.** Hypothesis: `key` is a join key for the inputs (`hkey`): compatible tuples of `r`
and `s` have equal keys. The number of partitions `m` and the function `h` are arbitrary
(collisions allowed); each compatible pair of input occurrences is emitted in exactly one
partition. Needs `[Fintype A]` and `[DecidableEq D]`. -/
theorem coe_hashJoin {A D κ : Type*} [Fintype A] [DecidableEq D] {m : ℕ}
    {key : Tuple A D → κ} (h : κ → Fin m) {r s : List (Tuple A D)}
    (hkey : ∀ t ∈ r, ∀ u ∈ s, Compatible t u → key t = key u) :
    (hashJoin key h r s : Multiset (Tuple A D)) = occurrenceJoin r s := by
  let bucket (l : List (Tuple A D)) (i : Fin m) := l.filter fun t => decide (h (key t) = i)
  -- A tuple in bucket `i` can only join with tuples in the same bucket.
  have hpart (i : Fin m) : (nestedLoopJoin (bucket r i) (bucket s i) : Multiset (Tuple A D)) =
      occurrenceJoin (bucket r i) s := by
    unfold bucket
    simp only [coe_nestedLoopJoin, ← Multiset.filter_coe]
    conv_rhs => rw [← Multiset.filter_add_not (fun u => h (key u) = i) (↑s : Multiset _)]
    rw [occurrenceJoin_add_right, left_eq_add]
    refine occurrenceJoin_eq_zero fun t ht u hu hcomp => ?_
    rw [Multiset.mem_filter] at ht hu
    exact hu.2 (hkey t ht.1 u hu.1 hcomp ▸ ht.2)
  -- Joining with `s` is additive in the outer input.
  let J : Multiset (Tuple A D) →+ Multiset (Tuple A D) :=
    { toFun := (occurrenceJoin · s)
      map_zero' := occurrenceJoin_eq_zero (by simp)
      map_add' := fun r r' => occurrenceJoin_add_left r r' s }
  calc (hashJoin key h r s : Multiset (Tuple A D))
      = ∑ i, (nestedLoopJoin (bucket r i) (bucket s i) : Multiset (Tuple A D)) :=
        (Multiset.coe_bind _ _).symm
    _ = ∑ i, J (bucket r i) := Finset.sum_congr rfl fun i _ => hpart i
    _ = J r := by
        rw [← map_sum]
        apply congrArg J
        -- Each tuple contributes its full multiplicity in exactly one partition.
        ext t
        simp only [bucket, ← Multiset.filter_coe, Multiset.count_sum', Multiset.count_filter,
          Fintype.sum_ite_eq]

/-- **Hash join of relations on their common attributes (bag semantics).** If every tuple of
the list `r` is over the schema `S` and every tuple of the list `s` is over the schema `S'`,
then hash join with the key `enc (t.restrict (S ∩ S'))`, for any map `enc` and any
partitioning function `h`, computes the occurrence join. Needs `[Fintype A]`,
`[DecidableEq A]` and `[DecidableEq D]`. -/
theorem coe_hashJoin_of_isOver {A D κ : Type*} [Fintype A] [DecidableEq A] [DecidableEq D]
    {m : ℕ} {S S' : Finset A} (enc : Tuple A D → κ) (h : κ → Fin m) {r s : List (Tuple A D)}
    (hr : IsOver S r.toFinset) (hs : IsOver S' s.toFinset) :
    (hashJoin (fun t => enc (t.restrict (S ∩ S'))) h r s : Multiset (Tuple A D)) =
      occurrenceJoin r s := by
  exact coe_hashJoin h (restrict_inter_key_eq_of_compatible enc hr hs)

/-! ### Output multiplicities on exact-schema inputs -/

/-- **Multiplicities of nested-loop join.** If the tuples of `r` are over `S`, those of `s`
over `S'`, and `w` is over `S ∪ S'`, then the number of occurrences of `w` in the output is
`r.count (w.restrict S) * s.count (w.restrict S')`. Needs `[Fintype A]`, `[DecidableEq A]` and
`[DecidableEq D]`. -/
theorem count_nestedLoopJoin_of_isOver {A D : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq D] {S S' : Finset A} {r s : List (Tuple A D)} (hr : IsOver S r.toFinset)
    (hs : IsOver S' s.toFinset) {w : Tuple A D} (hw : w.IsOver (S ∪ S')) :
    (nestedLoopJoin r s).count w = r.count (w.restrict S) * s.count (w.restrict S') := by
  simp only [← Multiset.coe_count]
  rw [coe_nestedLoopJoin]
  exact count_occurrenceJoin_of_isOver
    (fun t ht => hr t (List.mem_toFinset.mpr (Multiset.mem_coe.mp ht)))
    (fun u hu => hs u (List.mem_toFinset.mpr (Multiset.mem_coe.mp hu))) hw

/-- **Multiplicities of block nested-loop join, for every partition into blocks.** If the
tuples of `rs.flatten` are over `S`, those of `ss.flatten` over `S'`, and `w` is over `S ∪ S'`,
then the number of occurrences of `w` in the output is the product of the numbers of
occurrences of `w.restrict S` in `rs.flatten` and of `w.restrict S'` in `ss.flatten`. Needs
`[Fintype A]`, `[DecidableEq A]` and `[DecidableEq D]`. -/
theorem count_blockNestedLoopJoin_of_isOver {A D : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq D] {S S' : Finset A} {rs ss : List (List (Tuple A D))}
    (hr : IsOver S rs.flatten.toFinset) (hs : IsOver S' ss.flatten.toFinset) {w : Tuple A D}
    (hw : w.IsOver (S ∪ S')) :
    (blockNestedLoopJoin rs ss).count w =
      rs.flatten.count (w.restrict S) * ss.flatten.count (w.restrict S') := by
  rw [← Multiset.coe_count, coe_blockNestedLoopJoin, ← coe_nestedLoopJoin, Multiset.coe_count]
  exact count_nestedLoopJoin_of_isOver hr hs hw

/-- **Multiplicities of sort-merge join on the common attributes.** If the tuples of `r` are
over `S`, those of `s` over `S'`, and `w` is over `S ∪ S'`, then with the key
`enc (t.restrict (S ∩ S'))`, for any `enc` into a linear order `κ`, the number of occurrences
of `w` in the output is `r.count (w.restrict S) * s.count (w.restrict S')`. Needs
`[Fintype A]`, `[DecidableEq A]` and `[DecidableEq D]`. -/
theorem count_sortMergeJoin_of_isOver {A D κ : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq D] [LinearOrder κ] {S S' : Finset A} (enc : Tuple A D → κ)
    {r s : List (Tuple A D)} (hr : IsOver S r.toFinset) (hs : IsOver S' s.toFinset)
    {w : Tuple A D} (hw : w.IsOver (S ∪ S')) :
    (sortMergeJoin (fun t => enc (t.restrict (S ∩ S'))) r s).count w =
      r.count (w.restrict S) * s.count (w.restrict S') := by
  rw [← Multiset.coe_count, coe_sortMergeJoin_of_isOver enc hr hs, ← coe_nestedLoopJoin,
    Multiset.coe_count]
  exact count_nestedLoopJoin_of_isOver hr hs hw

/-- **Multiplicities of hash join on the common attributes.** If the tuples of `r` are over
`S`, those of `s` over `S'`, and `w` is over `S ∪ S'`, then with the key
`enc (t.restrict (S ∩ S'))`, for any `enc` and any partitioning function `h`, the number of
occurrences of `w` in the output is `r.count (w.restrict S) * s.count (w.restrict S')`. Needs
`[Fintype A]`, `[DecidableEq A]` and `[DecidableEq D]`. -/
theorem count_hashJoin_of_isOver {A D κ : Type*} [Fintype A] [DecidableEq A] [DecidableEq D]
    {m : ℕ} {S S' : Finset A} (enc : Tuple A D → κ) (h : κ → Fin m) {r s : List (Tuple A D)}
    (hr : IsOver S r.toFinset) (hs : IsOver S' s.toFinset) {w : Tuple A D}
    (hw : w.IsOver (S ∪ S')) :
    (hashJoin (fun t => enc (t.restrict (S ∩ S'))) h r s).count w =
      r.count (w.restrict S) * s.count (w.restrict S') := by
  rw [← Multiset.coe_count, coe_hashJoin_of_isOver enc h hr hs, ← coe_nestedLoopJoin,
    Multiset.coe_count]
  exact count_nestedLoopJoin_of_isOver hr hs hw

end Cslib.Databases
