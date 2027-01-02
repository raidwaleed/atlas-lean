/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Data.UnionFind.Lemmas
public import CSLibExt.Algorithms.Lean.DataStructures.UnionFind.Union
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Function.Iterate

import all Batteries.Data.UnionFind.Basic

/-!
# Rank bounds for union by rank with path compression

Tarjan and van Leeuwen, *Worst-case analysis of set union algorithms*, J. ACM 31(2) (1984)
245–281, §2. For the canonical Batteries union-find (`Batteries.UnionFind`: linking by rank,
`find` with path compression), every structure built from the empty one by `push` (make-set),
`find` and `union`:

* `two_pow_rank_le_classSize`: every root `r` satisfies `2 ^ rank r ≤ |class of r|`, the class
  being the set of nodes whose root is `r` (Lemma 2 of Tarjan–van Leeuwen, linking by rank,
  for the roots: compression changes neither ranks nor classes);
* `rank_le_log`: every rank is at most `⌊log₂ n⌋`, where `n` is the number of nodes;
* `iterate_parent_log`: following `⌊log₂ n⌋` parent pointers from any node reaches its root, so
  no find path has more than `⌊log₂ n⌋` edges (Corollary 2 of Tarjan–van Leeuwen).

In Tarjan–van Leeuwen, `rank` is the height in the forest without compression; in Batteries
it is the stored rank, which is the same number since compression never updates ranks (their
§3), and the proofs here use only the stored ranks.
-/

open Batteries

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.UnionByRank

/-- **Class size in a union-find structure.** The number of nodes `i < n` whose root is `r`,
where `n` is the number of nodes of the structure. -/
def classSize (uf : UnionFind) (r : ℕ) : ℕ :=
  ((Finset.range uf.size).filter (fun i => uf.rootD i = r)).card

/-- **Union-find structures built by make-set, find and union.** The structures obtained from
the empty structure by `push` (make-set), `find` (with path compression) and `union` (two finds
and a link by rank), as in the operation sequences analysed by Tarjan and van Leeuwen,
*Worst-case analysis of set union algorithms*, J. ACM 31(2) (1984), §1. -/
inductive Reachable : UnionFind → Prop
  | empty : Reachable UnionFind.empty
  | push {uf : UnionFind} : Reachable uf → Reachable uf.push
  | find {uf : UnionFind} (x : Fin uf.size) : Reachable uf → Reachable (uf.find x).1
  | union {uf : UnionFind} (x y : Fin uf.size) : Reachable uf → Reachable (uf.union x y)

/-- **Rank invariant of linking by rank.** Every root `r` of the structure has at least
`2 ^ rank r` nodes in its class. -/
def RankBounded (uf : UnionFind) : Prop :=
  ∀ r, r < uf.size → uf.parent r = r → 2 ^ uf.rank r ≤ classSize uf r

private theorem rootD_of_not_lt {uf : UnionFind} {i : ℕ} (h : ¬ i < uf.size) :
    uf.rootD i = i := by
  simp [UnionFind.rootD, h]

private theorem rank_of_not_lt {uf : UnionFind} {i : ℕ} (h : ¬ i < uf.size) :
    uf.rank i = 0 := by
  simp [UnionFind.rank, UnionFind.rankD, h]

theorem size_push (uf : UnionFind) : uf.push.size = uf.size + 1 := by
  simp [UnionFind.size, UnionFind.push]

theorem rank_find (uf : UnionFind) (x : Fin uf.size) (i : ℕ) :
    (uf.find x).1.rank i = uf.rank i :=
  UnionFind.rankD_findAux

theorem size_union (uf : UnionFind) (x y : Fin uf.size) :
    (uf.union x y).size = uf.size := by
  simp only [UnionFind.union]
  simp [UnionFind.size, UnionFind.link]

private theorem rootD_union (uf : UnionFind) (x y : Fin uf.size) (i : ℕ) :
    (uf.union x y).rootD i =
      if uf.rootD i = uf.rootD x ∨ uf.rootD i = uf.rootD y then
        (if uf.rank (uf.rootD y) < uf.rank (uf.rootD x) then uf.rootD x else uf.rootD y)
      else uf.rootD i := by
  simp only [UnionFind.union]
  rw [UnionFind.rootD_link_eq_ite]
  · simp only [UnionFind.find_root_1, UnionFind.find_root_2, rank_find]
  · rw [← UnionFind.rootD_eq_self]
    simp only [UnionFind.find_root_1, UnionFind.find_root_2, UnionFind.rootD_rootD]

theorem rankBounded_empty : RankBounded UnionFind.empty := by
  intro r hr
  simp [UnionFind.empty, UnionFind.mkEmpty, UnionFind.size] at hr

theorem rankBounded_push {uf : UnionFind} (h : RankBounded uf) : RankBounded uf.push := by
  intro r hr hroot
  have hcls : classSize uf.push r =
      ((insert uf.size (Finset.range uf.size)).filter (fun i => uf.rootD i = r)).card := by
    simp only [classSize, size_push, UnionFind.root_push, Finset.range_add_one]
  rw [size_push] at hr
  rw [UnionFind.parent_push] at hroot
  rw [UnionFind.rank_push, hcls, Finset.filter_insert, rootD_of_not_lt (lt_irrefl _)]
  split_ifs with hrn
  · simp [← hrn, rank_of_not_lt]
  · exact h r (by omega) hroot

theorem rankBounded_find {uf : UnionFind} (h : RankBounded uf) (x : Fin uf.size) :
    RankBounded (uf.find x).1 := by
  intro r hr hroot
  rw [← UnionFind.rootD_eq_self, UnionFind.find_root_1, UnionFind.rootD_eq_self] at hroot
  simpa only [classSize, rank_find, UnionFind.find_size, UnionFind.find_root_1] using
    h r (by simpa using hr) hroot

theorem rankBounded_union {uf : UnionFind} (h : RankBounded uf) (x y : Fin uf.size) :
    RankBounded (uf.union x y) := by
  intro r hr hroot
  have hr' := UnionFind.rootD_eq_self.2 hroot
  have ha := h _ (UnionFind.rootD_lt.2 x.2) (UnionFind.rootD_eq_self.1 UnionFind.rootD_rootD)
  have hb := h _ (UnionFind.rootD_lt.2 y.2) (UnionFind.rootD_eq_self.1 UnionFind.rootD_rootD)
  have hc := h r (size_union uf x y ▸ hr)
  rw [← UnionFind.rootD_eq_self] at hc
  rw [Batteries.UnionFind.rank_union]
  simp only [rootD_union, classSize, size_union] at *
  generalize uf.rootD x = a at *
  generalize uf.rootD y = b at *
  by_cases hab : a = b
  · -- Equal roots: every node keeps its root and its rank.
    subst b
    have hroots (i) : (if uf.rootD i = a ∨ uf.rootD i = a then a else uf.rootD i) = uf.rootD i := by
      grind
    simp only [ite_self, hroots] at hr' ⊢
    simpa using hc hr'
  · by_cases hra : uf.rootD r = a ∨ uf.rootD r = b
    · -- `r` is the merged root: its class is the disjoint union of the classes of `a` and `b`.
      rw [Finset.filter_congr (q := fun i => uf.rootD i = a ∨ uf.rootD i = b) (by grind),
        Finset.filter_or, Finset.card_union_of_disjoint (Finset.disjoint_filter.2 (by grind))]
      grind [pow_succ]
    · -- Any other root keeps its class and its rank.
      rw [Finset.filter_congr (q := fun i => uf.rootD i = r) (by grind)]
      grind

theorem rankBounded_of_reachable {uf : UnionFind} (h : Reachable uf) : RankBounded uf := by
  induction h with
  | empty => exact rankBounded_empty
  | push _ ih => exact rankBounded_push ih
  | find x _ ih => exact rankBounded_find ih x
  | union x y _ ih => exact rankBounded_union ih x y

/-- **Rank lemma for linking by rank (roots).** In every union-find structure built from the
empty one by make-set, find with path compression and union by rank, every root `r` has at
least `2 ^ rank r` nodes in its class (Tarjan and van Leeuwen, *Worst-case analysis of set union
algorithms*, J. ACM 31(2) (1984), §2, Lemma 2, "size(x) ≥ 2^rank(x)", here for the roots, whose
subtrees are their classes; path compression changes neither ranks nor classes). -/
theorem two_pow_rank_le_classSize {uf : UnionFind} (h : Reachable uf) {r : ℕ}
    (hr : r < uf.size) (hroot : uf.parent r = r) : 2 ^ uf.rank r ≤ classSize uf r :=
  rankBounded_of_reachable h r hr hroot

/-- **Ranks are at most `log₂ n`.** In every union-find structure with `n` nodes built from the
empty one by make-set, find with path compression and union by rank, every node has rank at most
`⌊log₂ n⌋` (Tarjan and van Leeuwen, *Worst-case analysis of set union algorithms*, J. ACM 31(2)
(1984), §2, consequence of Lemma 2; compare Corollary 1 with `i` above `log₂ n`). -/
theorem rank_le_log {uf : UnionFind} (h : Reachable uf) (i : ℕ) :
    uf.rank i ≤ Nat.log 2 uf.size := by
  by_cases hi : i < uf.size
  · have hpow := (two_pow_rank_le_classSize h (UnionFind.rootD_lt.2 hi)
      (UnionFind.rootD_eq_self.1 UnionFind.rootD_rootD)).trans (Finset.card_filter_le _ _)
    exact UnionFind.le_rank_root.trans
      (Nat.le_log_of_pow_le Nat.one_lt_two (by simpa using hpow))
  · simp [rank_of_not_lt hi]

private theorem iterate_parent_root_or_le (uf : UnionFind) (i : ℕ) (k : ℕ) :
    uf.parent (uf.parent^[k] i) = uf.parent^[k] i ∨ k ≤ uf.rank (uf.parent^[k] i) := by
  induction k with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases hk : uf.parent (uf.parent^[k] i) = uf.parent^[k] i
      · exact Or.inl (by rw [hk, hk])
      · exact Or.inr ((ih.resolve_left hk).trans_lt (UnionFind.rank_lt hk))

private theorem rootD_iterate_parent (uf : UnionFind) (i : ℕ) :
    ∀ k, uf.rootD (uf.parent^[k] i) = uf.rootD i
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply', UnionFind.rootD_parent, rootD_iterate_parent uf i k]

/-- **Find paths have at most `log₂ n` edges.** In every union-find structure with `n` nodes
built from the empty one by make-set, find with path compression and union by rank, following
`⌊log₂ n⌋` parent pointers from any node `i` reaches the root of `i` (Tarjan and van Leeuwen,
*Worst-case analysis of set union algorithms*, J. ACM 31(2) (1984), §2, Corollary 2, "no path
has length exceeding log n", here for the compressed structure; ranks strictly increase along
parent pointers and are at most `log₂ n`). -/
theorem iterate_parent_log {uf : UnionFind} (h : Reachable uf) (i : ℕ) :
    uf.parent^[Nat.log 2 uf.size] i = uf.rootD i := by
  rw [← rootD_iterate_parent uf i (Nat.log 2 uf.size), eq_comm, UnionFind.rootD_eq_self]
  refine (iterate_parent_root_or_le uf i _).elim id fun hk => ?_
  by_contra hne
  have := UnionFind.lt_rank_root.2 hne
  have := rank_le_log h (uf.rootD (uf.parent^[Nat.log 2 uf.size] i))
  omega

end Cslib.Algorithms.Lean.UnionByRank
