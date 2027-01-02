/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Order.MinMax

import Mathlib.Data.List.Induction

/-!
# Simultaneous minimum and maximum

The paired algorithm from CLRS, fourth edition, Section 9.1, pages 228-229.
One shared comparison orders each fresh pair; its smaller and larger members
then update the saved extrema with one comparison each. Length, parity, list
construction, recursion, and assignments are free in this comparison-count model.

Retained Lean was authored by Codex at Adam Kiezun's explicit selection.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.TimeM

universe u

@[no_expose] private def orderPair {α : Type u} [LinearOrder α] (a b : α) :
    TimeM Nat (α × α) := do
  tick 1
  if a ≤ b then pure (a, b) else pure (b, a)

private theorem orderPair_ret {α : Type u} [LinearOrder α] (a b : α) :
    (orderPair a b).ret = (min a b, max a b) := by
  by_cases hab : a ≤ b <;> simp [orderPair, min_def, max_def, hab]

private theorem orderPair_time {α : Type u} [LinearOrder α] (a b : α) :
    (orderPair a b).time = 1 := by
  by_cases hab : a ≤ b <;> simp [orderPair, hab]

@[no_expose] private def scanPairs {α : Type u} [LinearOrder α] (lo hi : α) :
    List α → TimeM Nat (α × α)
  | [] => pure (lo, hi)
  | [a] => do
      tick 1
      let lo' := if a < lo then a else lo
      tick 1
      let hi' := if hi < a then a else hi
      pure (lo', hi')
  | a :: b :: xs => do
      let pair ← orderPair a b
      tick 1
      let lo' := if pair.1 < lo then pair.1 else lo
      tick 1
      let hi' := if hi < pair.2 then pair.2 else hi
      scanPairs lo' hi' xs

/-- **Simultaneous minimum and maximum.** Given a list $xs$ over a linearly ordered type, the
paired algorithm returns no result when $xs$ is empty and otherwise returns a pair (a candidate
minimum and a candidate maximum), counting one unit of time for each comparison of elements. On a
one-element list $[a]$ it returns $(a, a)$ without a comparison. On a longer list of odd length
both candidates start at the first element without a comparison; on a list of even length they
start at the smaller and the larger of the first two elements, found with one comparison. The
remaining elements are then taken in consecutive pairs: one comparison orders the pair, its smaller
member replaces the candidate minimum if it is strictly smaller (one comparison), and its larger
member replaces the candidate maximum if it is strictly larger (one comparison). -/
public def minMax {α : Type u} [LinearOrder α] (xs : List α) :
    TimeM Nat (Option (α × α)) :=
  match xs with
  | [] => pure none
  | [a] => pure (some (a, a))
  | a :: b :: rest =>
      if xs.length % 2 = 1 then
        some <$> scanPairs a a (b :: rest)
      else do
        let pair ← orderPair a b
        some <$> scanPairs pair.1 pair.2 rest

private theorem scanPairs_ret {α : Type u} [LinearOrder α] (lo hi : α)
    (xs : List α) :
    (scanPairs lo hi xs).ret = (xs.foldl min lo, xs.foldl max hi) := by
  induction xs using List.twoStepInduction generalizing lo hi with
  | nil => simp [scanPairs]
  | singleton a => simp [scanPairs, ← min_def_lt', ← max_def_lt]
  | cons_cons a b xs ih _ =>
      simp [scanPairs, orderPair_ret, ← min_def_lt', ← max_def_lt, ih, min_assoc, max_assoc]

private theorem scanPairs_time_even {α : Type u} [LinearOrder α] (lo hi : α)
    (xs : List α) (k : Nat) (hlen : xs.length = 2 * k) :
    (scanPairs lo hi xs).time = 3 * k := by
  induction xs using List.twoStepInduction generalizing lo hi k with
  | nil =>
      simp only [List.length_nil] at hlen
      simp [scanPairs, show k = 0 by omega]
  | singleton a => simp only [List.length_singleton] at hlen; omega
  | cons_cons a b xs ih _ =>
      simp only [List.length_cons] at hlen
      simp only [scanPairs, time_bind, time_tick, orderPair_time]
      rw [ih _ _ (k - 1) (by omega)]
      omega

@[expose] public section

/-- **Correctness of the simultaneous minimum and maximum algorithm.** For every list $xs$ over a
linearly ordered type, the simultaneous minimum and maximum algorithm returns no result on $xs$
when $xs$ is empty, and returns the pair $(\min xs, \max xs)$ of the least and greatest elements
of $xs$ otherwise. -/
theorem minMax_ret {α : Type u} [LinearOrder α] (xs : List α) :
    (minMax xs).ret = xs.min?.bind (fun lo => xs.max?.map (fun hi => (lo, hi))) := by
  rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩ <;> simp [minMax, List.min?, List.max?]
  split <;> simp [scanPairs_ret, orderPair_ret]

/-- **The min–max algorithm returns no result exactly on the empty list.** For every list $xs$
over a linearly ordered type, the simultaneous minimum and maximum algorithm returns no result on
$xs$ if and only if $xs$ is empty. -/
theorem minMax_eq_none_iff {α : Type u} [LinearOrder α] (xs : List α) :
    (minMax xs).ret = none ↔ xs = [] := by
  rw [minMax_ret]
  cases xs <;> simp [List.min?, List.max?]

/-- **Characterization of the min–max output.** For every list $xs$ over a linearly ordered type
and all elements $lo$ and $hi$ of that type, the simultaneous minimum and maximum algorithm returns
the pair $(lo, hi)$ on $xs$ if and only if $lo$ and $hi$ both belong to $xs$, $lo \le x$ for every
$x$ in $xs$, and $x \le hi$ for every $x$ in $xs$. -/
theorem minMax_eq_some_iff {α : Type u} [LinearOrder α] (xs : List α) (lo hi : α) :
    (minMax xs).ret = some (lo, hi) ↔
      lo ∈ xs ∧ hi ∈ xs ∧ (∀ x ∈ xs, lo ≤ x) ∧ (∀ x ∈ xs, x ≤ hi) := by
  simp [minMax_ret, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    List.min?_eq_some_iff, List.max?_eq_some_iff, and_assoc, and_left_comm, and_comm]

/-- **The min–max algorithm on the empty list.** On the empty list, the simultaneous minimum and
maximum algorithm returns no result and makes no comparisons. -/
@[simp] theorem minMax_nil {α : Type u} [LinearOrder α] :
    minMax ([] : List α) = pure none := by
  ext <;> simp [minMax]

/-- **The min–max algorithm on a one-element list.** For every element $a$ of a linearly ordered
type, on the list $[a]$ the simultaneous minimum and maximum algorithm returns the pair $(a, a)$
and makes no comparisons. -/
@[simp] theorem minMax_singleton {α : Type u} [LinearOrder α] (a : α) :
    minMax [a] = pure (some (a, a)) := by
  ext <;> simp [minMax]

/-- **Comparisons of the min–max algorithm on odd-length lists.** For every natural number $k$ and
every list of length $2k + 1$ over a linearly ordered type, the simultaneous minimum and maximum
algorithm makes exactly $3k$ comparisons. -/
theorem minMax_time_odd {α : Type u} [LinearOrder α] (xs : List α) (k : Nat)
    (hlen : xs.length = 2 * k + 1) : (minMax xs).time = 3 * k := by
  rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hlen
  · omega
  · simp [show k = 0 by omega]
  · simp [minMax, show (xs.length + 1 + 1) % 2 = 1 by omega,
      scanPairs_time_even a a (b :: xs) k (by simpa using hlen)]

/-- **Comparisons of the min–max algorithm on even-length lists.** For every natural number
$k \ge 1$ and every list of length $2k$ over a linearly ordered type, the simultaneous minimum and
maximum algorithm makes exactly $3k - 2$ comparisons. -/
theorem minMax_time_even {α : Type u} [LinearOrder α] (xs : List α) (k : Nat)
    (hlen : xs.length = 2 * k) (hk : 1 ≤ k) : (minMax xs).time = 3 * k - 2 := by
  rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hlen
  · omega
  · omega
  · simp only [minMax, List.length_cons, show ¬(xs.length + 1 + 1) % 2 = 1 by omega, ite_false,
      time_bind, orderPair_time, time_map, scanPairs_time_even _ _ xs (k - 1) (by omega)]
    omega

/-- **Comparison count of the simultaneous minimum and maximum algorithm.** For every list of
length $n$ over a linearly ordered type, the simultaneous minimum and maximum algorithm makes no
comparisons when $n = 0$ and exactly $\lceil 3n/2 \rceil - 2$ comparisons when $n \ge 1$.

This counts element-order decisions, not full RAM instructions or comparator bit complexity. -/
theorem minMax_time {α : Type u} [LinearOrder α] (xs : List α) :
    (minMax xs).time =
      if xs.length = 0 then 0 else ((3 * xs.length + 1) / 2) - 2 := by
  split_ifs with hzero
  · simp [List.eq_nil_of_length_eq_zero hzero]
  · rcases Nat.mod_two_eq_zero_or_one xs.length with heven | hodd
    · rw [minMax_time_even xs (xs.length / 2) (by omega) (by omega)]
      omega
    · rw [minMax_time_odd xs (xs.length / 2) (by omega)]
      omega

end

end Cslib.Algorithms.Lean.TimeM
