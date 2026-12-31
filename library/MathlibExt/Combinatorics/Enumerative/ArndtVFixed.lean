/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ArndtV
public import Mathlib.Data.Nat.Fib.Basic
import MathlibExt.Combinatorics.Enumerative.ArndtFixed

/-!
# Compositions fixed by the map V

`arndtV_fixed_iff_and_count` characterizes the fixed compositions by their parts and
counts them in terms of the Fibonacci sequence.
-/

namespace MetaMathlibExt
namespace arndtV_fixed_iff_and_count

open ArndtFixed (run_eq_pair Pattern pattern_pair fixedLists increaseSecond)

private theorem fixed_pair {a b : ℕ} {xs : List ℕ} (ha : 0 < a) (hb : 0 < b) :
    arndtV (a :: b :: xs) = a :: b :: xs ↔
      a = 1 ∧ Odd b ∧ 3 ≤ b ∧ arndtV xs = xs := by
  rw [arndtV]
  split <;> rename_i hab <;> simp only [List.append_assoc, List.singleton_append]
  · rw [run_eq_pair hb (by omega) (by omega)]
    omega
  · rw [run_eq_pair hb (by omega) (by omega), Nat.odd_iff]
    constructor
    · rintro ⟨rfl, hr, he, hxs⟩
      exact ⟨rfl, by omega, by omega, hxs⟩
    · rintro ⟨rfl, ho, hb, hxs⟩
      exact ⟨rfl, by omega, by omega, hxs⟩

private theorem fixed_single (a : ℕ) : arndtV [a] = [a] ↔ a = 1 := by
  constructor
  · intro h
    simpa [arndtV] using congrArg List.length h
  · rintro rfl
    rfl

private theorem fixed_iff_pattern (xs : List ℕ) (hpos : ∀ a ∈ xs, 0 < a) :
    arndtV xs = xs ↔ Pattern Odd 3 xs := by
  induction xs using arndtV.induct with
  | case1 => simp [arndtV, Pattern]
  | case2 a => simp [fixed_single, Pattern]
  | case3 a b xs ih =>
    rw [fixed_pair (hpos a (by simp)) (hpos b (by simp)), pattern_pair,
      ih (fun x hx => hpos x (by simp [hx]))]

private theorem mem_fixedLists {xs : List ℕ} {n : ℕ} :
    xs ∈ fixedLists arndtV n ↔ xs.sum = n ∧ Pattern Odd 3 xs :=
  ArndtFixed.mem_fixedLists (by decide : 0 < 3) fixed_iff_pattern

private theorem exists_pair_of_mem {xs : List ℕ} {n : ℕ} (hn : 2 ≤ n)
    (hx : xs ∈ fixedLists arndtV n) : ∃ b ys, xs = 1 :: b :: ys ∧ 3 ≤ b := by
  obtain ⟨hs, hp⟩ := mem_fixedLists.mp hx
  match xs with
  | [] => simp at hs; omega
  | [a] => simp [Pattern] at hp; simp at hs; omega
  | a :: b :: ys =>
    obtain ⟨rfl, _, hb, _⟩ := (pattern_pair ..).mp hp
    exact ⟨b, ys, rfl, hb⟩

private def prependPair : List ℕ ↪ List ℕ where
  toFun xs := 1 :: 3 :: xs
  inj' := by intro x y; simp

-- The images are distinguished by the second part: three for a new pair, at least five
-- for a pair whose second part was increased.
private theorem count_recurrence (n : ℕ) :
    (fixedLists arndtV (n + 5)).card =
      (fixedLists arndtV (n + 3)).card + (fixedLists arndtV (n + 1)).card := by
  let longer := (fixedLists arndtV (n + 3)).map increaseSecond
  let prefixed := (fixedLists arndtV (n + 1)).map prependPair
  have hd : Disjoint longer prefixed := by
    apply Finset.disjoint_left.mpr
    intro xs hl hp
    obtain ⟨l, hmem, rfl⟩ := Finset.mem_map.mp hl
    obtain ⟨b, ys, rfl, hb⟩ := exists_pair_of_mem (n := n + 3) (by omega) hmem
    obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hp
    change 1 :: 3 :: z = 1 :: (b + 2) :: ys at hz
    simp only [List.cons.injEq] at hz
    omega
  have hu : fixedLists arndtV (n + 5) = longer ∪ prefixed := by
    let valid (k : ℕ) (xs : List ℕ) := xs.sum = k ∧ Pattern Odd 3 xs
    have prepend (ys : List ℕ) : valid (n + 5) (1 :: 3 :: ys) ↔ valid (n + 1) ys := by
      simp [valid, pattern_pair, Nat.odd_iff]
      omega
    have increase (b : ℕ) (ys : List ℕ) (hb : 1 < b) :
        valid (n + 5) (1 :: (b + 2) :: ys) ↔ valid (n + 3) (1 :: b :: ys) := by
      by_cases hy : Pattern Odd 3 ys <;> simp [valid, pattern_pair, Nat.odd_iff, hy]
      omega
    ext xs
    rw [Finset.mem_union, Finset.mem_map (f := increaseSecond), Finset.mem_map (f := prependPair)]
    simp only [mem_fixedLists]
    constructor
    · intro hx
      obtain ⟨b, ys, rfl, hb⟩ := exists_pair_of_mem (by omega) (mem_fixedLists.mpr hx)
      by_cases h : b = 3
      · subst b
        exact .inr ⟨ys, (prepend ys).mp hx, rfl⟩
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ b by omega)
      exact .inl ⟨1 :: c :: ys, (increase c ys (by omega)).mp hx, rfl⟩
    · rintro (⟨l, hl, rfl⟩ | ⟨ys, hy, rfl⟩)
      · obtain ⟨b, ys, rfl, hb⟩ := exists_pair_of_mem (by omega) (mem_fixedLists.mpr hl)
        exact (increase b ys (by omega)).mpr hl
      · exact (prepend ys).mpr hy
  rw [hu, Finset.card_union_of_disjoint hd]
  simp [longer, prefixed]

private theorem small_lists (n : ℕ) (hn : n ≤ 4) :
    fixedLists arndtV n = ({[], [1], [1, 3]} : Finset (List ℕ)).filter (·.sum = n) := by
  ext xs
  rw [mem_fixedLists, Finset.mem_filter, and_comm]
  refine and_congr_left fun hs => ?_
  match xs with
  | [] => simp [Pattern]
  | [a] => simp [Pattern]
  | [a, b] =>
    simp at hs
    simp [↓pattern_pair, Pattern, Nat.odd_iff]
    omega
  | a :: b :: d :: ds =>
    refine iff_of_false (fun hp => ?_) (by simp)
    obtain ⟨rfl, _, hb, ht⟩ := (pattern_pair ..).mp hp
    have hd : d = 1 := ht 0 (by simp)
    simp only [List.sum_cons] at hs
    omega

private theorem small_counts :
    (fixedLists arndtV 1).card = 1 ∧ (fixedLists arndtV 4).card = 1 ∧
      (fixedLists arndtV 2).card = 0 ∧ (fixedLists arndtV 3).card = 0 := by
  simp only [small_lists _ (by decide : 1 ≤ 4), small_lists _ (by decide : 4 ≤ 4),
    small_lists _ (by decide : 2 ≤ 4), small_lists _ (by decide : 3 ≤ 4)]
  decide

private theorem fib_counts (k : ℕ) :
    (fixedLists arndtV (2 * k + 2)).card = Nat.fib k ∧
      (fixedLists arndtV (2 * k + 3)).card = Nat.fib k := by
  obtain ⟨h1, h4, h2, h3⟩ := small_counts
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨h2, h3⟩
  | one =>
    have h5 : (fixedLists arndtV 5).card =
        (fixedLists arndtV 3).card + (fixedLists arndtV 1).card := count_recurrence 0
    exact ⟨h4, by simpa [h1, h3] using h5⟩
  | more k ih₀ ih₁ =>
    have he := count_recurrence (2 * k + 1)
    have ho := count_recurrence (2 * k + 2)
    rw [Nat.fib_add_two]
    simp only [Nat.mul_succ, Nat.add_assoc, Nat.reduceAdd] at he ho ih₁ ⊢
    omega

end arndtV_fixed_iff_and_count

open arndtV_fixed_iff_and_count
open ArndtFixed (fixedLists)

/-- **Compositions fixed by $V$ and their Fibonacci count.** A composition $(c_1, \dots, c_m)$
of $n$ is fixed by the map $V$ if and only if $c_i = 1$ for every odd $i$ and $c_i$ is odd and
at least $3$ for every even $i$. Let $c_V(n)$ be the number of compositions of $n$ fixed by $V$.
Then $c_V(n) = c_V(n - 2) + c_V(n - 4)$ for every $n \ge 5$, $c_V(1) = c_V(4) = 1$,
$c_V(2) = c_V(3) = 0$, and $c_V(2j) = c_V(2j + 1) = F_{j-1}$ for every $j \ge 1$, where $F$ is
the Fibonacci sequence with $F_0 = 0$ and $F_1 = 1$.

Source: Brian Hopkins and Aram Tangboonduangjit, *Arndt and De Morgan Compositions*, INTEGERS 26
(2026), Article A64, Proposition 2 (`integers-2026-A64-prop-2`). -/
public theorem arndtV_fixed_iff_and_count :
    (∀ (n : ℕ) (c : Composition n), arndtV c.blocks = c.blocks ↔
      ∀ (i : ℕ) (h : i < c.blocks.length),
        if i % 2 = 0 then c.blocks[i] = 1 else Odd c.blocks[i] ∧ 3 ≤ c.blocks[i]) ∧
    (∀ n : ℕ, 5 ≤ n →
      (Finset.univ.filter fun c : Composition n => arndtV c.blocks = c.blocks).card =
        (Finset.univ.filter fun c : Composition (n - 2) => arndtV c.blocks = c.blocks).card +
          (Finset.univ.filter fun c : Composition (n - 4) => arndtV c.blocks = c.blocks).card) ∧
    (Finset.univ.filter fun c : Composition 1 => arndtV c.blocks = c.blocks).card = 1 ∧
    (Finset.univ.filter fun c : Composition 4 => arndtV c.blocks = c.blocks).card = 1 ∧
    (Finset.univ.filter fun c : Composition 2 => arndtV c.blocks = c.blocks).card = 0 ∧
    (Finset.univ.filter fun c : Composition 3 => arndtV c.blocks = c.blocks).card = 0 ∧
    ∀ j : ℕ, 1 ≤ j →
      (Finset.univ.filter fun c : Composition (2 * j) => arndtV c.blocks = c.blocks).card =
          Nat.fib (j - 1) ∧
        (Finset.univ.filter fun c : Composition (2 * j + 1) =>
          arndtV c.blocks = c.blocks).card = Nat.fib (j - 1) := by
  obtain ⟨h1, h4, h2, h3⟩ := small_counts
  simp only [fixedLists, Finset.card_map] at h1 h4 h2 h3
  refine ⟨fun _ c => fixed_iff_pattern _ (fun _ => c.blocks_pos), ?_, h1, h4, h2, h3, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show k + 5 - 2 = k + 3 by omega, show k + 5 - 4 = k + 1 by omega]
    simpa only [fixedLists, Finset.card_map] using count_recurrence k
  · rintro (_ | k) hk
    · omega
    · simpa [fixedLists, Finset.card_map, Nat.mul_succ, Nat.add_assoc] using fib_counts k

end MetaMathlibExt
