/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ArndtU
public import MathlibExt.NumberTheory.PadovanSequence
import MathlibExt.Combinatorics.Enumerative.ArndtFixed

/-!
# Compositions fixed by the map U

We characterize the fixed points by their alternating parts and count them by
splitting at the first even-indexed part. The list and finset arguments adapt
those for the map V in `MathlibExt/Combinatorics/Enumerative/ArndtVFixed.lean`.
-/

namespace MetaMathlibExt
namespace arndtU_fixed_iff_and_count

open ArndtFixed (run_eq_pair Pattern pattern_pair fixedLists increaseSecond)

private theorem fixed_pair {a b : ℕ} {xs : List ℕ} (ha : 0 < a) (hb : 0 < b) :
    arndtU (a :: b :: xs) = a :: b :: xs ↔
      a = 1 ∧ Even b ∧ 2 ≤ b ∧ arndtU xs = xs := by
  rw [arndtU]
  split <;> rename_i hab <;> simp only [List.append_assoc, List.singleton_append]
  · rw [run_eq_pair hb (by omega) (by omega)]
    omega
  · rw [run_eq_pair hb (by omega) (by omega), Nat.even_iff]
    constructor
    · rintro ⟨rfl, hr, he, hxs⟩
      exact ⟨rfl, by omega, by omega, hxs⟩
    · rintro ⟨rfl, he, hb, hxs⟩
      exact ⟨rfl, by omega, by omega, hxs⟩

private theorem fixed_single (a : ℕ) : arndtU [a] = [a] ↔ a = 1 := by
  constructor
  · intro h
    simpa [arndtU] using congrArg List.length h
  · rintro rfl
    rfl

private theorem fixed_iff_pattern (xs : List ℕ) (hpos : ∀ a ∈ xs, 0 < a) :
    arndtU xs = xs ↔ Pattern Even 2 xs := by
  induction xs using arndtU.induct with
  | case1 => simp [arndtU, Pattern]
  | case2 a => simp [fixed_single, Pattern]
  | case3 a b xs ih =>
    rw [fixed_pair (hpos a (by simp)) (hpos b (by simp)), pattern_pair,
      ih (fun x hx => hpos x (by simp [hx]))]

private theorem fixed_blocks_iff {n : ℕ} (c : Composition n) :
    arndtU c.blocks = c.blocks ↔ ∀ (i : ℕ) (h : i < c.blocks.length),
      if i % 2 = 0 then c.blocks[i] = 1 else Even c.blocks[i] := by
  rw [fixed_iff_pattern _ (fun _ => c.blocks_pos), Pattern]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  split
  · rfl
  · have hpos := c.blocks_pos (List.getElem_mem hi)
    rw [Nat.even_iff]
    omega

private theorem mem_fixedLists {xs : List ℕ} {n : ℕ} :
    xs ∈ fixedLists arndtU n ↔ xs.sum = n ∧ Pattern Even 2 xs :=
  ArndtFixed.mem_fixedLists (by decide : 0 < 2) fixed_iff_pattern

private theorem exists_pair_of_mem {xs : List ℕ} {n : ℕ} (hn : 2 ≤ n)
    (hx : xs ∈ fixedLists arndtU n) : ∃ b ys, xs = 1 :: b :: ys ∧ 2 ≤ b := by
  obtain ⟨hs, hp⟩ := mem_fixedLists.mp hx
  match xs with
  | [] => simp at hs; omega
  | [a] => simp [Pattern] at hp; simp at hs; omega
  | a :: b :: ys =>
    obtain ⟨rfl, _, hb, _⟩ := (pattern_pair ..).mp hp
    exact ⟨b, ys, rfl, hb⟩

private def prependPair : List ℕ ↪ List ℕ where
  toFun xs := 1 :: 2 :: xs
  inj' := by intro x y; simp

-- The second part is two in the prepended image and at least four in the increased image.
private theorem count_recurrence (n : ℕ) :
    (fixedLists arndtU (n + 4)).card =
      (fixedLists arndtU (n + 2)).card + (fixedLists arndtU (n + 1)).card := by
  let increased := (fixedLists arndtU (n + 2)).map increaseSecond
  let prefixed := (fixedLists arndtU (n + 1)).map prependPair
  have hd : Disjoint increased prefixed := by
    apply Finset.disjoint_left.mpr
    intro xs hl hp
    obtain ⟨l, hmem, rfl⟩ := Finset.mem_map.mp hl
    obtain ⟨b, ys, rfl, hb⟩ := exists_pair_of_mem (n := n + 2) (by omega) hmem
    obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hp
    change 1 :: 2 :: z = 1 :: (b + 2) :: ys at hz
    simp only [List.cons.injEq] at hz
    omega
  have hu : fixedLists arndtU (n + 4) = increased ∪ prefixed := by
    let valid (k : ℕ) (xs : List ℕ) := xs.sum = k ∧ Pattern Even 2 xs
    have prepend (ys : List ℕ) : valid (n + 4) (1 :: 2 :: ys) ↔ valid (n + 1) ys := by
      simp [valid, pattern_pair]
      omega
    have increase (b : ℕ) (ys : List ℕ) (hb : 0 < b) :
        valid (n + 4) (1 :: (b + 2) :: ys) ↔ valid (n + 2) (1 :: b :: ys) := by
      by_cases hy : Pattern Even 2 ys <;> simp [valid, pattern_pair, Nat.even_iff, hy]
      omega
    ext xs
    rw [Finset.mem_union, Finset.mem_map (f := increaseSecond), Finset.mem_map (f := prependPair)]
    simp only [mem_fixedLists]
    constructor
    · intro hx
      obtain ⟨b, ys, rfl, hb⟩ := exists_pair_of_mem (by omega) (mem_fixedLists.mpr hx)
      by_cases h : b = 2
      · subst b
        exact .inr ⟨ys, (prepend ys).mp hx, rfl⟩
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hb
      exact .inl ⟨1 :: c :: ys, (increase c ys (by omega)).mp hx, rfl⟩
    · rintro (⟨l, hl, rfl⟩ | ⟨ys, hy, rfl⟩)
      · obtain ⟨b, ys, rfl, hb⟩ := exists_pair_of_mem (by omega) (mem_fixedLists.mpr hl)
        exact (increase b ys (by omega)).mpr hl
      · exact (prepend ys).mpr hy
  rw [hu, Finset.card_union_of_disjoint hd]
  simp [increased, prefixed]

private theorem small_lists (n : ℕ) (hn : n ≤ 3) :
    fixedLists arndtU n = ({[], [1], [1, 2]} : Finset (List ℕ)).filter (·.sum = n) := by
  ext xs
  rw [mem_fixedLists, Finset.mem_filter, and_comm]
  refine and_congr_left fun hs => ?_
  match xs with
  | [] => simp [Pattern]
  | [a] => simp [Pattern]
  | [a, b] =>
    simp at hs
    simp [↓pattern_pair, Pattern, Nat.even_iff]
    omega
  | a :: b :: d :: ds =>
    refine iff_of_false (fun hp => ?_) (by simp)
    obtain ⟨rfl, _, hb, ht⟩ := (pattern_pair ..).mp hp
    have hd : d = 1 := ht 0 (by simp)
    simp only [List.sum_cons] at hs
    omega

private theorem small_counts :
    (fixedLists arndtU 1).card = 1 ∧ (fixedLists arndtU 2).card = 0 ∧
      (fixedLists arndtU 3).card = 1 := by
  simp only [small_lists _ (by decide : 1 ≤ 3), small_lists _ (by decide : 2 ≤ 3),
    small_lists _ (by decide : 3 ≤ 3)]
  decide

private theorem padovan_counts (k : ℕ) :
    (fixedLists arndtU (k + 1)).card = shiftedPadovanSequence k := by
  obtain ⟨h1, h2, h3⟩ := small_counts
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | k
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · rw [count_recurrence k, shiftedPadovanSequence_add_three,
        ih (k + 1) (by omega), ih k (by omega)]

end arndtU_fixed_iff_and_count

open arndtU_fixed_iff_and_count
open ArndtFixed (fixedLists)

/-- **Compositions fixed by $U$ and their Padovan count.** A composition $(c_1, \dots, c_m)$ of
$n$ is fixed by the map $U$ if and only if $c_i = 1$ for every odd $i$ and $c_i$ is even for
every even $i$. Let $c_U(n)$ be the number of compositions of $n$ fixed by $U$. Then
$c_U(n) = c_U(n - 2) + c_U(n - 3)$ for every $n \ge 4$, $c_U(1) = 1$, $c_U(2) = 0$,
$c_U(3) = 1$, and $c_U(n) = P_{n-1}$ for every $n \ge 1$, where $P$ is the shifted Padovan
sequence, given by $P_0 = 1$, $P_1 = 0$, $P_2 = 1$ and $P_{j+3} = P_{j+1} + P_j$.

Source: Brian Hopkins and Aram Tangboonduangjit, *Arndt and De Morgan Compositions*, INTEGERS 26
(2026), Article A64, Proposition 1 (`integers-2026-A64-prop-1`). -/
public theorem arndtU_fixed_iff_and_count :
    (∀ (n : ℕ) (c : Composition n), arndtU c.blocks = c.blocks ↔
      ∀ (i : ℕ) (h : i < c.blocks.length),
        if i % 2 = 0 then c.blocks[i] = 1 else Even c.blocks[i]) ∧
    (∀ n : ℕ, 4 ≤ n →
      (Finset.univ.filter fun c : Composition n => arndtU c.blocks = c.blocks).card =
        (Finset.univ.filter fun c : Composition (n - 2) => arndtU c.blocks = c.blocks).card +
          (Finset.univ.filter fun c : Composition (n - 3) => arndtU c.blocks = c.blocks).card) ∧
    (Finset.univ.filter fun c : Composition 1 => arndtU c.blocks = c.blocks).card = 1 ∧
    (Finset.univ.filter fun c : Composition 2 => arndtU c.blocks = c.blocks).card = 0 ∧
    (Finset.univ.filter fun c : Composition 3 => arndtU c.blocks = c.blocks).card = 1 ∧
    ∀ n : ℕ, 1 ≤ n →
      (Finset.univ.filter fun c : Composition n => arndtU c.blocks = c.blocks).card =
        shiftedPadovanSequence (n - 1) := by
  obtain ⟨h1, h2, h3⟩ := small_counts
  simp only [fixedLists, Finset.card_map] at h1 h2 h3
  refine ⟨fun _ => fixed_blocks_iff, ?_, h1, h2, h3, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega]
    simpa only [fixedLists, Finset.card_map] using count_recurrence k
  · rintro (_ | k) hk
    · omega
    · simpa [fixedLists, Finset.card_map] using padovan_counts k

end MetaMathlibExt
