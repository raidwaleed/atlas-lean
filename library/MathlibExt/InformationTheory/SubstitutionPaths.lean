/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
import Mathlib.Data.List.Nodup

/-!
# Substitution paths in Hamming space

Copying the differing positions in any order gives a shortest path between two words.
The results here are derived from the coordinate description of Hamming distance.
-/

@[expose] public section

namespace SubstitutionPaths

variable {α : Type*} {n : ℕ}

/-- Given words `x, y` of length `n` and a list `L` of positions, the word at time `k`
takes its symbols from `y` on the first `k` entries of `L` and from `x` elsewhere.
Repeated positions are allowed. For `k ≥ L.length` the word stays at its final value. -/
def walk (x y : Fin n → α) (L : List (Fin n)) (k : ℕ) : Fin n → α :=
  fun i => if i ∈ L.take k then y i else x i

/-- Given words `x, y` of length `n` and a list `L` of positions, for `k < L.length` the step
from time `k` to `k + 1` sets position `L[k]` to the corresponding symbol of `y` and leaves
every other symbol unchanged. List indices start at zero. -/
lemma walk_succ (x y : Fin n → α) (L : List (Fin n)) {k : ℕ} (hk : k < L.length) :
    walk x y L (k + 1) = Function.update (walk x y L k) L[k] (y L[k]) := by
  funext i
  rw [Function.update_apply, walk, walk, List.take_succ_eq_append_getElem hk]
  by_cases hi : i = L[k] <;> simp only [List.mem_append, List.mem_singleton, hi, or_true,
    or_false, ite_true, ite_false]

variable [DecidableEq α]

private lemma walk_mismatches (x y : Fin n → α) (L : List (Fin n)) (hn : L.Nodup)
    (hL : ∀ i, i ∈ L ↔ x i ≠ y i) {p q : ℕ} (hpq : p ≤ q) :
    Finset.univ.filter (fun i => walk x y L p i ≠ walk x y L q i) =
      ((L.take q).drop p).toFinset := by
  have split : L.take p ++ (L.take q).drop p = L.take q := by
    simpa only [List.take_take, min_eq_left hpq] using List.take_append_drop p (L.take q)
  have hd : List.Disjoint (L.take p) ((L.take q).drop p) := by
    apply List.disjoint_of_nodup_append
    rw [split]
    exact hn.sublist (List.take_sublist _ _)
  ext i
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ i), List.mem_toFinset]
  by_cases hi : i ∈ (L.take q).drop p
  · have hq := List.mem_of_mem_drop hi
    have hp : i ∉ L.take p := fun h => hd h hi
    have hxy := (hL i).mp (List.mem_of_mem_take hq)
    simp [walk, hi, hp, hq, hxy]
  · have he : i ∈ L.take q ↔ i ∈ L.take p := by
      have h : i ∈ L.take p ++ (L.take q).drop p ↔ i ∈ L.take q := by rw [split]
      simpa only [List.mem_append, hi, or_false] using h.symm
    simp [walk, he, hi]

/-- Let `x, y` be words of length `n` over an alphabet with decidable equality. List exactly
the positions where they differ in `L`, in any order without repetition. Starting at `x`,
copy the symbol of `y` at each listed position in turn. This reaches `y` in `hammingDist x y`
steps, each changing exactly one symbol.

For `0 ≤ p ≤ q ≤ L.length`, the positions that differ between times `p` and `q` are precisely
the entries of `L` with zero-based indices from `p` up to but excluding `q`. The distance is
`q - p`, so in any increasing subsequence two retained neighbors differ in one position
exactly when their original indices are consecutive. If `x = y`, including at length zero,
the list is empty and only the initial word occurs. Derived here for fixed-length words. -/
theorem walk_distance (x y : Fin n → α) (L : List (Fin n)) (hn : L.Nodup)
    (hL : L.toFinset = Finset.univ.filter (fun i => x i ≠ y i)) :
    let u := walk x y L
    L.length = hammingDist x y ∧ u 0 = x ∧ u L.length = y ∧
      (∀ k < L.length, hammingDist (u k) (u (k + 1)) = 1) ∧
      (∀ p q : ℕ, p ≤ q → q ≤ L.length →
        Finset.univ.filter (fun i => u p i ≠ u q i) = ((L.take q).drop p).toFinset ∧
        hammingDist (u p) (u q) = q - p ∧ (hammingDist (u p) (u q) = 1 ↔ q = p + 1)) ∧
      (x = y → L = []) := by
  have hmem (i : Fin n) : i ∈ L ↔ x i ≠ y i := by
    rw [← List.mem_toFinset, hL, Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
  have hlen : L.length = hammingDist x y := by
    rw [← List.toFinset_card_of_nodup hn, hL, hammingDist]
  have dist (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ L.length) :
      hammingDist (walk x y L p) (walk x y L q) = q - p := by
    have hnd : ((L.take q).drop p).Nodup :=
      (hn.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _)
    rw [hammingDist, walk_mismatches x y L hn hmem hpq, List.toFinset_card_of_nodup hnd,
      List.length_drop, List.length_take_of_le hq]
  refine ⟨hlen, ?_, ?_, ?_, ?_, fun h => List.length_eq_zero_iff.mp
    (hlen.trans (hammingDist_eq_zero.mpr h))⟩
  · funext i
    simp [walk]
  · funext i
    by_cases h : x i = y i <;> simp [walk, hmem, h]
  · intro k hk
    rw [dist k (k + 1) (Nat.le_succ _) hk, Nat.add_sub_cancel_left]
  · intro p q hpq hq
    refine ⟨walk_mismatches x y L hn hmem hpq, dist p q hpq hq, ?_⟩
    rw [dist p q hpq hq]
    omega

/-- For words `x, y` of length `n` over any alphabet with decidable equality, their Hamming
distance is the least number of substitutions taking `x` to `y`. Each substitution changes
exactly one symbol. A path of length `m` only constrains the words at times `0` through `m`.
Equal words, including empty words, require zero steps. Derived here using the Hamming
triangle inequality `hammingDist_triangle`. -/
theorem least_substitutions (x y : Fin n → α) :
    IsLeast {m : ℕ | ∃ u : ℕ → Fin n → α, u 0 = x ∧ u m = y ∧
      ∀ k < m, hammingDist (u k) (u (k + 1)) = 1} (hammingDist x y) ∧
      (x = y → hammingDist x y = 0) := by
  refine ⟨⟨?_, ?_⟩, hammingDist_eq_zero.mpr⟩
  · let s := Finset.univ.filter (fun i => x i ≠ y i)
    obtain ⟨hlen, hstart, hend, hstep, _⟩ := walk_distance x y s.toList s.nodup_toList
      s.toList_toFinset
    rw [← hlen]
    exact ⟨walk x y s.toList, hstart, hend, hstep⟩
  · rintro m ⟨u, hstart, hend, hstep⟩
    have bound (k : ℕ) (hk : k ≤ m) : hammingDist (u 0) (u k) ≤ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        refine (hammingDist_triangle (u 0) (u k) (u (k + 1))).trans ?_
        rw [hstep k hk]
        exact Nat.add_le_add_right (ih (Nat.le_of_succ_le hk)) 1
    rw [← hstart, ← hend]
    exact bound m le_rfl

end SubstitutionPaths
