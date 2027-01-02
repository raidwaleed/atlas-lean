/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Order.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Nat

/-!
# Counting positive indices before a strict threshold crossing
-/

open Set

namespace MathlibExt

/-- For a nondecreasing real sequence starting at or below `T`, the positive indices
with value at most `T` form a finite set exactly when some term exceeds `T`, or equivalently
when there is a unique `n` with `s n ≤ T < s (n + 1)`. In that case the set is `Icc 1 n`
and has size `n`. It is empty if `T < s 1`. Every positive index at which the value
equals `T` is counted. -/
public theorem monotone_threshold_count_iff (s : ℕ → ℝ) (T : ℝ) (hs : Monotone s)
    (h0 : s 0 ≤ T) :
    let J := {j : ℕ | 1 ≤ j ∧ s j ≤ T}
    let P := fun n => s n ≤ T ∧ T < s (n + 1)
    (J.Finite ↔ ∃ k, T < s k) ∧ ((∃ k, T < s k) ↔ ∃! n, P n) ∧
      (∀ n, P n → J = Icc 1 n ∧ J.ncard = n) ∧ (∀ j, 1 ≤ j → s j = T → j ∈ J) := by
  intro J P
  have count (n : ℕ) (hn : P n) : J = Icc 1 n ∧ J.ncard = n := by
    have hJ : J = Icc 1 n := by
      ext j
      exact and_congr_right fun _ =>
        ⟨fun hj => Nat.le_of_lt_succ (hs.reflect_lt (hj.trans_lt hn.2)),
          fun hj => (hs hj).trans hn.1⟩
    exact ⟨hJ, by rw [hJ, ncard_Icc_nat, Nat.add_sub_cancel]⟩
  refine ⟨?_, ⟨?_, ?_⟩, count, fun _ hj he => ⟨hj, he.le⟩⟩
  · rw [finite_iff_bddAbove]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m + 1, lt_of_not_ge fun h => Nat.not_succ_le_self m ?_⟩
      exact hm (show m + 1 ∈ J from ⟨Nat.succ_pos m, h⟩)
    · rintro ⟨k, hk⟩
      exact ⟨k, fun _ hj => (hs.reflect_lt (hj.2.trans_lt hk)).le⟩
  · intro hex
    obtain ⟨n, hle, hlt⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
      (p := fun k => T < s k) h0.not_gt hex
    have hn : P n := ⟨not_lt.mp hle, hlt⟩
    exact ⟨n, hn, fun m hm => (count m hm).2.symm.trans (count n hn).2⟩
  · rintro ⟨n, hn, _⟩
    exact ⟨n + 1, hn.2⟩

end MathlibExt
