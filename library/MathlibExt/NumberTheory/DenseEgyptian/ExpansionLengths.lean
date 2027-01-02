/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.Split
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

/-!
# Egyptian expansions of one of every length at least three

Splitting the largest denominator of `1/2 + 1/3 + 1/6` repeatedly preserves distinctness.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset

/-- For every `k ≥ 3`, one has an expansion of one into `k` distinct positive unit
fractions; `m` is the largest denominator of the exhibited expansion. -/
public theorem exists_card_sum_one {k : ℕ} (hk : 3 ≤ k) :
    ∃ (m : ℕ) (s : Finset ℕ), s.card = k ∧ 0 ∉ s ∧ (∑ n ∈ s, (1 : ℚ) / n) = 1 ∧
      m ∈ s ∧ ∀ n ∈ s, n ≤ m := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨6, {2, 3, 6}, by decide, by decide, ?_, by decide, by decide⟩
    norm_num [sum_insert]
  | succ k hk ih =>
    obtain ⟨m, s, hc, h₀, hsum, hm, hmax⟩ := ih
    have hsub : s ⊆ Ioc 0 m := fun n hn ↦ mem_Ioc.mpr
      ⟨Nat.pos_of_ne_zero (fun he ↦ h₀ (he ▸ hn)), hmax n hn⟩
    have hkm : k ≤ m := by simpa [hc] using card_le_card hsub
    have hm₂ : 1 < m ^ 2 := (show 1 < m by omega).trans_le (Nat.le_self_pow (by decide) _)
    obtain ⟨t, htcard, ht₀, _, ht⟩ := split_max_denominator s h₀ hm hmax hm₂
    have htne : t.Nonempty := card_pos.mp (by omega)
    exact ⟨t.max' htne, t, by omega, ht₀, ht.trans hsum, max'_mem _ _, fun d hd ↦ le_max' _ d hd⟩

end MathlibExt.NumberTheory.DenseEgyptian
