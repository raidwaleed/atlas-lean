/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Logic.UnboundedConsecutiveGaps
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests of the unbounded consecutive gaps predicate

The empty set and the set of all natural numbers fail the predicate, and the powers of two
satisfy it.
-/

open WantedExt.Logic.UnboundedConsecutiveGapsWanted

-- The empty set has no elements to compare.
example : ¬ unboundedConsecutiveGaps.1 ∅ := by
  rw [unboundedConsecutiveGaps.2]
  intro h
  obtain ⟨a, b, ha, -⟩ := h 0
  exact ha

-- In the set of all natural numbers, consecutive elements differ by one.
example : ¬ unboundedConsecutiveGaps.1 Set.univ := by
  rw [unboundedConsecutiveGaps.2]
  intro h
  obtain ⟨a, b, -, -, hab, hk, hc⟩ := h 2
  exact hc (a + 1) (Set.mem_univ _) ⟨by omega, by omega⟩

-- Consecutive powers of two are arbitrarily far apart.
example : unboundedConsecutiveGaps.1 (Set.range fun n : ℕ => 2 ^ n) := by
  rw [unboundedConsecutiveGaps.2]
  intro k
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  refine ⟨2 ^ k, 2 ^ (k + 1), ⟨k, rfl⟩, ⟨k + 1, rfl⟩,
    Nat.pow_lt_pow_right (by norm_num) (by omega), ?_, ?_⟩
  · rw [pow_succ]
    omega
  · rintro c ⟨m, rfl⟩ ⟨h1, h2⟩
    have h1' := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h1
    have h2' := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h2
    omega
