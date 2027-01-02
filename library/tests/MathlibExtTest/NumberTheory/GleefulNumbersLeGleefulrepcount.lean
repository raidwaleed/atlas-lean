/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GleefulNumbersLeGleefulrepcount
import Mathlib.Tactic.NormNum

/-! # Instances of the lower bound for counting gleeful representations -/

namespace MathlibExtTest.NumberTheory.GleefulNumbersLeGleefulrepcount

open Real

private lemma first_six_squares :
    ∑ i ∈ Finset.range 6, Nat.nth Nat.Prime i ^ 2 = 377 := by
  have hp : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (by decide : Nat.Prime 13)
  norm_num [Finset.sum_range_succ, hp]

-- The smallest admissible `x` for squares and the shortest cutoff.
example :
    let D := (2 / 3 : ℝ) * (log 3 / (log 6 + 2 * log (log 8))) ^ (2 / 3 : ℝ)
    9 / 2 * ((377 : ℝ) ^ (2 / 3 : ℝ) / log 377 ^ (4 / 3 : ℝ)) * (5 / 6 * D ^ 2) ≤
      ({q : ℕ × ℕ | 0 < q.2 ∧
        ∑ i ∈ Finset.range q.2, Nat.nth Nat.Prime (q.1 + i) ^ 2 ≤ 377}.ncard : ℝ) := by
  have h := MetaMathlibExt.le_gleefulRepCount 2 6 377 (by decide) (by decide)
    first_six_squares.le
  norm_num at h ⊢
  exact h

-- Cubes with a longer cutoff and an `x` strictly above the corresponding sum.
example :
    let D := (7 / 10 : ℝ) * (log (7 / 2) / (log 7 + 2 * log (log 9))) ^ (3 / 4 : ℝ)
    8 * ((10000 : ℝ) ^ (1 / 2 : ℝ) / log 10000 ^ (3 / 2 : ℝ)) * (6 / 7 * D ^ 2) ≤
      ({q : ℕ × ℕ | 0 < q.2 ∧
        ∑ i ∈ Finset.range q.2, Nat.nth Nat.Prime (q.1 + i) ^ 3 ≤ 10000}.ncard : ℝ) := by
  have hp₅ : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (by decide : Nat.Prime 13)
  have hp₆ : Nat.nth Nat.Prime 6 = 17 := Nat.nth_count (by decide : Nat.Prime 17)
  have h := MetaMathlibExt.le_gleefulRepCount 3 7 10000 (by decide) (by decide)
    (by norm_num [Finset.sum_range_succ, hp₅, hp₆])
  norm_num at h ⊢
  exact h

end MathlibExtTest.NumberTheory.GleefulNumbersLeGleefulrepcount
