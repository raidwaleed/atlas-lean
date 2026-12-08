/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.PowerOfTwoSumFreeDensityErdosProblem1136Complete
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.PowerOfTwoSumFreeDensityErdosProblem1136Wanted

namespace MathlibExtTest.NumberTheory.PowerOfTwoSumFreeDensityErdosProblem1136Complete

/-- Positive test: `powerOfTwoSumFreeLowerDensityAboveThird_holds` proves Erdős Problem 1136. -/
example : powerOfTwoSumFreeLowerDensityAboveThird :=
  powerOfTwoSumFreeLowerDensityAboveThird_holds

/-- Positive test: the witness set from `powerOfTwoSumFreeLowerDensityAboveThird_holds` has
strictly positive lower density and never contains `1` (since `1 + 1 = 2^1`). -/
example : ∃ A : Set ℕ, 0 < A.lowerDensity ∧ 1 ∉ A ∧ AvoidsPowerOfTwoSums A := by
  obtain ⟨A, hdens, havoid⟩ := powerOfTwoSumFreeLowerDensityAboveThird_holds
  refine ⟨A, lt_trans (by norm_num : (0 : ℝ) < 1 / 3) hdens, ?_, havoid⟩
  intro h1
  exact havoid 1 h1 1 h1 1 (by norm_num)

/-- Genuine negative boundary test: the odd numbers `{n : ℕ | n % 2 = 1}` have density `1/2 > 1/3`,
yet fail `AvoidsPowerOfTwoSums` since `1 + 1 = 2^1`. Likewise, any set containing a power of two
`2^k` fails `AvoidsPowerOfTwoSums` since `2^k + 2^k = 2^(k + 1)`. -/
example : ¬ AvoidsPowerOfTwoSums {n : ℕ | n % 2 = 1} ∧
    ∀ (A : Set ℕ) (k : ℕ), 2 ^ k ∈ A → ¬ AvoidsPowerOfTwoSums A := by
  refine ⟨?_, ?_⟩
  · intro h
    exact h 1 (by norm_num) 1 (by norm_num) 1 (by norm_num)
  · intro A k hk h
    exact h (2 ^ k) hk (2 ^ k) hk (k + 1) (by rw [pow_succ, mul_two])

end MathlibExtTest.NumberTheory.PowerOfTwoSumFreeDensityErdosProblem1136Complete
