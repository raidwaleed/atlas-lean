/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiveCounterFourthMomentExtension
import Mathlib.Tactic

/-! # Sharp fourth-moment extension for five sketch signs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6, signed counters, p. 76. Vadhan asks about signed counters for the second frequency moment. The four-moment extension problem for five decorrelated signs is derived here. -/

namespace FiveCounterFourthMomentExtensionTest
open MathlibExt.Probability.FiveCounterFourthMomentExtension
open MathlibExt.Combinatorics.Coding.AntipodalHadamardBoundary (sylvester)

example : ∃! p : Fin 16 → ℝ, (∀ i, 0 ≤ p i) ∧
    moments p = ![1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by
  exact (extend 0 0 0 0 0 (by norm_num)).2 (by norm_num)

-- An explicit law: under uniform weights the product of the first four signs, mask fifteen,
-- has mean zero.
example : moments (fun _ ↦ 1/16) 15=0 := by
  have balanced : ∑ t : Fin (2 ^ 4), sylvester 4 t ⟨15, by norm_num⟩ = 0 := by decide +kernel
  have reading : ∑ t : Fin (2 ^ 4), (1/16 : ℝ) * (sylvester 4 t ⟨15, by norm_num⟩ : ℝ) = 0 := by
    rw [← Finset.mul_sum, ← Int.cast_sum, balanced, Int.cast_zero, mul_zero]
  exact (moments_apply (fun _ ↦ 1/16) 15).trans reading

end FiveCounterFourthMomentExtensionTest
