/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AlmostPrimeIndexNthAlmostPrimeIndexSetPairAsymptotic

/-! # Tests for the size of almost primes of almost prime index -/

namespace MathlibExtTest.NumberTheory.AlmostPrimeIndexNthAlmostPrimeIndexSetPairAsymptotic

open Filter MetaMathlibExt

example : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    |(Nat.nth (· ∈ almostPrimeIndexSet 3 [2]) (n - 1) : ℝ) -
        n * Real.log n ^ 2 * 2 / Real.log (Real.log n) ^ 3| ≤
      C * |n * Real.log n ^ 2 * 2 / Real.log (Real.log n) ^ 4| := by
  obtain ⟨C, hC, h⟩ := (nth_almostPrimeIndexSet_pair_asymptotic
    (j := 3) (k := 2) (by decide) (by decide)).exists_pos
  refine ⟨C, hC, h.bound.mono fun n hn => ?_⟩
  have hfactor : ((3 - 1 : ℕ).factorial : ℝ) * ((2 - 1 : ℕ).factorial : ℝ) = 2 := by
    norm_num [Nat.factorial]
  have hexp : (3 + 2 - 2 : ℕ) = 3 := by decide
  simpa only [Real.norm_eq_abs, hfactor, hexp, div_div, ← pow_succ] using hn

end MathlibExtTest.NumberTheory.AlmostPrimeIndexNthAlmostPrimeIndexSetPairAsymptotic
