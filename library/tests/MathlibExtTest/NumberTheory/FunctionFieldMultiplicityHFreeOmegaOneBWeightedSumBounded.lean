/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import MathlibExt.NumberTheory.FunctionFieldMultiplicityHFreeOmegaOneBWeightedSumBounded

/-!
# Weighted coefficient bound over the field with three elements
-/

namespace MathlibExtTest.NumberTheory.FunctionFieldMultiplicityHFreeOmegaOneBWeightedSumBounded

open MetaMathlibExt

example :
    ∃ c : ℝ, ∀ (z : ℂ), ‖z‖ ≤ 2 → ∀ n : ℕ, 2 ≤ n →
      ∑ a ∈ Finset.range (n + 1), ‖hFreeOmegaOneB (ZMod 3) 3 z a‖ / 3 ^ ((3 / 4 : ℝ) * a) ≤ c := by
  simpa only [ZMod.card, Nat.cast_ofNat] using
    hFreeOmegaOneB_weighted_sum_bounded (ZMod 3) 3 (by decide) 2 (3 / 4) (by norm_num)

end MathlibExtTest.NumberTheory.FunctionFieldMultiplicityHFreeOmegaOneBWeightedSumBounded
