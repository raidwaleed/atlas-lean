/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.RegularSequenceGrowth
import Mathlib.Tactic.NormNum

/-!
# Tests for a regular sequence of power-logarithmic growth

* For `k = 2`, `σ = 1` and `l = 1` there is a `2`-regular sequence with the value `4` at `3`, which
  has two binary digits, that has the order of `n log n`.
-/

namespace MathlibExtTest.Combinatorics.Words.RegularSequenceGrowth

open MetaMathlibExt Asymptotics Filter

example : ∃ h : ℕ → Algebra.adjoin ℤ {((2 : ℕ) : ℝ) ^ (1 : ℝ)}, IsKRegularSequenceOver 2 h ∧
    (h 3 : ℝ) = 4 ∧ (fun n => (h n : ℝ)) =Θ[atTop] fun n : ℕ => (n : ℝ) * Real.log n := by
  obtain ⟨a, h, -, h1, -, h2, -, h3⟩ := exists_isKRegularSequenceOver_isTheta le_rfl 1 1
  refine ⟨h, h2, ?_, by simpa only [Real.rpow_one, pow_one] using h3⟩
  rw [h1]
  norm_num

end MathlibExtTest.Combinatorics.Words.RegularSequenceGrowth
