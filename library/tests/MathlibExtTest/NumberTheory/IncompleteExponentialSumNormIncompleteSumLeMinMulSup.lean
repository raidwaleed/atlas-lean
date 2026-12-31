/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IncompleteExponentialSumNormIncompleteSumLeMinMulSup
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for explicit completion of exponential sums

The examples extract each estimate for quadratic phases on proper intervals.
-/

namespace MathlibExtTest.NumberTheory.IncompleteExponentialSumNormIncompleteSumLeMinMulSup

open Complex Finset Polynomial

/-- The largest complete additive twist for the square phase. -/
private noncomputable def quadraticMax (p : ℕ) : ℝ :=
  ((range p).sup fun y : ℕ =>
    ‖∑ x ∈ Icc 1 p, exp (2 * Real.pi * I * ((x : ℂ) ^ 2 + y * x) / p)‖₊ : NNReal)

example :
    ‖∑ x ∈ Icc 1 (6 : ℕ), exp (2 * Real.pi * I * (x : ℂ) ^ 2 / 7)‖ ≤
      (4 / Real.pi ^ 2 * Real.log 7 + 6 / 7 + 0.35) * quadraticMax 7 := by
  have : Fact (1 < (7 : ℕ)) := ⟨by decide⟩
  have h := MetaMathlibExt.norm_incompleteSum_le_min_mul_sup 7 (by decide)
    (X ^ 2) (by simp) 6 (by decide) (by decide)
  have h' := h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  simpa [quadraticMax] using h'

example :
    ‖∑ x ∈ Icc 1 (30000 : ℕ), exp (2 * Real.pi * I * (x : ℂ) ^ 2 / 10000019)‖ ≤
      (2 / Real.pi ^ 2 * Real.log 10000019 + 3.29 + 30000 / 10000019) *
        quadraticMax 10000019 := by
  have : Fact (1 < (10000019 : ℕ)) := ⟨by decide⟩
  have h := MetaMathlibExt.norm_incompleteSum_le_min_mul_sup 10000019 (by norm_num)
    (X ^ 2) (by simp) 30000 (by decide) (by decide)
  have h' := h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  simpa [quadraticMax] using h'

end MathlibExtTest.NumberTheory.IncompleteExponentialSumNormIncompleteSumLeMinMulSup
