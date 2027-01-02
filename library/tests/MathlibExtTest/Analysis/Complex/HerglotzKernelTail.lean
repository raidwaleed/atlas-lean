/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HerglotzKernelTail
import Mathlib.Tactic.NormNum

/-! # Boundary cases for the Herglotz kernel tail bounds -/

open MathlibExt

-- The zero-radius disk allows every real pole of absolute value at least one.
example (s : ℝ) (hs : 1 ≤ |s|) :
    (0 : ℂ) ≠ s ∧ ‖1 / (s : ℂ) - s / ((1 : ℂ) + s ^ 2)‖ ≤ 2 / (1 + s ^ 2) := by
  have h := herglotzKernel_tail_bounds 0 s 0 (by simpa using hs) (by simp)
  simpa using And.intro h.1 h.2.1

-- Both inequalities on the inputs can be equalities, even for a negative pole.
example : 1 / ‖(-3 : ℂ) - Complex.I‖ ^ 2 ≤ 4 / (1 + (-3 : ℝ) ^ 2) := by
  simpa using (herglotzKernel_tail_bounds 1 (-3) Complex.I (by norm_num) (by simp)).2.2
