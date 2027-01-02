/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.RobinRoots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open MathlibExt Real Set

/-- At level zero the unique trigonometric root is `π / 2`. -/
example {z : ℝ} (hz : z ∈ Ioo 0 π) (h : z * (cos z / sin z) = 0) : z = π / 2 := by
  obtain ⟨_, _, _, _, _, _, roots, _⟩ := cotangent_coth_unique_roots
  exact (roots 0 zero_lt_one).unique ⟨hz, h⟩ ⟨⟨pi_div_two_pos, half_lt_self pi_pos⟩, by simp⟩

/-- Clearing the denominator in the hyperbolic equation is valid on the positive domain. -/
example : ∃! z : ℝ, 0 < z ∧ z * cosh z = 2 * sinh z := by
  obtain ⟨_, _, _, _, _, _, _, roots⟩ := cotangent_coth_unique_roots
  refine (existsUnique_congr fun z ↦ and_congr_right fun hz ↦ ?_).mp (roots 2 one_lt_two)
  simp only [← mul_div_assoc, div_eq_iff (sinh_pos_iff.mpr hz).ne']
