/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GobelNonIntegralityGobelBoundariesEqIffJacobiSymmetries
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Tests for `gobel_boundaries_eq_iff_jacobi_symmetries`

For `p = 5` the reflection laws hold with `l = 2`, so the boundaries agree (the backward
direction). For `p = 13` no even `l ≤ 10` satisfies the reflection laws, so the boundaries
differ (the forward direction, used contrapositively).
-/

namespace MetaMathlibExtTest

open MetaMathlibExt

/-- For `p = 5` the left and right boundaries coincide. -/
example (lL lR : ℕ) (hl : IsGobelLeftBoundary 5 lL) (hr : IsGobelRightBoundary 5 lR) :
    lL = lR := by
  refine (gobel_boundaries_eq_iff_jacobi_symmetries 5 lL lR (by norm_num) (by norm_num)
    hl hr).2 ⟨2, even_two, by norm_num, ?_, ?_⟩
  · intro n h1 h2
    obtain rfl : n = 1 := by omega
    norm_num
  · intro n h1 h2
    obtain rfl : n = 1 := by omega
    norm_num

/-- For `p = 13` the left and right boundaries differ. -/
example (lL lR : ℕ) (hl : IsGobelLeftBoundary 13 lL) (hr : IsGobelRightBoundary 13 lR) :
    lL ≠ lR := by
  intro h
  obtain ⟨l, ⟨a, rfl⟩, hl10, h1, h2⟩ :=
    (gobel_boundaries_eq_iff_jacobi_symmetries 13 lL lR (by norm_num) (by norm_num)
      hl hr).1 h
  have ha : a ≤ 5 := by omega
  interval_cases a
  · have := h2 1 le_rfl (by norm_num)
    norm_num at this
  · have := h2 3 (by norm_num) (by norm_num)
    norm_num at this
  · have := h1 1 le_rfl (by norm_num)
    norm_num at this
  · have := h1 2 (by norm_num) (by norm_num)
    norm_num at this
  · have := h1 2 (by norm_num) (by norm_num)
    norm_num at this
  · have := h1 1 le_rfl (by norm_num)
    norm_num at this

end MetaMathlibExtTest
