/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.WaterRemovalSolidsFractionComplete
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Chemistry.WaterRemovalSolidsFractionComplete`

Positive tests on concrete milk-drying and zero-removal/zero-solids regimes, plus a
negative boundary test showing the biconditional fails when `0 < S + W - E` is dropped.
-/

namespace DomainsTest.Chemistry.WaterRemovalSolidsFractionComplete

open Engineering.Process.Drying
open WantedExt.Chemistry

/-- Positive test (milk drying: `S = 12`, `W = 88`, `E = 50`): solids fraction rises
strictly from `3/25` to `6/25`. -/
example :
    1 - wetBasis (88 : ℝ) 12 < 1 - wetBasis (88 - 50) 12 ∧
      1 - wetBasis (88 : ℝ) 12 = 3 / 25 ∧
      1 - wetBasis (88 - 50 : ℝ) 12 = 6 / 25 := by
  refine ⟨(water_removal_increases_solids_fraction_iff
    (by norm_num : (0 : ℝ) ≤ 12) (by norm_num : (0 : ℝ) ≤ 88)
    (by norm_num : (0 : ℝ) ≤ 50) (by norm_num : (50 : ℝ) ≤ 88)
    (by norm_num : (0 : ℝ) < 12 + 88 - 50)).mpr ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · unfold wetBasis; norm_num
  · unfold wetBasis; norm_num

/-- Positive boundary test (`E = 0` no water removed): solids fraction does not increase. -/
example : ¬ (1 - wetBasis (88 : ℝ) 12 < 1 - wetBasis (88 - 0) 12) := by
  rw [water_removal_increases_solids_fraction_iff
    (by norm_num : (0 : ℝ) ≤ 12) (by norm_num : (0 : ℝ) ≤ 88)
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 88)
    (by norm_num : (0 : ℝ) < 12 + 88 - 0)]
  norm_num

/-- Genuine negative boundary test: dropping `0 < S + W - E` with pure water completely
evaporated (`S = 0, W = 1, E = 1`) satisfies `0 ≤ S`, `0 ≤ W`, `0 ≤ E`, `E ≤ W`, yet
`1 - wetBasis 1 0 = 0 < 1 = 1 - wetBasis 0 0` while `¬ (0 < 0 ∧ 0 < 1)`. -/
example :
    ¬ ((1 - wetBasis (1 : ℝ) 0 < 1 - wetBasis (1 - 1) 0) ↔ (0 : ℝ) < 0 ∧ (0 : ℝ) < 1) := by
  unfold wetBasis
  norm_num

end DomainsTest.Chemistry.WaterRemovalSolidsFractionComplete
