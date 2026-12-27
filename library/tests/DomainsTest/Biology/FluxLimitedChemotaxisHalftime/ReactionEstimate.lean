/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.ReactionEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)

-- At the exact mass threshold with unit parameters, three times the
-- terminal time is at most one.
example {t : ℝ} (ht : 0 ≤ t)
    (hc : 24 * Real.pi / transportGain * (transportGain * 1 * 1 ^ 2 * (t / 2)) ≤
      2 * Real.pi * 1 / 1 + 2 * Real.pi * 1 * (3 * 1 * t)) :
    3 * t ≤ 1 := by
  have ha := transportGain_mem.1
  have hm : 0 < 24 * Real.pi / transportGain := by positivity
  have h := absorb_reaction zero_lt_one zero_lt_one zero_lt_one hm ht (by simp) hc
  field_simp at h
  linarith

end WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
