/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.AdjointWeight
import Mathlib.Tactic.Linarith

namespace WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)

-- An interval ending at the joining time is a valid test piece.
example (T : ℝ) :
    ∃ M : ℝ, 2 * 1 ≤ M ∧ FluxLimitedChemotaxis.TestWeight
      (Metric.closedBall 0 (testRadius 1 T)) 0 (T - FluxLimitedChemotaxis.halfAge 1) M
      (FluxLimitedChemotaxis.diskWeight (testRadius 1 T))
      (weight 1 512 1 T 1 (fun _ ↦ 0)) (weightRate 1 512 1 T 1 (fun _ ↦ 0)) := by
  have ha := FluxLimitedChemotaxis.halfAge_pos zero_lt_one
  obtain ⟨M, hm, hw, _⟩ := weight_test zero_lt_one le_rfl (by norm_num : (0 : ℝ) < 512)
    zero_le_one zero_lt_one (contDiff_const (c := (0 : ℝ))) (fun _ ↦ by norm_num)
    (fun _ _ ↦ rfl) (le_refl 0) (sub_le_self T ha.le) (fun s hs ↦ by linarith [hs.2])
  exact ⟨M, hm, hw⟩

end WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
