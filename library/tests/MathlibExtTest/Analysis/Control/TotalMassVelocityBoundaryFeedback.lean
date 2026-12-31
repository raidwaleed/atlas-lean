/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.TotalMassVelocityBoundaryFeedback
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests of the conservation law with total-mass velocity and boundary flux feedback

* A constant density is a trajectory from its own initial profile exactly when its flux meets the
  feedback condition.
* The reference density is a trajectory for every velocity and every gain.
* With unit velocity and gain `0`, it is the only constant trajectory.
-/

open WantedExt.Analysis.TotalMassVelocityBoundaryFeedbackWanted

namespace MathlibExtTest.Analysis.Control.TotalMassVelocityBoundaryFeedback

-- A constant density `c` has total mass `c` and equal inflow and outflow flux `v c * c`.
private theorem const_mem_iff {v : ℝ → ℝ} (hv hpos) {ρbar k c : ℝ} (h₀) :
    (fun _ => c) ∈ (classicalClosedLoopTrajectories v hv hpos ρbar k (fun _ => c) h₀).1 ↔
      v c * c - ρbar * v ρbar = k * (v c * c - ρbar * v ρbar) := by
  refine ((classicalClosedLoopTrajectories v hv hpos ρbar k (fun _ => c) h₀).2 _).trans ?_
  constructor
  · intro h
    simpa using h.2.2.2 1 one_pos
  · intro h
    exact ⟨contDiffOn_const, fun t _ x _ => by simp, fun _ _ => rfl, fun t _ => by simpa using h⟩

-- The reference density is a trajectory for every velocity and every gain.
example {v : ℝ → ℝ} (hv hpos) (ρbar k : ℝ) :
    (fun _ => ρbar) ∈
      (classicalClosedLoopTrajectories v hv hpos ρbar k (fun _ => ρbar) contDiffOn_const).1 :=
  (const_mem_iff _ _ _).2 (by ring)

-- With unit velocity and gain `0`, a constant density is a trajectory only at the reference value.
example (ρbar c : ℝ) :
    (fun _ => c) ∈ (classicalClosedLoopTrajectories (fun _ => 1) contDiff_const
      (fun _ => one_pos) ρbar 0 (fun _ => c) contDiffOn_const).1 ↔ c = ρbar := by
  rw [const_mem_iff]
  constructor <;> intro h <;> linarith

end MathlibExtTest.Analysis.Control.TotalMassVelocityBoundaryFeedback
