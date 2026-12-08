/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import Domains.Biology.ReporterScalingInvarianceComplete

/-!
# Tests for `Domains.Biology.ReporterScalingInvarianceComplete`

Positive nonzero instantiation on a steady-state reporter solution (`τ = 2, M = 1, P = 3,
α = 6, δm = 2, δp = 2` rescaled by `sM = 5, sP = 7`) and a sharp negative boundary test
dropping only `hsP : 0 < sP` (`sP = -1`).
-/

namespace DomainsTest.Biology.ReporterScalingInvarianceComplete

open WantedExt.Biology.ReporterScalingInvarianceWanted

private lemma steady_state_solution :
    IsReporterSolution (fun _ => (2 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => (3 : ℝ)) 6 2 2 := by
  refine ⟨fun _ => by norm_num, by norm_num, by norm_num, by norm_num, fun t => ⟨?_, ?_⟩⟩
  · convert hasDerivAt_const t (1 : ℝ) using 1; norm_num
  · convert hasDerivAt_const t (3 : ℝ) using 1; norm_num

/-- Positive nonzero test: rescaling the steady-state solution by `sM = 5, sP = 7`. -/
example :
    IsReporterSolution (fun _ => (5 : ℝ) * 2) (fun _ => (5 : ℝ) * 1) (fun _ => (7 : ℝ) * 3)
      ((7 / 5) * 6) 2 2 :=
  rescaled_isReporterSolution _ _ _ 6 2 2 5 7 steady_state_solution (by norm_num) (by norm_num)

/-- Negative boundary test: dropping only `hsP : 0 < sP` (`sP = -1` while `h` and `hsM : 0 < 5`
hold) causes the rescaled system to fail `IsReporterSolution` because `((sP / sM) * α) < 0`. -/
example :
    IsReporterSolution (fun _ => (2 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => (3 : ℝ)) 6 2 2 ∧
    (0 : ℝ) < 5 ∧
    ¬ IsReporterSolution (fun _ => (5 : ℝ) * 2) (fun _ => (5 : ℝ) * 1) (fun _ => (-1 : ℝ) * 3)
      (((-1 : ℝ) / 5) * 6) 2 2 := by
  refine ⟨steady_state_solution, by norm_num, ?_⟩
  rintro ⟨_, hα, _⟩
  norm_num at hα

end DomainsTest.Biology.ReporterScalingInvarianceComplete
