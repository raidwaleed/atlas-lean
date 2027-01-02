/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.E3Run
import Mathlib.Tactic

/-!
# Runs of a learner that may stop: tests

With one state, one action, the transition probability $1$ and the point mass at $1$ as payoff
law ($R_{\max} = 1$):

* the mean payoff is $1$;
* after a stop the move is the point mass at the current state.

Every hypothesis of these examples is proved.
-/

open MeasureTheory ProbabilityTheory CSLibExt.Algorithms.Lean.MDP.E3Run

-- One state, one action, and payoff `1`.
private noncomputable def unitProcess : PayoffMDP 1 1 1 where
  prob _ _ _ := 1
  prob_nonneg _ _ _ := zero_le_one
  sum_prob _ _ := by simp
  payoffLaw _ := Measure.dirac 1
  isProbabilityMeasure_payoffLaw _ := inferInstance
  ae_mem_Icc _ := (ae_dirac_iff measurableSet_Icc).2 (by norm_num)

example : unitProcess.meanPayoff 0 = 1 := by
  simp [PayoffMDP.meanPayoff, unitProcess]

example : unitProcess.moveKernel (0, none) = Measure.dirac 0 := rfl
