/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardinessMemNP

/-! # Checks for the single-server total tardiness verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardiness

example : twoMachineSingleServerUnitTotalTardinessDec ∈ Cslib.Complexity.NP :=
  twoMachineSingleServerUnitTotalTardiness_mem_NP

example : check ([], 0) [] = true := by decide
-- The certificate has exactly one entry per job.
example : check ([], 0) [(0, 0)] = false := by decide
example : check ([(0, 0), (0, 0)], 2) [(0, 0)] = false := by decide

-- Two identical jobs with empty setups can run simultaneously on different machines.
-- Each finishes at time one and is one unit late.
example : check ([(0, 0), (0, 0)], 2) [(0, 0), (1, 0)] = true := by decide
example : check ([(0, 0), (0, 0)], 1) [(0, 0), (1, 0)] = false := by decide
-- A machine collision and a third machine are both detected.
example : check ([(0, 0), (0, 0)], 2) [(0, 0), (0, 0)] = false := by decide
example : check ([(0, 0), (0, 0)], 2) [(0, 0), (2, 0)] = false := by decide

-- Nonempty setups cannot overlap, even on distinct machines.
example : check ([(1, 2), (1, 2)], 0) [(0, 0), (1, 0)] = false := by decide
-- One setup after the other makes the second job one unit late.
example : check ([(1, 2), (1, 2)], 1) [(0, 0), (1, 1)] = true := by decide
example : check ([(1, 2), (1, 2)], 0) [(0, 0), (1, 1)] = false := by decide

-- A job that finishes early does not make up for a late one.
example : check ([(0, 5), (0, 0)], 0) [(0, 0), (1, 0)] = false := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardiness
