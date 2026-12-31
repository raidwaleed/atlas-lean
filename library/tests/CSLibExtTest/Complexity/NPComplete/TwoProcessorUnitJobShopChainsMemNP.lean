/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChainsMemNP

/-! # Two-processor unit job shop: certificate checks -/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitJobShopChainsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChains

example : twoProcessorUnitJobShopChainsDec ∈ Cslib.Complexity.NP :=
  twoProcessorUnitJobShopChains_mem_NP

-- Two identical jobs may use the same processor at different times, not at the same time.
private def jobs (arcs : List (ℕ × ℕ)) : TwoProcessorUnitJobShopChainsInstance :=
  ((2, [[(1, 1)], [(1, 1)]], 2), arcs)

private def witness (label start : ℕ) : List Row :=
  [(0, [(1, 0)]), (label, [(1, start)])]

attribute [local simp] Check RowOk Fits ArcOk

example : Check (jobs [(0, 1)]) (witness 1 1) := by simp [jobs, witness]
example : ¬ Check (jobs [(1, 0)]) (witness 1 1) := by simp [jobs, witness]
example : ¬ Check (jobs []) (witness 1 0) := by simp [jobs, witness]
example : ¬ Check (jobs []) (witness 0 0) := by simp [jobs, witness]
example : ¬ Check (jobs []) (witness 1 2) := by simp [jobs, witness]

-- Both endpoints must exist, and the rows must cover all jobs.
example : ¬ Check (jobs [(0, 2)]) (witness 1 1) := by simp [jobs, witness]
example : ¬ Check (jobs [(2, 1)]) (witness 1 1) := by simp [jobs, witness]
example : ¬ Check (jobs []) [(0, [(1, 0)])] := by simp [jobs]

-- Waiting within a job is permitted, but its tasks cannot start simultaneously.
private def single (start : ℕ) : Prop :=
  Check ((2, [[(1, 1), (1, 2)]], 3), []) [(0, [(1, 0), (2, start)])]

example : single 2 := by simp [single]
example : ¬ single 0 := by simp [single]

-- The empty shop admits the empty schedule. Truncated encodings do not decode.
example : Check ((2, [], 1), []) [] := by simp
example : bitDecode (α := TwoProcessorUnitJobShopChainsInstance) [true] = none := by decide +kernel
example : bitDecode (α := List Row) [true] = none := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitJobShopChainsMemNP
