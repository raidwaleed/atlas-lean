/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletionMemNP

/-! # A full first batch, a zero weight and a chain crossing two slots -/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletion

example : chainsUnitParallelBatchingWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  chainsUnitParallelBatchingWeightedCompletion_mem_NP

private def jobs (bound : ℕ) : Inst := (2, [(1, 2), (1, 0), (1, 3)], bound, [(0, 2)])

private def plan (pos : ℕ) : Cert := [(0, 0), (0, pos), (1, 0)]

-- The first two jobs can share a slot but not a position in it.
example : Valid (jobs 8) (plan 1) := by decide
example : ¬ Valid (jobs 8) (plan 0) := by decide

-- Counting the last job's weight only once would give 5 instead of 8.
example : ¬ Valid (jobs 5) (plan 1) := by decide

-- There must be exactly one row per job.
example : ¬ Valid (jobs 8) [(0, 0), (1, 0)] := by decide
example : ¬ Valid (jobs 8) (plan 1 ++ [(1, 0)]) := by decide

-- Even the zero-weight job must start below the job count.
example : ¬ Valid (jobs 8) [(0, 0), (3, 0), (1, 0)] := by decide

-- A fork is not a union of chains.
example : ¬ Chains [0, 1, 2] [(0, 1), (0, 2)] := by decide

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletion
