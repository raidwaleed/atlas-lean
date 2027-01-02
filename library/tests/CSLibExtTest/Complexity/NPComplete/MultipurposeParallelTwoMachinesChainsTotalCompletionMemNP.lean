/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletionMemNP

/-!
# Tests for the two-machine chain scheduling verifier

Exercise the decoded check, including transitive arcs, a fork, a missing job, overlapping jobs and
a total above the bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion

open MetaMathlibExt.BitstringEncoding

private def threeJobs (arcs : List (ℕ × ℕ)) (K : ℕ) : Input :=
  ((2, [[(2, [1])], [(1, [2])], [(1, [1])]], K), arcs)

private def witness : Cert := ([(1, 0), (2, 2), (1, 3)], [(0, 1), (0, 2), (1, 2)])

-- The redundant arc from 0 to 2 does not give 0 two immediate successors.
private theorem redundant : check (threeJobs [(0, 1), (1, 2), (0, 2)] 9) witness = true := by
  decide

example : multipurposeParallelTwoMachinesChainsTotalCompletionDec
    (bitEncode (threeJobs [(0, 1), (1, 2), (0, 2)] 9)) = true := by
  obtain ⟨hw, hs, -⟩ := (check_iff _ _).1 redundant
  simpa only [multipurposeParallelTwoMachinesChainsTotalCompletionDec, bitDecode_bitEncode,
    decide_eq_true_eq] using And.intro hw ⟨_, _, hs⟩

-- The same reachability table cannot be used when the second arc is absent.
example : check (threeJobs [(0, 1), (0, 2)] 9) witness = false := by decide

-- The true table of a fork is not a union of chains.
example : check (threeJobs [(0, 1), (0, 2)] 9) (witness.1, [(0, 1), (0, 2)]) = false := by decide

-- The schedule leaves out the last job.
example : check (threeJobs [(0, 1), (1, 2)] 9) (witness.1.take 2, witness.2) = false := by decide

-- Without arcs, jobs 0 and 2 still may not overlap on the first machine.
example : check (threeJobs [] 9) ([(1, 0), (2, 0), (1, 2)], []) = true := by decide
example : check (threeJobs [] 9) ([(1, 0), (2, 0), (1, 1)], []) = false := by decide

-- The completion times 2, 3 and 4 add up to 9.
example : check (threeJobs [(0, 1), (1, 2)] 8) witness = false := by decide

example : check ((2, [], 0), []) ([], []) = true := by decide

-- A truncated input has no bounded witness for the verifier furnished by the theorem.
example : ∃ p : Polynomial ℕ, ∃ v : List Bool × List Bool → Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    ¬ ∃ w, List.length w ≤ p.eval 1 ∧ v ([true], w) = true := by
  obtain ⟨p, v, hv, hs⟩ := multipurposeParallelTwoMachinesChainsTotalCompletion_mem_NP
  refine ⟨p, v, hv, fun h => ?_⟩
  have h' := (hs [true]).mpr h
  have hd : bitDecode (α := Input) [true] = none := rfl
  simp [multipurposeParallelTwoMachinesChainsTotalCompletionDec, hd] at h'

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion
