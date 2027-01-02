/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DominatingSetCircleGraphMemNP

/-! # Tests of the circle-graph domination verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph

open BitstringEncoding (bitEncode bitDecode_bitEncode)

private def run (i : DominatingSetCircleGraphInstance) (d : List ℕ) : Bool :=
  verify (bitEncode i, bitEncode d)

private theorem run_iff (C : List (ℕ × ℕ)) (K : ℕ) (D : List ℕ) :
    run (C, K) D = true ↔ WellFormed (C, K) ∧ D.length ≤ K ∧
      (∀ u ∈ D, u < C.length) ∧ (circleGraph C).IsDominating ↑(selected C D) :=
  verify_iff (bitDecode_bitEncode (C, K)) (bitDecode_bitEncode D)

-- The first chord covers itself and crosses the second.
example : run ([(0, 2), (1, 3)], 1) [0] = true := by
  rw [run_iff]
  refine ⟨by simp [WellFormed], by decide, by simp, ?_⟩
  intro v
  fin_cases v
  · exact Or.inl (by decide)
  · refine Or.inr ⟨0, by decide, ?_⟩
    rw [circleGraph, SimpleGraph.fromRel_adj]
    decide

-- Nesting does not give an edge.
example : run ([(0, 3), (1, 2)], 1) [0] ≠ true := by
  intro h
  rcases ((run_iff _ _ _).mp h).2.2.2 1 with hv | ⟨u, hu, ha⟩
  · exact (by decide : (1 : Fin 2) ∉ selected [(0, 3), (1, 2)] [0]) hv
  · have h0 : u = 0 := Fin.ext (by simpa [selected] using hu)
    subst u
    exact (show ¬ (circleGraph [(0, 3), (1, 2)]).Adj 0 1 by
      rw [circleGraph, SimpleGraph.fromRel_adj]
      decide) ha

example : run ([(0, 2), (1, 3)], 1) [2] ≠ true := by
  intro h
  exact (Nat.lt_irrefl 2) (((run_iff _ _ _).mp h).2.2.1 2 (by simp))

example : run ([(0, 2), (1, 3)], 1) [0, 1] ≠ true := by
  intro h
  exact (by decide : ¬ (2 : ℕ) ≤ 1) ((run_iff _ _ _).mp h).2.1

example : run ([(0, 2), (0, 2)], 2) [0, 1] ≠ true := by
  intro h
  simpa [WellFormed] using ((run_iff _ _ _).mp h).1

example : run ([(2, 0)], 1) [0] = false := by decide
example : run ([(0, 1)], 2) [0] = false := by decide
example : verify ([true], bitEncode ([0] : List ℕ)) = false := by decide
example : verify (bitEncode (([(0, 1)], 1) : DominatingSetCircleGraphInstance), [true]) =
    false := by decide

end MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph
