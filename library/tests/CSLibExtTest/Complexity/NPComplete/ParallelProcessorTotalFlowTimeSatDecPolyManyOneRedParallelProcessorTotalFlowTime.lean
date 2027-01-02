/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ParallelProcessorTotalFlowTimeSatDecPolyManyOneRedParallelProcessorTotalFlowTime
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to parallel processor total flow time

* A single polynomial-time many-one reduction from SAT has these outcomes: for all truth values `a`
  and `b`, the formula with the two unit clauses `x = a` and `x = b` goes to a yes-instance if and
  only if `a = b`, and the bit string `[true]`, which does not decode to a formula, goes to a
  no-instance.
* Every decision problem in NP has a polynomial-time many-one reduction to parallel processor total
  flow time.
-/

namespace CSLibExtTest.Complexity.NPComplete.ParallelProcessorTotalFlowTimeSatDecPolyManyOneRedParallelProcessorTotalFlowTime

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.ParallelProcessorTotalFlowTime

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, satDec x = parallelProcessorTotalFlowTimeDec (f x)) ∧
    (∀ (n : ℕ) (a b : Bool),
      parallelProcessorTotalFlowTimeDec (f (encodeCNF [[(n, a)], [(n, b)]])) = true ↔ a = b) ∧
    parallelProcessorTotalFlowTimeDec (f [true]) = false := by
  obtain ⟨f, htime, hdec⟩ := satDec_polyManyOneRed_parallelProcessorTotalFlowTime
  refine ⟨f, htime, hdec, ?_, ?_⟩
  · intro n a b
    rw [← hdec, satDec_encodeCNF]
    constructor
    · rintro ⟨v, hv⟩
      have ha : v n = a := by simpa using hv [(n, a)] (by simp)
      have hb : v n = b := by simpa using hv [(n, b)] (by simp)
      exact ha.symm.trans hb
    · rintro rfl
      exact ⟨fun _ => a, by simp⟩
  · rw [← hdec]
    exact satDec_of_decodeCNF_eq_none rfl

example (L : MetaMathlibExt.ComplexityTheory.DecisionProblem) (hL : L ∈ Cslib.Complexity.NP) :
    Cslib.Complexity.PolyManyOneRed L parallelProcessorTotalFlowTimeDec :=
  parallelProcessorTotalFlowTime_npComplete.2 L hL

end CSLibExtTest.Complexity.NPComplete.ParallelProcessorTotalFlowTimeSatDecPolyManyOneRedParallelProcessorTotalFlowTime
