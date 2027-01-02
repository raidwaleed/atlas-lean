/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquationsHardness
import CSLibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquationsNPComplete
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS

A single polynomial-time many-one reduction from SAT has the following outcomes. The image of two
unit clauses on one variable is a yes-instance exactly when their signs agree. The image of the bit
string `[true]`, which encodes no formula, is a no-instance.

The other examples:

* The system of a knapsack instance with two items, written out, with the solution `(3, 0, 1, 0)`:
  one unit of the capacity is unused.
* One item of weight `2` and value `3`, capacity `3` and target value `4`: the system has no
  solution.
* The problem is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquations

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary
open IntegerProgramming (toInt dot)

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, satDec x = nonnegativeIntegerSolutionLinearEquationsDec (f x)) ∧
    (∀ (n : ℕ) (a b : Bool),
      nonnegativeIntegerSolutionLinearEquationsDec (f (encodeCNF [[(n, a)], [(n, b)]])) = true ↔
        a = b) ∧
    nonnegativeIntegerSolutionLinearEquationsDec (f [true]) = false := by
  obtain ⟨f, htime, hdec⟩ :=
    satDec_polyManyOneRed_nonnegativeIntegerSolutionLinearEquations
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

example : system ([(2, 3), (5, 4)], 7, 9) =
    (4, [([(2, 0), (5, 0), (1, 0), (0, 0)], (7, 0)),
      ([(3, 0), (4, 0), (0, 0), (0, 1)], (9, 0))]) := rfl

example : NonnegativeIntegerSolutionLinearEquationsFeasible (system ([(2, 3), (5, 4)], 7, 9)) :=
  ⟨[3, 0, 1, 0], rfl, by decide⟩

example : ¬ NonnegativeIntegerSolutionLinearEquationsFeasible (system ([(2, 3)], 3, 4)) := by
  rintro ⟨y, hy, hX⟩
  obtain ⟨a, u, w, rfl⟩ := List.length_eq_three.mp hy
  simp [system, dot, toInt] at hX
  omega

example : Cslib.Complexity.NPComplete nonnegativeIntegerSolutionLinearEquationsDec :=
  nonnegativeIntegerSolutionLinearEquations_npComplete

end MetaMathlibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquations
