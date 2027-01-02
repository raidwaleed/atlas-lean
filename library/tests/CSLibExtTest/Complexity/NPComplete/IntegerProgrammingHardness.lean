/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IntegerProgrammingHardness
import CSLibExt.Complexity.NPComplete.IntegerProgrammingNPComplete
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to INTEGER PROGRAMMING

A single polynomial-time many-one reduction from SAT has the following outcomes. The image of two
unit clauses on one variable is a yes-instance exactly when their signs agree. The image of the bit
string `[true]`, which encodes no formula, is a no-instance.

The other examples:

* The program of a knapsack instance with two items, written out.
* One item of weight `2` and value `3`, capacity `3` and target value `4`: the program has the
  rational solution `4/3` but no solution in integers.
* Items `(2, 1)` and `(1, 1)`, capacity `0` and target value `1`: the pair `(-1, 2)` satisfies the
  capacity constraint and the objective bound, and the constraints `-yₖ ≤ 0` exclude it.
* The problem is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntegerProgramming

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, satDec x = integerProgrammingDec (f x)) ∧
    (∀ (n : ℕ) (a b : Bool),
      integerProgrammingDec (f (encodeCNF [[(n, a)], [(n, b)]])) = true ↔
        a = b) ∧
    integerProgrammingDec (f [true]) = false := by
  obtain ⟨f, htime, hdec⟩ :=
    satDec_polyManyOneRed_integerProgramming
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

example : program ([(2, 3), (5, 4)], 6, 9) =
    (2, [([(2, 0), (5, 0)], (6, 0)), ([(0, 1), (0, 0)], (0, 0)), ([(0, 0), (0, 1)], (0, 0))],
      [(3, 0), (4, 0)], (9, 0)) := by
  decide

example : IntegerProgrammingFeasible (program ([(2, 3), (5, 4)], 6, 9)) :=
  ((program_correct _).mpr ⟨[3, 0], rfl, by decide, by decide⟩).2

example : ¬ IntegerProgrammingFeasible (program ([(2, 3)], 3, 4)) := by
  rintro ⟨y, hy, hX, hB⟩
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hy
  have h := hX _ List.mem_cons_self
  simp [program, dot, toInt] at h hB
  omega

example : ¬ IntegerProgrammingFeasible (program ([(2, 1), (1, 1)], 0, 1)) ∧
    dot (program ([(2, 1), (1, 1)], 0, 1)).2.2.1 [-1, 2] = 1 ∧
      dot [(2, 0), (1, 0)] [-1, 2] = 0 := by
  refine ⟨?_, by decide, by decide⟩
  rintro ⟨y, hy, hX, hB⟩
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hy
  simp [program, dot, toInt, List.range_succ] at hX hB
  omega

example : Cslib.Complexity.NPComplete integerProgrammingDec :=
  integerProgramming_npComplete

end MetaMathlibExt.Complexity.NPComplete.IntegerProgramming
