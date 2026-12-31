/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.QuadraticProgrammingHardness
import CSLibExt.Complexity.NPComplete.QuadraticProgrammingNPComplete
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to QUADRATIC PROGRAMMING

A single polynomial-time many-one reduction from SAT has the following outcomes. The image of two
unit clauses on one variable is a yes-instance exactly when their signs agree. The image of the bit
string `[true]`, which encodes no formula, is a no-instance.

The other examples:

* The quadratic program of the row `(1, -2)` with the right side `3`, written out.
* The 0-1 program `2 x ≤ 1`, `-2 x ≤ -1`: its quadratic program has no solution, although `1/2`
  satisfies both rows, and the objective value at `1/2` is `-1/4`.
* A 0-1 program without rows, with five unknowns: its quadratic program has no unknown and is
  feasible.
* A malformed 0-1 program, with a row that is too short, goes to a program without solution.
* The problem is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticProgramming

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, satDec x = quadraticProgrammingDec (f x)) ∧
    (∀ (n : ℕ) (a b : Bool),
      quadraticProgrammingDec (f (encodeCNF [[(n, a)], [(n, b)]])) = true ↔
        a = b) ∧
    quadraticProgrammingDec (f [true]) = false := by
  obtain ⟨f, htime, hdec⟩ :=
    satDec_polyManyOneRed_quadraticProgramming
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

example : box 2 [([(1, 0), (0, 2)], (3, 0))] =
    (2, [([((1, 0), 1), ((0, 2), 1)], ((3, 0), 1)),
      ([((1, 0), 1), ((0, 0), 1)], ((1, 0), 1)), ([((0, 0), 1), ((1, 0), 1)], ((1, 0), 1)),
      ([((0, 1), 1), ((0, 0), 1)], ((0, 0), 1)), ([((0, 0), 1), ((0, 1), 1)], ((0, 0), 1))],
      [((1, 0), 1), ((1, 0), 1)], [((0, 1), 1), ((0, 1), 1)], ((0, 0), 1)) :=
  rfl

example : ¬ QuadraticProgrammingFeasible
      (box 1 [([(2, 0)], (1, 0)), ([(0, 2)], (0, 1))]) ∧
    ratVal ((2, 0), 1) * (1 / 2) ≤ ratVal ((1, 0), 1) ∧
      ratVal ((0, 2), 1) * (1 / 2) ≤ ratVal ((0, 1), 1) ∧
        ratVal ((1, 0), 1) * (1 / 2) ^ 2 + ratVal ((0, 1), 1) * (1 / 2) = -1 / 4 := by
  refine ⟨?_, by norm_num [ratVal], by norm_num [ratVal], by norm_num [ratVal]⟩
  rw [feasible_box]
  rintro ⟨y, h01, h⟩
  have h₁ := h _ List.mem_cons_self
  have h₂ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rcases h01 0 with h₀ | h₀
  · norm_num [h₀] at h₂
  · norm_num [h₀] at h₁

example : program (5, [], []) = box 0 [] ∧ QuadraticProgrammingFeasible (box 0 []) :=
  ⟨ite_eq_left (by simp [ZeroOneILP.WellFormed]), feasible_box.mpr ⟨fun _ => 0, by simp, by simp⟩⟩

example : program (2, [[(1, 0)]], [(0, 0)]) = rejected ∧ ¬ QuadraticProgrammingFeasible rejected :=
  ⟨ite_eq_right (by simp [ZeroOneILP.WellFormed]), not_feasible_rejected⟩

example : Cslib.Complexity.NPComplete quadraticProgrammingDec :=
  quadraticProgramming_npComplete

end MetaMathlibExt.Complexity.NPComplete.QuadraticProgramming
