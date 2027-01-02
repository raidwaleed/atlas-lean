/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.SingleCrossingMajority
import Mathlib.Tactic.FinCases

/-!
# Tests for the Gans–Smart theorem

The alternatives are `0 < 1 < 2`.

* Three voters with the preferences `0 ≻ 1 ≻ 2`, `0 ≻ 1 ≻ 2`, `1 ≻ 2 ≻ 0` form a single-crossing
  profile, and the favourite `0` of the median voter is a Condorcet winner.
* Two voters with the preferences `0 ≻ 1 ≻ 2` and `1 ≻ 2 ≻ 0` form a single-crossing profile. The
  majority prefers `1` to `2`, and neither of `0` and `1` beats the other.
* The single-crossing hypothesis cannot be dropped: for Condorcet's cyclic profile of three voters,
  the majority prefers `0` to `1`, and voter `1` prefers `1` to `0`.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.SingleCrossingMajority

open MathlibExt.GameTheory.SocialChoice CondorcetCycle SingleCrossingMajority

private def three : ArrowWanted.Profile (Fin 3) (Fin (2 * 1 + 1)) :=
  ![cycOrder 0, cycOrder 0, cycOrder 1]

private def two : ArrowWanted.Profile (Fin 3) (Fin (2 * 0 + 2)) := ![cycOrder 0, cycOrder 1]

-- In the preference `0 ≻ 1 ≻ 2` no larger alternative is preferred to a smaller one.
private theorem not_lt {x y : Fin 3} (h : x < y) : ¬ (cycOrder 0).lt y x := by
  change ¬ crank 0 y < crank 0 x
  revert x y
  decide

example : IsCondorcetWinner three 0 := by
  refine (((gansSmart_singleCrossing_majority 1).1 three ?_).2.2.1 0).mpr ?_
  · intro x y h i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact fun h' => absurd h' (not_lt h)
      | exact absurd hij (by decide)
  · intro y hy
    change crank 0 0 < crank 0 y
    revert y
    decide

example : MajorityPrefers two 1 2 ∧ ¬ MajorityPrefers two 0 1 ∧ ¬ MajorityPrefers two 1 0 := by
  have h := (gansSmart_singleCrossing_majority 0).2 two (by
    intro x y h i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact fun h' => absurd h' (not_lt h)
      | exact absurd hij (by decide))
  refine ⟨(h 1 2).mpr ⟨?_, ?_⟩, fun h' => ?_, fun h' => ?_⟩
  · change crank 0 1 < crank 0 2
    decide
  · change crank 1 1 < crank 1 2
    decide
  · exact absurd ((h 0 1).mp h').2 (by change ¬ crank 1 0 < crank 1 1; decide)
  · exact absurd ((h 1 0).mp h').1 (by change ¬ crank 0 1 < crank 0 0; decide)

example : MajorityPrefers condorcetProfile 0 1 ∧ ¬ (condorcetProfile 1).lt 0 1 := by
  refine ⟨condorcet_maj01, ?_⟩
  change ¬ crank 1 0 < crank 1 1
  decide

end MathlibExtTest.GameTheory.SocialChoice.SingleCrossingMajority
