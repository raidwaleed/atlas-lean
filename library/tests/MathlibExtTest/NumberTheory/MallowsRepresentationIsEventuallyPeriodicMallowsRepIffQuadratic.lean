/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import MathlibExt.NumberTheory.MallowsRepresentationIsEventuallyPeriodicMallowsRepIffQuadratic
import MathlibExt.NumberTheory.PiTranscendence

/-!
# Tests for Lagrange's theorem for Mallows representations

The Mallows word of `√2 / 2` is eventually periodic, and the Mallows word of `1 / π` is not.
-/

namespace MathlibExtTest.NumberTheory
namespace MallowsRepresentationIsEventuallyPeriodicMallowsRepIffQuadratic

open MetaMathlibExt Polynomial

example : IsEventuallyPeriodic (mallowsRep (Real.sqrt 2 / 2)) := by
  let x : ℝ := Real.sqrt 2 / 2
  have hx : x ^ 2 = 1 / 2 := by
    dsimp [x]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hpos : 0 < x := by dsimp [x]; positivity
  have hunit : x ∈ Set.Ioo 0 1 := ⟨hpos, by nlinarith [sq_nonneg (x - 1)]⟩
  have hirr : Irrational x := by
    simpa [x] using irrational_sqrt_two.div_natCast (m := 2) (by decide)
  let P : ℚ[X] := X ^ 2 - C (1 / 2)
  have hP : P.natDegree = 2 := natDegree_X_pow_sub_C (1 / 2 : ℚ)
  have hne : P ≠ 0 := by intro hz; simp [hz] at hP
  have hroot : aeval x P = 0 := by
    simp only [P, map_sub, map_pow, aeval_X, aeval_C]
    change x ^ 2 - (((1 / 2 : ℚ) : ℝ)) = 0
    norm_num [hx]
  have halg : IsAlgebraic ℚ x := ⟨P, hne, hroot⟩
  have hint := halg.isIntegral
  have hupper := (natDegree_le_of_dvd (minpoly.dvd ℚ x hroot) hne).trans_eq hP
  have hlower := (minpoly.two_le_natDegree_iff hint).2 hirr
  exact (isEventuallyPeriodic_mallowsRep_iff_quadratic x hunit hirr).2
    ⟨hint, le_antisymm hupper hlower⟩

example : ¬ IsEventuallyPeriodic (mallowsRep Real.pi⁻¹) := by
  have hunit : Real.pi⁻¹ ∈ Set.Ioo 0 1 :=
    ⟨inv_pos.mpr Real.pi_pos, inv_lt_one_of_one_lt₀ (by linarith [Real.pi_gt_three])⟩
  intro h
  have hq := (isEventuallyPeriodic_mallowsRep_iff_quadratic _ hunit irrational_pi.inv).1 h
  exact transcendental_pi (IsAlgebraic.inv_iff.mp hq.1.isAlgebraic)

end MallowsRepresentationIsEventuallyPeriodicMallowsRepIffQuadratic
end MathlibExtTest.NumberTheory
