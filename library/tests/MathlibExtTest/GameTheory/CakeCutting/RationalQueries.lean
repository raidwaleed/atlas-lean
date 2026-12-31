/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CakeCutting.RationalQueries
import Mathlib.Data.Fin.VecNotation

/-! # Tests for rational evaluation and cut queries -/

open MathlibExt Set MeasureTheory

/-- Both of the first two pieces cover the query. The reversed third piece has no effect. -/
example : rationalDensityEval ![0, 1/4, 4/5] ![1/2, 3/4, 1/3] ![1, 1, 5] (1/4) (1/2) = 1/2 := by
  decide +kernel

/-- A disjoint query, a singleton, and a reversed query all return zero. -/
example :
    let E := rationalDensityEval ![0] ![1/2] ![2]
    E (3/4) 1 = 0 ∧ E (1/4) (1/4) = 0 ∧ E (1/2) 0 = 0 := by
  decide +kernel

/-- The value is constant on `[1/4,3/4]`, so the first half-value cut is its left endpoint.
A zero target on the plateau returns the starting point itself. -/
example :
    let cut := rationalDensityCut ![0, 3/4] ![1/4, 1] ![2, 2]
    cut 0 (1/2) = 1/4 ∧ cut (1/2) 0 = 1/2 ∧ cut 0 (3/4) = 7/8 := by
  decide +kernel

/-- For the normalized two-piece example, the actual Robertson–Webb cut is `1/4`. -/
example :
    let D := rationalDensity ![0, 3/4] ![1/4, 1] ![2, 2] (by decide +kernel)
    ∃ hD : (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (D.density t)) = 1,
      ∃ hα : (1 / 2 : ℝ) ∈ Icc 0 ((D.toRWValuation hD).eval 0 1),
        (D.toRWValuation hD).cut 0 (1/2) (by simp) hα = 1/4 := by
  intro D
  have hm : (∫ t in Icc (0 : ℝ) 1, D.density t) = 1 := by
    have h := (rational_densities_eval 2 ![0, 3/4] ![1/4, 1] ![2, 2] (by decide +kernel) 0 1).1
    rw [show rationalDensityEval ![0, 3/4] ![1/4, 1] ![2, 2] 0 1 = 1 by decide +kernel] at h
    simpa only [Rat.cast_zero, Rat.cast_one] using h
  obtain ⟨hD, he⟩ := rational_densities_eval_unit 2 (by decide +kernel) ![0, 3/4] ![1/4, 1] ![2, 2]
    (by decide +kernel) hm
  obtain ⟨hD', hc⟩ := rational_densities_cut_unit 2 (by decide +kernel) ![0, 3/4] ![1/4, 1] ![2, 2]
    (by decide +kernel) hm
  have h1 := (he 0 (by simp) 1 (by simp)).1 zero_le_one
  have hα : ((1 / 2 : ℚ) : ℝ) ∈ Icc 0 ((D.toRWValuation hD).eval (0 : ℚ) 1) := by
    rw [Rat.cast_one] at h1
    rw [h1]
    norm_num [Fin.sum_univ_two, min_def, max_def]
  have hcut := (hc 0 (1/2) (by simp) hα).1
  rw [show rationalDensityCut ![0, 3/4] ![1/4, 1] ![2, 2] 0 (1/2) = 1/4 by decide +kernel] at hcut
  refine ⟨hD, by simpa using hα, ?_⟩
  simpa [D] using hcut
