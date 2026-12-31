/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.MinimumDrops
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-- With minima `(4, 1)` and weights `(1, 2)`, a positive scale giving span `8` must be `2`. -/
example (c : ℝ) (hc : 0 < c)
    (h : ∑ i : Fin 2, max (![4, 1] i) (c * ![1, 2] i) = 8) : c = 2 := by
  have hu := MathlibExt.existsUnique_scale_for_minimum_drops le_rfl ![4, 1] ![1, 2] 8
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
  exact hu.unique ⟨hc, h⟩ ⟨by norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- At the sum of the minima, two different positive scales can give the same span. -/
example : ¬ ∃! c : ℝ, 0 < c ∧ ∑ _i : Fin 2, max 2 (c * 1) = 4 := by
  intro h
  have he : (1 : ℝ) = 2 := h.unique (by norm_num [Fin.sum_univ_two])
    (by norm_num [Fin.sum_univ_two])
  norm_num at he
