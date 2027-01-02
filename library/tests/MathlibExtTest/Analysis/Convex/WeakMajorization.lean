/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.WeakMajorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Weak majorization with unequal totals -/

open MathlibExt Set

/-- The lists `(2, 2)` and `(5, 0)` cross, and their totals are strictly ordered.
The interval includes its left endpoint and has no upper bound. -/
example (g : ℝ → ℝ) (hg : ConvexOn ℝ (Ici 0) g) (hm : MonotoneOn g (Ici 0))
    (h₀ : DifferentiableWithinAt ℝ g (Ioi 0) 0) : g 2 + g 2 ≤ g 5 + g 0 := by
  let x : Fin 2 → ℝ := fun _ => 2
  let y : Fin 2 → ℝ := fun i => if i = 0 then 5 else 0
  have h : (∑ i, g (x i)) ≤ ∑ i, g (y i) := by
    refine weak_prefix_convex_sum_le 2 (Ici 0) g x y (by decide) hg hm ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun a ha => ⟨a + 1, ha.trans (lt_add_one a).le, lt_add_one a⟩
    · intro a ha
      rw [ha.unique isLeast_Ici]
      exact h₀
    · intro i
      fin_cases i <;> norm_num [x, y]
    · exact antitone_const
    · intro i j hij
      fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [y]
    · intro k hk
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]
      interval_cases k <;> norm_num [x, y]
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
  simpa [x, y] using h
