/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.LogisticLaplaceTwoCycle
import Mathlib.Tactic.NormNum

/-! # Checks for logistic growth, its two-cycle points, the linearization and the limits -/

open Domains.Biology.Dynamics.LogisticLaplaceTwoCycle

example : logistic 2 (1 / 2) = 1 := by
  norm_num [logistic]

/-- For $ρ=5/2$ the cycle points are $3/5$ and $6/5$, and growth exchanges them. -/
example : cycleLow (5 / 2) = 3 / 5 ∧ cycleHigh (5 / 2) = 6 / 5 ∧
    logistic (5 / 2) (3 / 5) = 6 / 5 ∧ logistic (5 / 2) (6 / 5) = 3 / 5 := by
  have hs : Real.sqrt ((5 / 2 : ℝ) ^ 2 - 4) = 3 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cycleLow, hs]; norm_num
  · rw [cycleHigh, hs]; norm_num
  · norm_num [logistic]
  · norm_num [logistic]

example (σ x : ℝ) : laplaceConv σ (fun _ => 0) x = 0 := by
  simp [laplaceConv]

example (F' N₀ N₁ : ℝ → ℝ) (x : ℝ) : twoCycleLinearization F' N₀ N₁ (fun _ => 0) x = 0 := by
  simp [twoCycleLinearization, laplaceConv]

example (lam : ℂ) : limitMatrix lam 0 0 1 0 = 1 := by
  simp [limitMatrix]

example (lam : ℂ) : limitMatrix lam 2 3 3 0 = -3 := by
  simp [limitMatrix]

/-- With $P=0$ the exponents are $\pm1$. -/
example (lam : ℂ) (j k : Fin 2) : limitExponent lam 0 j k = (-1) ^ (j : ℕ) := by
  simp [limitExponent]
