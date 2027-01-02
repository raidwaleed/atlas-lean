/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.LinearAlgebra.Matrix.Notation
import MathlibExt.Probability.KolmogorovCycleNecessity
import MathlibExt.Probability.RateDrift

/-! # Tests for weighted drift of finite rate matrices -/

open Finset ProbabilityTheory

/-- With a jump only from the first state to the second, the second coefficient is the
first state's weight, even for a negative weight. -/
example (x : Fin 2 → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 0, 0]
    let w : Fin 2 → ℝ := ![-1, 2]
    (∑ i, w i * ∑ j ∈ univ.erase i, Q i j * (x j - x i)) = x 0 - x 1 := by
  intro Q w
  have hQ : IsRateMatrix Q := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Q]
    · intro i
      fin_cases i <;> simp [Q, Fin.sum_univ_two]
  exact (weighted_drift_coefficients Q hQ.nonneg_of_ne hQ.diag_eq x hx w).1.trans
    (by simp [Fin.sum_univ_two, w, Q, sub_eq_add_neg])

/-- The probability-weight clause applies to a finite-state distribution. -/
example {M : ℕ} {Q : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ} (hQ : IsRateMatrix Q)
    (π : StochasticMatrix.Distribution M) :
    (∀ x : Fin (M + 1) → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      ∑ i, π.val i * ∑ j ∈ univ.erase i, Q i j * (x j - x i) = 0) ↔
      ∀ j, ∑ i, π.val i * Q i j = 0 :=
  ((hQ.zero_drift_iff_pure π.val).2.2.1 π.nonneg π.sum_one).2

/-- A single state admits every real weight. -/
example {Q : Matrix Unit Unit ℝ} (hQ : IsRateMatrix Q) (w : Unit → ℝ) :
    ∀ j, ∑ i, w i * Q i j = 0 :=
  ((hQ.zero_drift_iff_pure w).2.2.2 (by simp)).2.2
