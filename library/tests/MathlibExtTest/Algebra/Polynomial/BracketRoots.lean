/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.BracketRoots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open Polynomial

private def HasQuarticBracket (p : ℝ[X]) : Prop :=
  ∃ (β α : ℝ) (γ : Fin 2 → ℝ), 0 < β ∧ β ≤ α ∧ Monotone γ ∧
    (∀ i, β < γ i ∧ γ i < α) ∧ p = (X - C β) * (X - C α) * ∏ i, (X + C (γ i))

private lemma quartic (x : ℝ) (hx : x = 2 ∨ x = 3) :
    HasQuarticBracket ((X - C 1) * (X - C 10) * (X + C x) * (X + C 3)) := by
  let p : ℝ[X] := (X - C 1) * (X - C 10) * (X + C x) * (X + C 3)
  have hm : p.Monic := (((monic_X_sub_C _).mul (monic_X_sub_C _)).mul (monic_X_add_C _)).mul
    (monic_X_add_C _)
  have hs : p.Splits := (((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_add_C _)).mul
    (Splits.X_add_C _)
  have hd : p.natDegree = 4 := by unfold p; compute_degree!
  have h0 : 0 < p.coeff 0 := by rcases hx with rfl | rfl <;> norm_num [p]
  have hneg (j : ℕ) (hj : 1 ≤ j) (hj4 : j < p.natDegree) : p.coeff j < 0 := by
    rw [hd] at hj4
    rcases hx with rfl | rfl <;> interval_cases j <;> norm_num [p, mul_add, mul_sub,
      coeff_add, coeff_sub, coeff_mul_X, coeff_mul_C, coeff_X, coeff_C, coeff_one]
  have h := MathlibExt.negative_root_norms_between_positive p hd.ge hm hs h0 hneg
  rw [hd] at h
  exact h

-- The root −3 occurs twice.
example : HasQuarticBracket ((X - C 1) * (X - C 10) * (X + C 3) * (X + C 3)) :=
  quartic 3 (Or.inr rfl)

-- The negative-root moduli are 2 and 3.
example : HasQuarticBracket ((X - C 1) * (X - C 10) * (X + C 2) * (X + C 3)) :=
  quartic 2 (Or.inl rfl)
