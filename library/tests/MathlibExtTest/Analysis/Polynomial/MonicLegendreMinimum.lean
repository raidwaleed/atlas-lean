/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.MonicLegendreMinimum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MathlibExt Polynomial

example : (∫ x in (-1 : ℝ)..1, ‖(1 : ℂ[X]).eval (x : ℂ)‖ ^ 2) = 2 := by
  have h := (monic_complex_legendre_minimum 0 1 monic_one natDegree_one).2.mpr (by
    norm_num [shiftedLegendre])
  rw [h]
  norm_num

example : (∫ x in (-1 : ℝ)..1, ‖(X : ℂ[X]).eval (x : ℂ)‖ ^ 2) = 2 / 3 := by
  have h := (monic_complex_legendre_minimum 1 X monic_X natDegree_X).2.mpr (by
    apply Polynomial.funext
    intro x
    norm_num [shiftedLegendre, Finset.sum_range_succ, Nat.choose]
    ring)
  rw [h]
  norm_num

example : (∫ x in (-1 : ℝ)..1, ‖(X ^ 2 - C (1 / 3) : ℂ[X]).eval (x : ℂ)‖ ^ 2) = 8 / 45 := by
  have h := (monic_complex_legendre_minimum 2 (X ^ 2 - C (1 / 3))
    (monic_X_pow_sub_C _ (by decide)) (natDegree_X_pow_sub_C _)).2.mpr (by
      apply Polynomial.funext
      intro x
      norm_num [shiftedLegendre, Finset.sum_range_succ, Nat.choose]
      ring)
  rw [h]
  norm_num [Nat.choose]

-- An imaginary constant changes the squared norm even though the real part stays the same.
example : 2 / 3 < ∫ x in (-1 : ℝ)..1, ‖(X + C Complex.I).eval (x : ℂ)‖ ^ 2 := by
  obtain ⟨h, he⟩ := monic_complex_legendre_minimum 1 (X + C Complex.I)
    (monic_X_add_C _) (natDegree_X_add_C _)
  have hne := mt he.mp (by
    intro e
    have hz := congrArg (eval (0 : ℂ)) e
    norm_num [shiftedLegendre, Finset.sum_range_succ, Nat.choose] at hz)
  norm_num [Nat.choose] at h hne ⊢
  exact lt_of_le_of_ne h (Ne.symm hne)
