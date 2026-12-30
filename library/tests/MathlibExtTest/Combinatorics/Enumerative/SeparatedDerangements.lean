/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SeparatedDerangements

/-! # Boundary cases of the separated derangement formula -/

open MetaMathlibExt PowerSeries

-- With no distinguished points this is the ordinary cycle-weighted derangement series.
example (x q : ℚ) (L : PowerSeries ℚ) (h0 : constantCoeff L = 0)
    (hL : subst L (exp ℚ) = permExcedanceCycleEGF (fun _ _ => True) x 1) :
    permExcedanceCycleEGF (IsRAssociatedCyclePerm 1) x q = subst (C q * (L - X)) (exp ℚ) := by
  simpa [permExcedanceCycleEGF, FirstPointsInDistinctCycles] using
    derangementEGF_firstPoints_q_iterate_derivative x q 0 L h0 hL

-- On two labels the only derangement is the transposition, with one cycle and one excedance.
example (x q : ℚ) : coeff 1 (derivative (permExcedanceCycleEGF
    (fun n σ => IsRAssociatedCyclePerm 1 n σ ∧ FirstPointsInDistinctCycles 1 n σ) x q)) = q * x := by
  let L := permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1
  have h0 : constantCoeff L = 0 := by
    unfold L
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_permExcedanceCycleEGF]
    simp
  have h := derangementEGF_firstPoints_q_iterate_derivative x q 1 L h0
    (exp_circularPermEGF_eq_permEGF x)
  rw [Function.iterate_one] at h
  have he : coeff 0 (subst (C q * (L - X)) (exp ℚ)) = 1 := by
    have hz : constantCoeff (C q * (L - X)) = 0 := by simp [h0]
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero hz, constantCoeff_exp, map_one]
  rw [h, pow_one, pow_one, pow_one]
  simp [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    he, coeff_permExcedanceCycleEGF, excedanceCount]
