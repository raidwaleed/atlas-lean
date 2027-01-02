/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.RatFunc.WeightedSubstitution
import Mathlib.Tactic.Ring

open Polynomial WeightedSubstitution

variable {K : Type*} [Field K]

local notation "ι" => algebraMap K[X] (RatFunc K)
local notation "A" => ((X : K[X]) ^ 2 + 1)
local notation "z" => (ι A / ι X)

private lemma cop : IsCoprime A X := ⟨1, -X, by ring⟩

private lemma gap : (X : K[X]).natDegree < natDegree A := by simp

-- A nonzero constant has reduced denominator one, even with nonconstant weight base.
example (c : K) (hc : c ≠ 0) : (aeval z (C c)).denom = 1 := by
  have h := cleared_aeval_natDegree_and_coprime (ne_zero_of_natDegree_gt (gap (K := K))) X_ne_zero
    cop gap (by simp) (C_ne_zero.mpr hc)
  obtain ⟨_, _, _, _, _, _, _, _, _, hzero⟩ := h
  exact (hzero (natDegree_C c)).2.2

-- A quadratic needs at least the second power of the denominator.
example (n : ℕ) : (∃ H : K[X], ι H = ι X ^ n * RatFunc.eval RatFunc.C z (ι (X ^ 2))) ↔
    2 ≤ n := by
  have h := weighted_substitution_polynomial_iff (ne_zero_of_natDegree_gt (gap (K := K))) X_ne_zero
    cop gap (by simp) n (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 X_ne_zero))
  rw [h.2.1]
  simp only [(RatFunc.algebraMap_injective K).eq_iff, exists_eq_left, natDegree_X_pow]

-- No weight makes the reciprocal of the substituted parameter a polynomial.
example (n : ℕ) : ¬ ∃ H : K[X], ι H = ι X ^ n * RatFunc.eval RatFunc.C z (ι X)⁻¹ := by
  have h := weighted_substitution_polynomial_iff (ne_zero_of_natDegree_gt (gap (K := K))) X_ne_zero
    cop gap (by simp) n (inv_ne_zero (RatFunc.algebraMap_ne_zero (X_ne_zero (R := K))))
  rintro ⟨H, hH⟩
  obtain ⟨P, hp, -⟩ := h.2.1.mp ⟨H, hH⟩
  have heq : P * X = 1 := RatFunc.algebraMap_injective K (by
    rw [map_mul, hp, inv_mul_cancel₀ (RatFunc.algebraMap_ne_zero X_ne_zero), map_one])
  simpa using congrArg constantCoeff heq
