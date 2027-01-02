/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.ReflectedDerivative

open MathlibExt Polynomial
open scoped ComplexConjugate

-- The linear polynomial X + i has phase i, not its conjugate.
example (z : ℂ) :
    let p := X + C Complex.I
    Complex.I = p.eval z - z * p.derivative.eval z := by
  intro p
  have h := reflected_derivative_reciprocal_formula p Complex.I
  rw [show p.natDegree = 1 from natDegree_X_add_C _] at h
  have hs : ∀ k ≤ 1, p.coeff (1 - k) = Complex.I * conj (p.coeff k) := by
    intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> simp [p, coeff_C]
  have h₁ : p.coeff 1 = 1 := by simp [p]
  simpa [h₁] using (h le_rfl Complex.norm_I hs).2.1 z

-- For X² + i the reciprocal formula gives a constant away from zero.
example (z : ℂ) (hz : z ≠ 0) :
    2 = z * conj ((derivative (X ^ 2 + C Complex.I)).eval (1 / conj z)) := by
  have h := reflected_derivative_reciprocal_formula (X ^ 2 + C Complex.I) Complex.I
  rw [natDegree_X_pow_add_C] at h
  have hs : ∀ k ≤ 2, (X ^ 2 + C Complex.I).coeff (2 - k) =
      Complex.I * conj ((X ^ 2 + C Complex.I).coeff k) := by
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [coeff_X_pow, coeff_C]
  simpa [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, coeff_X_pow, coeff_C] using
    (h (by decide) Complex.norm_I hs).1 z hz
