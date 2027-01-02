/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.LucasDerivatives
import MathlibExt.NumberTheory.GeneralizedFibonacciPolynomial

open MathlibExt MetaMathlibExt Polynomial

-- Map the integral sequences to the rationals. The second numerator is divisible by the
-- discriminant even when the index is zero.
example (n : ℕ) :
    let F := fun i => (generalizedFibonacciPolynomial 0 1 X 1 i).map (Int.castRingHom ℚ)
    let L := fun i => (generalizedFibonacciPolynomial 2 X X 1 i).map (Int.castRingHom ℚ)
    derivative (L n) = (n : ℚ[X]) * F n ∧ X ^ 2 + 4 ∣ (n : ℚ[X]) * L n - X * F n := by
  intro F L
  obtain ⟨hL, hF⟩ := lucas_fibonacci_derivative_identities F L (by simp [F]) (by simp [F])
    (by simp [L]) (by simp [L]) (by intro i; simp [F]) (by intro i; simp [L]) n
  exact ⟨hL, derivative (F n), hF.symm⟩
