/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.SparseBinomialMultiples

open MathlibExt

-- A single row gives the empty product of differences.
example (j : Fin 1 → ℕ) :
    (∏ r : Fin 1, (Nat.factorial r.val : ℤ)) *
      (Matrix.of fun a r : Fin 1 => (Nat.choose (j a) r.val : ℤ)).det = 1 := by
  have hj : StrictMono j := fun a b hab => False.elim (hab.ne (Subsingleton.elim a b))
  rw [factorial_mul_det_binomial_eq_vandermonde_of_strictMono le_rfl j hj]
  simp

-- Swapping the first two rows reverses the sign, and row zero has two zero entries.
example :
    (∏ r : Fin 3, (Nat.factorial r.val : ℤ)) *
      (Matrix.of fun a r : Fin 3 => (Nat.choose (![2, 0, 3] a) r.val : ℤ)).det = -6 := by
  rw [factorial_mul_det_binomial_eq_vandermonde]
  decide
