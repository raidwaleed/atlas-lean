/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Gaussian.SymmetricBinomial

/-! # The diagonal, vanishing range and small symmetric Gaussian binomials -/

open Finset MathlibExt LaurentPolynomial

private noncomputable def bracketProduct (M k : ℕ) (x : RatFunc ℚ) : RatFunc ℚ :=
  let q := fun n : ℕ => (x ^ n - (x ^ n)⁻¹) / (x - x⁻¹)
  if k ≤ M then ∏ t ∈ range k, q (M - t) / q (t + 1) else 0

/-- At the top index the product is one, including the empty product at `M = 0`. -/
example (M : ℕ) : bracketProduct M M RatFunc.X = 1 := by
  have h := (symmetric_gaussian_binomial M M).1 le_rfl
  simpa only [bracketProduct, Nat.sub_self, Nat.mul_zero, pow_zero, inv_one, gaussBinom_self,
    one_mul] using h

/-- Beyond the top index both the quotient expression and its Laurent representative vanish. -/
example (M k : ℕ) (hk : M < k) :
    bracketProduct M k RatFunc.X = 0 ∧
      T (-(↑(k * (M - k)) : ℤ)) * gaussBinom (T 2 : LaurentPolynomial ℕ) M k = 0 :=
  (symmetric_gaussian_binomial M k).2.1 hk

/-- The first nonconstant example has one term of degree `-1` and one of degree `1`. -/
example :
    let w := RatFunc.X (K := ℚ)
    bracketProduct 2 1 w = w⁻¹ + w := by
  intro w
  have h : bracketProduct 2 1 w = (w ^ (1 * (2 - 1 : ℕ)))⁻¹ * gaussBinom (w ^ 2) 2 1 :=
    (symmetric_gaussian_binomial 2 1).1 (by decide)
  rw [h, gaussBinom_succ_succ, gaussBinom_zero_right, gaussBinom_self]
  have hw : w ≠ 0 := RatFunc.X_ne_zero
  simp [pow_two, mul_add, hw]

/-- At `M = 4`, `k = 2`, specialize the canceled Laurent expression, not its brackets. -/
example : LaurentPolynomial.eval₂ (RingHom.id ℕ) 1 (T (-4) * gaussBinom (T 2) 4 2) = 6 :=
  (symmetric_gaussian_binomial 4 2).2.2.2.2.trans (by decide)
