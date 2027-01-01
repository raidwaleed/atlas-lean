/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.RootsOfUnity.Complex
import MathlibExt.RingTheory.Polynomial.Cyclotomic.DerivativesAtOne

/-! Tests for `MathlibExt.RingTheory.Polynomial.Cyclotomic.DerivativesAtOne`. -/

open Finset Polynomial

/-- The derivative of the variable is `1`, and that of its inverse is `-1 / X ^ 2`. -/
example {K : Type*} [Field K] : RatFunc.derivative (RatFunc.X : RatFunc K) = 1 ∧
    RatFunc.derivative (RatFunc.X : RatFunc K)⁻¹ = -(RatFunc.X ^ 2)⁻¹ := by
  have h : RatFunc.derivative (RatFunc.X : RatFunc K) = 1 := by
    simp [RatFunc.derivative]
  refine ⟨h, ?_⟩
  rw [Derivation.leibniz_inv, h]
  simp

/-- The first logarithmic derivative of the cyclotomic polynomial of index `2` is `1 / 2` at `1`. -/
example : RatFunc.eval (RingHom.id ℚ) 1
    (RatFunc.higherLogDeriv 1 (algebraMap ℚ[X] (RatFunc ℚ) (cyclotomic 2 ℚ))) = 1 / 2 := by
  rw [RatFunc.eval_one_higherLogDeriv_cyclotomic le_rfl one_ne_zero]
  norm_num [ArithmeticFunction.jordanTotient_prime Nat.prime_two,
    MetaMathlibExt.signedStirlingFirst_self]

/-- Lehmer's evaluation for the root of unity `-1` and the exponent `2`: both sides are `-1 / 4`. -/
example : ∑ j ∈ Icc 1 2, (bernoulli' j : ℚ) / j * MetaMathlibExt.signedStirlingFirst 2 j *
    (2 ^ j - 1) = -1 / 4 := by
  have h := (IsPrimitiveRoot.neg_one (R := ℚ) 0 (by decide)).neg_factorial_mul_sum_inv_sub_one_pow
    two_ne_zero two_ne_zero
  push_cast at h
  rw [← h]
  norm_num

/-- For `n ≥ 2` the derivative of the cyclotomic polynomial at `1` is half of `φ n` times its
value. -/
example {n : ℕ} (hn : 2 ≤ n) : (derivative (cyclotomic n ℂ)).eval 1 / (cyclotomic n ℂ).eval 1 =
    (n.totient : ℂ) / 2 := by
  have h := iterate_derivative_cyclotomic_eval_one_div hn 1
  rw [Function.iterate_one, MetaMathlibExt.completeBellPolynomial_one] at h
  rw [h]
  simp [MetaMathlibExt.signedStirlingFirst_self, ArithmeticFunction.jordanTotient_one_apply]
  ring

/-- In characteristic `2` the geometric sum of length `2` vanishes at `1`. -/
example : (∑ a ∈ range 2, (X : (ZMod 2)[X]) ^ a).eval 1 = 0 := by
  have h := (RatFunc.higherLogDeriv_cyclotomic (K := ZMod 2) le_rfl 1).2.1 2 (by decide)
  rw [h]
  decide
