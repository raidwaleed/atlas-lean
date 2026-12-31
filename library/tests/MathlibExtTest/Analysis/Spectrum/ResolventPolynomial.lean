/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Spectrum.ResolventPolynomial

/-! # Constant polynomials and powers in a resolvent product -/

open MathlibExt Polynomial

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  (x : B) (a : ℂ) (ha : a ∉ spectrum ℂ x)

include ha

-- The constant polynomial one gives the usual resolvent notation.
example : spectrum ℂ (resolvent x a) ⊆ (fun z ↦ 1 / (a - z)) '' spectrum ℂ x :=
  (spectrum_resolvent_mul_polynomial x a ha).2

-- The zero polynomial requires no assumption that the algebra is nontrivial.
example : spectrum ℂ (0 : B) ⊆ (fun _ : ℂ ↦ (0 : ℂ)) '' spectrum ℂ x := by
  simpa only [map_zero, mul_zero, eval_zero, zero_div] using
    (spectrum_resolvent_mul_polynomial x a ha).1 0

-- For a monomial the power stays on the right, including x^0 = 1.
example (n : ℕ) : spectrum ℂ (resolvent x a * x ^ n) ⊆
    (fun z ↦ z ^ n / (a - z)) '' spectrum ℂ x := by
  simpa only [resolvent, aeval_X_pow, eval_X_pow] using
    (spectrum_resolvent_mul_polynomial x a ha).1 (X ^ n)
