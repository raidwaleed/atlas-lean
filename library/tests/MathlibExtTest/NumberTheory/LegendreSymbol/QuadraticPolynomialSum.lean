/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LegendreSymbol.QuadraticPolynomialSum

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

example : ∑ x : ZMod 7, quadraticChar (ZMod 7) (x ^ 2 + x + 1) = -1 := by
  simpa [show (1 : ZMod 7) - 4 ≠ 0 by decide] using
    FiniteField.sum_quadraticChar_quadratic (F := ZMod 7) (by rw [ZMod.ringChar_zmod_n]; decide)
    (a := 1) (by decide) 1 1

example : ∑ x : ZMod 5, quadraticChar (ZMod 5) (x ^ 2 + 2 * x + 1) = 4 := by
  simpa [show (2 : ZMod 5) ^ 2 - 4 = 0 by decide] using
    FiniteField.sum_quadraticChar_quadratic (F := ZMod 5) (by rw [ZMod.ringChar_zmod_n]; decide)
    (a := 1) (by decide) 2 1

-- Over `ZMod 7`, `y ^ 2 + y = 1` has discriminant `5`, a nonsquare, so it has no roots.
example : ((Finset.univ.filter fun y : ZMod 7 => y ^ 2 + 1 * y = 1).card : ℤ) = 0 := by
  rw [FiniteField.card_filter_sq_add_mul_eq (by rw [ZMod.ringChar_zmod_n]; decide), ZMod.card]
  decide

-- Over `ZMod 5`, `y ^ 2 + y = 2` has discriminant `4`, a nonzero square, so it has two roots.
example : ((Finset.univ.filter fun y : ZMod 5 => y ^ 2 + 1 * y = 2).card : ℤ) = 2 := by
  rw [FiniteField.card_filter_sq_add_mul_eq (by rw [ZMod.ringChar_zmod_n]; decide), ZMod.card]
  decide
