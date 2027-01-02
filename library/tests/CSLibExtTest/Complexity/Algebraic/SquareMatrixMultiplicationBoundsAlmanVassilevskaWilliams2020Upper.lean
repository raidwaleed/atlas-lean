/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBoundsAlmanVassilevskaWilliams2020Upper
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the Alman–Vassilevska Williams 2020 bound on the square exponent
-/

namespace CSLibExtTest.Complexity.Algebraic
namespace SquareMatrixMultiplicationBoundsAlmanVassilevskaWilliams2020Upper

open Cslib.Complexity.Algebraic
open Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

example : squareMatrixMultiplicationCircuitExponent ℚ ≤
    ENNReal.ofReal ((23728596 : ℝ) / 10000000) :=
  almanVassilevskaWilliams2020Upper ℚ

example : squareMatrixMultiplicationCircuitExponent (ZMod 2) ≤
    ENNReal.ofReal ((23728596 : ℝ) / 10000000) :=
  almanVassilevskaWilliams2020Upper (ZMod 2)

/- Combined with the trivial lower bound, the exponent of `ℚ` lies in `[2, 2.3728596]`. -/
example : 2 ≤ squareMatrixMultiplicationCircuitExponent ℚ ∧
    squareMatrixMultiplicationCircuitExponent ℚ ≤
      ENNReal.ofReal ((23728596 : ℝ) / 10000000) :=
  ⟨two_le_squareMatrixMultiplicationCircuitExponent ℚ, almanVassilevskaWilliams2020Upper ℚ⟩

/- The new bound is strictly below Le Gall's `2.3728639`, so it improves on that row. -/
example : squareMatrixMultiplicationCircuitExponent ℚ <
    ENNReal.ofReal ((23728639 : ℝ) / 10000000) :=
  (almanVassilevskaWilliams2020Upper ℚ).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))

/- The exponent of `ℚ` is finite. -/
example : squareMatrixMultiplicationCircuitExponent ℚ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (almanVassilevskaWilliams2020Upper ℚ)

end SquareMatrixMultiplicationBoundsAlmanVassilevskaWilliams2020Upper
end CSLibExtTest.Complexity.Algebraic
