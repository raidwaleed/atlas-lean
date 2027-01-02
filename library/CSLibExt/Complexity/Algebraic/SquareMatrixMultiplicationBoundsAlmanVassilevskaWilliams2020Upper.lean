/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBoundsDuanWuZhou2022Upper

/-!
# The Alman–Vassilevska Williams 2020 bound on the square exponent

Over every field the square matrix multiplication exponent in the arithmetic-circuit model
is at most `2.3728596`. This follows from the stronger Duan–Wu–Zhou bound `2.371866`.
-/

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

universe u

/-- **Alman–Vassilevska Williams 2020 bound on the square exponent.** For every field $F$, the
square matrix multiplication exponent $\omega(F)$ of the arithmetic-circuit model satisfies
$\omega(F) \le 2.3728596$.

Source: C15a [AV2020], Alman--Vassilevska Williams bound `2.3728596`. -/
public theorem almanVassilevskaWilliams2020Upper :
    ∀ (F : Type u) [Field F],
      squareMatrixMultiplicationCircuitExponent F ≤
        ENNReal.ofReal ((23728596 : ℝ) / 10000000) := by
  intro F _
  exact (duanWuZhou2022Upper F).trans (ENNReal.ofReal_le_ofReal (by norm_num))

end Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted
