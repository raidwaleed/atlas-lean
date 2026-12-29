/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.SeshadriOrderBounds

namespace MathlibExt.AlgebraicGeometry.SeshadriConstant

-- A simple point costs at most one in the sum of squares.
example {x : Fin 10 → AffinePoint} (hx : PlaneInterpolation.Independent x)
    {f : PlanePolynomial} (hf : Irreducible f) (hp : multiplicity f (x 0) = 1) :
    ∑ i, multiplicity f (x i) ^ 2 ≤ f.totalDegree ^ 2 + 1 := by
  simpa [hp] using squares_le_of_motion hx hf (k := 0) (by rw [hp]; decide)

example {x : Fin 10 → AffinePoint} (hx : PlaneInterpolation.Independent x)
    {f : PlanePolynomial} (hf : Irreducible f)
    (h : multiplicity f (x 0) < multiplicity f (x 9)) :
    ∑ i, multiplicity f (x i) * multiplicity f (x (Equiv.swap 0 9 i)) ≤ f.totalDegree ^ 2 :=
  sum_swap_le hx hf h.ne

end MathlibExt.AlgebraicGeometry.SeshadriConstant
