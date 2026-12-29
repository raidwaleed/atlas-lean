/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.SeshadriPlaneOrders

namespace MathlibExt.AlgebraicGeometry.SeshadriConstant

example (p : AffinePoint) :
    multiplicity ((MvPolynomial.X 0 - MvPolynomial.C (p 0)) ^ 2) p = 2 := by
  let f : PlanePolynomial := MvPolynomial.X 0 - MvPolynomial.C (p 0)
  have h : f ≠ 0 := by
    intro h0
    have hm : multiplicity f p = 1 := multiplicity_X_sub_C p
    simp [h0, multiplicity, shifted] at hm
  rw [sq, multiplicity_mul h h, multiplicity_X_sub_C]

example (p : AffinePoint) (f : PlanePolynomial) (hf : f ≠ 0) :
    VanishesTo p (multiplicity f p) f := (vanishesTo_iff hf _ _).mpr le_rfl

end MathlibExt.AlgebraicGeometry.SeshadriConstant
