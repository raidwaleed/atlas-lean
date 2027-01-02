/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.PlaneTaylorCoefficients

namespace MathlibExt

example : DegreeBelow 2 (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) :=
  degreeBelow_succ.mpr (by simp)

example : planeJet 0 0 1 (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) = 1 := by
  rw [planeJet_origin]
  simp [planeExp]

example {f : MvPolynomial (Fin 2) ℤ} (h : DegreeBelow 0 f) : f = 0 := h.zero

end MathlibExt
