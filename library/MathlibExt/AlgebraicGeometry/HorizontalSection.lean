/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ArithmeticModelCurveDegrees
import MathlibExt.AlgebraicGeometry.AdelicPowers.Internal.HorizontalPowers

/-!
# Integral sections on horizontal curves

Let `C` be a horizontal curve of a scheme `Y`: a closed integral curve, finite and flat over `ℤ`.
For a line bundle `L` on `Y`, `horizontalSection` is a global section of the restriction of `L` to
`C` which is injective with finite cokernel on global sections and is nonzero at every complex point
of `C`. Such a section computes the arithmetic degree of `L` on `C`.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.HermitianModels

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AdelicPowers.Internal
open MathlibExt.AlgebraicGeometry.ArithmeticModelCurveDegrees
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

/-- Finite horizontal line modules have an actual integral section and finite cokernel. -/
public def horizontalSection {Y : Scheme.{0}} (C : ModelCurve Y) (L : Y.Modules)
    (hL : IsLineBundle L) (Q : Horizontal C) : HorizontalSection C L :=
  (nonempty_horizontalSection Q hL).some

end WantedExt.AlgebraicGeometry.HermitianModels
