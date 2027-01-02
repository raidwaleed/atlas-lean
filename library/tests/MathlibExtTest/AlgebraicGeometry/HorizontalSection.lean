/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HorizontalDegreeIndependent
import MathlibExt.AlgebraicGeometry.HorizontalSection

/-! # Tests for integral sections on horizontal curves -/

open AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ArithmeticModelCurveDegrees
open MathlibExt.AlgebraicGeometry.ArithmeticModelHermitianMetrics
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open WantedExt.AlgebraicGeometry.HermitianModels

variable {Y : Scheme.{0}} (C : ModelCurve Y) (L : Y.Modules) (hL : IsLineBundle L)
  (Q : Horizontal C)

-- The index of the section is a positive integer, so that its logarithm is meaningful.
example : 0 < Nat.card (sectionCokernel C L (horizontalSection C L hL Q).sectionMap) := by
  have := (horizontalSection C L hL Q).finite_cokernel
  unfold sectionCokernel at this ⊢
  exact Nat.card_pos

-- The degrees on a horizontal curve are nonnegative as soon as the one of this section is.
example (H : HermitianLine (curveLine C L))
    (h : 0 ≤ horizontalDegree C L Q H (horizontalSection C L hL Q)) (s : HorizontalSection C L) :
    0 ≤ horizontalDegree C L Q H s :=
  h.trans_eq (horizontalDegreeIndependent C L Q H _ s)
