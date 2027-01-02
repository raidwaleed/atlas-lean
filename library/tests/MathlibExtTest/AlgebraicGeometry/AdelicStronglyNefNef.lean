/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AdelicIsometryStronglyNef
import MathlibExt.AlgebraicGeometry.AdelicStronglyNefNef

/-! # Tests for nefness of strongly nef adelic metrics -/

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AdelicCompletionOperations
open MathlibExt.AlgebraicGeometry.AdelicSemipositiveClosures
open MathlibExt.AlgebraicGeometry.BoundaryMetricCompletionModels
open MathlibExt.AlgebraicGeometry.PlacewiseMetrizedLineModels
open MathlibExt.AlgebraicGeometry.RationalAdelicModelMetrics
open WantedExt.AlgebraicGeometry.AdelicSemipositiveClosures

variable {K : Type} [Field K] {A : AdelicField K} {X : Over (Spec (.of K))}
  {L M : X.left.Modules} (G : GroundBase (K := K)) (B : EffectiveBoundary A X)

-- A metric which is isometric to a strongly nef metric is nef.
example (m : FixedGaugeAdelicMetric (L := L) B) (n : FixedGaugeAdelicMetric (L := M) B)
    (h : IsIsometric B m n) (H : IsStronglyNef G B m) : IsNef G B n :=
  stronglyNefNef G B n (isometryStronglyNef G B m n h H)
