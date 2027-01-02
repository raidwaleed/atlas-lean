/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AdelicPowerMetric

/-! # Tests for tensor powers of fixed-gauge adelic metrics -/

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open PlacewiseMetrizedLineModels BoundaryMetricCompletionModels RationalAdelicModelMetrics
open AdelicCompletionEvaluations AdelicCompletionOperations
open WantedExt.AlgebraicGeometry.AdelicCompletionOperations (power)

variable {K : Type} [Field K] {A : AdelicField K} {X : Over (Spec (.of K))} {L : X.left.Modules}
  {B : EffectiveBoundary A X} (m : FixedGaugeAdelicMetric (L := L) B) {r : ℕ} (v : A.places)
  (p : Point (A := A) (X := X) v) (z : Vector (L := L) v p)

-- With exponent zero every power has norm one, also that of the zero vector.
example (F : AllPlacePower (A := A) (X := X) (L := L) 0) :
    fibreNorm B (power A X L B m 0 F).metric.val v p (F.map v p z) = 1 := by
  rw [(power A X L B m 0 F).normalized, pow_zero]

-- The norms of a metric are determined by its power with a positive exponent.
example (m' : FixedGaugeAdelicMetric (L := L) B) (hr : r ≠ 0)
    (F : AllPlacePower (A := A) (X := X) (L := L) r)
    (h : (power A X L B m r F).metric.val = (power A X L B m' r F).metric.val) :
    fibreNorm B m.val v p z = fibreNorm B m'.val v p z := by
  have e := (power A X L B m r F).normalized v p z
  rw [h, (power A X L B m' r F).normalized] at e
  exact ((pow_left_inj₀ (fibreNorm_nonnegative B _ v p z) (fibreNorm_nonnegative B _ v p z) hr).1
    e).symm
