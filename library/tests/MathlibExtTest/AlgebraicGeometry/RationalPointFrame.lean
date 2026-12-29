/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RationalPointFrame

/-!
# Rational point frames detect vanishing at every place

For a field with an adelic structure, a scheme over the field, a line bundle, and a
rational point, the basis vector has nonzero image at each place. For a section on an
open containing the rational point, its base change evaluates to zero at the chosen
valued point if and only if the section vanishes at the rational point.
-/

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries MeasuredLinePointHeights PlacewiseMetrizedLineModels
open RationalAdelicModelMetrics ValuedLineFibres
open WantedExt.AlgebraicGeometry.MeasuredLinePointHeights

variable {K : Type} [Field K] (A : AdelicField K) (X : Over (Spec (.of K)))
  (L : X.left.Modules) (hL : IsLineBundle L) (x : BasePoint (K := K) ⟶ X) (v : A.places)

example :
    let F := rationalPointFrame A X L hL x
    F.vector v (F.basis ()) ≠ 0 := by
  intro F h
  exact F.basis.ne_zero () (F.injective v (h.trans (map_zero (F.vector v)).symm))

example (U : X.left.Opens) (s : Γ(L,U)) (hx : x.left (IsLocalRing.closedPoint K) ∈ U) :
    let F := rationalPointFrame A X L hL x
    evaluateSection _ _ _ (placeSection U s v) (F.point v) (by
      change placeProjection A X v (F.point v).schemePoint ∈ U
      rwa [F.scheme_normalized]) = 0 ↔ pointSection X L x U s hx = 0 := by
  intro F
  rw [← F.section_normalized U s hx v]
  exact map_eq_zero_iff _ (F.injective v)
