/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimpleNormalCrossingStrata

/-!
# Tests for the strata of a simple normal crossing divisor

Each component of a simple normal crossing divisor, and the intersection of any two components,
is smooth over the field. For the empty set of components the intersection is the whole variety.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry.NormalCrossingsModels

namespace MathlibExt.AlgebraicGeometry.SimpleNormalCrossingDivisor

universe u

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {E : X.IdealSheafData} (hE : IsSNCDivisor k X E)
include hE

example (C : irreducibleComponents E.subscheme) :
    Smooth ((componentIdeal E C).subschemeι ≫ (X ↘ Spec (.of k))) := by
  have h := hE.smooth_componentIntersectionIdeal {C}
  rwa [componentIntersectionIdeal_singleton] at h

example (C D : irreducibleComponents E.subscheme) :
    Smooth ((componentIntersectionIdeal E {C, D}).subschemeι ≫ (X ↘ Spec (.of k))) :=
  hE.smooth_componentIntersectionIdeal {C, D}

example : Smooth ((componentIntersectionIdeal E ∅).subschemeι ≫ (X ↘ Spec (.of k))) :=
  hE.smooth_componentIntersectionIdeal ∅

end MathlibExt.AlgebraicGeometry.SimpleNormalCrossingDivisor
