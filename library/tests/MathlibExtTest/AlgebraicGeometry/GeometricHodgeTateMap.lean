/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FormalCartierCotangentBridge
import MathlibExt.AlgebraicGeometry.GeometricHodgeTateMap
import MathlibExt.AlgebraicGeometry.PDivisibleHodgeTateRealization
import MathlibExt.AlgebraicGeometry.PDivisibleIntegralTateProjections

/-!
# Normalizations of the geometric Hodge–Tate map
-/

open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open AlgebraicallyClosedPadicTests PDivisibleGroupSchemes PDivisibleCartierTowerModels
open PDivisibleLieModels PDivisibleFormalCartierCotangentModels PDivisibleHodgeTateRealizationModels
open WantedExt.AlgebraicGeometry.PDivisibleHodgeTateRealization

variable (p : ℕ) [Fact p.Prime] (C : FieldTest p) (G : PDivisibleGroup (IntegralScheme p C) p)
  (D : CartierDualTower p (integers p C) G) (L : LieModel p (integers p C) D.group)
  (P : IntegralProjectionSystem p C G) (B : CotangentBridge p (integers p C) G D L)

-- The sum of two images recovers the finite dlog of the sum of the original points.
example (n : ℕ) (x y : Tate p C G) :
    B.projection n ((geometricHodgeTateMap p C G D L P B).map x +
      (geometricHodgeTateMap p C G D L P B).map y) =
      geometricFiniteDlog p (integers p C) G n (Additive.ofMul (P.point n (x + y)).val) := by
  rw [← (geometricHodgeTateMap p C G D L P B).finite_normalization]
  exact congrArg (B.projection n) (map_add (geometricHodgeTateMap p C G D L P B).map x y).symm

-- At the scalar extension unit, the rational map agrees with the integral map.
example (x : Tate p C G) :
    (geometricHodgeTateMap p C G D L P B).rational
      (((ModuleCat.extendRestrictScalarsAdj (genericPadicScalars p C)).unit.app
        (ModuleCat.of (PadicInt p) (Tate p C G))) x) =
    ((ModuleCat.extendRestrictScalarsAdj (integerInclusion p C)).unit.app L.cotangent)
      ((geometricHodgeTateMap p C G D L P B).map x) := by
  have h := (geometricHodgeTateMap p C G D L P B).pure_normalization 1 x
  rw [@one_smul C.field (RationalTate p C G) _ _ _,
    @one_smul C.field (RationalTarget p C G D L) _ _ _] at h
  exact h

-- The library's own integral projections and cotangent comparison are valid inputs.
noncomputable example : HodgeTateMap p C G D L (integralTateFiniteProjections p C G)
    (@formalCartierCotangentBridge p _ (integers p C) _ (integers_adic_complete p C) G D L) :=
  geometricHodgeTateMap p C G D L _ _
