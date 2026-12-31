/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MoriCone.CurveDegrees
import MathlibExt.AlgebraicGeometry.MoriCone.GenusZeroSplitting
import MathlibExt.AlgebraicGeometry.MoriCone.PolynomialMaps.ProjectiveLine

/-!
# Tests for curves of genus zero and degrees along curves

The instances for the projective line and its identity as a curve of genus zero, the degree of a
power, and the bound `n + 1` for curves of genus zero of least degree, by the theorem on splitting.
-/

namespace MathlibExtTest.AlgebraicGeometry.MoriCone.GenusZeroSplitting

open CategoryTheory _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries CurvePositivity NumericalCurveCones ProjectiveLineSystems
open ProjectiveSpace

universe u

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}

-- The projective line is an integral proper curve, over any field.
example : IsProperCurve (projectiveSpace k 1).hom := inferInstance

example : IsIntegral (projectiveSpace k 1).left := inferInstance

-- Its identity is a curve of genus zero on it.
example [IsAlgClosed k] : ∃ C : Curve (projectiveSpace k 1), genus C.source.hom = 0 :=
  ⟨{ source := projectiveSpace k 1, map := 𝟙 _ }, genus_projectiveLine k⟩

-- The degree of a third power is three times the degree.
example (C : Curve X) (L : LineBundle X.left) :
    curveDegrees C ⟨power L.val 3, L.2.power 3⟩ = 3 * curveDegrees C L := by
  exact_mod_cast curveDegrees_power C L 3

-- A curve of genus zero that has least positive degree for `H` satisfies `-ω·C ≤ n + 1`.
example [IsAlgClosed k] [IsIntegral X.left] [IsNoetherian X.left] (n : ℕ)
    [SmoothOfRelativeDimension n X.hom] (projective : IsProjective X) (ω H : LineBundle X.left)
    (e : ω.val ≅ Scheme.Hom.topDifferentials X.hom n) (hH : IsAmpleLine H) (C : Curve X)
    (hC : genus C.source.hom = 0) (hpos : 0 < curveDegrees C H)
    (hmin : ∀ E : Curve X, genus E.source.hom = 0 → 0 < curveDegrees E H →
      curveDegrees C H ≤ curveDegrees E H) : -curveDegrees C ω ≤ n + 1 := by
  by_contra! h
  obtain ⟨m, hm, E, hE, hsum⟩ :=
    exists_curveClass_eq_sum_of_genus_eq_zero n projective ω H e hH C hC h
  have h1 : curveDegrees C H = ∑ j, curveDegrees (E j) H := by
    simpa [curveClass] using congrFun (congrArg Subtype.val hsum) H
  have h2 : m * curveDegrees C H ≤ ∑ j, curveDegrees (E j) H := by
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hmin (E j) (hE j).1 (hE j).2
  have h3 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

end MathlibExtTest.AlgebraicGeometry.MoriCone.GenusZeroSplitting
