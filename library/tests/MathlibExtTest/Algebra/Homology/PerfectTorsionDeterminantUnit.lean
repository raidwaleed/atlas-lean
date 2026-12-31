/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PerfectTorsionDeterminantUnit

/-!
# Tests for the determinant of a perfect torsion complex

For a complex with a torsion presentation which has rank one in degrees `-1` and `0`, the
coefficient of the differential is a unit of the total quotient ring.
-/

@[expose] public section

open MathlibExt.Algebra.Homology.PerfectTorsionDeterminants
open MathlibExt.AlgebraicGeometry.HurwitzBranchModels

universe u

example {R : Type u} [CommRing R] {C : CochainComplex (ModuleCat.{u} R) ℤ}
    (P : TorsionPresentation C) (e : OddIndex P ≃ EvenIndex P) [Unique (OddIndex P)]
    (hodd : ∀ i : OddIndex P, P.degree i = -1) (heven : ∀ i : EvenIndex P, P.degree i = 0) :
    IsUnit (differentialCoefficient P (e default) (default : OddIndex P)) := by
  have h := actualTorsionDeterminantUnit R C P e
  rw [torsionDeterminant, Matrix.det_unique] at h
  have h₁ : homotopyCoefficient P (e default) (default : OddIndex P) = 0 :=
    dite_eq_right (by rw [hodd, heven]; norm_num)
  rwa [torsionMatrix, h₁, add_zero] at h
