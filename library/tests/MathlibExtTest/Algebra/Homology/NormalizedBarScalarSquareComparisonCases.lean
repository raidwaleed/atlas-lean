/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.NormalizedBarScalarSquareDegreeZero
public import MathlibExtTest.Algebra.Homology.NormalizedBarScalarSquareComparison

/-!
# Degree-zero and bar comparison cases

The original unit class, vanishing degree-one comparison and doubled scalar readouts.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped TensorProduct ChangeOfRings Simplicial

namespace NormalizedBarScalarSquareTests

open scoped NormalizedBarScalarSquareTests

example : unitHomologyDecoder.hom classUnit = 1 ∧ classUnit ≠ 0 :=
  ⟨classUnit_value, classUnit_nonzero⟩

example : normalizedUnitDecoder.hom normalizedUnitClass = 1 := normalizedUnitClass_value

example : targetUnitDecoder.hom ((barA.f 0).hom rawUnit₀) = 1 := barA_unit_value

example : (HomologicalComplex.homologyMap barA 1).hom classX = 0 ∧ classX ≠ 0 :=
  ⟨bar_classX_zero, classX_nonzero⟩

example : targetUnitDecoder.hom ((barA.f 0).hom ((twiceA.f 0).hom rawUnit₀)) = 2 ∧
    targetUnitDecoder.hom ((targetTwiceA.f 0).hom ((barA.f 0).hom rawUnit₀)) = 2 :=
  ⟨bar_left_twice_value, bar_right_twice_value⟩

example : ((liftField.map targetUnitDecoder).hom
    ((liftField.map (barA.f 0)).hom
      ((liftField.map (twiceA.f 0)).hom (ULift.up rawUnit₀)))).down = 2 :=
  lifted_bar_twice_value

end NormalizedBarScalarSquareTests

end
