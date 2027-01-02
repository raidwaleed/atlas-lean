/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.NormalizedBarScalarSquareNormalization

/-!
# Coefficient and normalization cases for the bar square

The original nonflat polynomial coefficients, signed faces, homology classes and
universe-lifted readouts.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped TensorProduct ChangeOfRings Simplicial

namespace NormalizedBarScalarSquareTests

open scoped NormalizedBarScalarSquareTests

example : (Polynomial.X : R) • (1 : M) = 0 ∧ (Polynomial.X : R) ≠ 0 :=
  ⟨X_torsion, Polynomial.X_ne_zero⟩

example : ¬ ∃ s : M ⟶ Z, s ≫ residue = 𝟙 M := residue_nonsplit

example : ¬ Projective M := target_not_projective

example : ¬ Module.Flat R k := residue_not_flat

example : (F.map (a.counit.app V₀)).hom rawX₁ = 0 ∧
    (F.map (G.map (a.counit.app M))).hom rawX₁ = 0 :=
  ⟨mapped_face₀_X, mapped_face₁_X⟩

example : rawDecoder.hom rawX₁ = 1 ∧ rawX₁ ≠ 0 :=
  ⟨rawDecoder_X, rawX₁_nonzero⟩

example : homologyDecoder.hom classX = 1 ∧ classX ≠ 0 :=
  ⟨classX_value, classX_nonzero⟩

example : homologyDecoder.hom classTwoX = (2 : k) ∧ homologyDecoder.hom classTwoX ≠ 0 :=
  ⟨classTwoX_value, by rw [classTwoX_value]; decide⟩

example : rawUnitDecoder.hom rawUnit₀ = 1 := rawUnit_value

example : homologyDecoder.hom ((HomologicalComplex.homologyMap twiceA 1).hom classX) = 2 :=
  twice_classX_value

example : ((liftField.map homologyDecoder).hom
    ((liftField.map (HomologicalComplex.homologyMap twiceA 1)).hom liftedClassX)).down = 2 :=
  lifted_twice_value

example : normalizedDecoder.hom normalizedClassX = 1 ∧ normalizedClassX ≠ 0 :=
  ⟨normalizedClassX_value, normalizedClassX_nonzero⟩

example : normalizedDecoder.hom normalizedClassTwoX = 2 := normalizedClassTwoX_value

example : normalizedDecoder.hom
    ((HomologicalComplex.homologyMap twiceN 1).hom normalizedClassX) = 2 :=
  normalized_twice_value

example : targetUnitDecoder.hom ((scalarSquare.app M).hom rawUnit₀) = 1 :=
  scalarSquare_unit_value

example : (scalarSquare.app V₀).hom rawX₁ = 0 ∧ rawDecoder.hom rawX₁ = 1 :=
  ⟨scalarSquare_X_zero, rawDecoder_X⟩

example : ¬ Function.Injective (scalarSquare.app V₀).hom := scalarSquare_not_injective

example : targetUnitDecoder.hom ((scalarSquare.app M).hom ((2 : k) • rawUnit₀)) = 2 :=
  scalarSquare_two_unit_value

example : (liftedActualDecoder.hom liftedActualClassX).down = 1 :=
  liftedActualClassX_value

example : (liftedActualDecoder.hom
    ((HomologicalComplex.homologyMap liftedTwiceA 1).hom liftedActualClassX)).down = 2 :=
  liftedActualTwice_value

end NormalizedBarScalarSquareTests

end
