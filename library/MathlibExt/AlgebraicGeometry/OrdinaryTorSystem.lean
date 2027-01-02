/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.OrdinaryConstantModuleSource
public import MathlibExt.AlgebraicGeometry.OrdinaryConstantRingNormalization
import MathlibExt.Algebra.Homology.CofibrantBalancedTensor

/-!
# Constant coefficients on ordinary module complexes

Degree-zero coefficients act by multiplication on each term of the original complex;
all other coefficient groups vanish. Restricting scalars on cochains gives the homogeneous
maps of the comparison (`ordinary_constant_module_source`). Evaluation on pure tensors gives the
action on any coefficient module (`CofibrantBalancedTensor.ofRight`).
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryConstantCoefficientModels

open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.Algebra.Homology.CofibrantBalancedTensor
open OrdinarySchemeModuleFamilies DerivedCoefficientTensorModels

private def tensorAction (A : OrdinaryAlgebras) (N : ShuffleAlgebraFunctor ℤ)
    (P : RightModule ℤ (ringCategory A N)) : ActionModel (ringCategory A N) PUnit.unit P where
  map := (ofRight (D := N.functor.obj (constantCoefficients.obj A)) P).act
  normalized _ _ _ h a m := ofRight_smul (D := N.functor.obj (constantCoefficients.obj A)) P h a m

/-- The Tor system of `N` over all ordinary rings. For each ring `A` it consists of the constant
coefficient ring of `A` (`ring`), the comparison of complexes of `A`-modules with modules over the
DG category of these coefficients (`modules`), and, for every such module, the action of the
coefficient algebra on its value, which sends `f ⊗ v` to `f v` on homogeneous elements
(`action`). -/
public noncomputable def ordinary_tor_system (N : ShuffleAlgebraFunctor ℤ) :
    OrdinaryTorSystem N where
  ring A := ordinary_constant_ring_source A N
  modules A := ordinary_constant_module_source A N (ordinary_constant_ring_source A N)
  action A := tensorAction A N

end MathlibExt.AlgebraicGeometry.OrdinaryConstantCoefficientModels
