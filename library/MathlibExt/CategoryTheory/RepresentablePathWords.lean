/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGScalarTensorModule

/-!
# Scalar free modules for all paths in the DG bar diagonal

For a DG category over a field, tensor the middle Hom complexes of each bar path
with the enveloping representable of its endpoints. In every bar degree, an arrow
of degree `p` acts on the representable factor with sign `(-1)^(p * i)` when the
middle word has degree `i`.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

open CategoryTheory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.Algebra.Homology.DGCategoryCyclicBarModels
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open CochainComplex.HomComplex

universe u

/-- Every actual path word is a scalar free module on its enveloping representable. -/
public def dg_free_diagonal_system (k : Type u) [Field k] (C : DGCat k) : FreeDiagonalSystem C where
  free _ v := scalar_tensor_dg_module k (enveloping C C) (middleComplex v) (pathRepresentable v)

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
