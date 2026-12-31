/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DerivedSum
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.ModulePointQuasiIso
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryCharts
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryFamilyCharts
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint

/-!
# Derived direct sums on the source charts and spaces

Geometric stalks detect quasi-isomorphisms and commute with sums. Applying this to the exact
chart restrictions gives the same property for complexes of modules on the space.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.ModulePoint
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DerivedSum

universe u

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}

/- A category with small colimits has coproducts indexed by `I`. -/
local instance (priority := high) sums {A : Type*} [Category* A]
    [h : HasColimitsOfSize.{u, u} A] (I : Type u) : HasColimitsOfShape (Discrete I) A :=
  h.has_colimits_of_shape _

private theorem along_left {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasColimitsOfSize.{u, u} A] [HasColimitsOfSize.{u, u} B] (L : A ⥤ B)
    [L.Additive] [PreservesFiniteLimits L] [L.IsLeftAdjoint] {I : Type u}
    (h : ExactSums B I) {V W : I → CochainComplex A ℤ} (f : ∀ i, V i ⟶ W i)
    (hf : ∀ i, QuasiIso (f i)) : QuasiIso ((L.mapHomologicalComplex (.up ℤ)).map
      (Limits.Sigma.map f)) :=
  mapped L h f hf

/- Coproducts of étale modules satisfy `ExactSums`. -/
theorem etale_sums (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) (U : Scheme.{u}) (I : Type u) :
    ExactSums (EtaleModules O U) I := by
  intro V W f hf
  apply reflect_quasiIso (etaleStructureRing O U)
    (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' U)
  intro x
  exact along_left (stalk (etaleStructureRing O U) x.obj) of_exact f hf

variable [SourceTheory.{u}] (C : ChartRestrictionSystem O)

include C in
/- Coproducts of modules on `X` satisfy `ExactSums`. -/
theorem space_sums (X : SourceSpace.{u}) (I : Type u) : ExactSums (Modules X) I := by
  intro V W f hf
  apply affine_quasiIso C
  intro U
  have := Restriction.module_left_adjoint (C.chart X U.chart)
  exact along_left (chartModuleRestriction (C.chart X U.chart)) (etale_sums O U.chart.scheme I) f hf

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts
