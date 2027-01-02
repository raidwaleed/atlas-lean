/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SpaceChartRestrictionSystem

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceChartRestrictionSystem

universe u

variable (O : ∀ S : Scheme.{u}, EtaleStructureSource S) [SourceTheory.{u}]
  (X : SourceSpace.{u}) (U : EtaleChart X)

example : ((native_space_chart_restriction_system O).chart X U).reindex =
    reindex U := rfl

example (Z : U.scheme.Etale) :
    ((native_space_chart_restriction_system O).chart X U).ringMap.hom.app (op Z) = 𝟙 _ := rfl

example (M : Modules X) {Z Z' : U.scheme.Etale} (h : Z ⟶ Z') :
    ((chartModuleRestriction ((native_space_chart_restriction_system O).chart X U)).obj
      M).val.presheaf.map h.op = M.val.presheaf.map ((reindex U).map h).op := rfl

example : PreservesFiniteLimits
    (chartModuleRestriction ((native_space_chart_restriction_system O).chart X U)) := inferInstance

example : PreservesFiniteColimits
    (chartModuleRestriction ((native_space_chart_restriction_system O).chart X U)) := inferInstance
