/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SpaceChartRestrictionSite

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.SpaceChartRestrictionSystem

universe u

variable {X : SourceSpace.{u}} (U : EtaleChart X) (Z : U.scheme.Etale)

example : IsRepresentablyEtale (X := X) (represented.map Z.hom ≫ U.map) :=
  etale_comp_chart U Z.hom

example : ((reindex U).obj Z).map = represented.map Z.hom ≫ U.map := rfl

example {Z' : U.scheme.Etale} (f : Z ⟶ Z') : ((reindex U).map f).schemeMap = f.left := rfl

example (S : Sieve ((reindex U).obj Z)) (hS : S ∈ smallEtaleTopology X _) :
    S.functorPullback (reindex U) ∈ U.scheme.smallEtaleTopology Z :=
  (reindex U).cover_lift _ _ hS

example (S : Sieve Z) (hS : S ∈ U.scheme.smallEtaleTopology Z) :
    S.functorPushforward (reindex U) ∈ smallEtaleTopology X _ :=
  (CoverPreserving.of_isContinuous (reindex U) _ _).cover_preserve hS
