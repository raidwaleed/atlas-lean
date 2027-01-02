/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.NisLocal
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.PullVisible
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Correspondences.Components
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Sheafification of modules on the Nisnevich site

The map from a presheaf of `ℤ`-modules to its Nisnevich sheafification is locally surjective and
locally injective (`unit_surj`, `unit_inj`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.WeightZero
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels NisnevichTransferModels

variable {k : Type} [Field k]

attribute [local instance] Cylinder.nis_preservesSheafification

variable [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]

theorem unit_surj (P : (SmoothScheme k)ᵒᵖ ⥤ ModuleCat.{1} ℤ) : Presheaf.IsLocallySurjective
    nisnevichTopology (toSheafify nisnevichTopology P) :=
  Presheaf.isLocallySurjective_toSheafify' _ P

theorem unit_inj (P : (SmoothScheme k)ᵒᵖ ⥤ ModuleCat.{1} ℤ) : Presheaf.IsLocallyInjective
    nisnevichTopology (toSheafify nisnevichTopology P) :=
  Presheaf.isLocallyInjective_toSheafify' _ P

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.WeightZero
