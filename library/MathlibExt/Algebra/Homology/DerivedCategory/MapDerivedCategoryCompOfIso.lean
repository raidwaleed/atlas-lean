/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions are adapted from AxiomMath/Stacks,
StacksFrontier/AlgebraicGeometry/PseudoCoherent/PushforwardClosedImmersion.lean
commit ea58435651f8d008abd1b5ec5e534e75a56957bb.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.MapDerivedCategoryComparisons

/-!
# The composite comparison for an isomorphism of exact functors
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃]

section CompIso

attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

/-- An isomorphism `F ⋙ G ≅ H` between exact functors of abelian categories induces an
isomorphism `F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ H.mapDerivedCategory`.

It is the untwisted comparison
`DerivedCategory.Comparisons.mapDerivedCategoryCompIso`, which identifies
`(F ⋙ G).mapDerivedCategory` with `F.mapDerivedCategory ⋙ G.mapDerivedCategory`, followed by the
degreewise change of functor `DerivedCategory.Comparisons.mapDerivedCategoryIsoOfNatIso`
that `e` induces.  Both of those are lifts through the localization `DerivedCategory.Q`, so this
one is too, and `CategoryTheory.Functor.mapDerivedCategoryCompIso_hom_app_Q` evaluates it on the
image of a cochain complex. -/
public def mapDerivedCategoryCompIsoOfCompIso
    {F : C₁ ⥤ C₂} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {G : C₂ ⥤ C₃} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {H : C₁ ⥤ C₃} [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (e : F ⋙ G ≅ H) :
    F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ H.mapDerivedCategory :=
  (DerivedCategory.Comparisons.mapDerivedCategoryCompIso F G).symm ≪≫
    DerivedCategory.Comparisons.mapDerivedCategoryIsoOfNatIso (F ⋙ G) H e

end CompIso

end CategoryTheory.Functor
