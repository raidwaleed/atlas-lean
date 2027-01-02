/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Authors: @toskua

module

public import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.ComponentIso
public import MathlibExt.CategoryTheory.Abelian.RightDerived.DeltaPrecomposition
public import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.Transport
public import Mathlib.CategoryTheory.CommSq

/-!
# Isomorphisms of cohomological delta-functors

Natural isomorphisms in each degree that commute with the connecting
maps define an isomorphism of cohomological delta-functors between
preadditive categories. In abelian categories, the right-derived
precomposition comparison for an exact injective-preserving source
change gives such an isomorphism.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false


section

universe u w
open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Functor.RightDerived

universe uC vC uM vM uA vA
variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
variable {M : Type uM} [Category.{vM} M] [Abelian M] [HasInjectiveResolutions M]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable (E : C ⥤ M) [E.Additive] [E.PreservesInjectiveObjects]
variable [PreservesFiniteLimits E] [PreservesFiniteColimits E]
variable (B : M ⥤ A) [B.Additive] [PreservesFiniteLimits B]

/-- Let `C,M,A` be abelian, with injective resolutions in `C,M`,
`E : C → M` additive and preserving injectives, homology, finite limits,
and finite colimits, and `B : M → A` additive. For additive
`P : C → A` and `α : P ≅ E ⋙ B`, the
right-derived comparison gives an isomorphism from the delta-functor
of `P` to that of `B` precomposed with `E`. -/
def precompDeltaIsoOfIso {P : C ⥤ A} [P.Additive]
    (α : P ≅ E ⋙ B) : Functor.rightDerivedDeltaFunctor P ≅
      CohomologicalDeltaFunctor.precompose E (precompShortExact E)
        (Functor.rightDerivedDeltaFunctor B) :=
  CohomologicalDeltaFunctor.isoOfComponents _ _
    (fun n => Functor.rightDerivedPrecompIsoOfIso E B α n)
    (fun n S => DeltaFunctor.System.comm (precompDeltaHomOfIso E B α).hom n S)

omit [PreservesFiniteLimits B] in
/-- The degree-`n` component of the comparison of right-derived
delta-functors is the corresponding right-derived precomposition
isomorphism for the specified coefficient isomorphism. -/
theorem precompDeltaIsoOfIso_hom_app {P : C ⥤ A} [P.Additive]
    (α : P ≅ E ⋙ B) (n : ℕ) :
    CohomologicalDeltaFunctor.Hom.app (precompDeltaIsoOfIso E B α).hom n =
      (Functor.rightDerivedPrecompIsoOfIso E B α n).hom := rfl

end CategoryTheory.Functor.RightDerived

end
