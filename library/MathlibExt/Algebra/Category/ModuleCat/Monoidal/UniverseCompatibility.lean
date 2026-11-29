/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.Monoidal.Universe
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor

/-!
# Tensor and Tor compatibility in the ring's carrier universe

Let R be a commutative ring in universe u and take R-module carriers in that same universe.
Specializing the coefficient-universe tensor construction to zero additional lift height gives
the ordinary module tensor bifunctor, with the same objects and morphisms. The tensoring-left
functor is this bifunctor.

Tor is derived from the tensoring-left functor alone, so the two constructions give the same Tor
bifunctor in every homological degree q∈ℕ. These identities describe the specialization at the
ring's own carrier universe.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.MonoidalCategory

universe u
namespace ModuleCat.UniverseTensor

/-- For a commutative ring R in universe u and R-modules with carriers in u, the curried tensor
bifunctor from the coefficient-universe construction at additional height zero equals the
ordinary module tensor bifunctor. The equality includes the tensor objects M⊗_R N and all maps
f⊗g. -/
theorem curriedTensor_sameUniverse (R : Type u) [CommRing R] :
    (letI : MonoidalCategory (ModuleCat.{u} R) := monoidalCategory.{u,0};
      curriedTensor (ModuleCat.{u} R)) =
      (letI : MonoidalCategory (ModuleCat.{u} R) := ModuleCat.monoidalCategory;
        curriedTensor (ModuleCat.{u} R)) := rfl

/-- Let R be commutative in universe u and q∈ℕ. On R-modules with carriers in u, Tor_q obtained from
the coefficient-universe tensor structure at additional height zero equals the ordinary Tor_q
bifunctor. This is equality of the derived tensor functors, including both object values and
coefficient maps. -/
theorem nativeTor_sameUniverse (R : Type u) [CommRing R] (q : ℕ) :
    (letI : MonoidalCategory (ModuleCat.{u} R) := monoidalCategory.{u,0};
      letI : MonoidalPreadditive (ModuleCat.{u} R) := monoidalPreadditive.{u,0};
      Tor (ModuleCat.{u} R) q) =
      (letI : MonoidalCategory (ModuleCat.{u} R) := ModuleCat.monoidalCategory;
        letI : MonoidalPreadditive (ModuleCat.{u} R) := ModuleCat.instMonoidalPreadditive;
        Tor (ModuleCat.{u} R) q) := rfl

end ModuleCat.UniverseTensor
