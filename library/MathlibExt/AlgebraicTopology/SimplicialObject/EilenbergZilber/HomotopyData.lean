/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Homotopy
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ChainMap
public import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney.ChainMap

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalCategory

universe v u

namespace AlgebraicTopology.EilenbergZilber

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [(curriedTensor C).Additive]
  [∀ Z : C, ((curriedTensor C).obj Z).Additive]
  (X Y : SimplicialObject C)
  [HomologicalComplex.HasTensor
    ((alternatingFaceMapComplex C).obj X)
    ((alternatingFaceMapComplex C).obj Y)]

/-- The non-strict half of Eilenberg--Zilber at the category-theoretic
alternating-complex level. -/
def AlternatingAlexanderWhitneyShuffleHomotopy : Type _ :=
  Homotopy
    (AlgebraicTopology.AlexanderWhitney.alternatingMap X Y ≫ alternatingMap X Y)
    (𝟙 ((alternatingFaceMapComplex C).obj (X ⊗ Y)))

variable (D : Type u) [Category.{v} D] [Preadditive D] [MonoidalCategory D]
  [HasZeroObject D] [HasFiniteCoproducts D]
  [(curriedTensor D).Additive]
  [∀ Z : D, ((curriedTensor D).obj Z).Additive]
  [∀ Z : D, PreservesFiniteCoproducts ((curriedTensor D).obj Z)]
  [∀ Z : D, PreservesFiniteCoproducts ((curriedTensor D).flip.obj Z)]

/-- Pointwise category-theoretic Eilenberg--Zilber deformation homotopies. -/
def AlternatingAlexanderWhitneyShuffleHomotopyFamily : Type _ :=
  ∀ X Y : SimplicialObject D,
    AlternatingAlexanderWhitneyShuffleHomotopy X Y

/-- A category-theoretic Eilenberg--Zilber deformation homotopy, natural in
both simplicial-object variables on every homotopy component. -/
structure NaturalAlternatingAlexanderWhitneyShuffleHomotopy where
  homotopy : AlternatingAlexanderWhitneyShuffleHomotopyFamily D
  naturality {X X' Y Y' : SimplicialObject D}
      (f : X ⟶ X') (g : Y ⟶ Y') (i j : ℕ) :
    (homotopy X Y).hom i j ≫
        ((alternatingFaceMapComplex D).map (f ⊗ₘ g)).f j =
      ((alternatingFaceMapComplex D).map (f ⊗ₘ g)).f i ≫
        (homotopy X' Y').hom i j

end AlgebraicTopology.EilenbergZilber
