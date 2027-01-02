/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShihOperator
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShihFormula

/-!
# Packaging the explicit Shih formula

This file turns the degreewise explicit Shih components into the generic
operator family expected by `NaturalAlternatingShihOperator`.  The boundary
identity remains a separate theorem, so its combinatorial proof is not mixed
with the categorical packaging.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial
open scoped MonoidalCategory

universe v u

namespace AlgebraicTopology.EilenbergZilber

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [HasZeroObject C] [HasFiniteCoproducts C]
  [(curriedTensor C).Additive]
  [∀ Z : C, ((curriedTensor C).obj Z).Additive]
  [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).obj Z)]
  [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).flip.obj Z)]

/-- The operator family represented by the explicit Eilenberg--Mac Lane
Shih formula. -/
def explicitAlternatingShihOperator (X Y : SimplicialObject C) :
    AlternatingShihOperator X Y :=
  fun i j hij => by
    rw [ComplexShape.down_Rel] at hij
    subst j
    exact shihComponent X Y i

omit [HasZeroObject C] [HasFiniteCoproducts C]
    [(curriedTensor C).Additive]
    [∀ Z : C, ((curriedTensor C).obj Z).Additive]
    [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).obj Z)]
    [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).flip.obj Z)] in
@[simp]
theorem explicitAlternatingShihOperator_apply (X Y : SimplicialObject C)
    (n : ℕ) (h : (ComplexShape.down ℕ).Rel (n + 1) n) :
    explicitAlternatingShihOperator X Y n (n + 1) h =
      shihComponent X Y n := by
  rfl

omit [HasZeroObject C] [HasFiniteCoproducts C]
    [(curriedTensor C).Additive]
    [∀ Z : C, ((curriedTensor C).obj Z).Additive]
    [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).obj Z)]
    [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).flip.obj Z)] in
theorem explicitAlternatingShihOperator_naturality
    {X X' Y Y' : SimplicialObject C} (f : X ⟶ X') (g : Y ⟶ Y')
    (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel j i) :
    explicitAlternatingShihOperator X Y i j hij ≫
        ((alternatingFaceMapComplex C).map (f ⊗ₘ g)).f j =
      ((alternatingFaceMapComplex C).map (f ⊗ₘ g)).f i ≫
        explicitAlternatingShihOperator X' Y' i j hij := by
  rw [ComplexShape.down_Rel] at hij
  subst j
  exact shihComponent_naturality f g i

/-- Once the degreewise boundary identity has been proved, the explicit
formula packages immediately as a natural Shih operator. -/
def naturalAlternatingShihOperatorOfBoundary
    (hboundary : ∀ X Y : SimplicialObject C,
      AlexanderWhitney.alternatingMap X Y ≫ alternatingMap X Y -
          𝟙 ((alternatingFaceMapComplex C).obj (X ⊗ Y)) =
        Homotopy.nullHomotopicMap'
          (explicitAlternatingShihOperator X Y)) :
    NaturalAlternatingShihOperator (C := C) where
  operator := explicitAlternatingShihOperator
  boundary := hboundary
  naturality := explicitAlternatingShihOperator_naturality

end AlgebraicTopology.EilenbergZilber
