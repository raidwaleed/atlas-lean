/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.HomotopyData

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalCategory

universe v u

namespace AlgebraicTopology.EilenbergZilber

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [HasZeroObject C] [HasFiniteCoproducts C]
  [(curriedTensor C).Additive]
  [∀ Z : C, ((curriedTensor C).obj Z).Additive]
  [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).obj Z)]
  [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).flip.obj Z)]

/-- The degree-raising components of a prospective Shih operator. -/
def AlternatingShihOperator (X Y : SimplicialObject C) : Type _ :=
  ∀ i j : ℕ, (ComplexShape.down ℕ).Rel j i →
    (((alternatingFaceMapComplex C).obj (X ⊗ Y)).X i ⟶
      ((alternatingFaceMapComplex C).obj (X ⊗ Y)).X j)

/-- A natural Shih operator whose boundary is the difference between the
Alexander--Whitney--shuffle composite and the identity.  The boundary is
stated through `nullHomotopicMap'`, keeping all degree bookkeeping in the
generic homological-complex API. -/
structure NaturalAlternatingShihOperator where
  operator (X Y : SimplicialObject C) : AlternatingShihOperator X Y
  boundary (X Y : SimplicialObject C) :
    AlexanderWhitney.alternatingMap X Y ≫ alternatingMap X Y -
        𝟙 ((alternatingFaceMapComplex C).obj (X ⊗ Y)) =
      Homotopy.nullHomotopicMap' (operator X Y)
  naturality {X X' Y Y' : SimplicialObject C}
      (f : X ⟶ X') (g : Y ⟶ Y') (i j : ℕ)
      (hij : (ComplexShape.down ℕ).Rel j i) :
    operator X Y i j hij ≫
        ((alternatingFaceMapComplex C).map (f ⊗ₘ g)).f j =
      ((alternatingFaceMapComplex C).map (f ⊗ₘ g)).f i ≫
        operator X' Y' i j hij

namespace NaturalAlternatingShihOperator

variable (S : NaturalAlternatingShihOperator (C := C))

/-- The chain homotopy canonically packaged from a natural Shih operator. -/
noncomputable def homotopy (X Y : SimplicialObject C) :
    AlternatingAlexanderWhitneyShuffleHomotopy X Y :=
  Homotopy.equivSubZero.symm
    ((Homotopy.ofEq (S.boundary X Y)).trans
      (Homotopy.nullHomotopy' (S.operator X Y)))

omit [HasZeroObject C]
    [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).obj Z)]
    [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).flip.obj Z)] in
set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem homotopy_hom (X Y : SimplicialObject C) (i j : ℕ) :
    (S.homotopy X Y).hom i j =
      if hij : (ComplexShape.down ℕ).Rel j i then S.operator X Y i j hij else 0 := by
  simp [homotopy, Homotopy.equivSubZero, Homotopy.nullHomotopy']
  congr

/-- A natural Shih operator supplies the natural alternating-complex
Eilenberg--Zilber homotopy datum. -/
noncomputable def toNaturalAlternatingAlexanderWhitneyShuffleHomotopy :
    NaturalAlternatingAlexanderWhitneyShuffleHomotopy C where
  homotopy := S.homotopy
  naturality f g i j := by
    by_cases hij : (ComplexShape.down ℕ).Rel j i
    · simp only [homotopy_hom, dite_eq_left hij]
      exact S.naturality f g i j hij
    · simp only [homotopy_hom, dite_eq_right hij, zero_comp, comp_zero]

end NaturalAlternatingShihOperator

end AlgebraicTopology.EilenbergZilber
