/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShihBoundaryAssembly
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShihBoundaryComponent
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShihBoundaryDegreeZero

/-!
# All-degree assembly of the explicit Shih boundary

This file combines the degree-zero endpoint and the positive-degree boundary
calculation, then packages the resulting natural Shih operator and homotopy.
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

omit [HasZeroObject C]
    [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).obj Z)]
    [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).flip.obj Z)] in
/-- Positive-face identities in all degrees imply the raw boundary equality
required to package the explicit Shih formula. -/
theorem explicitAlternatingShihOperator_boundary_of_positiveFaces
    (X Y : SimplicialObject C)
    (h : ∀ n : ℕ, ShihPositiveFaceIdentity X Y n) :
    AlexanderWhitney.alternatingMap X Y ≫ alternatingMap X Y -
        𝟙 ((alternatingFaceMapComplex C).obj (X ⊗ Y)) =
      Homotopy.nullHomotopicMap' (explicitAlternatingShihOperator X Y) := by
  ext n
  cases n with
  | zero =>
      rw [HomologicalComplex.sub_f_apply,
        alternatingMap_comp_f_eq_awShuffleDiagonalComponent,
        HomologicalComplex.id_f]
      exact (explicitNullHomotopicMap_f_zero_eq_diagonal_sub_id X Y).symm
  | succ n =>
      rw [HomologicalComplex.sub_f_apply,
        alternatingMap_comp_f_eq_awShuffleDiagonalComponent,
        HomologicalComplex.id_f]
      exact (explicitNullHomotopicMap_f_succ_eq_diagonal_sub_id X Y n
        (h n)).symm

/-- The natural explicit Shih operator supplied by positive-face identities
in every degree. -/
noncomputable def naturalAlternatingShihOperatorOfPositiveFaces
    (h : ∀ (X Y : SimplicialObject C) (n : ℕ),
      ShihPositiveFaceIdentity X Y n) :
    NaturalAlternatingShihOperator (C := C) :=
  naturalAlternatingShihOperatorOfBoundary fun X Y =>
    explicitAlternatingShihOperator_boundary_of_positiveFaces X Y (h X Y)

/-- The natural Alexander--Whitney/shuffle chain homotopy supplied by
positive-face identities in every degree. -/
noncomputable def naturalAlternatingAlexanderWhitneyShuffleHomotopyOfPositiveFaces
    (h : ∀ (X Y : SimplicialObject C) (n : ℕ),
      ShihPositiveFaceIdentity X Y n) :
    NaturalAlternatingAlexanderWhitneyShuffleHomotopy C :=
  NaturalAlternatingShihOperator.toNaturalAlternatingAlexanderWhitneyShuffleHomotopy
    (naturalAlternatingShihOperatorOfPositiveFaces h)

end AlgebraicTopology.EilenbergZilber
