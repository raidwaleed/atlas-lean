/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShihExplicitOperator
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShihPositiveFaceGate

/-!
# Assembly of the explicit Shih boundary

This file isolates the formal passage from the remaining positive-face
identity to the chain-complex boundary equation.  The combinatorial proof of
the positive-face identity remains independent of this categorical packaging.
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

omit [HasZeroObject C] [HasFiniteCoproducts C]
    [(curriedTensor C).Additive]
    [∀ Z : C, ((curriedTensor C).obj Z).Additive]
    [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).obj Z)]
    [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).flip.obj Z)] in
set_option backward.isDefEq.respectTransparency false in
/-- The degree-`n+1` component of the null-homotopic map attached to the
explicit operator is the two finite boundary sums. -/
theorem explicitNullHomotopicMap_f_succ (X Y : SimplicialObject C) (n : ℕ) :
    (Homotopy.nullHomotopicMap'
        (explicitAlternatingShihOperator X Y)).f (n + 1) =
      ( ∑ i : ShihIndex (n + 1),
          ∑ k : Fin (n + 3), shihUpperBoundaryTerm X Y (n + 1) i k) +
        ∑ i : ShihIndex n,
          ∑ k : Fin (n + 2), shihLowerBoundaryTerm X Y n k i := by
  rw [Homotopy.nullHomotopicMap'_f
    (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) by simp)
    (show (ComplexShape.down ℕ).Rel (n + 1) n by simp)]
  simp only [explicitAlternatingShihOperator_apply,
    AlgebraicTopology.alternatingFaceMapComplex_obj_d]
  rw [shihComponent_comp_d, d_comp_shihComponent]
  simp only [Fintype.sum_prod_type]
  rw [show
    (∑ x : Fin (n + 3), ∑ y : ShihIndex (n + 1),
        shihUpperBoundaryTerm X Y (n + 1) y x) =
      ∑ y : ShihIndex (n + 1), ∑ x : Fin (n + 3),
        shihUpperBoundaryTerm X Y (n + 1) y x by
      exact Finset.sum_comm]
  abel

omit [HasZeroObject C]
    [HasFiniteCoproducts C]
    [(curriedTensor C).Additive]
    [∀ Z : C, ((curriedTensor C).obj Z).Additive]
    [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).obj Z)]
    [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).flip.obj Z)] in
set_option backward.isDefEq.respectTransparency false in
/-- A proof of the positive-face identity identifies the null-homotopic map
in every positive degree with the assembled diagonal boundary. -/
theorem explicitNullHomotopicMap_f_succ_eq_diagonal_sub_id
    (X Y : SimplicialObject C) (n : ℕ)
    (h : ShihPositiveFaceIdentity X Y n) :
    (Homotopy.nullHomotopicMap'
        (explicitAlternatingShihOperator X Y)).f (n + 1) =
      awShuffleDiagonalComponent X Y (n + 1) -
        𝟙 (X.obj (Opposite.op ⦋n + 1⦌) ⊗
          Y.obj (Opposite.op ⦋n + 1⦌)) := by
  rw [explicitNullHomotopicMap_f_succ]
  exact shihBoundary_sum_eq_awShuffle_sub_id_of_positiveFaces X Y n h

end AlgebraicTopology.EilenbergZilber
