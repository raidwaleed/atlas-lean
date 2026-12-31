/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney.ChainMap
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ChainMap
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShihGapOneSurvivor

/-!
# The degreewise Alexander--Whitney/shuffle composite

This file identifies the component of the alternating Alexander--Whitney map
followed by the shuffle map with the explicit diagonal shuffle sum.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial SimplexCategory
open scoped MonoidalCategory

universe v u

namespace AlgebraicTopology.EilenbergZilber

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private theorem tensorEqToHom_eq_map_tensor_map (X Y : SimplicialObject C)
    {m n : ℕ} (h : m = n) :
    (eqToHom (congrArg
      (fun k => X.obj (Opposite.op (SimplexCategory.mk k)) ⊗
        Y.obj (Opposite.op (SimplexCategory.mk k))) h) :
      (X.obj (Opposite.op (SimplexCategory.mk m)) ⊗
        Y.obj (Opposite.op (SimplexCategory.mk m))) ⟶
      (X.obj (Opposite.op (SimplexCategory.mk n)) ⊗
        Y.obj (Opposite.op (SimplexCategory.mk n)))) =
      X.map (eqToHom (congrArg SimplexCategory.mk h.symm)).op ⊗ₘ
        Y.map (eqToHom (congrArg SimplexCategory.mk h.symm)).op := by
  subst n
  simp

variable [Preadditive C] [HasFiniteCoproducts C]
  [(curriedTensor C).Additive]
  [∀ Z : C, ((curriedTensor C).obj Z).Additive]

set_option backward.isDefEq.respectTransparency.types false in
/-- The degree-`n` component of `AlexanderWhitney.alternatingMap ≫
alternatingMap` is the explicit diagonal shuffle sum. -/
theorem alternatingMap_comp_f_eq_awShuffleDiagonalComponent
    (X Y : SimplicialObject C) (n : ℕ) :
    (AlexanderWhitney.alternatingMap X Y ≫ alternatingMap X Y).f n =
      awShuffleDiagonalComponent X Y n := by
  simp only [HomologicalComplex.comp_f, AlexanderWhitney.alternatingMap_f,
    alternatingMap_f, AlgebraicTopology.alternatingFaceMapComplex_obj_X,
    Monoidal.tensorObj_obj]
  rw [AlexanderWhitney.alternatingComponent_eq_sum]
  rw [Preadditive.sum_comp]
  unfold awShuffleDiagonalComponent
  apply Finset.sum_congr rfl
  intro p _
  have hι := ιTensorObj_comp_shuffleComponent X Y (p : ℕ) (n - (p : ℕ)) n
    (by omega)
  refine (Category.assoc
    (AlexanderWhitney.frontFace X (show (p : ℕ) + (n - (p : ℕ)) = n by omega) ⊗ₘ
      AlexanderWhitney.backFace Y (show (p : ℕ) + (n - (p : ℕ)) = n by omega))
    (HomologicalComplex.ιTensorObj
      ((alternatingFaceMapComplex C).obj X)
      ((alternatingFaceMapComplex C).obj Y)
      (p : ℕ) (n - (p : ℕ)) n (by omega))
    (shuffleComponent X Y n)).trans ?_
  rw [hι]
  unfold shuffleBidegree
  simp only [Preadditive.comp_sum, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro s _
  unfold awShuffleDiagonalSummand awShuffleLeftHom awShuffleRightHom
    shuffleSummand AlexanderWhitney.frontFace AlexanderWhitney.backFace
  let hr : (p : ℕ) + (n - (p : ℕ)) = n := by omega
  let e :
      (X.obj (Opposite.op (SimplexCategory.mk ((p : ℕ) + (n - (p : ℕ))))) ⊗
        Y.obj (Opposite.op (SimplexCategory.mk ((p : ℕ) + (n - (p : ℕ)))))) ⟶
      (X.obj (Opposite.op (SimplexCategory.mk n)) ⊗
        Y.obj (Opposite.op (SimplexCategory.mk n))) :=
    eqToHom (congrArg
      (fun k => X.obj (Opposite.op (SimplexCategory.mk k)) ⊗
        Y.obj (Opposite.op (SimplexCategory.mk k))) hr)
  let c : SimplexCategory.mk n ⟶
      SimplexCategory.mk ((p : ℕ) + (n - (p : ℕ))) :=
    eqToHom (congrArg SimplexCategory.mk hr.symm)
  have he : e = X.map c.op ⊗ₘ Y.map c.op :=
    tensorEqToHom_eq_map_tensor_map X Y hr
  change
    (X.map (AlexanderWhitney.frontInclusion (p : ℕ) (n - (p : ℕ)) n
          (by omega)).op ⊗ₘ
        Y.map (AlexanderWhitney.backInclusion (p : ℕ) (n - (p : ℕ)) n
          (by omega)).op) ≫
      ((shuffleSignZ s • (X.map s.leftHom.op ⊗ₘ Y.map s.rightHom.op)) ≫ e) = _
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  rw [MonoidalCategory.tensorHom_comp_tensorHom, he,
    MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [← X.map_comp, ← Y.map_comp]
  congr

end AlgebraicTopology.EilenbergZilber
