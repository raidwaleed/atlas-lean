/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShihExplicitOperator
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShihGapOneSurvivor
import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShuffleUnit
import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney.Coherence

/-!
# Degree-zero boundary of the explicit Shih operator

This file proves the degree-zero endpoint needed to combine the positive-degree
Shih boundary calculation with the generic homotopy packaging.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial SimplexCategory
open scoped MonoidalCategory

universe v u

namespace AlgebraicTopology.EilenbergZilber

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The explicit Shih homotopy has zero boundary component in degree zero. -/
theorem explicitNullHomotopicMap_f_zero (X Y : SimplicialObject C) :
    (Homotopy.nullHomotopicMap'
        (explicitAlternatingShihOperator X Y)).f 0 = 0 := by
  change (Homotopy.nullHomotopicMap'
    (fun i j hij => explicitAlternatingShihOperator X Y i j hij)).f 0 = 0
  rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left
    (show (ComplexShape.down ℕ).Rel 1 0 by simp)]
  · rw [explicitAlternatingShihOperator_apply]
    rw [show shihComponent X Y 0 = 0 by
        unfold shihComponent
        exact Finset.sum_eq_zero fun i _ => Fin.elim0 i.p]
    change (0 : ((alternatingFaceMapComplex C).obj (X ⊗ Y)).X 0 ⟶
      ((alternatingFaceMapComplex C).obj (X ⊗ Y)).X 1) ≫
        ((alternatingFaceMapComplex C).obj (X ⊗ Y)).d 1 0 = 0
    simp only [zero_comp]
  · intro l hl
    simp at hl

private theorem backInclusion_zero_left (n : ℕ) :
    AlexanderWhitney.backInclusion 0 n n (Nat.zero_add n) = 𝟙 ⦋n⦌ := by
  ext i
  exact (AlexanderWhitney.backInclusion_toOrderHom 0 n n (Nat.zero_add n) i).trans
    (Nat.add_zero i.val)

/-- In degree zero the unique Alexander--Whitney/shuffle diagonal summand is
the identity. -/
theorem awShuffleDiagonalComponent_zero (X Y : SimplicialObject C) :
    awShuffleDiagonalComponent X Y 0 =
      𝟙 (X.obj (Opposite.op (SimplexCategory.mk 0)) ⊗
        Y.obj (Opposite.op (SimplexCategory.mk 0))) := by
  let _ : Unique (Shuffle 0 0) :=
    { default := Shuffle.leftUnitShuffle 0
      uniq := fun s => Shuffle.eq_leftUnitShuffle s }
  unfold awShuffleDiagonalComponent
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero]
  rw [Fintype.sum_unique]
  rw [Shuffle.eq_leftUnitShuffle (q := 0) (default : Shuffle 0 0)]
  simp [awShuffleDiagonalSummand, awShuffleLeftHom, awShuffleRightHom,
    AlexanderWhitney.frontInclusion_zero_right,
    backInclusion_zero_left]

/-- The degree-zero boundary is the diagonal Alexander--Whitney/shuffle
component minus the identity, matching the positive-degree assembly theorem. -/
theorem explicitNullHomotopicMap_f_zero_eq_diagonal_sub_id
    (X Y : SimplicialObject C) :
    (Homotopy.nullHomotopicMap'
        (explicitAlternatingShihOperator X Y)).f 0 =
      awShuffleDiagonalComponent X Y 0 -
        𝟙 (X.obj (Opposite.op (SimplexCategory.mk 0)) ⊗
          Y.obj (Opposite.op (SimplexCategory.mk 0))) := by
  rw [explicitNullHomotopicMap_f_zero, awShuffleDiagonalComponent_zero,
    sub_self]
  rfl

end AlgebraicTopology.EilenbergZilber
