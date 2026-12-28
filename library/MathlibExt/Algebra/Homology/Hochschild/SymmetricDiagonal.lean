/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.Hochschild.SymmetricCoefficients
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricDiagonal.Raw
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShuffleUnit
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShuffleChainPairing
public import MathlibExt.Algebra.Category.ModuleCat.Monoidal.Universe
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# The coefficient diagonal and Hochschild shuffle pairing

Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module. In equal
simplicial degree n, the diagonal sends (a₀ ⊗ a) ⊗ (m ⊗ b) to (a₀.down • m) ⊗ (i ↦ aᵢbᵢ). It
commutes with each coefficient-bar face. Composing its alternating-face chain map with the
signed Eilenberg–Zilber shuffle gives a pairing Cₚ(ULift A) ⊗ Cᵩ(M) → Cₚ₊ᵩ(M).

For commutative Hochschild diagonals, see J.-L. Loday, Cyclic Homology, 2nd ed., §§4.2.1–4.2.2
and 4.2.10.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct Simplicial MonoidalCategory BigOperators ModuleCat.UniverseTensor

universe u v w

namespace ModuleCat.Algebra.Hochschild.Symmetric

attribute [local instance] ModuleCat.Algebra.Hochschild.uliftSMulCommClass

variable (k : Type u) (A : Type v) (M : Type w) [CommRing k] [CommRing A]
  [Algebra k A] [AddCommGroup M] [Module k M] [Module A M]
  [IsScalarTower k A M]

/-- The signed coefficient Hochschild chain pairing.

For a commutative ring k, a commutative k-algebra A and a compatible A-module M, the
Eilenberg–Zilber shuffle followed by the diagonal gives a chain pairing Cₚ(ULift A) ⊗ Cᵩ(M) →
Cₚ₊ᵩ(M). The shuffle uses integer permutation signs. -/
def pairing :
  letI : MonoidalCategoryStruct (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.tensorStructure.{u, max v w} (R := k)
  letI : MonoidalCategory (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalCategory.{u, max v w} (R := k)
  letI : MonoidalPreadditive (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{u, max v w} (R := k)
  letI : MonoidalLinear k (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalLinear.{u, max v w} (R := k)

  HomologicalComplex.ChainGradedPairing
    (chainComplex k A (ULift.{w} A)) (chainComplex k A M) (chainComplex k A M) := by
  letI : MonoidalCategoryStruct (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.tensorStructure.{u, max v w} (R := k)
  letI : MonoidalCategory (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalCategory.{u, max v w} (R := k)
  letI : MonoidalPreadditive (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{u, max v w} (R := k)
  letI : MonoidalLinear k (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalLinear.{u, max v w} (R := k)
  exact HomologicalComplex.tensorHom
      (chainComplexIso k A (ULift.{w} A)).hom
      (chainComplexIso k A M).hom ≫
    AlgebraicTopology.EilenbergZilber.alternatingPairing (coefficientBar k A (ULift.{w} A))
        (coefficientBar k A M) ≫
      diagonalChainMap k A M


section PairingComponents

/-- The shuffle-and-diagonal formula for one coefficient pairing component.

For a commutative ring k, a commutative k-algebra A and a compatible A-module M, the (p,q)
component first uses the two coefficient-bar chain isomorphisms, then shuffleBidegree(p,q),
then diagonalComponent(p+q). -/
theorem pairing_pair (p q : ℕ) :
  letI : MonoidalCategoryStruct (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.tensorStructure.{u, max v w} (R := k)
  letI : MonoidalCategory (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalCategory.{u, max v w} (R := k)
  letI : MonoidalPreadditive (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{u, max v w} (R := k)
  letI : MonoidalLinear k (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalLinear.{u, max v w} (R := k)

  (pairing.{u, v, w} k A M).pair p q =
    (((chainComplexIso.{u, v, max v w} k A (ULift.{w} A)).hom.f p) ⊗ₘ
      ((chainComplexIso.{u, v, w} k A M).hom.f q)) ≫
    AlgebraicTopology.EilenbergZilber.shuffleBidegree
      (C := ModuleCat.{max u v w} k)
      (coefficientBar.{u, v, max v w} k A (ULift.{w} A)) (coefficientBar.{u, v, w} k A M) p q ≫
    diagonalComponent.{u, v, w} k A M (p + q) := by
  letI : MonoidalCategoryStruct (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.tensorStructure.{u, max v w} (R := k)
  letI : MonoidalCategory (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalCategory.{u, max v w} (R := k)
  letI : MonoidalPreadditive (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{u, max v w} (R := k)
  letI : MonoidalLinear k (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalLinear.{u, max v w} (R := k)

  let X : SimplicialObject (ModuleCat.{max u v w} k) :=
    coefficientBar.{u, v, max v w} k A (ULift.{w} A)
  let Y : SimplicialObject (ModuleCat.{max u v w} k) :=
    coefficientBar.{u, v, w} k A M
  let K : ChainComplex (ModuleCat.{max u v w} k) ℕ :=
    chainComplex.{u, v, max v w} k A (ULift.{w} A)
  let L : ChainComplex (ModuleCat.{max u v w} k) ℕ :=
    chainComplex.{u, v, w} k A M
  let f := (chainComplexIso.{u, v, max v w} k A (ULift.{w} A)).hom
  let g := (chainComplexIso.{u, v, w} k A M).hom
  let N := AlgebraicTopology.EilenbergZilber.alternatingPairing
    (C := ModuleCat.{max u v w} k) X Y
  let D := diagonalChainMap.{u, v, w} k A M
  let P : HomologicalComplex.ChainGradedPairing K L
      ((AlgebraicTopology.alternatingFaceMapComplex
        (ModuleCat.{max u v w} k)).obj (X ⊗ Y)) :=
    HomologicalComplex.tensorHom f g ≫ N
  have hDefinition : pairing.{u, v, w} k A M = P.postcomp D := by
    change HomologicalComplex.tensorHom f g ≫ N ≫ D =
      (HomologicalComplex.tensorHom f g ≫ N) ≫ D
    exact (Category.assoc _ _ _).symm
  have hPre : (f.f p ⊗ₘ g.f q) ≫ N.pair p q = P.pair p q := by
    have h := HomologicalComplex.ChainGradedPairing.pair_naturality
      P N f g (𝟙 _)
      (show HomologicalComplex.tensorHom f g ≫ N = P ≫ 𝟙 _ from
        (Category.comp_id P).symm) p q
    simpa only [HomologicalComplex.id_f, Category.comp_id] using h
  calc
    (pairing.{u, v, w} k A M).pair p q = (P.postcomp D).pair p q :=
      congrArg (fun Q : HomologicalComplex.ChainGradedPairing K L L => Q.pair p q) hDefinition
    _ = P.pair p q ≫ D.f (p + q) :=
      HomologicalComplex.ChainGradedPairing.pair_postcomp P D p q
    _ = (f.f p ⊗ₘ g.f q) ≫ N.pair p q ≫ D.f (p + q) := by
      rw [← hPre, Category.assoc]
    _ = _ := by
      rw [AlgebraicTopology.EilenbergZilber.alternatingPairing_pair
        (C := ModuleCat.{max u v w} k) X Y p q]
      simp only [Category.assoc,
        AlgebraicTopology.EilenbergZilber.ιTensorObj_comp_shuffleComponent_assoc,
        AlgebraicTopology.alternatingFaceMapComplex_obj_X, eqToHom_refl,
        Category.id_comp]
      rfl

/-- The coefficient pairing in bidegree zero retains the head action.

For a commutative ring k, a commutative k-algebra A and a compatible A-module M, two empty
words with heads a₀ and m pair to (a₀.down • m) ⊗ the empty tensor word. -/
theorem pairing_pair_zero_zero_tprod (a0 : ULift.{w} A) (m : M)
    (a b : Fin 0 → A) :
  letI : MonoidalCategoryStruct (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.tensorStructure.{u, max v w} (R := k)
  letI : MonoidalCategory (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalCategory.{u, max v w} (R := k)
  letI : MonoidalPreadditive (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{u, max v w} (R := k)
  letI : MonoidalLinear k (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalLinear.{u, max v w} (R := k)

  ((pairing.{u, v, w} k A M).pair 0 0).hom
      ((a0 ⊗ₜ[k] PiTensorProduct.tprod k a) ⊗ₜ[k]
        (m ⊗ₜ[k] PiTensorProduct.tprod k b)) =
    (a0.down • m) ⊗ₜ[k] PiTensorProduct.tprod k (fun i => a i * b i) := by
  letI : MonoidalCategoryStruct (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.tensorStructure.{u, max v w} (R := k)
  letI : MonoidalCategory (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalCategory.{u, max v w} (R := k)
  letI : MonoidalPreadditive (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{u, max v w} (R := k)
  letI : MonoidalLinear k (ModuleCat.{max u v w} k) :=
    ModuleCat.UniverseTensor.monoidalLinear.{u, max v w} (R := k)

  have hl : (AlgebraicTopology.EilenbergZilber.Shuffle.rightUnitShuffle 0).leftHom =
      𝟙 ⦋0⦌ :=
    SimplexCategory.hom_zero_zero _
  have hr : (AlgebraicTopology.EilenbergZilber.Shuffle.rightUnitShuffle 0).rightHom =
      𝟙 ⦋0⦌ :=
    SimplexCategory.hom_zero_zero _
  have hmX : (coefficientBar.{u, v, max v w} k A (ULift.{w} A)).map (𝟙 ⦋0⦌).op =
      𝟙 ((coefficientBar.{u, v, max v w} k A (ULift.{w} A)).obj (Opposite.op ⦋0⦌)) := by
    rw [op_id]
    exact (coefficientBar.{u, v, max v w} k A (ULift.{w} A)).map_id _
  have hmY : (coefficientBar.{u, v, w} k A M).map (𝟙 ⦋0⦌).op =
      𝟙 ((coefficientBar.{u, v, w} k A M).obj (Opposite.op ⦋0⦌)) := by
    rw [op_id]
    exact (coefficientBar.{u, v, w} k A M).map_id _
  have hcomp : (pairing.{u, v, w} k A M).pair 0 0 = ModuleCat.ofHom (diagonalRaw.{u, v, w} k A M 0)
      := by
    rw [pairing_pair.{u, v, w} k A M,
      AlgebraicTopology.EilenbergZilber.shuffleBidegree_right_zero_eq_summand
        (C := ModuleCat.{max u v w} k)
        (coefficientBar.{u, v, max v w} k A (ULift.{w} A))
        (coefficientBar.{u, v, w} k A M) 0]
    change ((coefficientBarObjIso.{u, v, max v w} k A (ULift.{w} A) 0).inv ⊗ₘ
        (coefficientBarObjIso.{u, v, w} k A M 0).inv) ≫
      (AlgebraicTopology.EilenbergZilber.shuffleSignZ
        (AlgebraicTopology.EilenbergZilber.Shuffle.rightUnitShuffle 0) •
        ((coefficientBar.{u, v, max v w} k A (ULift.{w} A)).map
            (AlgebraicTopology.EilenbergZilber.Shuffle.rightUnitShuffle 0).leftHom.op ⊗ₘ
          (coefficientBar.{u, v, w} k A M).map
            (AlgebraicTopology.EilenbergZilber.Shuffle.rightUnitShuffle 0).rightHom.op)) ≫
      (((coefficientBarObjIso.{u, v, max v w} k A (ULift.{w} A) 0).hom ⊗ₘ
        (coefficientBarObjIso.{u, v, w} k A M 0).hom) ≫
          ModuleCat.ofHom (diagonalRaw.{u, v, w} k A M 0)) = _
    rw [AlgebraicTopology.EilenbergZilber.Shuffle.rightUnitShuffle_sign,
      hl, hr, hmX, hmY, one_smul, MonoidalCategory.id_tensorHom_id, Category.id_comp]
    rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [Iso.inv_hom_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]
    rfl
  rw [hcomp]
  change diagonalRaw.{u, v, w} k A M 0
    ((a0 ⊗ₜ[k] PiTensorProduct.tprod k a) ⊗ₜ[k]
      (m ⊗ₜ[k] PiTensorProduct.tprod k b)) = _
  exact diagonalRaw_tprod.{u, v, w} k A M 0 a0 m a b

end PairingComponents

end ModuleCat.Algebra.Hochschild.Symmetric
