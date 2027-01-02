/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.DoldKan.HomotopyNaturality
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate

/-!
# Naturality of the normalization projection homotopy

The homotopy from the normalization projection to the identity on simplicial-set
chains commutes componentwise with the map induced by a map of simplicial sets.
The comparison uses `AlgebraicTopology.DoldKan.homotopyPInftyToId_hom_naturality`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Simplicial

universe w v u

namespace SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  {X Y : SSet.{w}} (f : X ⟶ Y) (R : C)

set_option backward.isDefEq.respectTransparency false in
/-- The Dold--Kan homotopy used by normalized simplicial-set chains is natural
in the simplicial set, on every homotopy component. -/
theorem normalizationProjectionHomotopy_hom_naturality (n m : ℕ) :
    (X.homotopyEquivNormalizedChainComplex R).homotopyHomInvId.hom n m ≫
        (chainComplexMap f R).f m =
      (chainComplexMap f R).f n ≫
        (Y.homotopyEquivNormalizedChainComplex R).homotopyHomInvId.hom n m := by
  simp only [homotopyEquivNormalizedChainComplex,
    SimplicialObject.Splitting.homotopyEquivNondegComplex,
    Homotopy.trans_hom, Homotopy.ofEq_hom, Pi.zero_apply, zero_add]
  change
    (AlgebraicTopology.DoldKan.homotopyPInftyToId
      (((SimplicialObject.whiskering _ _).obj (sigmaConst.obj R)).obj X)).hom n m ≫
        (((SimplicialObject.whiskering _ _).obj (sigmaConst.obj R)).map f).app
          (Opposite.op ⦋m⦌) =
      (((SimplicialObject.whiskering _ _).obj (sigmaConst.obj R)).map f).app
          (Opposite.op ⦋n⦌) ≫
        (AlgebraicTopology.DoldKan.homotopyPInftyToId
          (((SimplicialObject.whiskering _ _).obj (sigmaConst.obj R)).obj Y)).hom n m
  exact AlgebraicTopology.DoldKan.homotopyPInftyToId_hom_naturality
    n m (((SimplicialObject.whiskering _ _).obj (sigmaConst.obj R)).map f)

end SSet
