/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ClassicalScalarFrameEdgeMaps

/-!
# Tests for scalar frame edge maps
-/

open CategoryTheory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels
open MathlibExt.AlgebraicGeometry.DerivedGlobalSectionBaseChange
open scoped Simplicial

universe u

variable (k : Type u) [CommRing k] (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N)
  (R : DGFrame k (oppositeCategory (scalarCategory k))) (r : ScalarFramePoint R)
  (I : ScalarFrameInterval r) (P : StrictPerfectSystem N S) (A : CommAlgCat.{u} k)

-- Converting the native module map back to a cycle recovers the original interval image.
example {x y : ((underivedModuliFunctor R P).obj A) _⦋0⦌} (e : SSet.Edge x y) :
    HEq ((DGFunctor.homEquivDGCycles k _ _)
      (nativeEdgeModuleMap (classical_scalar_frame_edge_maps k N S R r I P A) e)).val
      (frameEdgeModuleImage I P A e.edge) := by
  unfold nativeEdgeModuleMap closedModuleMap
  rw [Equiv.apply_symm_apply]
  exact (classical_scalar_frame_edge_maps k N S R r I P A).normalized e

-- The constant edge uses the image of the degenerate simplex at its vertex.
example (x : ((underivedModuliFunctor R P).obj A) _⦋0⦌) :
    HEq ((classical_scalar_frame_edge_maps k N S R r I P A).map (SSet.Edge.id x))
      (frameEdgeModuleImage I P A (((underivedModuliFunctor R P).obj A).σ 0 x)) :=
  (classical_scalar_frame_edge_maps k N S R r I P A).normalized (SSet.Edge.id x)
