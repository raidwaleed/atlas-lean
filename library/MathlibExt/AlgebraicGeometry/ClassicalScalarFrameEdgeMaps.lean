/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels

/-!
# Module maps from scalar frame edges

An edge sends the closed interval arrow to a closed arrow, as does the realization
in the category of modules. The two face equalities identify its source and target
with the modules of the prescribed vertices.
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
open scoped Simplicial

universe u

/-- Transport only the native endpoint equalities of every edge's actual interval image. -/
public noncomputable def classical_scalar_frame_edge_maps (k : Type u) [CommRing k]
    (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N)
    (R : DGFrame k (oppositeCategory (scalarCategory k))) (r : ScalarFramePoint R)
    (I : ScalarFrameInterval r) (P : StrictPerfectSystem N S) (A : CommAlgCat.{u} k) :
    ScalarFrameEdgeMaps I P A := by
  let X := (underivedModuliFunctor R P).obj A
  have closed (s : X _⦋1⦌) : dgDifferential k 0 (frameEdgeModuleImage I P A s) = 0 := by
    unfold frameEdgeModuleImage
    apply EnrichedFunctor.dgDifferential_dgMap_eq_zero
    exact s.dgDifferential_dgMap_eq_zero I.closed
  let image {x y : X _⦋0⦌} (s : X _⦋1⦌) (hs : X.δ 1 s = x) (ht : X.δ 0 s = y) :
      { f : DGHom k 0 (vertexModule r P A x) (vertexModule r P A y) //
        dgDifferential k 0 f = 0 ∧ HEq f (frameEdgeModuleImage I P A s) } := by
    rw [SimplicialObject.δ_def, SimplexCategory.δ_one_eq_const] at hs
    rw [SimplicialObject.δ_def, SimplexCategory.δ_zero_eq_const] at ht
    subst x y
    exact ⟨frameEdgeModuleImage I P A s, closed s, HEq.rfl⟩
  exact {
    map := fun e => (image e.edge e.src_eq e.tgt_eq).val
    closed := fun e => (image e.edge e.src_eq e.tgt_eq).property.1
    normalized := fun e => (image e.edge e.src_eq e.tgt_eq).property.2 }
