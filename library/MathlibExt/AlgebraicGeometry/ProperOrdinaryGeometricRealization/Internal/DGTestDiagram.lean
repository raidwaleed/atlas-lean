/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGWeightedAction
public import MathlibExt.CategoryTheory.DGPerfectExtension.CellRealization

/-!
# Test diagrams associated to an enriched functor

For a diagram `V` the module `realization V Z` associated to `Z` has components `Hom(V i, Z)`
with their actual differentials. The universal legs for a representable weight then recover
`V` on all homogeneous arrows, including those which are not closed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Diagram

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open MathlibExt.DGPerfectExtension (realization realize realize_app)
open CochainComplex CochainComplex.HomComplex

universe v u t

variable {k : Type v} [CommRing k] {I : Type t} {W : DGCat k}
    {C : Type u} [DGCategory k C] (V : EnrichedFunctor (Cochains k) W C) (r : I → W)

/- The module `realization V Z` of maps from the diagram `V` to `Z` acts by precomposition. -/
theorem acts (Z : C) {i j : W} {n : ℤ} (a : DGHom k n i j) :
    (realization V Z).toEnrichedFunctor.dgMap n (X := op j) (Y := op i) a =
      dgPrecomp k Z n (V.dgMap n a) := by
  change ((EnrichedFunctor.op (V := Cochains k) V).comp (Cochains k) (dgRepresentable k Z)).dgMap
    n (X := op j) (Y := op i) a = _
  rw [EnrichedFunctor.comp_dgMap, EnrichedFunctor.op_dgMap]
  exact dgRepresentable_dgMap k Z _

/- The identity DG functor of `C`. -/
abbrev incl (k : Type v) [CommRing k] (C : Type u) [DGCategory k C] :=
  EnrichedFunctor.id (Cochains k) C

/- The test data given by the diagram `V` and its objects `V.obj (r i)`. -/
def tests : Tests (incl k C) (realize V) r (fun i => V.obj (r i)) :=
  testsOfValues _ _ _ _ (fun _ _ => rfl) (fun _ _ _ b i => by
    rw [realize_app, incl, EnrichedFunctor.id_dgMap]
    rfl)

/- The identity of `C` satisfies `DenseTests` for the objects `V.obj (r i)`. -/
theorem dense : DenseTests (incl k C) (fun i => V.obj (r i)) where
  full _ _ _ a := ⟨a, EnrichedFunctor.id_dgMap a⟩
  split i := ⟨V.obj (r i), dgId k _, dgId k _, dgId_dgComp _ _⟩

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Diagram
