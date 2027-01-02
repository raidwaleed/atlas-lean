/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
import MathlibExt.AlgebraicGeometry.AffineCoefficientModules
import MathlibExt.AlgebraicGeometry.EtaleCoefficientTestMate
import MathlibExt.AlgebraicGeometry.OrdinaryVertexCoefficientUnits

/-!
# Coefficient maps for the classical complexes comparison

Combine the affine tilde comparison with the ordinary vertex unit and the étale
adjunction mate of its tilde map.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence
open MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open scoped Simplicial

universe u

open MathlibExt.AlgebraicGeometry.AffineCoefficientModules in
/-- Construct the coefficient maps with their actual module unit and all-test étale adjunction mates. -/
def classical_coefficient_map_system (k : Type u) [CommRing k]
    (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N)
    (R : DGFrame k (oppositeCategory (scalarCategory k))) (r : ScalarFramePoint R)
    (P : StrictPerfectSystem N S) (O : ∀ X : Scheme.{u}, EtaleStructureSource X)
    (L : EtalePullbackSystem O) (Z : OrdinaryComplexSourceSystem r P O L) :
  CoefficientMapSystem Z where
  tilde φ := by
    let f := CommRingCat.ofHom φ.hom.toRingHom
    refine ⟨pullbackTildeIso f, ?_⟩
    intro M x
    let N := (ModuleCat.extendScalars f.hom).obj M
    have e := congrArg (fun t => (ModuleCat.Hom.hom t) x) (pullbackTildeIso_unit f M)
    change (((pullbackTildeIso f).hom.app M).app ⊤)
      ((globalPullbackUnit (Spec.map f) ((tilde.functor _).obj M)) ((tilde.isoTop M).hom.hom x)) =
      (tilde.isoTop N).hom.hom ((ModuleCat.ExtendRestrictScalarsAdj.Unit.map f.hom).hom x) at e
    rw [e]
    exact Iso.hom_inv_id_apply (tilde.isoTop N) _
  ordinary {A B} f E := MathlibExt.AlgebraicGeometry.OrdinaryVertexCoefficientUnits.ordinary
    S f (Z.module A) (Z.module B) r P E
  etale {A B} _ _ := MathlibExt.AlgebraicGeometry.EtaleCoefficientTestMate.etale
    L (Z.etale A) (Z.etale B) _
