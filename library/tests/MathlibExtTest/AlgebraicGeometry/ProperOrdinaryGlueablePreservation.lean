/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ProperOrdinaryGlueablePreservation

/-!
# Coefficient change on the ordinary glueable locus

The preservation theorem supplies the hypothesis under which a map of coefficient algebras acts on
the spaces of glueable simplices.
-/

set_option autoImplicit false

open WantedExt.AlgebraicGeometry.ProperOrdinaryRealizationWanted
open CategoryTheory AlgebraicGeometry
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomModels
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.ProperOrdinaryModuleRealization
open MathlibExt.AlgebraicGeometry.ProperOrdinaryGlueableRealization
open MathlibExt.AlgebraicGeometry.ProperOrdinaryCoefficientTransport
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

universe u
attribute [local instance] HasDerivedCategory.standard

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
    (L : EtalePullbackSystem O) (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
    (C : ChartRestrictionSystem O) (D : ProperSpaceSituation.{u}) (B : AffineProperFamily D)
    (SB : ScalarLinearitySource B.ring (affineProperProjection D B)) (UL : CochainLiftModel B.ring)
    (T : SmallPerfectTestModel O L J C SB UL) (F : DGFrame B.ring (oppositeCategory T.category))
    {N : ShuffleAlgebraFunctor B.ring} {S : AffineScalarSystem N} (P : StrictPerfectSystem N S)
    (Q : PullbackSystem.{u}) (FB : NativeFramePerfectTests O L J C D B SB UL T F)

/-- A coefficient transport induces a map between the spaces of glueable simplices. -/
noncomputable example {A A' : CommAlgCat.{u} B.ring} (f : A ⟶ A')
    (G : OrdinaryCoefficientGeometry O L J C D B SB UL T F (N := N) Q FB A)
    (G' : OrdinaryCoefficientGeometry O L J C D B SB UL T F (N := N) Q FB A')
    (R : OrdinaryModuleRealization O L J C D B SB UL T F Q FB A G)
    (R' : OrdinaryModuleRealization O L J C D B SB UL T F Q FB A' G')
    (H : OrdinaryCoefficientTransport O L J C D B SB UL T F Q FB f G G' R R')
    (M : ModuliSimplexModuleSources F P A) (M' : ModuliSimplexModuleSources F P A') :
    glueableSpace O L J C D B SB UL T F P Q FB A G R M ⟶
      glueableSpace O L J C D B SB UL T F P Q FB A' G' R' M' :=
  glueableCoefficientMap O L J C D B SB UL T F Q FB f G G' R R' M M'
    (native_glueable_coefficient_preservation O L J C D B SB UL T F P Q FB f G G' R R' H M M')
