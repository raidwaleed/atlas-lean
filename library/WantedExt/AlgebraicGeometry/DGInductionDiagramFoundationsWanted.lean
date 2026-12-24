/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.DGModuleBiproductMap
public import MathlibExt.CategoryTheory.DGInductionSplittingModels
public import MathlibExt.CategoryTheory.DGRestrictionIdentity
public import MathlibExt.CategoryTheory.DGModuleConeShiftModelsShiftMap
public import MathlibExt.CategoryTheory.DGModuleBarDiagramModels
public import MathlibExt.CategoryTheory.DGModuleBiproductLift
public import MathlibExt.CategoryTheory.DGCoherentIndexModels
public import MathlibExt.AlgebraicGeometry.DGModuleBiproductDesc
public import MathlibExt.CategoryTheory.DGRestrictionComposition

/-!
# Wanted actual induction coherence and whole-diagram bar constructions

All objects, units, bar paths, representable maps and higher category
cells have fixed native formulas. These are shared construction requests;
none returns a glued CY nondegeneracy assertion.

References: Brav--Dyckerhoff, arXiv:1606.00619v1, §§2/4/6;
Keller, Deriving DG categories, §6; Bousfield--Kan, XII.
-/

namespace WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

open CategoryTheory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.CategoryTheory.DGCalabiYauMapModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open MathlibExt.CategoryTheory.DGInductionCoherenceModels
open MathlibExt.CategoryTheory.DGModuleBiproductModels
open MathlibExt.CategoryTheory.DGInductionSplittingModels
open MathlibExt.CategoryTheory.DGMoritaCospanModels
open MathlibExt.CategoryTheory.DGModuleBarDiagramModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels
open MathlibExt.CategoryTheory.DGCoherentIndexModels

universe u

/-- Compatibility name for the identity restriction of right DG modules. -/
@[deprecated MathlibExt.CategoryTheory.DGRestrictionIdentity.dg_restriction_identity
  (since := "2026-12-04")]
public noncomputable abbrev dg_restriction_identity (k : Type u) [Field k] (A : DGCat k)
    (T : EnvelopingMap (𝟙 A)) (R : RestrictionModel T.functor) :
    RestrictionIdentityModel A T R :=
  MathlibExt.CategoryTheory.DGRestrictionIdentity.dg_restriction_identity k A T R


/-- Left duality splits actual finite module biproducts through the same source inclusions. -/
def_wanted dg_module_dual_biproduct (k : Type u) [Field k] (C : DGCat k)
    (M N : DGDerivedModules k (enveloping C C)) (P : CofibrantBiproductModel M N)
    (DM : ModuleLeftDualModel C M) (DN : ModuleLeftDualModel C N)
    (DP : ModuleLeftDualModel C (⟨P.module, P.cofibrant⟩)) : ModuleDualBiproductModel M N P DM DN DP

end WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted
