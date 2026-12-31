/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryLocalGeneration

/-!
# The local generation conditions on the source and changed charts

The replacement of a perfect test has a strict presentation on a spectrum chart. The actual
augmentation of its pullback transports that presentation to the changed chart using the
restriction isomorphism and the two derived counits.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FiniteSupport

universe u
attribute [local instance] HasDerivedCategory.standard

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z} [SourceTheory.{u}]
    (L : EtalePullbackSystem O) (J : ∀ S : CommRingCat.{u}, AffineEtaleModuleSource O S)
    (C : ChartRestrictionSystem O) {D : ProperSpaceSituation.{u}} {B B' : FamilyTest D}
    (V : CochainComplex (Modules (familySpace D B)) ℤ)

private theorem on_representative (U : EtaleChart (familySpace D B))
    (h : localThick O U.scheme (DerivedCategory.Q.obj
      (applied (chartModuleRestriction (C.chart _ U)) V))) :
    OnChartBuilt C U (DerivedCategory.Q.obj V) := by
  intro P _ _ _ hP
  exact P.prop_of_iso (((chartModuleRestriction
    (C.chart _ U)).mapDerivedCategoryFactors.symm).app V)
    (h P hP)

variable (S : CommRingCat.{u}) (f : represented.obj (Spec S) ⟶ (familySpace D B).sheaf)
    (hf : IsRepresentablyEtale f)

local notation "W" => OrdinaryFamilyCharts.spectrum S f hf
local notation "U" => AffineSourceChart.chart W

/- A replacement of a perfect complex is affine perfect on a spectrum chart. -/
theorem strict_on_replacement {K : CochainComplex (Modules (familySpace D B)) ℤ}
    (s : V ⟶ K) [QuasiIso s] (h : IsSourcePerfect O L J C (DerivedCategory.Q.obj K)) :
    IsAffinePerfect (J S) (DerivedCategory.Q.obj (sectionsOn C V W)) := by
  obtain ⟨P, ⟨e⟩⟩ := perfect_on_spectrum L C K J h S f hf
  let F := restrictChart C W
  have hq := HomologicalComplex.quasiIso_map_of_preservesHomology s F
  exact ⟨P, ⟨asIso (DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map s)) ≪≫ e⟩⟩

/- An affine perfect complex on the chart is built from the structure module there. -/
theorem generated_on_spectrum (hv : IsAffinePerfect (J S) (DerivedCategory.Q.obj
    (sectionsOn C V W))) :
    OnChartBuilt C U (DerivedCategory.Q.obj V) := by
  obtain ⟨P, ⟨e⟩⟩ := hv
  apply on_representative
  intro Q _ _ _ hQ
  exact Q.prop_of_iso e.symm (strict_built (J S) P Q hQ)

variable (g : B' ⟶ B) (Q : PullbackSystem.{u})
    (Y : CochainComplex (Modules (familySpace D B')) ℤ)

local notation "R₀" => C.chart _ U
local notation "R₁" => C.chart _ (chart g U)
local notation "H" => L.ringed (projection g U)

include L in
/- The pullback of an affine perfect complex is built from the structure module. -/
theorem generated_on_change (hv : IsAffinePerfect (J S) (DerivedCategory.Q.obj (sectionsOn C V W)))
    (h : IsIso ((pullCounit Q (familyMap g)).app V))
    (a : applied (Q.module (familyMap g)).functor V ⟶ Y) [QuasiIso a] :
    OnChartBuilt C (chart g U) (DerivedCategory.Q.obj Y) := by
  let e := complexPullIso g C R₀ R₁ H (Q.module (familyMap g)) V
  let b := ((chartModuleRestriction R₁).mapHomologicalComplex (.up ℤ)).map a
  have hb : QuasiIso b := HomologicalComplex.quasiIso_map_of_preservesHomology a
    (chartModuleRestriction R₁)
  have hc := acyclic_on_chart g L C Q V U h
  exact on_representative C Y (chart g U)
    (inverse_built (J S) H (L.derived (projection g U)) hv hc (e.hom ≫ b))

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction
