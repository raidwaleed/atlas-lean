/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SpaceChartRestrictionSite
import MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

/-!
# Exact restriction to all étale charts of a space

Given an étale structure source on every scheme and a source theory for spaces, we construct
the restriction of modules to every étale chart of every source space. On the underlying
presheaves of abelian groups, restriction is precomposition.
It preserves finite limits there. For finite colimits, cover lifting ensures that the
restricted sheafification unit is locally bijective, so restriction commutes with
sheafification.
The module structure comes from the identity on the sections of each test scheme.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.ProperComplexFamilySources
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources

universe u

noncomputable section

namespace MathlibExt.AlgebraicGeometry.SpaceChartRestrictionSystem

-- Every diagram in the reflective subcategory is the reflection of its inclusion.
-- Apply preservesColimit_of_preserves_colimit_cocone to that lifted diagram.
private lemma preserves_after_reflection {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {L : A ⥤ B} {I : B ⥤ A} (adj : L ⊣ I) [IsIso adj.counit] [HasFiniteColimits A]
    (G : B ⥤ C) [PreservesFiniteColimits (L ⋙ G)] : PreservesFiniteColimits G where
  preservesFiniteColimits J _ _ := by
    constructor
    intro D
    have := adj.isLeftAdjoint
    have hc := colimit.isColimit (D ⋙ I)
    have : PreservesColimit ((D ⋙ I) ⋙ L) G :=
      preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves L hc)
        (isColimitOfPreserves (L ⋙ G) hc)
    exact preservesColimit_of_iso_diagram G
      (Functor.associator D I L ≪≫ Functor.isoWhiskerLeft D (asIso adj.counit) ≪≫ D.rightUnitor)

variable {C D : Type*} [Category* C] [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

-- PresheafOfModules.sheafificationCompToSheaf identifies the underlying additive
-- sheaf of the reflected module with the reflection of its additive presheaf.
private lemma forget_colimits (S : Sheaf J RingCat.{u})
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] :
    PreservesFiniteColimits (SheafOfModules.toSheaf.{u} S) := by
  have : PreservesFiniteColimits (PresheafOfModules.sheafification.{u} (𝟙 S.obj) ⋙
      SheafOfModules.toSheaf S) :=
    preservesFiniteColimits_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf (𝟙 S.obj)).symm
  exact preserves_after_reflection
    (PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)) _

variable (F : C ⥤ D) [F.IsContinuous J K]

private lemma restrict_colimits [F.IsCocontinuous J K]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}] :
    PreservesFiniteColimits (F.sheafPushforwardContinuous AddCommGrpCat.{u} J K) := by
  let W := (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj F.op
  let G := F.sheafPushforwardContinuous AddCommGrpCat.{u} J K
  let L := presheafToSheaf K AddCommGrpCat.{u}
  let L' := presheafToSheaf J AddCommGrpCat.{u}
  -- Restrict the unit on D and sheafify on C. Cocontinuity transports the two
  -- local conditions even when pointwise right Kan extensions are unavailable.
  let t := Functor.whiskerRight (toSheafification K AddCommGrpCat.{u}) (W ⋙ L')
  have : IsIso t := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro P
    change IsIso (L'.map (Functor.whiskerLeft F.op (toSheafify K P)))
    rw [← J.W_iff, J.W_iff_isLocallyBijective]
    exact ⟨Presheaf.isLocallyInjective_whisker J K F _,
      Presheaf.isLocallySurjective_whisker J K F _⟩
  have e : W ⋙ L' ≅ L ⋙ G :=
    asIso t ≪≫ Functor.isoWhiskerLeft (L ⋙ G) (sheafificationNatIso J _).symm
  have : PreservesFiniteColimits (L ⋙ G) := preservesFiniteColimits_of_natIso e
  exact preserves_after_reflection (sheafificationAdjunction K _) G

variable {F} {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)

private lemma pushforward_limits : PreservesFiniteLimits (SheafOfModules.pushforward.{u} φ) := by
  let G := SheafOfModules.toSheaf.{u} S ⋙ sheafToPresheaf _ _
  have : PreservesFiniteLimits (SheafOfModules.pushforward.{u} φ ⋙ G) := by
    change PreservesFiniteLimits ((SheafOfModules.toSheaf.{u} R ⋙ sheafToPresheaf _ _) ⋙
      (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj F.op)
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves _ G

-- Reflect colimits in additive sheaves, where restriction commutes with sheafification.
private lemma pushforward_colimits [F.IsCocontinuous J K]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}] :
    PreservesFiniteColimits (SheafOfModules.pushforward.{u} φ) := by
  have := forget_colimits S
  have := forget_colimits R
  have := restrict_colimits.{u} (J := J) (K := K) F
  have : ReflectsFiniteColimits (SheafOfModules.toSheaf.{u} S) :=
    { reflects := fun _ _ _ => { reflectsColimit := fun {_} => by infer_instance } }
  have : PreservesFiniteColimits
      (SheafOfModules.pushforward.{u} φ ⋙ SheafOfModules.toSheaf S) := by
    change PreservesFiniteColimits
      (SheafOfModules.toSheaf R ⋙ F.sheafPushforwardContinuous AddCommGrpCat.{u} J K)
    infer_instance
  exact preservesFiniteColimits_of_reflects_of_preserves _ (SheafOfModules.toSheaf S)

end MathlibExt.AlgebraicGeometry.SpaceChartRestrictionSystem

open MathlibExt.AlgebraicGeometry.SpaceChartRestrictionSystem

/-- Assemble the same source restriction on every actual chart and every scheme test. -/
@[expose] public def native_space_chart_restriction_system
    (O : ∀ S : Scheme.{u}, EtaleStructureSource S) [SourceTheory.{u}] : ChartRestrictionSystem O
    where
  chart X U :=
    { reindex := reindex U
      scheme_eq := fun _ => rfl
      object_map := fun _ => HEq.rfl
      map_eq := fun _ _ _ => HEq.rfl
      ringMap := ⟨{ app := fun _ => 𝟙 _, naturality := by intros; simp; rfl }⟩
      ringMap_eq := by intro Z; simp; rfl
      finiteLimits := by exact pushforward_limits _
      finiteColimits := by exact pushforward_colimits _ }
