/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence
public import MathlibExt.AlgebraicGeometry.PerfectComplexNegativeFibreExt

/-!
# Derived inverse images along identities and negative self-extensions

The derived inverse image of small étale modules along the identity of a scheme does not change the
objects (`nonempty_derivedPullback_id_iso`). The derived inverse images of a universally glueable
perfect complex on an affine scheme have no negative self-extensions
(`MathlibExt.AlgebraicGeometry.PerfectComplexNegativeFibreExt`), so the same holds for the complex
itself (`subsingleton_shift_of_complexesProperty`).
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence

universe u

attribute [local instance] HasDerivedCategory.standard

namespace MathlibExt.AlgebraicGeometry.SmallEtaleDerivedPullback

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X} {X : Scheme.{u}}

/-- A scheme étale over `X` is isomorphic to its base change along the identity of `X`. -/
noncomputable def etaleBaseChangeIdIso (X : Scheme.{u}) : 𝟭 X.Etale ≅ etaleBaseChange (𝟙 X) :=
  (NatIso.ofComponents (fun U ↦ MorphismProperty.Over.isoMk (asIso (pullback.fst U.hom (𝟙 X)))
      (pullback.condition.trans (Category.comp_id _)))
    fun _ ↦ MorphismProperty.Over.Hom.ext (pullback.lift_fst _ _ _)).symm

private theorem etaleBaseChangeIdIso_hom_app_left_fst (U : X.Etale) :
    ((etaleBaseChangeIdIso X).hom.app U).left ≫ pullback.fst U.hom (𝟙 X) = 𝟙 U.left :=
  IsIso.inv_hom_id (pullback.fst U.hom (𝟙 X))

/-- The map of structure sheaves given by an identity is the identity, up to the identification of
the base change. -/
theorem ringMap_comp_etaleBaseChangeIdIso (D : EtaleRingedMapSource O (𝟙 X)) :
    letI := D.continuous
    D.ringMap ≫ (Functor.sheafPushforwardContinuousNatTrans (etaleBaseChangeIdIso X).hom
      RingCat.{u} X.smallEtaleTopology X.smallEtaleTopology).app (etaleStructureRing O X) =
        𝟙 (etaleStructureRing O X) := by
  let := D.continuous
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext ⟨U⟩
  have h : (pullback.fst U.hom (𝟙 X)).op ≫ ((etaleBaseChangeIdIso X).hom.app U).left.op =
      𝟙 (op U.left) := congrArg Quiver.Hom.op (etaleBaseChangeIdIso_hom_app_left_fst U)
  change D.ringMap.hom.app (op U) ≫ (forget₂ CommRingCat RingCat).map
    (Scheme.Γ.map ((etaleBaseChangeIdIso X).hom.app U).left.op) = 𝟙 _
  rw [D.ringMap_eq, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  refine (congrArg (fun a ↦ (forget₂ CommRingCat RingCat).map (Scheme.Γ.map a)) h).trans ?_
  exact (congrArg (forget₂ CommRingCat RingCat).map (Scheme.Γ.map_id (op U.left))).trans
    ((forget₂ CommRingCat RingCat).map_id _)

/-- The direct image of small étale modules along an identity is the identity functor. -/
noncomputable def modulePushforwardIdIso (D : EtaleRingedMapSource O (𝟙 X)) :
    etaleModulePushforward D ≅ 𝟭 (EtaleModules O X) :=
  letI := D.continuous
  SheafOfModules.pushforwardCongr₂ D.ringMap (etaleBaseChangeIdIso X)
      (ringMap_comp_etaleBaseChangeIdIso D) ≪≫
    SheafOfModules.pushforwardId (etaleStructureRing O X)

/-- The inverse image of small étale modules along an identity is the identity functor. -/
noncomputable def modulePullbackIdIso (D : EtaleRingedMapSource O (𝟙 X)) :
    etaleModulePullback D ≅ 𝟭 (EtaleModules O X) :=
  (etalePullPushAdjunction D).leftAdjointIdIso (modulePushforwardIdIso D)

/-- The derived inverse image along an identity does not change the objects. -/
theorem nonempty_derivedPullback_id_iso {D : EtaleRingedMapSource O (𝟙 X)}
    (L : EtaleDerivedPullbackSource D) (E : EtaleDerived O X) :
    Nonempty ((etaleDerivedPullback L).obj E ≅ E) := by
  let W := HomologicalComplex.quasiIso (EtaleModules O X) (.up ℤ)
  let e : etalePullbackBeforeDeriving D ≅ DerivedCategory.Q :=
    Functor.isoWhiskerRight (NatIso.mapHomologicalComplex (modulePullbackIdIso D) (.up ℤ) ≪≫
      Functor.mapHomologicalComplexIdIso _ (.up ℤ)) DerivedCategory.Q ≪≫ Functor.leftUnitor _
  have hW : W.IsInvertedBy (etalePullbackBeforeDeriving D) :=
    (MorphismProperty.IsInvertedBy.iff_of_iso W e).2 (Localization.inverts DerivedCategory.Q W)
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts (etaleDerivedPullback L)
    (etaleDerivedPullbackCounit L) hW
  let i := DerivedCategory.Q.objObjPreimageIso E
  exact ⟨(etaleDerivedPullback L).mapIso i.symm ≪≫
    (asIso (etaleDerivedPullbackCounit L)).app _ ≪≫ e.app _ ≪≫ i⟩

/-- **Universally glueable complexes have no negative self-extensions.** -/
theorem subsingleton_shift_of_complexesProperty {L : EtalePullbackSystem O} {A : CommRingCat.{u}}
    {J : AffineEtaleModuleSource O A} {E : EtaleDerived O (Spec A)} (hE : ComplexesProperty L J E)
    {i : ℤ} (hi : i < 0) : Subsingleton (E ⟶ E⟦i⟧) := by
  obtain ⟨e⟩ := nonempty_derivedPullback_id_iso (L.derived (𝟙 (Spec A))) E
  let F := etaleDerivedPullback (L.derived (𝟙 (Spec A)))
  let e' : F.obj (F.obj E) ≅ E := F.mapIso e ≪≫ e
  exact (Iso.homCongr e' ((shiftFunctor _ i).mapIso e')).subsingleton_congr.1
    (PerfectComplexNegativeFibreExt.subsingleton_derivedPullback_of_hasNoNegativeFibreExt
      hE.1 hE.2 (𝟙 _) (𝟙 _) i hi)

end MathlibExt.AlgebraicGeometry.SmallEtaleDerivedPullback
