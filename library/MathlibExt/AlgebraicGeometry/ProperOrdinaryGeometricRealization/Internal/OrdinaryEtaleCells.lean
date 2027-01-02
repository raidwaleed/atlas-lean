/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmallEtaleDerivedPullbackStalks
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.ModulePointQuasiIso

/-!
# Inverse images of bounded-above free cell complexes on small étale sites

A small model of the affine basis detects maps of modules. Sums of free cells have projective
stalks, so the given total derived comparison is invertible on bounded-above complexes of them
(`SmallEtaleDerivedPullback.isIso_derivedPullbackCounit_app`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells

universe u
attribute [local instance] HasDerivedCategory.standard

/- The étale scheme over `Y` given by a small index of its affine étale site. -/
def smallTest (Y : Scheme.{u}) (i : SmallModel.{u} Y.AffineEtale) : Y.Etale :=
  (Scheme.AffineEtale.Spec Y).obj ((equivSmallModel.{u} Y.AffineEtale).inverse.obj i)

/- The small affine tests detect maps of étale modules. -/
theorem smallTest_detects {Y : Scheme.{u}} (R : Sheaf Y.smallEtaleTopology RingCat.{u}) :
    Detects R (smallTest Y) := by
  intro M N f g h
  apply (SheafOfModules.toSheaf _).map_injective
  let H := (Scheme.AffineEtale.Spec Y).sheafPushforwardContinuous AddCommGrpCat.{u}
    (Scheme.AffineEtale.topology Y) Y.smallEtaleTopology
  apply H.map_injective
  ext1
  let F := (equivSmallModel.{u} Y.AffineEtale).inverse.op
  apply ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj F).map_injective
  refine NatTrans.ext (funext fun i => ?_)
  ext x
  exact h i.unop x

variable {O : ∀ S : Scheme.{u}, EtaleStructureSource S} {X Y : Scheme.{u}} {g : X ⟶ Y}
    (H : EtaleRingedMapSource O g) (d : EtaleDerivedPullbackSource H)

/- The derived counit of pullback is an isomorphism on cellular complexes. -/
theorem computed_on_cells (V : CochainComplex (EtaleModules O Y) ℤ)
    (h : Cellular (etaleStructureRing O Y) V) :
    IsIso ((etaleDerivedPullbackCounit d).app V) := by
  obtain ⟨⟨n, hn⟩, h⟩ := h
  exact SmallEtaleDerivedPullback.isIso_derivedPullbackCounit_app d V n fun j _ _ _ _ =>
    MathlibExt.CategoryTheory.OrdinaryRealization.Internal.ModulePoint.sum_projective _ _ (h j)

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction
