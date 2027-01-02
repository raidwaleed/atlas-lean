/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.LogarithmicGeometryAssociatedLogUnitCondition
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.Logification

/-!
# Inverse image log structures

Every scheme morphism `T ⟶ Y` to a log scheme `Y` underlies a strict log morphism to `Y`: the log
structure of `T` is the logification of the inverse image of the log structure of `Y`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open LogStructures EtaleLogSchemes EtaleLogDiagrams SmallEtaleGeometry EtaleLogNativeCategory
open KatoChartCoefficientModels GeometricLogGhosts
open WantedExt.AlgebraicGeometry.LogarithmicGeometryWanted

namespace MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal

/- The scheme `T` with the logification of a prelog structure. -/
def logify {T : Scheme.{0}} (P : Prelog T.smallEtaleTopology (structureRing T)) :
    LogScheme.{0} where
  scheme := T
  log := ⟨associatedPrelog _ P, associated_log_unit_condition _ _ _⟩

/- The map from a prelog structure to its logification. -/
def toLogify {T : Scheme.{0}} (P : Prelog T.smallEtaleTopology (structureRing T)) :
    P.left ⟶ logSheaf (logify P) :=
  (toAssociated _ P).left

theorem toLogify_alpha {T : Scheme.{0}} (P : Prelog T.smallEtaleTopology (structureRing T)) :
    toLogify P ≫ alpha _ (logify P).log = P.hom :=
  Over.w (toAssociated _ P)

/- A prelog structure generates its logification. -/
theorem generates_toLogify {T : Scheme.{0}} (P : Prelog T.smallEtaleTopology (structureRing T)) :
    Generates (logify P) (toLogify P) := by
  have h : unitMap _ (logify P).log =
      (pushout.inr _ _ : units _ (structureRing T) ⟶ (associatedPrelog _ P).left) := by
    symm
    refine (factorThroughUnits _ (logify P).log (pushout.inr _ _) (𝟙 _) ?_).trans
      (Category.id_comp _)
    exact (pushout.inr_desc _ _ _).trans (Category.id_comp _).symm
  rw [generates_iff (logify P) _ (toLogify_alpha P), h]
  exact IsPushout.of_hasPushout _ _

variable [InverseImageTheory.{0}]

section Lift

variable (Y : LogScheme.{0}) {T : Scheme.{0}} (t : T ⟶ Y.scheme)

/- The inverse image of the log structure of `Y`, before logification. -/
abbrev liftPrelog : Prelog T.smallEtaleTopology (structureRing T) :=
  inversePrelog ⟨T, trivialLog _ _⟩ Y t

/- The scheme `T` with the inverse image of the log structure of `Y`. -/
abbrev strictLift : LogScheme.{0} := logify (liftPrelog Y t)

/- The projection from the scheme `T` with the inverse image of the log structure of `Y`. -/
def strictLiftHom : EtaleLogSchemes.Hom (strictLift Y t) Y where
  map := t
  logMap := Over.homMk ((largeAdjunction t).homEquiv _ _ (toLogify (liftPrelog Y t))) (by
    change (largeAdjunction t).homEquiv _ _ (toLogify (liftPrelog Y t)) ≫
      (directImage t).map (alpha _ (logify (liftPrelog Y t)).log) = _
    rw [← Adjunction.homEquiv_naturality_right, toLogify_alpha]
    exact Equiv.apply_symm_apply _ _)

/- The projection from the inverse image log structure is strict. -/
theorem isStrict_strictLiftHom : IsStrict (strictLiftHom Y t) := by
  rw [isStrict_iff_generates]
  have h : inverseImageMap (strictLiftHom Y t) = toLogify (liftPrelog Y t) :=
    Equiv.symm_apply_apply _ _
  rw [h]
  exact generates_toLogify _

end Lift

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
