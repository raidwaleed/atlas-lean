/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.GlobalCharts
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.StrictLift

/-!
# The log scheme of a homomorphism to the regular functions

A homomorphism from a monoid `P` to the regular functions on a scheme `T` defines a log
structure on `T`, for which `P` is a global chart.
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

namespace MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal

variable (D : RegularSectionComparisons) (T : Scheme.{0}) {P : CommMonCat.{1}}
  (a : P →* Γ(T, ⊤))

/- The restriction of a regular function to an étale neighbourhood, as a section of the
structure sheaf. -/
def regularSection (V : T.Etale) : CommMonCat.of Γ(T, ⊤) →*
    (ringMonoids T.smallEtaleTopology (structureRing T)).obj.obj (op V) where
  toFun r := (regularValue D T V).symm (V.hom.appTop r)
  map_one' := (congrArg (regularValue D T V).symm (map_one V.hom.appTop.hom)).trans (map_one _)
  map_mul' r s := (congrArg (regularValue D T V).symm (map_mul V.hom.appTop.hom r s)).trans
    (map_mul (regularValue D T V).symm _ _)

private theorem map_regularSection {V W : T.Etale} (g : W ⟶ V) (r : Γ(T, ⊤)) :
    (structureRing T).obj.map g.op (regularSection D T V r) = regularSection D T W r := by
  apply (regularValue D T W).injective
  refine (regularValue_map D T g _).trans ?_
  refine (congrArg g.left.appTop ((regularValue D T V).apply_symm_apply _)).trans ?_
  refine Eq.trans ?_ ((regularValue D T W).apply_symm_apply _).symm
  refine (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop g.left V.hom) r).symm.trans ?_
  exact congrArg (fun q ↦ q.appTop r) (MorphismProperty.Over.w g)

theorem regularSection_natural {V W : T.Etale} (g : W ⟶ V) :
    CommMonCat.ofHom ((regularSection D T V).comp a) ≫
      (ringMonoids T.smallEtaleTopology (structureRing T)).obj.map g.op =
        CommMonCat.ofHom ((regularSection D T W).comp a) := by
  ext p
  exact map_regularSection D T g (a p)

/- The prelog structure given by a homomorphism to the regular functions. -/
def chartPrelog : Prelog T.smallEtaleTopology (structureRing T) :=
  Over.mk (constantDesc (P := P) (F := ringMonoids T.smallEtaleTopology (structureRing T))
    (fun V ↦ CommMonCat.ofHom ((regularSection D T V).comp a)) (regularSection_natural D T a))

private theorem chartPrelog_app (V : T.Etale) (p : P) :
    (chartPrelog D T a).hom.hom.app (op V) (constantSection P V p) = regularSection D T V (a p) :=
  ConcreteCategory.congr_hom (constantSection_constantDesc
    (F := ringMonoids T.smallEtaleTopology (structureRing T))
    (fun V ↦ CommMonCat.ofHom ((regularSection D T V).comp a)) (regularSection_natural D T a) V) p

/- The log scheme given by a homomorphism to the regular functions. -/
abbrev chartLogScheme : LogScheme.{0} := logify (chartPrelog D T a)

/- The global sections of the log scheme given by the elements of the monoid. -/
def chartLogSection : P ⟶ GlobalSections (chartLogScheme D T a) :=
  constantSection P (identityEtale T) ≫
    (toLogify (chartPrelog D T a)).hom.app (op (identityEtale T))

private theorem constantToLog_chartLogSection :
    constantToLog (chartLogSection D T a) = toLogify (chartPrelog D T a) := by
  apply constant_hom_ext
  intro V p
  refine (constantToLog_app (chartLogSection D T a) V p).trans ?_
  refine (NatTrans.naturality_apply (toLogify (chartPrelog D T a)).hom (toIdentity V).op
    (constantSection P (identityEtale T) p)).symm.trans ?_
  exact congrArg ((toLogify (chartPrelog D T a)).hom.app (op V))
    (map_constantSection P (toIdentity V) p)

/- The monoid is a global chart of the log scheme that it defines. -/
theorem isChartOver_chartLogSection : IsChartOver (chartLogSection D T a) := by
  rw [← generates_iff_isChartOver, constantToLog_chartLogSection]
  exact generates_toLogify _

/- The values of the sections of the chart are the given regular functions. -/
theorem globalValue_chartLogSection (p : P) :
    globalValue D (chartLogScheme D T a) (chartLogSection D T a p) = a p := by
  have h₁ := ConcreteCategory.congr_hom (congrArg (fun q ↦ q.hom.app (op (identityEtale T)))
    (toLogify_alpha (chartPrelog D T a))) (constantSection P (identityEtale T) p)
  refine (congrArg (regularValue D T (identityEtale T)) h₁).trans ?_
  refine (congrArg (regularValue D T (identityEtale T))
    (chartPrelog_app D T a (identityEtale T) p)).trans ?_
  refine ((regularValue D T (identityEtale T)).apply_symm_apply _).trans ?_
  exact ConcreteCategory.congr_hom Scheme.Hom.id_appTop (a p)

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
