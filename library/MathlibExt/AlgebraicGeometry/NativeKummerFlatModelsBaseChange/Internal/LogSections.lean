/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.LogPoints
public import MathlibExt.AlgebraicGeometry.KatoChartCoefficientModels
public import MathlibExt.AlgebraicGeometry.GeometricLogGhosts

/-!
# Sections of log schemes and their regular functions

For a log scheme `X` and an étale `U` over it, a section of the log structure over `U` has a
regular function on `U` as its value. A log morphism pulls sections back along every map of
étale neighbourhoods that covers it, and the pullback commutes with values, restrictions and
composition.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open LogStructures EtaleLogSchemes EtaleLogDiagrams SmallEtaleGeometry KatoChartCoefficientModels

namespace MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal

/- The sheaf of monoids of a log scheme. -/
abbrev logSheaf (X : LogScheme.{0}) : Sheaf X.scheme.smallEtaleTopology CommMonCat.{1} :=
  monoid X.scheme.smallEtaleTopology X.log

/- The sections of a log scheme over an étale neighbourhood. -/
abbrev Sections (X : LogScheme.{0}) (U : X.scheme.Etale) : CommMonCat.{1} :=
  (logSheaf X).obj.obj (op U)

variable (D : RegularSectionComparisons)

/- The regular function given by a section of the structure sheaf. -/
def regularValue (X : Scheme.{0}) (U : X.Etale) :
    (structureRing X).obj.obj (op U) ≃+* Γ(U.left, ⊤) :=
  (regularIso D X U).symm.commRingCatIsoToRingEquiv.trans ULift.ringEquiv

private theorem regularValue_unit (X : Scheme.{0}) (U : X.Etale) (r : Γ(U.left, ⊤)) :
    regularValue D X U (regularUnit X U (ULift.up r)) = r := by
  have h := ConcreteCategory.congr_hom (regularIso D X U).hom_inv_id (ULift.up r)
  exact congrArg ULift.down h

theorem regularValue_map (X : Scheme.{0}) {U V : X.Etale} (a : V ⟶ U)
    (r : (structureRing X).obj.obj (op U)) :
    regularValue D X V ((structureRing X).obj.map a.op r) =
      a.left.appTop (regularValue D X U r) := by
  obtain ⟨r, rfl⟩ := (regularValue D X U).symm.surjective r
  rw [RingEquiv.apply_symm_apply]
  have h : (regularValue D X U).symm r = regularUnit X U (ULift.up r) := by
    rw [RingEquiv.symm_apply_eq, regularValue_unit]
  have hn := ConcreteCategory.congr_hom
    (((sheafificationAdjunction X.smallEtaleTopology CommRingCat.{1}).unit.app
      (rawRing X)).naturality a.op) (ULift.up r)
  rw [h]
  refine (congrArg (regularValue D X V) hn.symm).trans ?_
  exact regularValue_unit D X V _

theorem regularValue_ringSharp {X Y : Scheme.{0}} (f : X ⟶ Y) [HasInverseImage f]
    (U : Y.Etale) (r : (structureRing Y).obj.obj (op U)) :
    regularValue D X ((etaleBaseChange f).obj U) ((ringSharp f).hom.app (op U) r) =
      (projection f U).appTop (regularValue D Y U r) := by
  obtain ⟨r, rfl⟩ := (regularValue D Y U).symm.surjective r
  rw [RingEquiv.apply_symm_apply]
  have h : (regularValue D Y U).symm r = regularUnit Y U (ULift.up r) := by
    rw [RingEquiv.symm_apply_eq, regularValue_unit]
  rw [h]
  have hn : (sheafificationAdjunction Y.smallEtaleTopology CommRingCat.{1}).unit.app (rawRing Y) ≫
      (ringSharp f).hom = rawPullback f ≫ Functor.whiskerLeft (etaleBaseChange f).op
        ((sheafificationAdjunction X.smallEtaleTopology CommRingCat.{1}).unit.app (rawRing X)) := by
    have := ((sheafificationAdjunction Y.smallEtaleTopology CommRingCat.{1}).homEquiv
      (rawRing Y) (((etaleBaseChange f).sheafPushforwardContinuous CommRingCat
        Y.smallEtaleTopology X.smallEtaleTopology).obj (structureRing X))).apply_symm_apply
      (rawPullback f ≫ Functor.whiskerLeft (etaleBaseChange f).op
        ((sheafificationAdjunction X.smallEtaleTopology CommRingCat.{1}).unit.app (rawRing X)))
    rw [Adjunction.homEquiv_unit] at this
    exact this
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app hn (op U)) (ULift.up r)
  refine (congrArg (regularValue D X ((etaleBaseChange f).obj U)) h').trans ?_
  exact regularValue_unit D X _ _

/- The regular function given by a section of a log scheme. -/
def value (X : LogScheme.{0}) (U : X.scheme.Etale) : Sections X U →* Γ(U.left, ⊤) where
  toFun m := regularValue D X.scheme U ((alpha _ X.log).hom.app (op U) m)
  map_one' := (congrArg (regularValue D X.scheme U)
    (map_one ((alpha _ X.log).hom.app (op U)).hom)).trans (map_one _)
  map_mul' m n := (congrArg (regularValue D X.scheme U)
    (map_mul ((alpha _ X.log).hom.app (op U)).hom m n)).trans (map_mul _ _ _)

theorem value_map (X : LogScheme.{0}) {U V : X.scheme.Etale} (a : V ⟶ U) (m : Sections X U) :
    value D X V ((logSheaf X).obj.map a.op m) = a.left.appTop (value D X U m) :=
  (congrArg (regularValue D X.scheme V)
    (NatTrans.naturality_apply (alpha _ X.log).hom a.op m)).trans (regularValue_map D X.scheme a _)

/- A section is a unit if its value is. -/
theorem isUnit_of_isUnit_value (X : LogScheme.{0}) {U : X.scheme.Etale} {m : Sections X U}
    (h : IsUnit (value D X U m)) : IsUnit m := by
  have hr : IsUnit ((alpha _ X.log).hom.app (op U) m) :=
    (MulEquiv.isUnit_map (regularValue D X.scheme U)).mp h
  obtain ⟨t, ht⟩ := (unitPart _ X.log).exists_eq _ _ hr
  rw [(unitPart _ X.log).eq_of_eq _ _ _ ht.symm]
  exact ((unitPart _ X.log).isUnit _ t).map ((unitMap _ X.log).hom.app (op U)).hom

/- Sections with the same unit value are equal. -/
theorem eq_of_value_eq (X : LogScheme.{0}) {U : X.scheme.Etale} {m n : Sections X U}
    (hm : IsUnit m) (h : value D X U m = value D X U n) : m = n := by
  have h' : (alpha _ X.log).hom.app (op U) m = (alpha _ X.log).hom.app (op U) n :=
    (regularValue D X.scheme U).injective h
  obtain ⟨t, ht⟩ := (unitPart _ X.log).exists_eq _ _ (hm.map ((alpha _ X.log).hom.app (op U)).hom)
  rw [(unitPart _ X.log).eq_of_eq _ _ _ ht.symm,
    (unitPart _ X.log).eq_of_eq _ n t (h'.symm.trans ht.symm)]

section Pull

/- A map of étale neighbourhoods over `f` as a map to the base change. -/
def liftEtale {X Y : Scheme.{0}} (f : X ⟶ Y) {V : X.Etale} {U : Y.Etale} (a : V.left ⟶ U.left)
    (h : a ≫ U.hom = V.hom ≫ f) : V ⟶ (etaleBaseChange f).obj U :=
  MorphismProperty.Over.homMk (pullback.lift a V.hom h) (pullback.lift_snd ..)

theorem liftEtale_projection {X Y : Scheme.{0}} (f : X ⟶ Y) {V : X.Etale} {U : Y.Etale}
    (a : V.left ⟶ U.left) (h : a ≫ U.hom = V.hom ≫ f) :
    (liftEtale f a h).left ≫ projection f U = a :=
  pullback.lift_fst ..

theorem etaleBaseChange_hom_ext {X Y : Scheme.{0}} (f : X ⟶ Y) {V : X.Etale} {U : Y.Etale}
    {a b : V ⟶ (etaleBaseChange f).obj U}
    (h : a.left ≫ projection f U = b.left ≫ projection f U) : a = b := by
  apply MorphismProperty.Over.Hom.ext
  exact pullback.hom_ext h ((MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm)

variable {X Y Z : LogScheme.{0}}

/- The pullback of sections along a log morphism and a map of étale neighbourhoods over it. -/
def pull (f : EtaleLogSchemes.Hom X Y) {V : X.scheme.Etale} {U : Y.scheme.Etale}
    (a : V.left ⟶ U.left) (h : a ≫ U.hom = V.hom ≫ f.map) : Sections Y U →* Sections X V :=
  ((logSheaf X).obj.map (liftEtale f.map a h).op).hom.comp ((monoidSharp f).hom.app (op U)).hom

theorem value_sharp (f : EtaleLogSchemes.Hom X Y) (U : Y.scheme.Etale) (m : Sections Y U) :
    value D X ((etaleBaseChange f.map).obj U) ((monoidSharp f).hom.app (op U) m) =
      (projection f.map U).appTop (value D Y U m) := by
  have h := ConcreteCategory.congr_hom (congrArg (fun q ↦ q.hom.app (op U)) (Over.w f.logMap)) m
  refine (congrArg (regularValue D X.scheme ((etaleBaseChange f.map).obj U)) h).trans ?_
  exact regularValue_ringSharp D f.map U _

theorem value_pull (f : EtaleLogSchemes.Hom X Y) {V : X.scheme.Etale} {U : Y.scheme.Etale}
    (a : V.left ⟶ U.left) (h : a ≫ U.hom = V.hom ≫ f.map) (m : Sections Y U) :
    value D X V (pull f a h m) = a.appTop (value D Y U m) := by
  refine (value_map D X (liftEtale f.map a h) ((monoidSharp f).hom.app (op U) m)).trans ?_
  refine (congrArg (liftEtale f.map a h).left.appTop (value_sharp D f U m)).trans ?_
  have := congrArg (fun q ↦ q.appTop (value D Y U m)) (liftEtale_projection f.map a h)
  refine Eq.trans ?_ this
  exact (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop _ (projection f.map U)) _).symm

theorem sharp_eq_pull (f : EtaleLogSchemes.Hom X Y) (U : Y.scheme.Etale) (m : Sections Y U) :
    (monoidSharp f).hom.app (op U) m =
      pull f (V := (etaleBaseChange f.map).obj U) (projection f.map U) pullback.condition m := by
  have : liftEtale f.map (V := (etaleBaseChange f.map).obj U) (projection f.map U)
      pullback.condition = 𝟙 _ := by
    apply etaleBaseChange_hom_ext
    rw [liftEtale_projection]
    exact (Category.id_comp _).symm
  refine Eq.trans ?_ (congrArg (fun q ↦ (logSheaf X).obj.map q.op
    ((monoidSharp f).hom.app (op U) m)) this).symm
  exact (ConcreteCategory.congr_hom ((logSheaf X).obj.map_id _) _).symm

/- Restriction after pullback. -/
theorem map_pull (f : EtaleLogSchemes.Hom X Y) {V W : X.scheme.Etale} {U : Y.scheme.Etale}
    (a : V.left ⟶ U.left) (h : a ≫ U.hom = V.hom ≫ f.map) (b : W ⟶ V) (m : Sections Y U)
    (h' : (b.left ≫ a) ≫ U.hom = W.hom ≫ f.map) :
    (logSheaf X).obj.map b.op (pull f a h m) = pull f (b.left ≫ a) h' m := by
  have : liftEtale f.map (b.left ≫ a) h' = b ≫ liftEtale f.map a h := by
    apply etaleBaseChange_hom_ext
    rw [liftEtale_projection]
    exact (congrArg (b.left ≫ ·) (liftEtale_projection f.map a h).symm).trans
      (Category.assoc ..).symm
  change (logSheaf X).obj.map b.op ((logSheaf X).obj.map (liftEtale f.map a h).op _) =
    (logSheaf X).obj.map (liftEtale f.map (b.left ≫ a) h').op _
  rw [this, op_comp, Functor.map_comp]
  rfl

/- Pullback after restriction. -/
theorem pull_map (f : EtaleLogSchemes.Hom X Y) {V : X.scheme.Etale} {U W : Y.scheme.Etale}
    (a : V.left ⟶ W.left) (h : a ≫ W.hom = V.hom ≫ f.map) (b : W ⟶ U) (m : Sections Y U)
    (h' : (a ≫ b.left) ≫ U.hom = V.hom ≫ f.map) :
    pull f a h ((logSheaf Y).obj.map b.op m) = pull f (a ≫ b.left) h' m := by
  have : liftEtale f.map (a ≫ b.left) h' = liftEtale f.map a h ≫ (etaleBaseChange f.map).map b := by
    apply etaleBaseChange_hom_ext
    rw [liftEtale_projection]
    refine Eq.trans ?_ (Category.assoc ..).symm
    exact (congrArg (· ≫ b.left) (liftEtale_projection f.map a h).symm).trans
      ((Category.assoc ..).trans (congrArg _ (projection_naturality f.map b).symm))
  have hn : (monoidSharp f).hom.app (op W) ((logSheaf Y).obj.map b.op m) =
      (logSheaf X).obj.map ((etaleBaseChange f.map).map b).op ((monoidSharp f).hom.app (op U) m) :=
    NatTrans.naturality_apply (monoidSharp f).hom b.op m
  change (logSheaf X).obj.map (liftEtale f.map a h).op ((monoidSharp f).hom.app (op W) _) =
    (logSheaf X).obj.map (liftEtale f.map (a ≫ b.left) h').op _
  rw [hn, this, op_comp, Functor.map_comp]
  rfl

/- Log morphisms with the same underlying map and the same pullbacks are equal. -/
theorem hom_ext {f g : EtaleLogSchemes.Hom X Y} (h : f.map = g.map)
    (h' : ∀ (V : X.scheme.Etale) (U : Y.scheme.Etale) (a : V.left ⟶ U.left)
      (e : a ≫ U.hom = V.hom ≫ f.map) (m : Sections Y U),
        pull f a e m = pull g a (e.trans (congrArg _ h)) m) : f = g := by
  obtain ⟨f, fl⟩ := f
  obtain ⟨g, gl⟩ := g
  obtain rfl : f = g := h
  congr 1
  apply Over.OverMorphism.ext
  ext U m
  have := h' ((etaleBaseChange f).obj U.unop) U.unop (projection f U.unop) pullback.condition m
  rw [← sharp_eq_pull ⟨f, fl⟩, ← sharp_eq_pull ⟨f, gl⟩] at this
  exact this

end Pull

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
