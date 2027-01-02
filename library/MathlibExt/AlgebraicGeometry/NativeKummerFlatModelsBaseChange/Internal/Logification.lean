/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.LogComposition

/-!
# Log morphisms to a logification

Let the log structure of `X` be the logification of a sheaf of monoids `N` over the structure
sheaf, and let `s` be a scheme morphism from the underlying scheme of a log scheme `S` to that
of `X`. A log morphism over `s` is the same as a map from `N` to the direct image of the log
structure of `S` that is compatible with the maps to the structure sheaves.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open LogStructures EtaleLogSchemes EtaleLogDiagrams SmallEtaleGeometry EtaleLogNativeCategory
open KatoChartCoefficientModels

namespace MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal

/- `g : N ⟶ M` makes the log structure of `X` the logification of `N`. -/
def Generates (X : LogScheme.{0}) {N : Sheaf X.scheme.smallEtaleTopology CommMonCat.{1}}
    (g : N ⟶ logSheaf X) : Prop :=
  IsPushout (pullback.fst (g ≫ alpha _ X.log) (unitInclusion _ (structureRing X.scheme)))
    (pullback.snd (g ≫ alpha _ X.log) (unitInclusion _ (structureRing X.scheme))) g
    (unitMap _ X.log)

theorem generates_iff (X : LogScheme.{0}) {N : Sheaf X.scheme.smallEtaleTopology CommMonCat.{1}}
    (g : N ⟶ logSheaf X) {p : N ⟶ ringMonoids _ (structureRing X.scheme)}
    (hp : g ≫ alpha _ X.log = p) : Generates X g ↔
      IsPushout (pullback.fst p (unitInclusion _ (structureRing X.scheme)))
        (pullback.snd p (unitInclusion _ (structureRing X.scheme))) g (unitMap _ X.log) := by
  subst hp
  rfl

variable [InverseImageTheory.{0}]

/- The direct image of sheaves of monoids. -/
abbrev directImage {S X : Scheme.{0}} (s : S ⟶ X) :
    Sheaf S.smallEtaleTopology CommMonCat.{1} ⥤ Sheaf X.smallEtaleTopology CommMonCat.{1} :=
  (etaleBaseChange s).sheafPushforwardContinuous CommMonCat.{1} X.smallEtaleTopology
    S.smallEtaleTopology

/- The pullback of regular functions as a map of sheaves of monoids. -/
abbrev monoidRingSharp {S X : Scheme.{0}} (s : S ⟶ X) :
    ringMonoids X.smallEtaleTopology (structureRing X) ⟶
      (directImage s).obj (ringMonoids S.smallEtaleTopology (structureRing S)) :=
  (ringMonoidsFunctor X.smallEtaleTopology).map (ringSharp s) ≫
    (pushRingMonoidsIso S.smallEtaleTopology X.smallEtaleTopology
      (etaleBaseChange s) (structureRing S)).hom

section Construction

variable {S X : LogScheme.{0}} (s : S.scheme ⟶ X.scheme)
  {N : Sheaf X.scheme.smallEtaleTopology CommMonCat.{1}} {g : N ⟶ logSheaf X}
  (hg : Generates X g) (n : N ⟶ (directImage s).obj (logSheaf S))
  (hn : n ≫ (directImage s).map (alpha _ S.log) = g ≫ alpha _ X.log ≫ monoidRingSharp s)

/- The units of `X` as sections of the direct image of the log structure of `S`. -/
def unitsToDirectImage : units X.scheme.smallEtaleTopology (structureRing X.scheme) ⟶
    (directImage s).obj (logSheaf S) :=
  (sheafCompose X.scheme.smallEtaleTopology unitFunctor.{1}).map (monoidRingSharp s) ≫
    (directImage s).map (unitMap _ S.log)

private theorem unitsToDirectImage_alpha :
    unitsToDirectImage (S := S) (X := X) s ≫ (directImage s).map (alpha _ S.log) =
      unitInclusion _ (structureRing X.scheme) ≫ monoidRingSharp s := by
  rw [unitsToDirectImage, Category.assoc, ← Functor.map_comp, unitMap_alpha]
  ext U c
  rfl

include hn in
theorem generated_compatible :
    pullback.fst (g ≫ alpha _ X.log) (unitInclusion _ (structureRing X.scheme)) ≫ n =
      pullback.snd (g ≫ alpha _ X.log) (unitInclusion _ (structureRing X.scheme)) ≫
        unitsToDirectImage (S := S) (X := X) s := by
  ext U k
  let t := (pullback.snd (g ≫ alpha _ X.log)
    (unitInclusion _ (structureRing X.scheme))).hom.app U k
  let c := ((sheafCompose X.scheme.smallEtaleTopology unitFunctor.{1}).map
    (monoidRingSharp s)).hom.app U t
  refine (unitPart _ S.log).eq_of_eq (op ((etaleBaseChange s).obj U.unop)) _ c ?_
  refine (ConcreteCategory.congr_hom (congrArg (fun q ↦ q.hom.app U) hn)
    ((pullback.fst (g ≫ alpha _ X.log)
      (unitInclusion _ (structureRing X.scheme))).hom.app U k)).trans ?_
  exact congrArg ((monoidRingSharp s).hom.app U) (ConcreteCategory.congr_hom
    (congrArg (fun q ↦ q.hom.app U) (pullback.condition (f := g ≫ alpha _ X.log)
      (g := unitInclusion _ (structureRing X.scheme)))) k)

/- The log morphism over `s` that is given by `n` on the generating sheaf. -/
def homOfGenerates : EtaleLogSchemes.Hom S X where
  map := s
  logMap := Over.homMk (IsPushout.desc hg n (unitsToDirectImage (S := S) (X := X) s)
    (generated_compatible s n hn)) (by
      change IsPushout.desc hg n _ _ ≫ (directImage s).map (alpha _ S.log) =
        alpha _ X.log ≫ monoidRingSharp s
      apply hg.hom_ext
      · rw [← Category.assoc, IsPushout.inl_desc, hn]
      · rw [← Category.assoc, IsPushout.inr_desc, unitsToDirectImage_alpha,
          ← Category.assoc (unitMap _ X.log), unitMap_alpha])

theorem comp_monoidSharp_homOfGenerates : g ≫ monoidSharp (homOfGenerates s hg n hn) = n :=
  IsPushout.inl_desc hg ..

omit [InverseImageTheory.{0}] in
include hg in
/- A log morphism is determined by the underlying map and its values on the generating sheaf. -/
theorem morphismAlong_ext_of_generates (D : RegularSectionComparisons) {s : S.scheme ⟶ X.scheme}
    [HasInverseImage s] {b b' : MorphismAlong S X s} (h : g ≫ b.left = g ≫ b'.left) : b = b' := by
  apply Over.OverMorphism.ext
  apply hg.hom_ext h
  ext U c
  have hu : IsUnit ((unitMap _ X.log).hom.app U c) :=
    ((unitPart _ X.log).isUnit U c).map ((unitMap _ X.log).hom.app U).hom
  refine eq_of_value_eq D S (U := (etaleBaseChange s).obj U.unop) (hu.map (b.left.hom.app U).hom)
    ?_
  exact (value_sharp D ⟨s, b⟩ U.unop _).trans (value_sharp D ⟨s, b'⟩ U.unop _).symm

end Construction

section Strict

omit [InverseImageTheory.{0}] in
private theorem isIso_desc_iff {C : Type*} [Category* C] {A B B' E : C} {a : A ⟶ B} {b : A ⟶ B'}
    [HasPushout a b] {i : B ⟶ E} {j : B' ⟶ E} (w : a ≫ i = b ≫ j) :
    IsIso (pushout.desc i j w) ↔ IsPushout a b i j := by
  refine ⟨fun _ ↦ .of_iso_pushout ⟨w⟩ (asIso (pushout.desc i j w)).symm (by simp) (by simp),
    fun h ↦ ?_⟩
  have : pushout.desc i j w = h.isoPushout.inv := by apply pushout.hom_ext <;> simp
  rw [this]
  infer_instance

variable {X Y : LogScheme.{0}}

/- The inverse image of the log structure of `Y`, mapped to the log structure of `X`. -/
abbrev inverseImageMap (f : EtaleLogSchemes.Hom X Y) :
    (largePullback f.map).obj (logSheaf Y) ⟶ logSheaf X :=
  (inverseCandidateMap f).left

/- A log morphism is strict if and only if the inverse image generates the log structure of the
source. -/
theorem isStrict_iff_generates (f : EtaleLogSchemes.Hom X Y) :
    IsStrict f ↔ Generates X (inverseImageMap f) := by
  have hw : inverseImageMap f ≫ alpha _ X.log = (inversePrelog X Y f.map).hom :=
    Over.w (inverseCandidateMap f)
  rw [generates_iff X _ hw]
  exact isIso_desc_iff _

theorem homEquiv_inverseImageMap (f : EtaleLogSchemes.Hom X Y) :
    (largeAdjunction f.map).homEquiv _ _ (inverseImageMap f) = monoidSharp f :=
  Equiv.apply_symm_apply _ _

omit [InverseImageTheory.{0}] in
theorem projection_comp_hom {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Etale) :
    projection f U ≫ U.hom = ((etaleBaseChange f).obj U).hom ≫ f :=
  pullback.condition

omit [InverseImageTheory.{0}] in
theorem projection_projection_comp_hom {S X Y : Scheme.{0}} (s : S ⟶ X) (f : X ⟶ Y)
    (U : Y.Etale) : (projection s ((etaleBaseChange f).obj U) ≫ projection f U) ≫ U.hom =
      ((etaleBaseChange s).obj ((etaleBaseChange f).obj U)).hom ≫ s ≫ f := by
  rw [Category.assoc, projection_comp_hom, ← Category.assoc, projection_comp_hom, Category.assoc]

variable (D : RegularSectionComparisons) {S : LogScheme.{0}}

/- The sections of `Y` pulled back along a log morphism `a : S ⟶ Y` whose underlying map factors
through that of `f : X ⟶ Y`. -/
def factorSections (f : EtaleLogSchemes.Hom X Y) (s : S.scheme ⟶ X.scheme)
    (a : EtaleLogSchemes.Hom S Y) (h : s ≫ f.map = a.map) :
    logSheaf Y ⟶ (directImage f.map).obj ((directImage s).obj (logSheaf S)) where
  hom :=
    { app U := CommMonCat.ofHom (pull a (V := (etaleBaseChange s).obj
        ((etaleBaseChange f.map).obj U.unop)) (projection s _ ≫ projection f.map U.unop)
          ((projection_projection_comp_hom s f.map U.unop).trans (congrArg _ h)))
      naturality U V b := by
        ext m
        let W (U : Y.scheme.Etale) := (etaleBaseChange s).obj ((etaleBaseChange f.map).obj U)
        let c (U : Y.scheme.Etale) : (W U).left ⟶ U.left := projection s _ ≫ projection f.map U
        have hc (U : Y.scheme.Etale) : c U ≫ U.hom = (W U).hom ≫ a.map :=
          (projection_projection_comp_hom s f.map U).trans (congrArg _ h)
        let d : W V.unop ⟶ W U.unop := (etaleBaseChange s).map ((etaleBaseChange f.map).map b.unop)
        have hd : d.left ≫ c U.unop = c V.unop ≫ b.unop.left := by
          have e₁ := projection_naturality s ((etaleBaseChange f.map).map b.unop)
          have e₂ := projection_naturality f.map b.unop
          calc d.left ≫ c U.unop = (d.left ≫ projection s _) ≫ projection f.map U.unop :=
                (Category.assoc _ _ _).symm
            _ = (projection s _ ≫ ((etaleBaseChange f.map).map b.unop).left) ≫
                projection f.map U.unop := congrArg (· ≫ projection f.map U.unop) e₁
            _ = projection s _ ≫ projection f.map V.unop ≫ b.unop.left :=
                (Category.assoc _ _ _).trans (congrArg (projection s _ ≫ ·) e₂)
            _ = _ := (Category.assoc _ _ _).symm
        have h₁ : (c V.unop ≫ b.unop.left) ≫ U.unop.hom = (W V.unop).hom ≫ a.map := by
          rw [← hd, Category.assoc, hc]
          exact (Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ a.map) (MorphismProperty.Over.w d))
        refine (pull_map a (c V.unop) (hc _) b.unop m h₁).trans ?_
        refine Eq.trans ?_ (map_pull a (c U.unop) (hc _) d m (by rw [hd]; exact h₁)).symm
        simp only [hd] }

include D in
private theorem factorSections_compatible (f : EtaleLogSchemes.Hom X Y) (s : S.scheme ⟶ X.scheme)
    (a : EtaleLogSchemes.Hom S Y) (h : s ≫ f.map = a.map) :
    ((largeAdjunction f.map).homEquiv _ _).symm (factorSections f s a h) ≫
      (directImage s).map (alpha _ S.log) =
        inverseImageMap f ≫ alpha _ X.log ≫ monoidRingSharp s := by
  apply ((largeAdjunction f.map).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
    Equiv.apply_symm_apply, homEquiv_inverseImageMap]
  ext U m
  let W := (etaleBaseChange s).obj ((etaleBaseChange f.map).obj U.unop)
  apply (regularValue D S.scheme W).injective
  refine (value_pull D a (V := W) (projection s _ ≫ projection f.map U.unop)
    ((projection_projection_comp_hom s f.map U.unop).trans (congrArg _ h)) m).trans ?_
  refine Eq.trans ?_ (regularValue_ringSharp D s ((etaleBaseChange f.map).obj U.unop)
    ((alpha _ X.log).hom.app _ ((monoidSharp f).hom.app U m))).symm
  refine Eq.trans ?_ (congrArg (projection s _).appTop (value_sharp D f U.unop m)).symm
  exact ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop (projection s _) _) _

variable {f : EtaleLogSchemes.Hom X Y} (hf : IsStrict f)

include D hf in
/- A log morphism to the target of a strict morphism `f` lifts along `f` if its underlying map
does. -/
theorem exists_lift_of_isStrict (s : S.scheme ⟶ X.scheme) (a : EtaleLogSchemes.Hom S Y)
    (h : s ≫ f.map = a.map) : ∃ b : EtaleLogSchemes.Hom S X, b.map = s ∧
      ∀ (W : S.scheme.Etale) (V : X.scheme.Etale) (U : Y.scheme.Etale) (c : W.left ⟶ V.left)
        (d : V.left ⟶ U.left) (hc : c ≫ V.hom = W.hom ≫ b.map) (hd : d ≫ U.hom = V.hom ≫ f.map)
        (hcd : (c ≫ d) ≫ U.hom = W.hom ≫ a.map) (m : Sections Y U),
          pull b c hc (pull f d hd m) = pull a (c ≫ d) hcd m := by
  have hg := (isStrict_iff_generates f).mp hf
  let n := ((largeAdjunction f.map).homEquiv _ _).symm (factorSections f s a h)
  let b := homOfGenerates s hg n (factorSections_compatible D f s a h)
  have hb : monoidSharp f ≫ (directImage f.map).map (monoidSharp b) = factorSections f s a h := by
    let β : logSheaf X ⟶ (directImage s).obj (logSheaf S) := monoidSharp b
    have e₁ := (largeAdjunction f.map).homEquiv_naturality_right (inverseImageMap f) β
    rw [homEquiv_inverseImageMap] at e₁
    refine e₁.symm.trans ?_
    have e₂ : inverseImageMap f ≫ β = n := comp_monoidSharp_homOfGenerates ..
    rw [e₂]
    exact Equiv.apply_symm_apply _ _
  refine ⟨b, rfl, fun W V U c d hc hd hcd m ↦ ?_⟩
  have h₁ : (c ≫ (liftEtale f.map d hd).left) ≫ ((etaleBaseChange f.map).obj U).hom =
      W.hom ≫ b.map := by
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ hc)
    exact congrArg (c ≫ ·) (MorphismProperty.Over.w (liftEtale f.map d hd))
  refine (pull_map b c hc (liftEtale f.map d hd) ((monoidSharp f).hom.app (op U) m) h₁).trans ?_
  have h₂ : (monoidSharp b).hom.app (op ((etaleBaseChange f.map).obj U))
      ((monoidSharp f).hom.app (op U) m) =
        pull a (V := (etaleBaseChange s).obj ((etaleBaseChange f.map).obj U))
          (projection s _ ≫ projection f.map U)
            ((projection_projection_comp_hom s f.map U).trans (congrArg _ h)) m :=
    ConcreteCategory.congr_hom (congrArg (fun q ↦ q.hom.app (op U)) hb) m
  refine (congrArg ((logSheaf S).obj.map (liftEtale b.map _ h₁).op) h₂).trans ?_
  have h₃ : (liftEtale b.map (c ≫ (liftEtale f.map d hd).left) h₁).left ≫
      projection s _ ≫ projection f.map U = c ≫ d := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ projection f.map U) (liftEtale_projection b.map _ h₁)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (c ≫ ·) (liftEtale_projection f.map d hd))
  refine (map_pull a _ _ (liftEtale b.map _ h₁) m (by rw [h₃]; exact hcd)).trans ?_
  simp only [h₃]

include D hf in
/- A log morphism to the source of a strict morphism `f` is determined by its underlying map and
by the pullbacks of the sections that come from the target of `f`. -/
theorem hom_ext_of_isStrict {b b' : EtaleLogSchemes.Hom S X} (h : b.map = b'.map)
    (h' : ∀ (W : S.scheme.Etale) (V : X.scheme.Etale) (U : Y.scheme.Etale) (c : W.left ⟶ V.left)
        (d : V.left ⟶ U.left) (hc : c ≫ V.hom = W.hom ≫ b.map) (hd : d ≫ U.hom = V.hom ≫ f.map)
        (m : Sections Y U), pull b c hc (pull f d hd m) =
          pull b' c (hc.trans (congrArg _ h)) (pull f d hd m)) : b = b' := by
  have hg := (isStrict_iff_generates f).mp hf
  obtain ⟨b, bl⟩ := b
  obtain ⟨b', bl'⟩ := b'
  obtain rfl : b = b' := h
  congr 1
  apply morphismAlong_ext_of_generates hg D
  apply ((largeAdjunction f.map).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
    homEquiv_inverseImageMap]
  ext U m
  have := h' ((etaleBaseChange b).obj ((etaleBaseChange f.map).obj U.unop))
    ((etaleBaseChange f.map).obj U.unop) U.unop (projection b _) (projection f.map U.unop)
      pullback.condition pullback.condition m
  rw [← sharp_eq_pull f, ← sharp_eq_pull ⟨b, bl⟩, ← sharp_eq_pull ⟨b, bl'⟩] at this
  exact this

end Strict

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
