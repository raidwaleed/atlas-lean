/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.ChartStalks
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.Logification

/-!
# Log morphisms to a log scheme with a global chart

Let `X` be a log scheme with a global chart by a monoid `P`. A log morphism to `X` is the same
as a scheme morphism to the underlying scheme of `X` together with a homomorphism from `P` to
the global sections of the log structure of the source that has compatible values.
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

/- The map from an étale neighbourhood to the whole scheme. -/
def toIdentity {X : Scheme.{0}} (V : X.Etale) : V ⟶ identityEtale X :=
  MorphismProperty.Over.homMk V.hom (Category.comp_id _)

private theorem comp_identityEtale_hom {X S : Scheme.{0}} (a : S ⟶ X) :
    a ≫ (identityEtale X).hom = a :=
  Category.comp_id a

private theorem identityEtale_hom_comp {X S : Scheme.{0}} (a : X ⟶ S) :
    (identityEtale X).hom ≫ a = a :=
  Category.id_comp a

theorem hom_identityEtale_ext {X : Scheme.{0}} {V : X.Etale} (a b : V ⟶ identityEtale X) :
    a = b := by
  apply MorphismProperty.Over.Hom.ext
  exact ((Category.comp_id a.left).symm.trans (MorphismProperty.Over.w a)).trans
    ((Category.comp_id b.left).symm.trans (MorphismProperty.Over.w b)).symm

/- The global sections of the log structure of a log scheme. -/
abbrev GlobalSections (X : LogScheme.{0}) : CommMonCat.{1} := Sections X (identityEtale X.scheme)

variable (D : RegularSectionComparisons)

/- The regular function given by a global section of a log scheme. -/
def globalValue (X : LogScheme.{0}) : GlobalSections X →* Γ(X.scheme, ⊤) :=
  value D X (identityEtale X.scheme)

section Pull

variable {X Y Z : LogScheme.{0}}

theorem identityEtale_condition (f : EtaleLogSchemes.Hom X Y) :
    f.map ≫ (identityEtale Y.scheme).hom = (identityEtale X.scheme).hom ≫ f.map :=
  (comp_identityEtale_hom f.map).trans (identityEtale_hom_comp f.map).symm

/- The pullback of global sections along a log morphism. -/
def globalPull (f : EtaleLogSchemes.Hom X Y) : GlobalSections Y →* GlobalSections X :=
  pull f (V := identityEtale X.scheme) (U := identityEtale Y.scheme) f.map
    (identityEtale_condition f)

theorem globalValue_globalPull (f : EtaleLogSchemes.Hom X Y) (m : GlobalSections Y) :
    globalValue D X (globalPull f m) = f.map.appTop (globalValue D Y m) :=
  value_pull D f (V := identityEtale X.scheme) (U := identityEtale Y.scheme) f.map
    (identityEtale_condition f) m

/- Pulling back the restriction of a global section. -/
theorem pull_map_toIdentity (f : EtaleLogSchemes.Hom X Y) {W : X.scheme.Etale}
    {V : Y.scheme.Etale} (a : W.left ⟶ V.left) (h : a ≫ V.hom = W.hom ≫ f.map)
    (m : GlobalSections Y) :
    pull f a h ((logSheaf Y).obj.map (toIdentity V).op m) =
      (logSheaf X).obj.map (toIdentity W).op (globalPull f m) := by
  have h₁ : (a ≫ (toIdentity V).left) ≫ (identityEtale Y.scheme).hom = W.hom ≫ f.map :=
    (comp_identityEtale_hom (a ≫ (toIdentity V).left)).trans h
  have h₂ : ((toIdentity W).left ≫ f.map) ≫ (identityEtale Y.scheme).hom = W.hom ≫ f.map :=
    comp_identityEtale_hom ((toIdentity W).left ≫ f.map)
  refine (pull_map f a h (toIdentity V) m h₁).trans ?_
  refine Eq.trans ?_ (map_pull f (V := identityEtale X.scheme) (U := identityEtale Y.scheme) f.map
    (identityEtale_condition f) (toIdentity W) m h₂).symm
  have h₃ : a ≫ (toIdentity V).left = (toIdentity W).left ≫ f.map := h
  simp only [h₃]

variable [N : NativeCategoryModel.{0}]

theorem globalPull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (m : GlobalSections Z) :
    globalPull (f ≫ g) m = globalPull f (globalPull g m) := by
  have h : (f.map ≫ g.map) ≫ (identityEtale Z.scheme).hom =
      (identityEtale X.scheme).hom ≫ (f ≫ g).map := by
    rw [comp_map]
    exact (comp_identityEtale_hom _).trans (identityEtale_hom_comp _).symm
  refine Eq.trans ?_ (pull_comp f g (W := identityEtale X.scheme) (V := identityEtale Y.scheme)
    (U := identityEtale Z.scheme) f.map g.map _ _ h m)
  simp only [globalPull, comp_map]

end Pull

section Generation

variable {X : LogScheme.{0}} {P : CommMonCat.{1}} (φ : P ⟶ GlobalSections X)

theorem restriction_natural {U V : X.scheme.Etale} (g : V ⟶ U) :
    (φ ≫ (logSheaf X).obj.map (toIdentity U).op) ≫ (logSheaf X).obj.map g.op =
      φ ≫ (logSheaf X).obj.map (toIdentity V).op := by
  rw [Category.assoc, ← Functor.map_comp, ← op_comp]
  exact congrArg (fun q ↦ φ ≫ (logSheaf X).obj.map q.op) (hom_identityEtale_ext _ _)

/- A homomorphism to the global sections as a map from the constant sheaf. -/
def constantToLog :
    (constantSheaf X.scheme.smallEtaleTopology CommMonCat.{1}).obj P ⟶ logSheaf X :=
  constantDesc (fun V ↦ φ ≫ (logSheaf X).obj.map (toIdentity V).op) (restriction_natural φ)

theorem constantToLog_app (V : X.scheme.Etale) (p : P) :
    (constantToLog φ).hom.app (op V) (constantSection P V p) =
      (logSheaf X).obj.map (toIdentity V).op (φ p) :=
  ConcreteCategory.congr_hom (constantSection_constantDesc
    (fun V ↦ φ ≫ (logSheaf X).obj.map (toIdentity V).op) (restriction_natural φ) V) p

private theorem isChartMap_constantToLog_iff {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X.scheme) (u : (point x).fiber.obj (identityEtale X.scheme)) :
    IsChartMap (stalkMap (point x) (constantToLog φ)).hom ↔
      IsChartMap (φ ≫ germ (point x) (logSheaf X) u).hom := by
  have h : φ ≫ germ (point x) (logSheaf X) u =
      (constantSection P (identityEtale X.scheme) ≫ germ (point x) _ u) ≫
        stalkMap (point x) (constantToLog φ) := by
    ext p
    refine Eq.trans ?_ (stalkMap_germ (point x) (constantToLog φ) u _).symm
    refine congrArg (germ (point x) (logSheaf X) u) ?_
    refine Eq.trans ?_ (constantToLog_app φ (identityEtale X.scheme) p).symm
    rw [hom_identityEtale_ext (toIdentity (identityEtale X.scheme)) (𝟙 _)]
    exact (ConcreteCategory.congr_hom ((logSheaf X).obj.map_id _) _).symm
  have hb := bijective_germ_constantSection (J := X.scheme.smallEtaleTopology) P (point x) u
  rw [h]
  exact ⟨fun h' ↦ h'.comp_bijective hb, fun h' ↦ .of_comp_bijective hb h'⟩

/- A global chart generates the log structure. -/
theorem generates_iff_isChartOver : Generates X (constantToLog φ) ↔ IsChartOver φ := by
  constructor
  · intro h Ω _ _ x u
    exact (isChartMap_constantToLog_iff φ x u).mp
      (isChartMap_of_isPushout _ (unitPart _ X.log) h (point x))
  · intro h
    refine isPushout_of_isChartMap (detectsCovers_isGeometricPoint X.scheme) _ rfl
      (unitPart _ X.log) ?_
    rintro Φ ⟨Ω, _, _, x, rfl⟩
    let u : (point x).fiber.obj (identityEtale X.scheme) := Over.homMk x (Category.comp_id _)
    exact (isChartMap_constantToLog_iff φ x u).mpr (h Ω x u)

end Generation

section UniversalProperty

variable [InverseImageTheory.{0}] {S X : LogScheme.{0}} {P : CommMonCat.{1}}
  {φ : P ⟶ GlobalSections X} (h : IsChartOver φ)

variable (s : S.scheme ⟶ X.scheme) (ψ : P ⟶ GlobalSections S)

/- A homomorphism to the global sections of `S` as a map to the direct image of its log
structure. -/
def constantToDirectImage :
    (constantSheaf X.scheme.smallEtaleTopology CommMonCat.{1}).obj P ⟶
      (directImage s).obj (logSheaf S) :=
  constantDesc (fun V ↦ ψ ≫ (logSheaf S).obj.map (toIdentity ((etaleBaseChange s).obj V)).op)
    (fun g ↦ restriction_natural ψ ((etaleBaseChange s).map g))

private theorem constantToDirectImage_app (V : X.scheme.Etale) (p : P) :
    (constantToDirectImage s ψ).hom.app (op V) (constantSection P V p) =
      (logSheaf S).obj.map (toIdentity ((etaleBaseChange s).obj V)).op (ψ p) :=
  ConcreteCategory.congr_hom (constantSection_constantDesc
    (F := (directImage s).obj (logSheaf S))
    (fun V ↦ ψ ≫ (logSheaf S).obj.map (toIdentity ((etaleBaseChange s).obj V)).op)
    (fun g ↦ restriction_natural ψ ((etaleBaseChange s).map g)) V) p

variable {s ψ}

theorem constantToDirectImage_compatible
    (hψ : ∀ p, globalValue D S (ψ p) = s.appTop (globalValue D X (φ p))) :
    constantToDirectImage s ψ ≫ (directImage s).map (alpha _ S.log) =
      constantToLog φ ≫ alpha _ X.log ≫ monoidRingSharp s := by
  apply constant_hom_ext
  intro V p
  let W := (etaleBaseChange s).obj V
  have h₁ : ((constantToDirectImage s ψ ≫ (directImage s).map (alpha _ S.log)).hom.app (op V))
      (constantSection P V p) = (alpha _ S.log).hom.app (op W)
        ((logSheaf S).obj.map (toIdentity W).op (ψ p)) :=
    congrArg ((alpha _ S.log).hom.app (op W)) (constantToDirectImage_app s ψ V p)
  have h₂ : ((constantToLog φ ≫ alpha _ X.log ≫ monoidRingSharp s).hom.app (op V))
      (constantSection P V p) = (ringSharp s).hom.app (op V) ((alpha _ X.log).hom.app (op V)
        ((logSheaf X).obj.map (toIdentity V).op (φ p))) :=
    congrArg (fun m ↦ (ringSharp s).hom.app (op V) ((alpha _ X.log).hom.app (op V) m))
      (constantToLog_app φ V p)
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  apply (regularValue D S.scheme W).injective
  refine (value_map D S (toIdentity W) (ψ p)).trans ?_
  refine Eq.trans ?_ (regularValue_ringSharp D s V _).symm
  refine Eq.trans ?_ (congrArg (projection s V).appTop (value_map D X (toIdentity V) (φ p))).symm
  refine (congrArg W.hom.appTop (hψ p)).trans ?_
  have h₃ := congrArg (fun q ↦ q.appTop (globalValue D X (φ p))) (projection_comp_hom s V)
  refine Eq.trans ?_ (h₃.symm.trans ?_)
  · exact (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop W.hom s) _).symm
  · exact ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop (projection s V) V.hom) _

/- The log morphism to a log scheme with a global chart that is given by a scheme morphism and
a homomorphism on the chart. -/
def homOfChart (hψ : ∀ p, globalValue D S (ψ p) = s.appTop (globalValue D X (φ p))) :
    EtaleLogSchemes.Hom S X :=
  homOfGenerates s ((generates_iff_isChartOver φ).mpr h) (constantToDirectImage s ψ)
    (constantToDirectImage_compatible D hψ)

theorem globalPull_homOfChart
    (hψ : ∀ p, globalValue D S (ψ p) = s.appTop (globalValue D X (φ p))) (p : P) :
    globalPull (homOfChart D h hψ) (φ p) = ψ p := by
  let b := homOfChart D h hψ
  have h₁ : constantToLog φ ≫ monoidSharp b = constantToDirectImage s ψ :=
    comp_monoidSharp_homOfGenerates ..
  have h₂ := ConcreteCategory.congr_hom
    (congrArg (fun q ↦ q.hom.app (op (identityEtale X.scheme))) h₁)
      (constantSection P (identityEtale X.scheme) p)
  have h₃ : (monoidSharp b).hom.app (op (identityEtale X.scheme)) (φ p) =
      (logSheaf S).obj.map (toIdentity ((etaleBaseChange s).obj (identityEtale X.scheme))).op
        (ψ p) := by
    refine Eq.trans ?_ (h₂.trans (constantToDirectImage_app s ψ (identityEtale X.scheme) p))
    refine congrArg ((monoidSharp b).hom.app (op (identityEtale X.scheme))) ?_
    refine Eq.trans ?_ (constantToLog_app φ (identityEtale X.scheme) p).symm
    rw [hom_identityEtale_ext (toIdentity (identityEtale X.scheme)) (𝟙 _)]
    exact (ConcreteCategory.congr_hom ((logSheaf X).obj.map_id _) _).symm
  let l := liftEtale b.map (V := identityEtale S.scheme) (U := identityEtale X.scheme) b.map
    (identityEtale_condition b)
  refine (congrArg ((logSheaf S).obj.map l.op) h₃).trans ?_
  refine (ConcreteCategory.congr_hom ((logSheaf S).obj.map_comp _ _) _).symm.trans ?_
  refine (congrArg (fun q ↦ (logSheaf S).obj.map q.op (ψ p))
    (hom_identityEtale_ext (l ≫ toIdentity _) (𝟙 _))).trans ?_
  exact ConcreteCategory.congr_hom ((logSheaf S).obj.map_id _) _

include D h in
omit [InverseImageTheory.{0}] in
/- A log morphism to a log scheme with a global chart is determined by the underlying scheme
morphism and by the pullback of the sections of the chart. -/
theorem hom_ext_of_isChartOver {b b' : EtaleLogSchemes.Hom S X} (e : b.map = b'.map)
    (e' : ∀ p, globalPull b (φ p) = globalPull b' (φ p)) : b = b' := by
  obtain ⟨b, bl⟩ := b
  obtain ⟨b', bl'⟩ := b'
  obtain rfl : b = b' := e
  congr 1
  apply morphismAlong_ext_of_generates ((generates_iff_isChartOver φ).mpr h) D
  apply constant_hom_ext
  intro V p
  let W := (etaleBaseChange b).obj V
  have key (cl : MorphismAlong S X b) :
      cl.left.hom.app (op V) ((constantToLog φ).hom.app (op V) (constantSection P V p)) =
        (logSheaf S).obj.map (toIdentity W).op (globalPull ⟨b, cl⟩ (φ p)) := by
    refine (congrArg (cl.left.hom.app (op V)) (constantToLog_app φ V p)).trans ?_
    refine (sharp_eq_pull ⟨b, cl⟩ V _).trans ?_
    exact pull_map_toIdentity ⟨b, cl⟩ (W := W) (V := V) _ _ (φ p)
  exact (key bl).trans ((congrArg _ (e' p)).trans (key bl').symm)

end UniversalProperty

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
