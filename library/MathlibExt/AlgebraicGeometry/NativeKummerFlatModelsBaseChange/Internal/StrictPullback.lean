/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.FineSaturated
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.StrictLift
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModels

/-!
# Pullbacks along strict morphisms of fine saturated log schemes

A log morphism to the target of a strict morphism lifts along it uniquely as soon as its
underlying map is lifted. Therefore the pullback of a strict morphism in the category of fine
saturated log schemes exists, is strict and has the pullback of schemes as underlying scheme.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open LogStructures EtaleLogSchemes EtaleLogDiagrams SmallEtaleGeometry EtaleLogNativeCategory
open KatoChartCoefficientModels NativeKummerFlatModels GeometricLogGhosts

namespace MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal

variable [InverseImageTheory.{0}] [N : NativeCategoryModel.{0}] (D : RegularSectionComparisons)

section Category

variable {S X Y Z : LogScheme.{0}}

include D in
/- Lifting along a strict morphism, in the category of log schemes. -/
private theorem exists_lift_comp_eq {f : X ⟶ Y} (hf : IsStrict f) (s : S.scheme ⟶ X.scheme)
    (a : S ⟶ Y) (h : s ≫ f.map = a.map) : ∃ b : S ⟶ X, b.map = s ∧ b ≫ f = a := by
  obtain ⟨b, hb, hb'⟩ := exists_lift_of_isStrict D hf s a h
  have hm : (b ≫ f).map = a.map := by rw [comp_map, hb, h]
  refine ⟨b, hb, hom_ext hm fun W U e he m ↦ ?_⟩
  have he' : e ≫ U.hom = (W.hom ≫ b.map) ≫ f.map := by rw [he, comp_map, Category.assoc]
  let c : W.left ⟶ ((etaleBaseChange f.map).obj U).left := pullback.lift e (W.hom ≫ b.map) he'
  have hc : c ≫ ((etaleBaseChange f.map).obj U).hom = W.hom ≫ b.map := pullback.lift_snd _ _ _
  have hce : c ≫ projection f.map U = e := pullback.lift_fst _ _ _
  have h₁ : (c ≫ projection f.map U) ≫ U.hom = W.hom ≫ (b ≫ f).map := by rw [hce, he]
  have h₂ : (c ≫ projection f.map U) ≫ U.hom = W.hom ≫ a.map := by rw [h₁, hm]
  have e₁ := pull_comp b f c (projection f.map U) hc (projection_comp_hom f.map U) h₁ m
  have e₂ := hb' W _ U c (projection f.map U) hc (projection_comp_hom f.map U) h₂ m
  have e₃ := e₁.trans e₂
  simp only [hce] at e₃
  exact e₃

include D in
/- Uniqueness of lifts along a strict morphism, in the category of log schemes. -/
private theorem lift_unique {f : X ⟶ Y} (hf : IsStrict f) {b b' : S ⟶ X} (h : b.map = b'.map)
    (h' : b ≫ f = b' ≫ f) : b = b' := by
  refine hom_ext_of_isStrict D hf h fun W V U c d hc hd m ↦ ?_
  have h₁ : (c ≫ d) ≫ U.hom = W.hom ≫ (b ≫ f).map := by
    rw [Category.assoc, hd, ← Category.assoc, hc, comp_map, Category.assoc]
  have h₂ : (c ≫ d) ≫ U.hom = W.hom ≫ (b' ≫ f).map := by rw [h₁, h']
  rw [← pull_comp b f c d hc hd h₁ m, ← pull_comp b' f c d _ hd h₂ m]
  congr 2

section Stalk

variable {Ω : Type} [Field Ω] [IsSepClosed Ω]

/- The map of stalks induced by a log morphism, with a given image point. -/
def stalkHomOf (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X.scheme) (y : Spec (.of Ω) ⟶ Y.scheme)
    (h : x ≫ f.map = y) : stalk (point y) (logSheaf Y) ⟶ stalk (point x) (logSheaf X) :=
  eqToHom (by rw [h]) ≫ stalkHom f x

theorem stalkHomOf_germ (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X.scheme) (y : Spec (.of Ω) ⟶ Y.scheme)
    (h : x ≫ f.map = y) {U : Y.scheme.Etale} {V : X.scheme.Etale} (a : (point y).fiber.obj U)
    (v : (point x).fiber.obj V) (c : V.left ⟶ U.left) (hc : c ≫ U.hom = V.hom ≫ f.map)
    (e : v.left ≫ c = a.left) (m : Sections Y U) :
    stalkHomOf f x y h (germ (point y) (logSheaf Y) a m) =
      germ (point x) (logSheaf X) v (pull f c hc m) := by
  subst h
  refine Eq.trans ?_ (stalkHom_germ f x a v c hc e m)
  exact congrArg (stalkHom f x) rfl

theorem isStrict_iff_stalkHomOf (f : X ⟶ Y) : IsStrict f ↔ ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X.scheme) (y : Spec (.of Ω) ⟶ Y.scheme) (h : x ≫ f.map = y),
      IsChartMap (stalkHomOf f x y h).hom := by
  have e (Ω : Type) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X.scheme) :
      stalkHomOf f x _ rfl = stalkHom f x := Category.id_comp _
  rw [isStrict_iff_isChartMap]
  constructor
  · rintro H Ω _ _ x _ rfl
    rw [e]
    exact H Ω x
  · intro H Ω _ _ x
    rw [← e]
    exact H Ω x _ rfl

/- The map of stalks of a composite. -/
theorem stalkHomOf_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Spec (.of Ω) ⟶ X.scheme)
    (y : Spec (.of Ω) ⟶ Y.scheme) (z : Spec (.of Ω) ⟶ Z.scheme) (h : x ≫ f.map = y)
    (h' : y ≫ g.map = z) (h'' : x ≫ (f ≫ g).map = z) :
    stalkHomOf (f ≫ g) x z h'' = stalkHomOf g y z h' ≫ stalkHomOf f x y h := by
  ext m
  obtain ⟨U, a, m, rfl⟩ := exists_germ_eq (point z) m
  let V := (etaleBaseChange g.map).obj U
  let W := (etaleBaseChange f.map).obj V
  subst h'
  subst h
  let v := geometricLift g.map (x ≫ f.map) U a
  let w := geometricLift f.map x V v
  have hv : v.left ≫ projection g.map U = a.left := pullback.lift_fst _ _ _
  have hw : w.left ≫ projection f.map V = v.left := pullback.lift_fst _ _ _
  have hc : (projection f.map V ≫ projection g.map U) ≫ U.hom = W.hom ≫ (f ≫ g).map := by
    rw [comp_map]
    exact projection_projection_comp_hom f.map g.map U
  refine (stalkHomOf_germ (f ≫ g) x _ h'' a w (projection f.map V ≫ projection g.map U) hc (by
    rw [← Category.assoc, hw, hv]) m).trans ?_
  refine Eq.trans ?_ (congrArg (stalkHomOf f x _ rfl) (stalkHomOf_germ g _ _ rfl a v
    (projection g.map U) (projection_comp_hom g.map U) hv m)).symm
  refine Eq.trans ?_ (stalkHomOf_germ f x _ rfl v w (projection f.map V)
    (projection_comp_hom f.map V) hw _).symm
  rw [pull_comp f g (projection f.map V) (projection g.map U) (projection_comp_hom f.map V)
    (projection_comp_hom g.map U) hc m]

end Stalk

/- The composite of strict morphisms is strict. -/
theorem isStrict_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsStrict f) (hg : IsStrict g) :
    IsStrict (f ≫ g) := by
  rw [isStrict_iff_stalkHomOf] at hf hg ⊢
  intro Ω _ _ x z h
  have h' : (x ≫ f.map) ≫ g.map = z := by rw [← h, comp_map, Category.assoc]
  rw [stalkHomOf_comp f g x _ z rfl h' h]
  exact (hf Ω x _ rfl).comp (hg Ω _ z h')

private theorem stalkHomOf_id {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X.scheme)
    (h : x ≫ EtaleLogSchemes.Hom.map (𝟙 X) = x) : stalkHomOf (𝟙 X) x x h = 𝟙 _ := by
  ext m
  obtain ⟨U, a, m, rfl⟩ := exists_germ_eq (point x) m
  have hc : (𝟙 U : U ⟶ U).left ≫ U.hom = U.hom ≫ EtaleLogSchemes.Hom.map (𝟙 X) := by
    rw [id_map]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  refine (stalkHomOf_germ (𝟙 X) x x h a a (𝟙 U : U ⟶ U).left hc (Category.comp_id _) m).trans ?_
  rw [pull_id X (𝟙 U) hc m]
  exact congrArg _ (ConcreteCategory.congr_hom ((logSheaf X).obj.map_id _) m)

/- Isomorphisms of log schemes are strict. -/
theorem isStrict_of_isIso (f : X ⟶ Y) [IsIso f] : IsStrict f := by
  rw [isStrict_iff_stalkHomOf]
  intro Ω _ _ x y h
  have h' : y ≫ (inv f).map = x := by
    rw [← h, Category.assoc, ← comp_map, IsIso.hom_inv_id, id_map, Category.comp_id]
  have h₁ : y ≫ (inv f ≫ f).map = y := by rw [IsIso.inv_hom_id, id_map, Category.comp_id]
  have h₂ : x ≫ (f ≫ inv f).map = x := by rw [IsIso.hom_inv_id, id_map, Category.comp_id]
  have e₁ : stalkHomOf f x y h ≫ stalkHomOf (inv f) y x h' = 𝟙 _ := by
    rw [← stalkHomOf_comp (inv f) f y x y h' h h₁]
    simp only [IsIso.inv_hom_id]
    exact stalkHomOf_id y _
  have e₂ : stalkHomOf (inv f) y x h' ≫ stalkHomOf f x y h = 𝟙 _ := by
    rw [← stalkHomOf_comp f (inv f) x y x h h' h₂]
    simp only [IsIso.hom_inv_id]
    exact stalkHomOf_id x _
  have : IsIso (stalkHomOf f x y h) := ⟨⟨_, e₁, e₂⟩⟩
  exact .of_bijective (ConcreteCategory.bijective_of_isIso (stalkHomOf f x y h))

end Category

section FineSaturated

variable {X X' W Z : FineSaturatedSchemes}

include D in
/- The pullback of a strict morphism along any morphism of fine saturated log schemes. -/
theorem exists_strict_pullback (j : X' ⟶ X) (hj : IsStrict j.hom) (p : W ⟶ X) :
    ∃ (W' : FineSaturatedSchemes) (a : W' ⟶ X') (b : W' ⟶ W), IsPullback a b j p ∧
      IsStrict b.hom ∧ IsPullback a.hom.map b.hom.map j.hom.map p.hom.map := by
  let P := pullback j.hom.map p.hom.map
  let t : P ⟶ W.obj.scheme := pullback.snd _ _
  let b : strictLift W.obj t ⟶ W.obj := strictLiftHom W.obj t
  have hb : IsStrict b := isStrict_strictLiftHom W.obj t
  let W' : FineSaturatedSchemes := ⟨strictLift W.obj t, isFineSaturated_of_isStrict hb W.property⟩
  obtain ⟨a, ha, ha'⟩ := exists_lift_comp_eq D hj (S := W'.obj) (pullback.fst _ _) (b ≫ p.hom)
    (by rw [comp_map]; exact pullback.condition)
  refine ⟨W', ObjectProperty.homMk a, ObjectProperty.homMk b, ?_, hb, ?_⟩
  · have hw : (ObjectProperty.homMk a : W' ⟶ X') ≫ j = (ObjectProperty.homMk b : W' ⟶ W) ≫ p :=
      ObjectProperty.hom_ext _ ha'
    have key (G : FineSaturatedSchemes) (x : G ⟶ X') (w : G ⟶ W) (e : x ≫ j = w ≫ p) :
        ∃ c : G ⟶ W', c ≫ ObjectProperty.homMk a = x ∧ c ≫ ObjectProperty.homMk b = w := by
      have e' : x.hom ≫ j.hom = w.hom ≫ p.hom := congrArg InducedCategory.Hom.hom e
      have e₀ : x.hom.map ≫ j.hom.map = w.hom.map ≫ p.hom.map := by
        rw [← comp_map, ← comp_map, e']
      obtain ⟨c, hc, hc'⟩ := exists_lift_comp_eq D hb (pullback.lift x.hom.map w.hom.map e₀) w.hom
        (pullback.lift_snd _ _ _)
      have hcx : c ≫ a = x.hom := by
        apply lift_unique D hj
        · rw [comp_map, hc, ha]
          exact pullback.lift_fst _ _ _
        · rw [Category.assoc, ha', ← Category.assoc, hc', e']
      exact ⟨ObjectProperty.homMk c, ObjectProperty.hom_ext _ hcx, ObjectProperty.hom_ext _ hc'⟩
    choose l hl₁ hl₂ using fun s : PullbackCone j p ↦ key s.pt s.fst s.snd s.condition
    refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw l hl₁ hl₂ fun s m h₁ h₂ ↦ ?_⟩⟩
    apply ObjectProperty.hom_ext
    have h₁' : m.hom ≫ a = (l s).hom ≫ a := congrArg InducedCategory.Hom.hom (h₁.trans (hl₁ s).symm)
    have h₂' : m.hom ≫ b = (l s).hom ≫ b := congrArg InducedCategory.Hom.hom (h₂.trans (hl₂ s).symm)
    refine lift_unique D hb (pullback.hom_ext ?_ ?_) h₂'
    · have := congrArg EtaleLogSchemes.Hom.map h₁'
      rwa [comp_map, comp_map, ha] at this
    · have := congrArg EtaleLogSchemes.Hom.map h₂'
      rwa [comp_map, comp_map] at this
  · change IsPullback a.map t _ _
    rw [ha]
    exact IsPullback.of_hasPullback _ _

end FineSaturated

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
