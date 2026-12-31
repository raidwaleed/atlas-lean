/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.SheafCharts
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Point.Over

/-!
# Stalks of constant sheaves and of restrictions to slices

The stalk at a point of the constant sheaf of a monoid is that monoid. The stalk of the
restriction of a sheaf to a slice, at a point above a point of the site, is the stalk of the
sheaf.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}

section Constant

variable [HasSheafify J CommMonCat.{1}] [J.WEqualsLocallyBijective CommMonCat.{1}]
  (P : CommMonCat.{1})

/- The constant section of the constant sheaf with a given value. -/
def constantSection (X : C) : P ⟶ ((constantSheaf J CommMonCat.{1}).obj P).obj.obj (op X) :=
  (toSheafify J ((Functor.const Cᵒᵖ).obj P)).app (op X)

omit [J.WEqualsLocallyBijective CommMonCat.{1}] in
theorem map_constantSection {X Y : C} (g : Y ⟶ X) (p : P) :
    ((constantSheaf J CommMonCat.{1}).obj P).obj.map g.op (constantSection (J := J) P X p) =
      constantSection P Y p :=
  (NatTrans.naturality_apply (toSheafify J ((Functor.const Cᵒᵖ).obj P)) g.op p).symm

section Desc

variable {P} {F : Sheaf J CommMonCat.{1}} (ψ : ∀ X : C, P ⟶ F.obj.obj (op X))
  (hψ : ∀ {X Y : C} (g : Y ⟶ X), ψ X ≫ F.obj.map g.op = ψ Y)

/- A compatible family of homomorphisms from a monoid to the sections of a sheaf gives a map from
the constant sheaf. -/
def constantDesc : (constantSheaf J CommMonCat.{1}).obj P ⟶ F :=
  ((sheafificationAdjunction J CommMonCat.{1}).homEquiv _ _).symm
    { app X := ψ X.unop
      naturality _ _ g := (Category.id_comp _).trans (hψ g.unop).symm }

omit [J.WEqualsLocallyBijective CommMonCat.{1}] in
theorem constantSection_constantDesc (X : C) :
    constantSection P X ≫ (constantDesc ψ hψ).hom.app (op X) = ψ X := by
  have h : toSheafify J ((Functor.const Cᵒᵖ).obj P) ≫ (constantDesc ψ hψ).hom =
      { app X := ψ X.unop
        naturality X Y g := (Category.id_comp _).trans (hψ g.unop).symm } := by
    have := ((sheafificationAdjunction J CommMonCat.{1}).homEquiv
      ((Functor.const Cᵒᵖ).obj P) F).apply_symm_apply
        { app X := ψ X.unop
          naturality X Y g := (Category.id_comp _).trans (hψ g.unop).symm }
    rw [Adjunction.homEquiv_unit] at this
    exact this
  exact NatTrans.congr_app h (op X)

omit [J.WEqualsLocallyBijective CommMonCat.{1}] in
/- Maps from a constant sheaf that agree on the constant sections are equal. -/
theorem constant_hom_ext {a b : (constantSheaf J CommMonCat.{1}).obj P ⟶ F}
    (h : ∀ (X : C) (p : P), a.hom.app (op X) (constantSection P X p) =
      b.hom.app (op X) (constantSection P X p)) : a = b := by
  apply ((sheafificationAdjunction J CommMonCat.{1}).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  ext X p
  exact h X.unop p

end Desc

/- The monoid is the stalk of its constant sheaf. -/
theorem bijective_germ_constantSection (Φ : GrothendieckTopology.Point.{0} J) {X : C}
    (u : Φ.fiber.obj X) : Function.Bijective
      (constantSection P X ≫ germ Φ ((constantSheaf J CommMonCat.{1}).obj P) u) := by
  constructor
  · intro p q h
    obtain ⟨Y, g, y, -, h⟩ := (germ_eq_iff Φ _ _ _ _).mp h
    have h' : constantSection P Y p = constantSection P Y q :=
      (map_constantSection P g p).symm.trans (h.trans (map_constantSection P g q))
    obtain ⟨Z, k, hk, -⟩ := Φ.jointly_surjective _ (Presheaf.equalizerSieve_mem J
      (toSheafify J ((Functor.const Cᵒᵖ).obj P)) (X := op Y) p q h') y
    exact hk
  · intro t
    obtain ⟨Y, y, s, rfl⟩ := exists_germ_eq Φ t
    obtain ⟨Z, k, ⟨p, hp⟩, z, rfl⟩ := Φ.jointly_surjective _ (Presheaf.imageSieve_mem J
      (toSheafify J ((Functor.const Cᵒᵖ).obj P)) (U := op Y) s) y
    refine ⟨p, ?_⟩
    rw [← germ_map]
    refine Eq.trans ?_ (congrArg (germ Φ _ z) hp)
    obtain ⟨W, a, b, w, rfl, rfl⟩ := exists_common_neighborhood Φ u z
    change germ Φ _ _ (constantSection P X p) = germ Φ _ _ (constantSection P Z p)
    rw [← germ_map, ← germ_map, map_constantSection, map_constantSection]

end Constant

section Slice

variable (Φ : GrothendieckTopology.Point.{0} J) {U : C} (u : Φ.fiber.obj U)
  (F : Sheaf J CommMonCat.{1})

/- The stalk of the restriction of a sheaf to a slice maps to the stalk of the sheaf. -/
def sliceStalk : stalk (Φ.over u) ((J.overPullback CommMonCat U).obj F) ⟶ stalk Φ F :=
  (Φ.over u).presheafFiberDesc (P := ((J.overPullback CommMonCat U).obj F).obj)
    (T := stalk Φ F) (fun V v ↦ germ Φ F (X := V.left) v.1) (by
    intro V W i v
    exact Φ.toPresheafFiber_w i.left v.1 F.obj)

private theorem germ_comp_sliceStalk (V : Over U) (v : (Φ.over u).fiber.obj V) :
    germ (Φ.over u) ((J.overPullback CommMonCat U).obj F) v ≫ sliceStalk Φ u F =
      germ Φ F (X := V.left) v.1 :=
  (Φ.over u).toPresheafFiber_presheafFiberDesc (P := ((J.overPullback CommMonCat U).obj F).obj)
    (T := stalk Φ F) (fun V v ↦ germ Φ F (X := V.left) v.1) _ V v

theorem sliceStalk_germ (V : Over U) (v : (Φ.over u).fiber.obj V)
    (s : ((J.overPullback CommMonCat U).obj F).obj.obj (op V)) :
    sliceStalk Φ u F (germ (Φ.over u) ((J.overPullback CommMonCat U).obj F) v s) =
      germ Φ F (X := V.left) v.1 s :=
  ConcreteCategory.congr_hom (germ_comp_sliceStalk Φ u F V v) s

theorem bijective_sliceStalk : Function.Bijective (sliceStalk Φ u F) := by
  constructor
  · intro s t h
    obtain ⟨V, v, s, t, rfl, rfl⟩ := exists_germ_eq₂ (Φ.over u) s t
    obtain ⟨W, a, w, hw, h⟩ := (germ_eq_iff Φ F _ _ _).mp
      ((sliceStalk_germ Φ u F V v s).symm.trans (h.trans (sliceStalk_germ Φ u F V v t)))
    refine (germ_eq_iff (Φ.over u) _ _ _ _).mpr ⟨Over.mk (a ≫ V.hom), Over.homMk a, ⟨w, ?_⟩, ?_, h⟩
    · rw [FunctorToTypes.mem_fromOverSubfunctor_iff]
      have hv := v.2
      rw [FunctorToTypes.mem_fromOverSubfunctor_iff] at hv
      simpa [← hw] using hv
    · exact Subtype.ext hw
  · intro t
    obtain ⟨V, v, s, rfl⟩ := exists_germ_eq Φ t
    obtain ⟨W, a, b, w, rfl, rfl⟩ := exists_common_neighborhood Φ v u
    refine ⟨germ (Φ.over _) ((J.overPullback CommMonCat U).obj F) (X := Over.mk b)
      ⟨w, by rw [FunctorToTypes.mem_fromOverSubfunctor_iff]; rfl⟩ (F.obj.map a.op s), ?_⟩
    exact (sliceStalk_germ _ _ _ _ _ _).trans (germ_map Φ F a w s)

end Slice

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
