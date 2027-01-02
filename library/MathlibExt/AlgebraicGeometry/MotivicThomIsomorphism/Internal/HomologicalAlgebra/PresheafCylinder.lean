/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Products with a fixed object and cylinders of presheaves

Products with a fixed object `T` of a site form a continuous functor. The cylinder of a presheaf
of modules `M` has the sections `Hom(U, T) →₀ M(U)`. It is left adjoint to precomposition with the
product functor.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
open CategoryTheory CategoryTheory.Limits Opposite

universe w

variable {C : Type*} [Category.{0} C]

/- Products with a fixed object, as a functor with its two projections. -/
structure ProductWith (T : C) where
  /- The product functor. -/
  functor : C ⥤ C
  /- The first projection. -/
  fst : functor ⟶ 𝟭 C
  /- The second projection. -/
  snd : ∀ U, functor.obj U ⟶ T
  map_snd : ∀ {U V : C} (f : U ⟶ V), functor.map f ≫ snd V = snd U
  /- The map with given components. -/
  lift : ∀ {V U : C}, (V ⟶ U) → (V ⟶ T) → (V ⟶ functor.obj U)
  lift_fst : ∀ {V U : C} (a : V ⟶ U) (b : V ⟶ T), lift a b ≫ fst.app U = a
  lift_snd : ∀ {V U : C} (a : V ⟶ U) (b : V ⟶ T), lift a b ≫ snd U = b
  hom_ext : ∀ {V U : C} (a b : V ⟶ functor.obj U), a ≫ fst.app U = b ≫ fst.app U →
    a ≫ snd U = b ≫ snd U → a = b

namespace ProductWith
variable {T : C} (t : ProductWith T)

lemma map_fst {U V : C} (f : U ⟶ V) : t.functor.map f ≫ t.fst.app V = t.fst.app U ≫ f :=
  t.fst.naturality f

/- Every map to a product factors through the graph of its second component. -/
private lemma eq_graph {V U : C} (h : V ⟶ t.functor.obj U) :
    t.lift (𝟙 V) (h ≫ t.snd U) ≫ t.functor.map (h ≫ t.fst.app U) = h := by
  apply t.hom_ext
  · rw [Category.assoc, map_fst, ← Category.assoc, lift_fst, Category.id_comp]
    rfl
  · rw [Category.assoc, map_snd, lift_snd]
    rfl

lemma comp_lift {V' V U : C} (g : V' ⟶ V) (a : V ⟶ U) (b : V ⟶ T) :
    g ≫ t.lift a b = t.lift (g ≫ a) (g ≫ b) := by
  apply t.hom_ext
  · rw [Category.assoc, lift_fst, lift_fst]
  · rw [Category.assoc, lift_snd, lift_snd]

lemma lift_map {V U U' : C} (a : V ⟶ U) (b : V ⟶ T) (g : U ⟶ U') :
    t.lift a b ≫ t.functor.map g = t.lift (a ≫ g) b := by
  apply t.hom_ext
  · rw [Category.assoc, map_fst, ← Category.assoc, lift_fst, lift_fst]
  · rw [Category.assoc, map_snd, lift_snd, lift_snd]

/- **Products with a fixed object are continuous** for every topology. -/
theorem isContinuous (J : GrothendieckTopology C) : t.functor.IsContinuous J J := by
  apply Functor.isContinuous_of_coverPreserving
  · constructor
    intro ℱ Z S x hx Y₁ Y₂ X f₁ f₂ g₁ g₂ hg₁ hg₂ e
    have hb : f₁ ≫ t.snd Y₁ = f₂ ≫ t.snd Y₂ := by
      have e' := congrArg (· ≫ t.snd Z) e
      simpa only [Category.assoc, map_snd] using e'
    have ha : (f₁ ≫ t.fst.app Y₁) ≫ g₁ = (f₂ ≫ t.fst.app Y₂) ≫ g₂ := by
      have e' := congrArg (· ≫ t.fst.app Z) e
      simpa only [Category.assoc, map_fst] using e'
    have hc := hx (f₁ ≫ t.fst.app Y₁) (f₂ ≫ t.fst.app Y₂) hg₁ hg₂ ha
    have h₁ : ℱ.obj.map f₁.op (x g₁ hg₁) = ℱ.obj.map (t.lift (𝟙 X) (f₁ ≫ t.snd Y₁)).op
        (ℱ.obj.map (t.functor.map (f₁ ≫ t.fst.app Y₁)).op (x g₁ hg₁)) := by
      rw [← ConcreteCategory.comp_apply, ← ℱ.obj.map_comp, ← op_comp, eq_graph]
    have h₂ : ℱ.obj.map f₂.op (x g₂ hg₂) = ℱ.obj.map (t.lift (𝟙 X) (f₂ ≫ t.snd Y₂)).op
        (ℱ.obj.map (t.functor.map (f₂ ≫ t.fst.app Y₂)).op (x g₂ hg₂)) := by
      rw [← ConcreteCategory.comp_apply, ← ℱ.obj.map_comp, ← op_comp, eq_graph]
    rw [h₁, h₂, hb]
    exact congrArg _ hc
  · constructor
    intro U S hS
    refine J.superset_covering ?_ (J.pullback_stable (t.fst.app U) hS)
    intro V h hh
    exact ⟨V, h ≫ t.fst.app U, t.lift (𝟙 V) (h ≫ t.snd U), hh, (t.eq_graph h).symm⟩

end ProductWith

variable (T : C) {R : Type*} [Ring R]

/- The cylinder of a presheaf of modules: finite sums of sections indexed by maps to `T`. -/
def cylinder : (Cᵒᵖ ⥤ ModuleCat.{w} R) ⥤ (Cᵒᵖ ⥤ ModuleCat.{w} R) where
  obj M :=
    { obj U := ModuleCat.of R ((U.unop ⟶ T) →₀ M.obj U)
      map {U V} a := ModuleCat.ofHom
        ((Finsupp.lmapDomain (M.obj V) R (fun f : U.unop ⟶ T => a.unop ≫ f)).comp
          (Finsupp.mapRange.linearMap (M.map a).hom))
      map_id U := by
        apply ModuleCat.hom_ext
        apply Finsupp.lhom_ext
        intro f m
        simp
      map_comp a b := by
        apply ModuleCat.hom_ext
        apply Finsupp.lhom_ext
        intro f m
        simp }
  map φ :=
    { app U := ModuleCat.ofHom (Finsupp.mapRange.linearMap (φ.app U).hom)
      naturality U V a := by
        apply ModuleCat.hom_ext
        apply Finsupp.lhom_ext
        intro f m
        simp [] }
  map_id M := by
    ext U : 2
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro f m
    simp
  map_comp φ ψ := by
    ext U : 2
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro f m
    simp

section Formulas
variable {T}
variable {M N : Cᵒᵖ ⥤ ModuleCat.{w} R}

/- One summand of the cylinder. -/
def cyl (M : Cᵒᵖ ⥤ ModuleCat.{w} R) {U : Cᵒᵖ} (f : U.unop ⟶ T) (m : M.obj U) :
    ((cylinder T).obj M).obj U := Finsupp.single f m

lemma cylinder_map_cyl {U V : Cᵒᵖ} (a : U ⟶ V) (f : U.unop ⟶ T) (m : M.obj U) :
    ((cylinder T).obj M).map a (cyl M f m) = cyl M (a.unop ≫ f) (M.map a m) := by
  change (Finsupp.lmapDomain (M.obj V) R (fun f : U.unop ⟶ T => a.unop ≫ f))
    (Finsupp.mapRange.linearMap (M.map a).hom (Finsupp.single f m)) = _
  simp [cyl]

lemma cylinder_app_cyl (φ : M ⟶ N) {U : Cᵒᵖ} (f : U.unop ⟶ T) (m : M.obj U) :
    ((cylinder T).map φ).app U (cyl M f m) = cyl N f (φ.app U m) := by
  change Finsupp.mapRange.linearMap (φ.app U).hom (Finsupp.single f m) = _
  simp [cyl]

/- Maps out of a cylinder are determined on its summands. -/
lemma cylinder_ext {U : Cᵒᵖ} {X : ModuleCat.{w} R} (a b : ((cylinder T).obj M).obj U ⟶ X)
    (h : ∀ (f : U.unop ⟶ T) (m : M.obj U), a (cyl M f m) = b (cyl M f m)) : a = b := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  exact h

/- The map out of a cylinder with given values on its summands. -/
def cylinderDesc {U : Cᵒᵖ} {X : ModuleCat.{w} R} (g : (U.unop ⟶ T) → (M.obj U ⟶ X)) :
    ((cylinder T).obj M).obj U ⟶ X := ModuleCat.ofHom (Finsupp.lsum ℕ fun f => (g f).hom)

lemma cylinderDesc_cyl {U : Cᵒᵖ} {X : ModuleCat.{w} R} (g : (U.unop ⟶ T) → (M.obj U ⟶ X))
    (f : U.unop ⟶ T) (m : M.obj U) : cylinderDesc g (cyl M f m) = g f m := by
  change Finsupp.lsum ℕ (fun f => (g f).hom) (Finsupp.single f m) = _
  simp

/- The inclusion of one summand. -/
def cylHom (M : Cᵒᵖ ⥤ ModuleCat.{w} R) {U : Cᵒᵖ} (f : U.unop ⟶ T) :
    M.obj U ⟶ ((cylinder T).obj M).obj U := ModuleCat.ofHom (Finsupp.lsingle f)

variable (T) in
/- The projection of the cylinder. -/
def cylinderProj : cylinder (R := R) T ⟶ 𝟭 (Cᵒᵖ ⥤ ModuleCat.{w} R) where
  app M :=
    { app U := cylinderDesc fun _ => 𝟙 (M.obj U)
      naturality U V a := by
        apply cylinder_ext
        intro f m
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, cylinder_map_cyl,
          cylinderDesc_cyl, cylinderDesc_cyl]
        rfl }
  naturality M N φ := by
    ext U : 2
    apply cylinder_ext
    intro f m
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, cylinder_app_cyl, cylinderDesc_cyl, cylinderDesc_cyl]
    rfl

lemma cylinderProj_cyl {U : Cᵒᵖ} (f : U.unop ⟶ T) (m : M.obj U) :
    ((cylinderProj T).app M).app U (cyl M f m) = m :=
  cylinderDesc_cyl _ _ _

/- The cylinder preserves injective maps of sections. -/
lemma cylinder_injective (φ : M ⟶ N) (U : Cᵒᵖ) (h : Function.Injective (φ.app U)) :
    Function.Injective (((cylinder T).map φ).app U) :=
  Finsupp.mapRange_injective _ (map_zero (φ.app U).hom) h

instance cylinder_mono (φ : M ⟶ N) [Mono φ] : Mono ((cylinder T).map φ) := by
  have (U : Cᵒᵖ) : Mono (((cylinder T).map φ).app U) :=
    ConcreteCategory.mono_of_injective _ (cylinder_injective φ U
      ((ModuleCat.mono_iff_injective (φ.app U)).1 inferInstance))
  exact NatTrans.mono_of_mono_app _

end Formulas

variable {T} (t : ProductWith T)

/- Precomposition with the product functor. -/
abbrev pathObj : (Cᵒᵖ ⥤ ModuleCat.{w} R) ⥤ (Cᵒᵖ ⥤ ModuleCat.{w} R) :=
  (Functor.whiskeringLeft Cᵒᵖ Cᵒᵖ (ModuleCat.{w} R)).obj t.functor.op

/- The unit: a section, pulled back to the product and indexed by the second projection. -/
def cylinderUnit : 𝟭 (Cᵒᵖ ⥤ ModuleCat.{w} R) ⟶ cylinder T ⋙ pathObj t where
  app M :=
    { app U := M.map (t.fst.app U.unop).op ≫
        cylHom (U := op (t.functor.obj U.unop)) M (t.snd U.unop)
      naturality U V a := by
        ext m
        change cyl M _ (M.map _ (M.map a m)) =
          ((cylinder T).obj M).map (t.functor.op.map a) (cyl M _ (M.map _ m))
        rw [cylinder_map_cyl, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
          ← M.map_comp, ← M.map_comp]
        congr 1
        · exact (t.map_snd a.unop).symm
        · exact congrArg (fun b => M.map b m) (congrArg Quiver.Hom.op (t.map_fst a.unop).symm) }
  naturality M N φ := by
    ext U m
    change cyl N _ (N.map _ (φ.app U m)) = ((cylinder T).map φ).app _ (cyl M _ (M.map _ m))
    rw [cylinder_app_cyl]
    exact congrArg _ (ConcreteCategory.congr_hom (φ.naturality (t.fst.app U.unop).op) m).symm

/- The counit: restriction along the graph of the index. -/
def cylinderCounit : pathObj t ⋙ cylinder T ⟶ 𝟭 (Cᵒᵖ ⥤ ModuleCat.{w} R) where
  app N :=
    { app U := cylinderDesc fun f => N.map (t.lift (𝟙 U.unop) f).op
      naturality U V a := by
        apply cylinder_ext
        intro f m
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
        change cylinderDesc _ (((cylinder T).obj (t.functor.op ⋙ N)).map a
          (cyl (t.functor.op ⋙ N) f m)) = N.map a (cylinderDesc _ (cyl _ f m))
        rw [cylinder_map_cyl, cylinderDesc_cyl, cylinderDesc_cyl]
        change N.map _ (N.map (t.functor.map a.unop).op m) = N.map a (N.map _ m)
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← N.map_comp,
          ← N.map_comp]
        refine congrArg (fun b => N.map b m) (Quiver.Hom.unop_inj ?_)
        change t.lift (𝟙 V.unop) (a.unop ≫ f) ≫ t.functor.map a.unop =
          a.unop ≫ t.lift (𝟙 U.unop) f
        rw [t.lift_map, t.comp_lift, Category.id_comp, Category.comp_id] }
  naturality M N φ := by
    ext U : 2
    apply cylinder_ext
    intro f m
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply]
    change cylinderDesc _ (((cylinder T).map (Functor.whiskerLeft t.functor.op φ)).app U
      (cyl _ f m)) = φ.app U (cylinderDesc _ (cyl _ f m))
    rw [cylinder_app_cyl, cylinderDesc_cyl, cylinderDesc_cyl]
    exact (ConcreteCategory.congr_hom (φ.naturality (t.lift (𝟙 U.unop) f).op) m).symm

section Triangles
variable {t}
variable {M N : Cᵒᵖ ⥤ ModuleCat.{w} R}

private lemma cylinderUnit_apply (U : Cᵒᵖ) (m : M.obj U) :
    ((cylinderUnit t).app M).app U m =
      cyl (U := op (t.functor.obj U.unop)) M (t.snd U.unop) (M.map (t.fst.app U.unop).op m) := rfl

private lemma cylinderCounit_cyl {U : Cᵒᵖ} (f : U.unop ⟶ T)
    (n : N.obj (op (t.functor.obj U.unop))) :
    ((cylinderCounit t).app N).app U (cyl (U := U) (t.functor.op ⋙ N) f n) =
      N.map (t.lift (𝟙 U.unop) f).op n :=
  cylinderDesc_cyl (U := U) (M := t.functor.op ⋙ N) _ f n

lemma triangle_left {U : Cᵒᵖ} (f : U.unop ⟶ T) (m : M.obj U) :
    ((cylinderCounit t).app ((cylinder T).obj M)).app U
      (((cylinder T).map ((cylinderUnit t).app M)).app U (cyl M f m)) = cyl M f m := by
  have e₁ : ((cylinder T).map ((cylinderUnit t).app M)).app U (cyl M f m) =
      cyl (U := U) (t.functor.op ⋙ (cylinder T).obj M) f (((cylinderUnit t).app M).app U m) :=
    cylinder_app_cyl _ f m
  rw [e₁, cylinderCounit_cyl, cylinderUnit_apply]
  have e₂ := cylinder_map_cyl (M := M) (t.lift (𝟙 U.unop) f).op (t.snd U.unop)
    (M.map (t.fst.app U.unop).op m)
  refine e₂.trans ?_
  rw [← ConcreteCategory.comp_apply, ← M.map_comp]
  have h₁ : (t.lift (𝟙 U.unop) f).op.unop ≫ t.snd U.unop = f := t.lift_snd _ _
  have h₂ : (t.fst.app U.unop).op ≫ (t.lift (𝟙 U.unop) f).op = 𝟙 U :=
    Quiver.Hom.unop_inj (t.lift_fst _ _)
  rw [h₁, h₂]
  exact congrArg (cyl M f) (ConcreteCategory.congr_hom (M.map_id U) m)

lemma triangle_right {U : Cᵒᵖ} (n : N.obj (op (t.functor.obj U.unop))) :
    ((cylinderCounit t).app N).app (op (t.functor.obj U.unop))
      (((cylinderUnit t).app (t.functor.op ⋙ N)).app U n) = n := by
  rw [cylinderUnit_apply (M := t.functor.op ⋙ N)]
  refine (cylinderCounit_cyl (U := op (t.functor.obj U.unop)) _ _).trans ?_
  change N.map _ (N.map (t.functor.map (t.fst.app U.unop)).op n) = n
  rw [← ConcreteCategory.comp_apply, ← N.map_comp]
  have h : (t.functor.map (t.fst.app U.unop)).op ≫
      (t.lift (𝟙 (t.functor.obj U.unop)) (t.snd U.unop)).op = 𝟙 _ := by
    apply Quiver.Hom.unop_inj
    have e := t.eq_graph (𝟙 (t.functor.obj U.unop))
    rwa [Category.id_comp, Category.id_comp] at e
  exact (congrArg (fun b => N.map b n) h).trans (ConcreteCategory.congr_hom (N.map_id _) n)

end Triangles

/- **The cylinder is left adjoint to precomposition with the product functor.** -/
def cylinderAdj : cylinder (R := R) T ⊣ pathObj t where
  unit := cylinderUnit t
  counit := cylinderCounit t
  left_triangle_components M := by
    apply NatTrans.ext
    funext U
    apply cylinder_ext
    exact triangle_left
  right_triangle_components N := by
    apply NatTrans.ext
    funext U
    ext n
    exact triangle_right n

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
