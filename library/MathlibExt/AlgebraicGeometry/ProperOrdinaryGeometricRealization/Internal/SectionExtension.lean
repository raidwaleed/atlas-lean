/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Extending a family of sections into an injective sheaf

Take two families of sections indexed by a small type. If all linear relations on a dense
basis satisfied by the first family also hold for the second, the second family factors
through the first when its target is injective. This argument needs no identification of
infinite sheaf coproducts with presheaf coproducts.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SectionExtension

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite

universe u v w

private theorem factor_kernel {A : Type*} [Category* A] [Abelian A] {X Y I : A} [Injective I]
    (f : X ⟶ Y) (g : X ⟶ I) (h : kernel.ι f ≫ g = 0) : ∃ a : Y ⟶ I, f ≫ a = g := by
  let t : Abelian.coimage f ⟶ I := cokernel.desc _ g h
  obtain ⟨a, ha⟩ := Injective.factors t (Abelian.factorThruCoimage f)
  refine ⟨a, ?_⟩
  have he : Abelian.coimage.π f ≫ Abelian.factorThruCoimage f = f := by simp
  rw [← he, Category.assoc, ha]
  exact cokernel.π_desc _ _ _

variable {C : Type v} [Category.{u} C] {D : Type w} [Category.{u} D]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
    (G : D ⥤ C) [G.IsCoverDense J] {ι : Type u}
    {M N : SheafOfModules.{u} R}

/- The free presheaf of modules with basis `ι`. -/
abbrev free (ι : Type u) := (PresheafOfModules.free R.obj).obj ((Functor.const _).obj ι)

/- The map from the free module on `ι` to `M` given by the global sections `a i`. -/
def presentation (a : ι → (SheafOfModules.unit R ⟶ M)) : free R ι ⟶ M.val :=
  PresheafOfModules.freeObjDesc (F := (Functor.const _).obj ι) (G := M.val)
    { app := fun U => ↾fun i => (M.unitHomEquiv (a i)).val U
      naturality := by
        intro U V f
        apply ConcreteCategory.hom_ext
        intro i
        exact ((M.unitHomEquiv (a i)).property f).symm }

/- The map `presentation R a` sends the basis element `i` to the section `a i`. -/
theorem generator (a : ι → (SheafOfModules.unit R ⟶ M)) (U : Cᵒᵖ) (i : ι) :
    ((presentation R a).app U).hom (ModuleCat.freeMk i) =
      ((a i).val.app U).hom (1 : R.obj.obj U) := by
  exact ModuleCat.freeDesc_apply _ _

private theorem dense_ext {P : PresheafOfModules.{u} R.obj} (f g : P ⟶ M.val)
    (h : ∀ U : D, ∀ z : P.obj (op (G.obj U)), (f.app _).hom z = (g.app _).hom z) : f = g := by
  apply PresheafOfModules.hom_ext
  rintro ⟨U⟩
  ext x
  let T := (sheafCompose J (forget AddCommGrpCat.{u})).obj ((SheafOfModules.toSheaf R).obj M)
  refine Functor.IsCoverDense.ext G T U ?_
  intro V a
  exact (PresheafOfModules.naturality_apply f a.op x).symm.trans
    ((h V ((P.map a.op).hom x)).trans (PresheafOfModules.naturality_apply g a.op x))

variable [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

private theorem underlying_injective [Injective M] : Injective M.val := by
  let F := PresheafOfModules.sheafification.{u} (R := R) (𝟙 R.obj)
  let H := SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
  have : H.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (PresheafOfModules.sheafificationAdjunction.{u} (R := R) (𝟙 R.obj))
  exact inferInstanceAs (Injective (H.obj M))

/- Global sections of an injective `N` satisfying the relations of `M` extend to a map. -/
theorem extend [Injective N] (a : ι → (SheafOfModules.unit R ⟶ M))
    (b : ι → (SheafOfModules.unit R ⟶ N))
    (h : ∀ U : D, ∀ z : (free R ι).obj (op (G.obj U)),
      ((presentation R a).app _).hom z = 0 → ((presentation R b).app _).hom z = 0) :
    ∃ t : M ⟶ N, ∀ i, a i ≫ t = b i := by
  have := underlying_injective R (M := N)
  let f := presentation R a
  let g := presentation R b
  have hz : kernel.ι f ≫ g = 0 := by
    apply dense_ext R G
    intro U x
    refine h U (((kernel.ι f).app _).hom x) ?_
    exact congrArg (fun t => (t.app (op (G.obj U))).hom x) (kernel.condition f)
  obtain ⟨t, ht⟩ := factor_kernel f g hz
  refine ⟨⟨t⟩, fun i => N.unitHomEquiv.injective ?_⟩
  refine PresheafOfModules.sections_ext _ _ fun U => ?_
  have he := congrArg (fun t => (t.app U).hom (ModuleCat.freeMk i)) ht
  change (t.app U).hom (((presentation R a).app U).hom (ModuleCat.freeMk i)) =
    ((presentation R b).app U).hom (ModuleCat.freeMk i) at he
  rw [generator, generator] at he
  exact he

omit [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat] in
/- Maps from `M` that agree on generating global sections are equal. -/
theorem unique (a : ι → (SheafOfModules.unit R ⟶ M))
    (h : ∀ U : D, Function.Surjective (((presentation R a).app (op (G.obj U))).hom))
    {t t' : M ⟶ N} (e : ∀ i, a i ≫ t = a i ≫ t') : t = t' := by
  apply SheafOfModules.hom_ext
  apply dense_ext R G
  intro U x
  obtain ⟨z, rfl⟩ := h U x
  have eq : presentation R a ≫ t.val = presentation R a ≫ t'.val := by
    apply PresheafOfModules.freeHomEquiv.injective
    refine NatTrans.ext (funext fun V => ?_)
    apply ConcreteCategory.hom_ext
    intro i
    change (t.val.app V).hom (((presentation R a).app V).hom (ModuleCat.freeMk i)) =
      (t'.val.app V).hom (((presentation R a).app V).hom (ModuleCat.freeMk i))
    rw [generator]
    exact congrArg (fun f => (N.unitHomEquiv f).val V) (e i)
  exact congrArg (fun f => (f.app (op (G.obj U))).hom z) eq

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SectionExtension
