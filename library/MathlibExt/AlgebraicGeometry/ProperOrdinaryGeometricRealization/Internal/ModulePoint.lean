/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.PointStalk
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.SheafCells

/-!
# Fibres of sheaves of modules on a site

The stalk functor at a point of a ringed site and its adjunction with skyscrapers are those of
`MathlibExt.Algebra.Category.ModuleCat.Sheaf.PointStalk`. Every element of a stalk comes from a
section, and the underlying additive group agrees with the usual fibre functor for abelian
sheaves. Stalks carry free representables to projective modules, since an epimorphism of modules
lifts each member of a family separately.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.ModulePoint

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite

universe u v

/- A linear map, as a morphism of modules. -/
def bundled {A : Type u} [Ring A] {X Y : ModuleCat.{u} A} (f : X →ₗ[A] Y) : X ⟶ Y :=
  ModuleCat.ofHom f

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) (p : J.Point.{u})

/- The stalk of the structure ring at the point `p`. -/
abbrev ring : RingCat.{u} := SheafOfModules.pointRing p R

/- The stalk functor at the point `p`. -/
abbrev stalk : SheafOfModules.{u} R ⥤ ModuleCat.{u} (ring R p) := SheafOfModules.stalkFunctor p

/- The stalk functor is left adjoint to the skyscraper functor. -/
abbrev adj : stalk R p ⊣ SheafOfModules.skyscraperModuleFunctor p :=
  SheafOfModules.stalkSkyscraperAdjunction p

/- The germ of a section at a point of its fibre. -/
abbrev germModule (M : SheafOfModules.{u} R) (U : C) (x : p.fiber.obj U) :
    M.val.obj (op U) →+ (stalk R p).obj M :=
  (p.toPresheafFiber U x M.val.presheaf).hom

/- Maps of sheaves of modules commute with germs. -/
theorem germ_natural {M N : SheafOfModules.{u} R} (f : M ⟶ N) (U : C) (x : p.fiber.obj U)
    (m : M.val.obj (op U)) :
    ((stalk R p).map f).hom (germModule R p M U x m) =
      germModule R p N U x ((f.val.app (op U)).hom m) := by
  let G := PresheafOfModules.pushforward₀.{u} (Functor.Elements.π p.fiber) R.obj
  exact PresheafOfModules.ModuleColimit.map_apply (p.isColimitPresheafFiberCocone R.obj)
    (colimit.isColimit (G.obj M.val).presheaf) (colimit.isColimit (G.obj N.val).presheaf)
    (G.map f.val) (U := op (p.fiber.elementsMk U x)) m

/- Every element of the stalk is the germ of a section. -/
theorem representative (M : SheafOfModules.{u} R) (m : (stalk R p).obj M) :
    ∃ (U : C) (x : p.fiber.obj U) (s : M.val.obj (op U)), germModule R p M U x s = m := by
  let G := PresheafOfModules.pushforward₀.{u} (Functor.Elements.π p.fiber) R.obj
  obtain ⟨i, a, e⟩ := PresheafOfModules.ModuleColimit.ιM_jointly_surjective
    (hcR := p.isColimitPresheafFiberCocone R.obj)
    (hcM := colimit.isColimit (G.obj M.val).presheaf) m
  exact ⟨i.unop.1, i.unop.2, a, e⟩

/- The underlying group of the stalk is the stalk of the underlying sheaf. -/
def underlying : stalk R p ⋙ forget₂ _ AddCommGrpCat.{u} ≅
    SheafOfModules.toSheaf R ⋙ p.sheafFiber := by
  refine NatIso.ofComponents (fun M => Iso.refl _) ?_
  intro M N f
  erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  ext m
  obtain ⟨U, x, a, rfl⟩ := representative R p M m
  exact (germ_natural R p f U x a).trans
    (p.toPresheafFiber_naturality_apply ((SheafOfModules.toSheaf _).map f).hom U x a).symm

variable [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/- The stalks of free cells are projective. -/
theorem cell_projective (U : C) : Projective ((stalk R p).obj (SheafCells.cell R U)) where
  factors {Y Z} f g hg := by
    let M := SheafCells.cell R U
    let a := SheafCells.sections R U _ ((adj R p).homEquiv M Z f)
    have h := (ModuleCat.epi_iff_surjective g).1 hg
    choose b hb using fun x : p.fiber.obj U => h (a x)
    let t := (SheafCells.sections R U ((SheafOfModules.skyscraperModuleFunctor p).obj Y)).symm b
    refine ⟨((adj R p).homEquiv M Y).symm t, ?_⟩
    apply ((adj R p).homEquiv M Z).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    apply (SheafCells.sections R U _).injective
    rw [SheafCells.sections_post, show t = _ from rfl, Equiv.apply_symm_apply]
    exact funext hb

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.ModulePoint
