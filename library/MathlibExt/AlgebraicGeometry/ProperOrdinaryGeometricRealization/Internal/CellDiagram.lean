/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.ModulePoint
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.CoveringComplex

/-!
# The free cell functor on a ringed site

The fibres of free representable cells are free on the sets of lifts of the point.
Consequently any natural splitting of the projection on point fibres induces one on the
stalks of cells, whether or not the projection splits in the site.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.ModulePoint

universe u v w

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/- The standard section of the cell at `U`, given by its identity. -/
def standard (U : C) := sections R U _ (𝟙 (cell R U))

private theorem sections_apply {U : C} {M : SheafOfModules.{u} R} (a : cell R U ⟶ M) :
    sections R U M a = (a.val.app (op U)).hom (standard R U) := by
  simpa only [Category.id_comp] using! sections_post R U (𝟙 _) a

/- The section given by a difference of maps is the difference of their sections. -/
theorem sections_sub {U : C} {M : SheafOfModules.{u} R} (a b : cell R U ⟶ M) :
    sections R U M (a - b) = sections R U M a - sections R U M b := by
  rw [sections_apply, sections_apply R a, sections_apply R b]
  rfl

/- The zero map corresponds to the zero section. -/
theorem sections_zero (U : C) (M : SheafOfModules.{u} R) : sections R U M 0 = 0 := by
  rw [sections_apply]
  rfl

/- The map of cells induced by a map of the site. -/
def onMap {U V : C} (f : U ⟶ V) : cell R U ⟶ cell R V :=
  (sections R U _).symm (((cell R V).val.map f.op).hom (standard R V))

/- Precomposition with a map of cells restricts the section. -/
theorem sections_pre {U V : C} (f : U ⟶ V) {M : SheafOfModules.{u} R} (a : cell R V ⟶ M) :
    sections R U M (onMap R f ≫ a) = (M.val.map f.op).hom (sections R V M a) := by
  rw [sections_post, onMap, Equiv.apply_symm_apply, sections_apply R a]
  exact PresheafOfModules.naturality_apply a.val f.op (standard R V)

/- The cells, as a functor from the site to sheaves of modules. -/
def cells : C ⥤ SheafOfModules.{u} R where
  obj := cell R
  map := onMap R
  map_id U := by
    apply (sections R U _).injective
    rw [onMap, Equiv.apply_symm_apply, op_id, PresheafOfModules.map_id]
    rfl
  map_comp {U V W} f g := by
    apply (sections R U _).injective
    rw [sections_pre, onMap, onMap, Equiv.apply_symm_apply, Equiv.apply_symm_apply, op_comp]
    exact (cell R W).val.map_comp_apply _ _ _

variable (p : J.Point.{u})

/- The stalk at `p` of the cell at `U`. -/
abbrev atCell (U : C) := (stalk R p).obj (cell R U)

/- Maps from the stalk of the cell at `U` to `N` are functions from the fibre at `U` to `N`. -/
def read (U : C) (N : ModuleCat.{u} (ring R p)) :
    (atCell R p U ⟶ N) ≃ (p.fiber.obj U → N) :=
  ((adj R p).homEquiv _ N).trans (sections R U _)

private theorem read_pre {U V : C} (f : U ⟶ V) {N : ModuleCat.{u} (ring R p)}
    (a : atCell R p V ⟶ N) (x : p.fiber.obj U) :
    read R p U N ((stalk R p).map (onMap R f) ≫ a) x = read R p V N a (p.fiber.map f x) := by
  unfold read
  erw [Equiv.trans_apply, Adjunction.homEquiv_naturality_left, sections_pre]
  rfl

private theorem read_post {U : C} {M N : ModuleCat.{u} (ring R p)}
    (a : atCell R p U ⟶ M) (b : M ⟶ N) (x : p.fiber.obj U) :
    read R p U N (a ≫ b) x = b.hom (read R p U M a x) := by
  unfold read
  erw [Equiv.trans_apply, Adjunction.homEquiv_naturality_right, sections_post]
  rfl

/- The basis vector of the stalk of the cell at `U` given by `x`. -/
def basisVector (U : C) (x : p.fiber.obj U) : atCell R p U := read R p U _ (𝟙 _) x

private theorem read_basis {U : C} {N : ModuleCat.{u} (ring R p)} (a : atCell R p U ⟶ N)
    (x : p.fiber.obj U) : read R p U N a x = a.hom (basisVector R p U x) := by
  simpa only [Category.id_comp] using! read_post R p (𝟙 _) a x

private theorem map_basis {U V : C} (f : U ⟶ V) (x : p.fiber.obj U) :
    ((stalk R p).map (onMap R f)).hom (basisVector R p U x) = basisVector R p V
      (p.fiber.map f x) := by
  rw [← read_basis]
  simpa only [Category.comp_id] using! read_pre R p f (𝟙 _) x

variable {D : Type w} [Category* D] (F : D ⥤ C) {T : D ⥤ D}
    (s : F ⋙ p.fiber ⟶ T ⋙ F ⋙ p.fiber)

/- The diagram of stalks at `p` of the cells of `F`. -/
abbrev cellDiagram := F ⋙ cells R ⋙ stalk R p

/- The map on stalks of cells induced by the section `s`. -/
def splitMap (U : D) : atCell R p (F.obj U) ⟶ atCell R p (F.obj (T.obj U)) :=
  (read R p (F.obj U) _).symm (fun x => basisVector R p _ (s.app U x))

private theorem splitMap_apply (U : D) (x : p.fiber.obj (F.obj U)) :
    read R p (F.obj U) _ (splitMap R p F s U) x = basisVector R p _ (s.app U x) := by
  rw [splitMap, Equiv.apply_symm_apply]

/- The maps `splitMap R p F s`, as a natural transformation. -/
def splitSection : cellDiagram R p F ⟶ T ⋙ cellDiagram R p F where
  app := splitMap R p F s
  naturality U V f := by
    apply (read R p (F.obj U) (atCell R p (F.obj (T.obj V)))).injective
    funext x
    change read R p _ _ ((stalk R p).map (onMap R (F.map f)) ≫ splitMap R p F s V) x =
      read R p _ _ (splitMap R p F s U ≫ (stalk R p).map (onMap R (F.map (T.map f)))) x
    rw [read_pre, splitMap_apply, read_post, splitMap_apply, map_basis]
    exact congrArg (basisVector R p _) (NatTrans.naturality_apply s f x)

/- If `s` splits `π` on the fibres, `splitSection` splits the induced map of cells. -/
theorem split_projection (π : T ⟶ 𝟭 D)
    (hs : ∀ U, s.app U ≫ (F ⋙ p.fiber).map (π.app U) = 𝟙 _) (U : D) :
    (splitSection R p F s).app U ≫ (cellDiagram R p F).map (π.app U) = 𝟙 _ := by
  apply (read R p (F.obj U) (atCell R p (F.obj U))).injective
  funext x
  change read R p _ _ (splitMap R p F s U ≫ (stalk R p).map (onMap R (F.map (π.app U)))) x = _
  rw [read_post, splitMap_apply, map_basis]
  exact congrArg (basisVector R p _) (ConcreteCategory.congr_hom (hs U) x)

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells
