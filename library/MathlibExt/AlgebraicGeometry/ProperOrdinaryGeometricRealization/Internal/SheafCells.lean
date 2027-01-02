/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DescendingResolution
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.GrothendieckAbelian

/-!
# Resolutions on a ringed site with a small detecting family

A family of objects of the site detecting equality of module maps gives epimorphisms from
small direct sums of sheafified free representables, and hence bounded-above resolutions by
such sums. The site itself need not be small.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open scoped ZeroObject

universe u v

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/- Sheaves of modules have coproducts indexed by types in the universe of the rings. -/
theorem has_sums (I : Type u) : HasColimitsOfShape (Discrete I) (SheafOfModules.{u} R) :=
  have : HasColimitsOfSize.{u, u} (SheafOfModules.{u} R) := inferInstance
  HasColimitsOfSize.has_colimits_of_shape _

attribute [local instance high] has_sums

/- The free sheaf of modules on `U`. -/
abbrev cell (U : C) : SheafOfModules.{u} R := SheafOfModules.freeYoneda R U

/- Maps from the cell at `U` to `M` are the sections of `M` over `U`. -/
abbrev sections (U : C) (M : SheafOfModules.{u} R) : (cell R U ⟶ M) ≃ M.val.obj (op U) :=
  SheafOfModules.freeYonedaEquiv R

/- Composition with `g` applies `g` to the section. -/
theorem sections_post (U : C) {M N : SheafOfModules.{u} R} (f : cell R U ⟶ M) (g : M ⟶ N) :
    sections R U N (f ≫ g) = (g.val.app (op U)).hom (sections R U M f) :=
  SheafOfModules.freeYonedaEquiv_comp f g

variable {I : Type u} (W : I → C)

/- Maps that agree on all sections over the `W i` are equal. -/
def Detects : Prop := ∀ ⦃M N : SheafOfModules.{u} R⦄ (f g : M ⟶ N),
  (∀ i : I, ∀ x : M.val.obj (op (W i)), (f.val.app _).hom x = (g.val.app _).hom x) → f = g

variable (M : SheafOfModules.{u} R)

/- The index of all sections of `M` over the objects `W i`. -/
abbrev index := Σ i : I, M.val.obj (op (W i))

/- The free cell at the object on which the section `p` lives. -/
abbrev part (p : index R W M) := cell R (W p.1)

/- The sum of a free cell for each section of `M` over the `W i`. -/
abbrev cover : SheafOfModules.{u} R := ∐ part R W M

/- The map from the cover to `M` given by all the sections. -/
def descend : cover R W M ⟶ M :=
  Sigma.desc fun p => (sections R (W p.1) M).symm p.2

/- If the `W i` detect maps, the cover of `M` by cells is an epimorphism. -/
theorem epi_descend (h : Detects R W) : Epi (descend R W M) where
  left_cancellation {N} f g e := by
    apply h
    intro i x
    let p : index R W M := ⟨i, x⟩
    have hh := congrArg (fun a => Sigma.ι (part R W M) p ≫ a) e
    rw [descend, ← Category.assoc, ← Category.assoc, Sigma.ι_comp_desc] at hh
    have hh' := congrArg (sections R (W i) N) hh
    rw [sections_post, sections_post] at hh'
    dsimp only [p] at hh'
    rwa [Equiv.apply_symm_apply] at hh'

/- The modules that are zero or sums of the cells at the `W i`. -/
def SumOfCells : ObjectProperty (SheafOfModules.{u} R) := fun M =>
  IsZero M ∨ ∃ (A : Type u) (i : A → I), Nonempty (M ≅ ∐ fun a => cell R (W (i a)))

/- The covers by sums of cells. -/
def covers (h : Detects R W) : DescendingResolution.Covers (SumOfCells R W) where
  zero := Or.inl (isZero_zero _)
  obj := cover R W
  good M := Or.inr ⟨index R W M, Sigma.fst, ⟨Iso.refl _⟩⟩
  map := descend R W
  epi M := epi_descend R W M h

/- A complex bounded above has a resolution by sums of the cells at the `W i`. -/
theorem resolve (h : Detects R W) (K : CochainComplex (SheafOfModules.{u} R) ℤ)
    (n : ℤ) [K.IsStrictlyLE n] :
    ∃ (L : CochainComplex (SheafOfModules.{u} R) ℤ) (s : L ⟶ K),
      QuasiIso s ∧ L.IsStrictlyLE n ∧ ∀ i, SumOfCells R W (L.X i) :=
  DescendingResolution.exists_resolution (covers R W h) K n

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells
