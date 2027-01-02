/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPerfectExtension.HomotopyLifts

/-!
# Representing a localized retraction between cofibrant modules

Every morphism out of a cofibrant right DG module in the localization is represented by a module
map. If one cofibrant module is a retract of another in the localization, it is also a retract up
to DG module homotopy.
-/

public noncomputable section

open CategoryTheory Opposite HomologicalComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open DGHomotopyCategory Localization.Construction
namespace MathlibExt.DGPerfectExtension
universe u
variable {k : Type u} [CommRing k] {C D : DGCat k}

/-- Every zigzag out of a cofibrant DG module is represented by a raw module map. -/
theorem surjective_localization (K : DGDerivedModules k C) (N : RightModule k C) :
    Function.Surjective ((loc C).map : (K.obj ⟶ N) → _) := by
  intro g
  induction g using hom_induction_fixed_source with
  | id => exact ⟨𝟙 K.obj, (loc C).map_id K.obj⟩
  | comp_map f φ hφ =>
    obtain ⟨a, rfl⟩ := hφ
    exact ⟨a ≫ f, (loc C).map_comp a f⟩
  | comp_wInv w hw φ hφ =>
    obtain ⟨a, rfl⟩ := hφ
    obtain ⟨b, hb⟩ := Path.lift_weak _ _ K w hw a
    exact ⟨b, (Iso.eq_comp_inv (wIso w hw)).mpr (by rw [wIso_hom]; exact hb)⟩

private theorem weak_of_loc_eq_id {M : RightModule k C} (p : M ⟶ M)
    (hp : (loc C).map p = 𝟙 _) : weak C p := by
  intro x
  change QuasiIso (moduleComponent p x)
  rw [quasiIso_iff]
  intro n
  let F := moduleEvaluationFunctor (k := k) x ⋙
    HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) n
  have invF : (weak C).IsInvertedBy F := by
    intro A B m hm
    exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((hm x).quasiIsoAt n)
  apply (quasiIsoAt_iff_isIso_homologyMap _ n).mpr
  change IsIso (F.map p)
  rw [← NatIso.isIso_map_iff (eqToIso (fac F invF)) p, Functor.comp_map, hp]
  infer_instance

/-- If `M` is a retract of `N` after localization, there are DG module maps from `M.obj` to
`N.obj` and back whose composite is homotopic to the identity of `M.obj`. -/
theorem homotopyRetract_of_localized (M N : DGDerivedModules k C)
    (i : (loc C).obj M.obj ⟶ (loc C).obj N.obj) (r : (loc C).obj N.obj ⟶ (loc C).obj M.obj)
    (hir : i ≫ r = 𝟙 _) : ∃ (a : M.obj ⟶ N.obj) (b : N.obj ⟶ M.obj) (h : DGHom k (-1) M M),
      dgDifferential k (-1) h = (asCycle (a ≫ b)).val - dgId k M := by
  obtain ⟨a, rfl⟩ := surjective_localization M N.obj i
  obtain ⟨b, rfl⟩ := surjective_localization N M.obj r
  let F := toH0 C
  have hw := weak_of_loc_eq_id (a ≫ b) (((loc C).map_comp a b).trans hir)
  have hi : IsIso (F.map (a ≫ b)) := Path.isIso_of_weak M M (a ≫ b) hw
  obtain ⟨d, hpd, _⟩ := hi
  obtain ⟨b', he⟩ := Path.class_surjective (F.map b ≫ d)
  have e : F.map (a ≫ b') = 𝟙 _ := by
    rw [F.map_comp]
    exact (congrArg (F.map a ≫ ·) he).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ d) (F.map_comp a b).symm).trans hpd))
  have hclass := e.trans (homOf_dgId k M.obj).symm
  obtain ⟨h, hh⟩ := (mem_dgBoundaries k).mp ((homOf_eq_iff k _ _).mp hclass)
  refine ⟨a, b', h, ?_⟩
  simpa only [DGFullSubcategory.dgDifferential_eq, DGFullSubcategory.dgId_eq] using hh

/-- Preservation reduces to cofibrancy and preservation on native finite-cell modules. -/
theorem sufficient_cells {f : C ⟶ D} {R : RestrictionModel f} (L : ExtensionModel f R)
    (cells : ∀ P : FiniteCellDG C, ∃ hP : IsCofibrantModule (cellModule P),
      IsPerfectModule D (L.functor.obj ⟨cellModule P, hP⟩).obj) : PreservesPerfect L := by
  rintro M ⟨P, i, r, hir⟩
  obtain ⟨hP, hLP⟩ := cells P
  let N : DGDerivedModules k C := ⟨cellModule P, hP⟩
  obtain ⟨a, b, h, hh⟩ := homotopyRetract_of_localized M N i r hir
  exact perfect_of_extend_homotopyRetract L (M := M) (N := N) a b h hh hLP

end MathlibExt.DGPerfectExtension
