/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGModuleLeftDual

/-!
# Tests for the enveloping left dual

Lift the identity of a swapped representable through the actual augmentation, and check a
homogeneous action starting at a prescribed Hom element, not just at a point of the dual.
-/

open CategoryTheory Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
open CochainComplex.HomComplex

universe u

variable {k : Type u} [Field k] (C : DGCat k)

example (x y : C) :
    let R := (dgYoneda k (C := enveloping C C)).obj (op y, x)
    let D := dg_module_left_dual k C ⟨R, isCofibrantModule_dgRepresentable _⟩
    let z := moduleIndex C C x (op y)
    ∃ v : (D.replacement.module.toEnrichedFunctor.obj z).X 0,
      (D.valueIso x (op y)).hom.f 0 ((moduleComponent D.replacement.augmentation z).f 0 v) =
        dgId k R := by
  intro R D z
  let e := D.valueIso x (op y)
  obtain ⟨v, hv⟩ := (D.replacement.trivialFibration z).2 0 (e.inv.f 0 (dgId k R))
  refine ⟨v, ?_⟩
  rw [hv]
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom e.inv_hom_id 0) (dgId k R)

example (M : DGDerivedModules k (enveloping C C)) (x x' : C) (y y' : Cᵒᵖ) (p r : ℤ)
    (a : DGHom k p (moduleIndex C C x y) (moduleIndex C C x' y'))
    (v : DGHom k r M.obj ((dgYoneda k (C := enveloping C C)).obj (op y.unop, x))) :
    let D := dg_module_left_dual k C M
    (D.valueIso x' y').hom.f (r + p) (((D.module.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v
      r (r + p) rfl) ((D.valueIso x y).inv.f r v)) =
      (moduleDualAction C M x x' y y' p a).v r (r + p) rfl v := by
  intro D
  rw [D.action_eq]
  exact congrArg _ (ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (D.valueIso x y).inv_hom_id r) v)
