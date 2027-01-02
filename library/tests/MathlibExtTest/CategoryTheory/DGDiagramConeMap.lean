/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGDiagramConeMap

/-! # The two columns of the map between DG module cones -/

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open CochainComplex CochainComplex.HomComplex
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

universe u
variable {k : Type u} [Field k] {C : DGCat k} {M N M' N' : RightModule k C}
    (f : M ⟶ N) (g : M' ⟶ N') (Q : ModuleConeModel f) (Q' : ModuleConeModel g)
    (a : M ⟶ M') (b : N ⟶ N') (h : DGHom k (-1) M N')
    (boundary : dgDifferential k (-1) h = moduleCycle (f ≫ b) - moduleCycle (a ≫ g))
    (x : Cᵒᵖ) (r : ℤ)

local notation "φ" => dg_diagram_cone_map k C M N M' N' f g Q Q' a b h boundary

/-- The unshifted summand maps by `b`, with no shifted component. -/
example : (moduleComponent Q.inclusion x).f r ≫ (moduleComponent (φ).map x).f r ≫
    (Q'.valueIso x).hom.f r =
    (moduleComponent b x).f r ≫ (moduleComponent Q'.inclusion x).f r ≫
      (Q'.valueIso x).hom.f r := by
  rw [(φ).normalized, ← Category.assoc, Q.inclusion_eq, Q'.inclusion_eq,
    Preadditive.comp_add, mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc,
    Limits.zero_comp, zero_add]

/-- The shifted summand maps by `a` and the supplied positive homotopy `h`. -/
example : (mappingCone.inl (moduleComponent f x)).v (r + 1) r (by omega) ≫
    (Q.valueIso x).inv.f r ≫ (moduleComponent (φ).map x).f r ≫ (Q'.valueIso x).hom.f r =
    (moduleComponent a x).f (r + 1) ≫
      (mappingCone.inl (moduleComponent g x)).v (r + 1) r (by omega) +
    (DGFunctor.dgApp k (-1) x h : Cochain _ _ (-1)).v (r + 1) r (by omega) ≫
      (mappingCone.inr (moduleComponent g x)).f r := by
  rw [(φ).normalized, ← Category.assoc ((Q.valueIso x).inv.f r), ← HomologicalComplex.comp_f,
    Iso.inv_hom_id, HomologicalComplex.id_f, Category.id_comp, Preadditive.comp_add,
    mappingCone.inl_v_fst_v_assoc, mappingCone.inl_v_snd_v_assoc, Limits.zero_comp, add_zero]
