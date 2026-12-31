/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Functor.KanExtension.EssentiallySmallFiniteLimits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Preservation of monomorphisms by pointwise left Kan extension

Pointwise left Kan extension preserves monomorphisms when each actual
comma colimit does. This uses the ordinary evaluation comparison of the
chosen left Kan extension. In contrast to a left-exactness criterion
for arbitrary coefficients, no representable flatness or filteredness
of the whole comma category is required.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory.Limits

universe u₁ u₂ u₃ v₁ v₂ v₃

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] [HasPullbacks E]

/-- Precomposition preserves monomorphisms of diagrams with values in a category with pullbacks. -/
theorem whiskeringLeft_obj_preservesMonomorphisms (L : C ⥤ D) :
    ((whiskeringLeft C D E).obj L).PreservesMonomorphisms where
  preserves α hα := (NatTrans.mono_iff_mono_app _).2 fun X =>
    (NatTrans.mono_iff_mono_app α).1 hα (L.obj X)

/-- Taking colimits preserves monomorphisms after replacing the index by an equivalent one. -/
theorem colim_preservesMonomorphisms_of_equivalence (e : C ≌ D)
    [HasColimitsOfShape C E] [HasColimitsOfShape D E]
    [(colim (J := C) (C := E)).PreservesMonomorphisms] :
    (colim (J := D) (C := E)).PreservesMonomorphisms := by
  let : ((whiskeringLeft C D E).obj e.functor).PreservesMonomorphisms :=
    whiskeringLeft_obj_preservesMonomorphisms e.functor
  exact PreservesMonomorphisms.of_iso (Final.colimIso (E := E) e.functor)

/-- Pointwise monomorphism preservation passes from comma colimits to left Kan extension. -/
theorem lan_preservesMonomorphisms_of_colim (L : C ⥤ D)
    [∀ X : D, HasColimitsOfShape (CostructuredArrow L X) E]
    [∀ X : D, (colim (J := CostructuredArrow L X) (C := E)).PreservesMonomorphisms] :
    (L.lan : (C ⥤ E) ⥤ D ⥤ E).PreservesMonomorphisms where
  preserves α hα := by
    apply (NatTrans.mono_iff_mono_app _).2
    intro X
    let : ((whiskeringLeft _ _ E).obj (CostructuredArrow.proj L X)).PreservesMonomorphisms :=
      whiskeringLeft_obj_preservesMonomorphisms (CostructuredArrow.proj L X)
    let : (L.lan ⋙ (evaluation D E).obj X).PreservesMonomorphisms :=
      PreservesMonomorphisms.of_iso (lanEvaluationIsoColimGeneral L E X).symm
    let : Mono α := hα
    exact inferInstanceAs (Mono ((L.lan ⋙ (evaluation D E).obj X).map α))

end CategoryTheory.Functor
