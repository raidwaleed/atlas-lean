/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.LocalCategory

/-!
# Density of the units of a local category

The argument works for any choice of terminal object and of right adjoint to global sections.
-/

public section

namespace CategoryTheory.LocalCategory

open Limits

universe v u

variable {C : Type u} [Category.{v} C]

/-- If `T` is terminal in `C` and `C(T, -)` is left adjoint to `R`, then applying `C(T, -)`
to any component of the adjunction unit gives a bijection. No other limits are required.

Source: derived here. -/
lemma bijective_map_unit_of_isTerminal {T : C} (hT : IsTerminal T) {R : Type v ⥤ C}
    (adj : coyoneda.obj (Opposite.op T) ⊣ R) (X : C) :
    Function.Bijective ((coyoneda.obj (Opposite.op T)).map (adj.unit.app X)) := by
  let : Unique (T ⟶ T) := ⟨⟨𝟙 T⟩, fun f ↦ hT.hom_ext f _⟩
  let Γ := coyoneda.obj (Opposite.op T)
  -- Transpose a global element and evaluate the transpose at the sole endomorphism of T.
  let e : (T ⟶ R.obj (Γ.obj X)) ≃ (T ⟶ X) :=
    ((adj.homEquiv T (Γ.obj X)).symm.trans TypeCat.homEquiv).trans
      (Equiv.funUnique (T ⟶ T) (T ⟶ X))
  have h : (fun f : T ⟶ X ↦ f ≫ adj.unit.app X) = ⇑e.symm := by
    funext f
    apply e.eq_symm_apply.mpr
    change ((adj.homEquiv T (Γ.obj X)).symm (f ≫ adj.unit.app X)) (𝟙 T) = f
    rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_symm_unit, Category.comp_id]
    exact Category.id_comp f
  change Function.Bijective (fun f : T ⟶ X ↦ f ≫ adj.unit.app X)
  rw [h]
  exact e.symm.bijective

/-- In a local category, the unit `X ⟶ ∇ Γ X` at every object `X` is dense: it induces a
bijection on global sections. The category need not be well-pointed.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure
Appl. Algebra 223(5) (2019), 2000–2014 (not read; unverified). The statement occurs in the
proof of Lemma 3.5, p. 9 of arXiv:1404.6997v2, with the reflection discussed after
Definition 3.2, p. 8 (not read; unverified). The proof here is derived independently. -/
lemma isDense_unit [HasFiniteLimits C] [IsLocal C] (X : C) : IsDense (unit X) :=
  (isDense_iff _).mpr (bijective_map_unit_of_isTerminal terminalIsTerminal
    (Adjunction.ofIsLeftAdjoint (globalSections C)) X)

end CategoryTheory.LocalCategory
