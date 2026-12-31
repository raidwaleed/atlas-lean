/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.LocalUnits

open CategoryTheory CategoryTheory.Limits CategoryTheory.LocalCategory

universe v u

variable {C : Type u} [Category.{v} C]

-- Every global element of ∇ Γ X lifts uniquely through the unit.
example [HasFiniteLimits C] [IsLocal C] (X : C)
    (g : ⊤_ C ⟶ nabla.obj ((globalSections C).obj X)) :
    ∃! f : ⊤_ C ⟶ X, f ≫ unit X = g :=
  ((isDense_iff _).mp (isDense_unit X)).existsUnique g

-- Cancellation on global elements also holds for an arbitrary choice of adjunction.
example {T : C} (hT : IsTerminal T) {R : Type v ⥤ C}
    (adj : coyoneda.obj (Opposite.op T) ⊣ R) {X : C} (f g : T ⟶ X)
    (h : f ≫ adj.unit.app X = g ≫ adj.unit.app X) : f = g :=
  (bijective_map_unit_of_isTerminal hT adj X).injective h
