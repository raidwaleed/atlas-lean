/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomotopyCategory.KInjectiveOfRightAdjoint
public import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Additive adjunctions on cochain homotopy categories

The induced functors on the homotopy category inherit the adjunction. Its unit
and counit are images of the literal degreewise unit and counit under the
homotopy quotient; the triangle identities hold on representatives.
-/

@[expose] public section
set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
variable {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (adj : F ⊣ G)

local notation "shape" => ComplexShape.up ℤ
local notation "qC" => HomotopyCategory.quotient C shape
local notation "qD" => HomotopyCategory.quotient D shape
local notation "hF" => F.mapHomotopyCategory shape
local notation "hG" => G.mapHomotopyCategory shape

/-- The counit of the adjunction applied degreewise to a cochain complex. -/
def counitCochainComplex (L : CochainComplex D ℤ) :
    (F.mapHomologicalComplex shape).obj ((G.mapHomologicalComplex shape).obj L) ⟶ L where
  f i := adj.counit.app (L.X i)
  comm' i j _ := (adj.counit.naturality (L.d i j)).symm

/-- The literal image of the degreewise unit in the homotopy quotient. -/
def unitCochainHomotopy : 𝟭 (HomotopyCategory C shape) ⟶ hF ⋙ hG :=
  Quotient.natTransLift (homotopic C shape) {
    app K := (qC).map (adj.unitHomologicalComplex K)
    naturality K L f := by
      change (qC).map f ≫ (qC).map (adj.unitHomologicalComplex L) =
        (qC).map (adj.unitHomologicalComplex K) ≫
          (qC).map ((G.mapHomologicalComplex shape).map ((F.mapHomologicalComplex shape).map f))
      rw [← (qC).map_comp, ← (qC).map_comp]
      congr 1
      ext i : 1
      exact adj.unit.naturality (f.f i) }

/-- The literal image of the degreewise counit in the homotopy quotient. -/
def counitCochainHomotopy : hG ⋙ hF ⟶ 𝟭 (HomotopyCategory D shape) :=
  Quotient.natTransLift (homotopic D shape) {
    app L := (qD).map (adj.counitCochainComplex L)
    naturality K L f := by
      change (qD).map ((F.mapHomologicalComplex shape).map ((G.mapHomologicalComplex shape).map f)) ≫
          (qD).map (adj.counitCochainComplex L) =
        (qD).map (adj.counitCochainComplex K) ≫ (qD).map f
      rw [← (qD).map_comp, ← (qD).map_comp]
      congr 1
      ext i : 1
      exact adj.counit.naturality (f.f i) }

/-- The adjunction on homotopy categories of cochain complexes. -/
def cochainHomotopyAdjunction : hF ⊣ hG where
  unit := adj.unitCochainHomotopy
  counit := adj.counitCochainHomotopy
  left_triangle_components X := by
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
    change (qD).map ((F.mapHomologicalComplex shape).map (adj.unitHomologicalComplex K)) ≫
        (qD).map (adj.counitCochainComplex ((F.mapHomologicalComplex shape).obj K)) =
      𝟙 ((qD).obj ((F.mapHomologicalComplex shape).obj K))
    rw [← (qD).map_comp, ← (qD).map_id]
    congr 1
    ext i : 1
    exact adj.left_triangle_components (K.X i)
  right_triangle_components Y := by
    obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective Y
    change (qC).map (adj.unitHomologicalComplex ((G.mapHomologicalComplex shape).obj L)) ≫
        (qC).map ((G.mapHomologicalComplex shape).map (adj.counitCochainComplex L)) =
      𝟙 ((qC).obj ((G.mapHomologicalComplex shape).obj L))
    rw [← (qC).map_comp, ← (qC).map_id]
    congr 1
    ext i : 1
    exact adj.right_triangle_components (L.X i)

/-- At a represented complex the unit is the image of the original degreewise unit. -/
theorem cochainHomotopyAdjunction_unit_app (K : CochainComplex C ℤ) :
    adj.cochainHomotopyAdjunction.unit.app ((qC).obj K) =
      (qC).map (adj.unitHomologicalComplex K) := rfl

/-- At a represented complex the counit is the image of the original degreewise counit. -/
theorem cochainHomotopyAdjunction_counit_app (L : CochainComplex D ℤ) :
    adj.cochainHomotopyAdjunction.counit.app ((qD).obj L) =
      (qD).map (adj.counitCochainComplex L) := rfl

end CategoryTheory.Adjunction
