/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Finite support in the source variable

Consider maps into a fixed family of summands with inclusions admitting coordinate projections.
A map is supported on a finite set if it is killed by every endomorphism that vanishes on those
summands. With this formulation the extension argument requires only a single use of exactness
of the triangle. After testing all shifts, the sources form a thick subcategory.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FiniteSupport

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated
open scoped ZeroObject

universe v u t

variable {C : Type u} [Category.{v} C] [Preadditive C] {J : Type t}
    {V : J → C} {U X Y : C} (ι : ∀ i, V i ⟶ U)

/- `x` is killed by every endomorphism of `U` that kills finitely many given inclusions. -/
def Supported (x : X ⟶ U) : Prop :=
  ∃ s : Finset J, ∀ a : U ⟶ U, (∀ i ∈ s, ι i ≫ a = 0) → x ≫ a = 0

/- The inclusions `ι i` have projections. -/
def Coordinates : Prop :=
  ∃ p : ∀ i, U ⟶ V i, (∀ i, ι i ≫ p i = 𝟙 _) ∧ ∀ i j, i ≠ j → ι i ≫ p j = 0

/- The inclusions of a coproduct have projections. -/
theorem coordinates_of_sum (h : IsColimit (Cofan.mk U ι)) : Coordinates ι := by
  classical
  let a (j i : J) : V i ⟶ V j := if e : i = j then eqToHom (congrArg V e) else 0
  let p (j : J) := Cofan.IsColimit.desc h (a j)
  have e (i j : J) : ι i ≫ p j = a j i := Cofan.IsColimit.fac h _ i
  exact ⟨p, fun i => by rw [e]; simp [a], fun i j hij => by rw [e]; simp [a, hij]⟩

variable {ι}

/- Precomposition preserves finite support. -/
theorem Supported.pre {x : X ⟶ U} (h : Supported ι x) (f : Y ⟶ X) : Supported ι (f ≫ x) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, fun a ha => by rw [Category.assoc, hs a ha, comp_zero]⟩

/- A finite sum of maps through the inclusions has finite support. -/
theorem Supported.of_sum (s : Finset J) (y : ∀ j, X ⟶ V j) :
    Supported ι (∑ j ∈ s, y j ≫ ι j) := by
  refine ⟨s, fun a ha => ?_⟩
  rw [Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun j hj => by rw [Category.assoc, ha j hj, comp_zero]

private theorem tail_zero (s : Finset J) (p : ∀ i, U ⟶ V i) (h₁ : ∀ i, ι i ≫ p i = 𝟙 _)
    (h₂ : ∀ i j, i ≠ j → ι i ≫ p j = 0) (i : J) (hi : i ∈ s) :
    ι i ≫ (𝟙 U - ∑ j ∈ s, p j ≫ ι j) = 0 := by
  rw [Preadditive.comp_sub, Category.comp_id, Preadditive.comp_sum,
    Finset.sum_eq_single_of_mem i hi, ← Category.assoc, h₁, Category.id_comp, sub_self]
  intro j _ hj
  rw [← Category.assoc, h₂ i j (Ne.symm hj), zero_comp]

private theorem Coordinates.cut (h : Coordinates ι) (s : Finset J) :
    ∃ b : U ⟶ U, (∀ i ∈ s, ι i ≫ b = 0) ∧ ∀ a : U ⟶ U, (∀ i ∈ s, ι i ≫ a = 0) → b ≫ a = a := by
  obtain ⟨p, h₁, h₂⟩ := h
  refine ⟨𝟙 _ - ∑ j ∈ s, p j ≫ ι j, tail_zero s p h₁ h₂, fun a ha => ?_⟩
  rw [Preadditive.sub_comp, Category.id_comp, Preadditive.sum_comp,
    Finset.sum_eq_zero (fun j hj => by rw [Category.assoc, ha j hj, comp_zero]), sub_zero]

/- If the inclusions have projections, a map of finite support is a finite sum of components. -/
theorem Supported.exists_sum {x : X ⟶ U} (hx : Supported ι x) (h : Coordinates ι) :
    ∃ (s : Finset J) (y : ∀ j, X ⟶ V j), x = ∑ j ∈ s, y j ≫ ι j := by
  obtain ⟨p, h₁, h₂⟩ := h
  obtain ⟨s, hs⟩ := hx
  have e := hs _ (tail_zero s p h₁ h₂)
  rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero, Preadditive.comp_sum] at e
  exact ⟨s, fun j => x ≫ p j, e.trans (Finset.sum_congr rfl fun _ _ => (Category.assoc ..).symm)⟩

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
    [Pretriangulated C]

private theorem middle (h : Coordinates ι) (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : ∀ x : T.obj₁ ⟶ U, Supported ι x) (h₃ : ∀ x : T.obj₃ ⟶ U, Supported ι x)
    (x : T.obj₂ ⟶ U) : Supported ι x := by
  classical
  obtain ⟨s, hs⟩ := h₁ (T.mor₁ ≫ x)
  obtain ⟨b, hb, hb'⟩ := h.cut s
  obtain ⟨y, hy⟩ := T.yoneda_exact₂ hT (x ≫ b) (by rw [← Category.assoc, hs b hb])
  obtain ⟨t, ht⟩ := h₃ y
  refine ⟨s ∪ t, fun a ha => ?_⟩
  have e := hb' a (fun i hi => ha i (Finset.mem_union_left _ hi))
  have z := ht a (fun i hi => ha i (Finset.mem_union_right _ hi))
  rw [← e, ← Category.assoc, hy, Category.assoc, z, comp_zero]

variable (ι)

/- The objects all of whose shifted maps to `U` have finite support. -/
def allShifts : ObjectProperty C := fun X => ∀ (n : ℤ) (x : X⟦n⟧ ⟶ U), Supported ι x

/- The class `allShifts ι` is closed under retracts. -/
instance allShiftsRetracts : (allShifts ι).IsStableUnderRetracts where
  of_retract r h n x := by
    have e := (h n (r.r⟦n⟧' ≫ x)).pre (r.i⟦n⟧')
    rwa [← Category.assoc, ← Functor.map_comp, r.retract, CategoryTheory.Functor.map_id,
      Category.id_comp] at e

/- The class `allShifts ι` is closed under isomorphisms. -/
instance allShiftsIso : (allShifts ι).IsClosedUnderIsomorphisms where
  of_iso e := (allShifts ι).prop_of_retract (Retract.ofIso e.symm)

/- The class `allShifts ι` is closed under shifts. -/
instance allShiftsShift : (allShifts ι).IsStableUnderShift ℤ where
  isStableUnderShiftBy m := ⟨by
    intro X h n x
    let e := (shiftFunctorAdd C m n).app X
    have hx := (h (m + n) (e.hom ≫ x)).pre e.inv
    rwa [Iso.inv_hom_id_assoc] at hx⟩

/- The objects of `allShifts ι` form a triangulated subcategory. -/
theorem triangulated (h : Coordinates ι) : (allShifts ι).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun n _ =>
    ⟨∅, fun _ _ => ((CategoryTheory.shiftFunctor C n).map_isZero (isZero_zero _)).eq_of_src _ _⟩⟩
  ext₂' T hT h₁ h₃ := (allShifts ι).le_isoClosure _ fun n =>
    middle h _ (T.shift_distinguished hT n) (h₁ n) (h₃ n)

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] in
/- Maps to `U` from an object of `allShifts ι` have finite support. -/
theorem unshifted (h : allShifts ι X) (x : X ⟶ U) : Supported ι x := by
  let e := (shiftFunctorZero C ℤ).app X
  have hx := (h 0 (e.hom ≫ x)).pre e.inv
  rwa [Iso.inv_hom_id_assoc] at hx

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FiniteSupport
