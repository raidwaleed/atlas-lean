/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCoalgebra.ZeroDifferential
public import MathlibExt.CategoryTheory.GradedObject.Kernels
public import MathlibExt.CategoryTheory.Monoidal.Comon.Primitives
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Primitive kernels under zero-differential homology

In a preadditive monoidal category, a comonoid C and a chosen map η from the
tensor unit have primitive equation Δ_C minus the two unit-insertion terms.
An additive strong monoidal functor transports this equation through its inverse
tensor map. Native kernel comparison therefore gives a natural primitive map,
and kernel preservation makes that map an isomorphism.

Restricted homology on zero-differential complexes is both strong monoidal and an
equivalence. It supplies the primitive comparison isomorphism without flatness,
projectivity or a comparison-isomorphism premise. The chosen unit map need not
be a comonoid morphism to define the primitive equation.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj

universe u v

namespace HomologicalComplex.HomologyCoalgebra.ZeroDifferential

variable {V : Type u} [Category.{v} V] [Preadditive V]
  [CategoryWithHomology V] [HasZeroObject V] [HasFiniteColimits V] [HasKernels V]
  [MonoidalCategory V] [MonoidalPreadditive V]
  [∀ X : V, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : V, PreservesFiniteColimits (tensorRight X)]

local notation "c" => ComplexShape.down ℕ
local notation "Z" => HomologicalComplex.ZeroDifferential.Complexes V c
local notation "Gr" => GradedObject ℕ V
local notation "F" => HomologicalComplex.ZeroDifferential.homologyFunctor V c

/--
The zero-differential category inherits equalizers through its actual equivalence with graded
objects, requiring only kernels in the preadditive base category.
-/
local instance zeroCategoryEqualizers : HasEqualizers Z := by
  let _ : HasEqualizers Gr := Preadditive.hasEqualizers_of_hasKernels
  exact Adjunction.hasLimitsOfShape_of_equivalence
    (HomologicalComplex.ZeroDifferential.gradedEquivalence V c).inverse

/--
The zero-differential preadditive category has kernels through the equalizers supplied by its
graded-object equivalence.
-/
local instance zeroCategoryKernels : HasKernels Z := by infer_instance

/--
Restricted graded homology preserves addition of morphisms by the native degreewise homology-map
addition law.
-/
local instance zeroHomologyAdditive : Functor.Additive F where
  map_add := by
    intro X Y f g
    funext n
    change HomologicalComplex.homologyMap (f.hom + g.hom) n =
      HomologicalComplex.homologyMap f.hom n + HomologicalComplex.homologyMap g.hom n
    exact HomologicalComplex.homologyMap_add f.hom g.hom n

/-- The primitive complex of a zero-differential comonoid is its actual kernel
in the zero-differential category. Its existence requires only kernels in V. -/
def primitiveComplex (C : Z) [ComonObj C] (η : 𝟙_ Z ⟶ C) : Z :=
  CategoryTheory.ComonObj.primitives C η

/-- The homology primitive object uses the actual transported homology coproduct
and the actual transported chosen unit map. -/
def primitiveHomology (C : Z) [ComonObj C] (η : 𝟙_ Z ⟶ C) : Gr :=
  letI : ComonObj ((F).obj C) := Functor.obj.instComonObj C F
  CategoryTheory.ComonObj.primitives ((F).obj C) (CategoryTheory.ComonObj.primitivePoint F η)

/-- The zero-differential primitive comparison descends from the homology image
of the actual source primitive inclusion. -/
def primitiveHomologyComparison (C : Z) [ComonObj C] (η : 𝟙_ Z ⟶ C) :
    (F).obj (primitiveComplex C η) ⟶ primitiveHomology C η :=
  CategoryTheory.ComonObj.primitiveComparison F C η

/-- Zero-differential homology preserves the selected primitive kernel because
it is an actual equivalence, so its primitive comparison is invertible without flatness. -/
def primitiveHomologyIso (C : Z) [ComonObj C] (η : 𝟙_ Z ⟶ C) :
    (F).obj (primitiveComplex C η) ≅ primitiveHomology C η :=
  CategoryTheory.ComonObj.primitiveIso F C η

/-- The forward zero-differential primitive isomorphism is the native comparison map. -/
theorem primitiveHomologyIso_hom (C : Z) [ComonObj C] (η : 𝟙_ Z ⟶ C) :
    (primitiveHomologyIso C η).hom = primitiveHomologyComparison C η :=
  CategoryTheory.ComonObj.primitiveIso_hom F C η

/-- Inclusion of the compared primitive is the actual homology image of the source inclusion. -/
@[reassoc (attr := simp)]
theorem primitiveHomologyComparison_ι (C : Z) [ComonObj C] (η : 𝟙_ Z ⟶ C) :
    letI : ComonObj ((F).obj C) := Functor.obj.instComonObj C F
    primitiveHomologyComparison C η ≫
      kernel.ι (CategoryTheory.ComonObj.primitiveEquation ((F).obj C)
        (CategoryTheory.ComonObj.primitivePoint F η)) =
      (F).map (kernel.ι (CategoryTheory.ComonObj.primitiveEquation C η)) :=
  CategoryTheory.ComonObj.primitiveComparison_ι F C η

end HomologicalComplex.HomologyCoalgebra.ZeroDifferential
