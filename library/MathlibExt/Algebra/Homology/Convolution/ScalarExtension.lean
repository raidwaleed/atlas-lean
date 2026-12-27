/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Convolution.MapFunctor

/-!
# Actual scalar extension of convolution cochains

Native extension of scalars supplies additivity, monoidality and preservation
of the integer total coproducts. The constructed functor on complexes therefore
transports the actual coefficient algebra and source coalgebra, preserves
homogeneous convolution and the canonical unit, and derives the target curvature.
The rings share the universe used by the native monoidal module categories.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex

universe u

namespace CochainComplex.Convolution

open HomComplex.Cochain

variable {R S : Type u} [CommRing R] [CommRing S]

local instance extendScalars_additive (σ : R →+* S) :
    (ModuleCat.extendScalars.{u, u, u} σ).Additive := by
  exact (CategoryTheory.preservesFiniteColimits_le_additiveFunctor _ _) _ (by
    rw [ObjectProperty.preservesFiniteColimits_iff]
    infer_instance)

local instance extendScalars_tensorator_isIso (σ : R →+* S) :
    ∀ X Y : ModuleCat.{u} R,
      IsIso (Functor.LaxMonoidal.μ (ModuleCat.extendScalars.{u, u, u} σ) X Y) :=
  fun X Y => by infer_instance

variable {C A : CochainComplex (ModuleCat.{u} R) ℤ} [ComonObj C] [MonObj A]

/-- Arbitrary ground-ring maps preserve the actual signed homogeneous convolution
under the native mapped coefficient/source structures. -/
theorem extendScalars_conv (σ : R →+* S) {m n : ℤ}
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    let F := ModuleCat.extendScalars.{u, u, u} σ
    let Q := F.mapHomologicalComplex (.up ℤ)
    letI := extendScalarsMapHomologicalComplexMonoidal σ
    letI : MonObj (Q.obj A) := Functor.monObjObj (F := Q) A
    letI : ComonObj (Q.obj C) := Functor.obj.instComonObj C Q
    (conv f g).map F = conv (f.map F) (g.map F) := by
  exact map_conv (ModuleCat.extendScalars.{u, u, u} σ) f g

/-- The native scalar extension preserves the original counit–unit cochain. -/
theorem extendScalars_convOne (σ : R →+* S) :
    let F := ModuleCat.extendScalars.{u, u, u} σ
    let Q := F.mapHomologicalComplex (.up ℤ)
    letI := extendScalarsMapHomologicalComplexMonoidal σ
    letI : MonObj (Q.obj A) := Functor.monObjObj (F := Q) A
    letI : ComonObj (Q.obj C) := Functor.obj.instComonObj C Q
    (convOne (C := C) (A := A)).map F = convOne (C := Q.obj C) (A := Q.obj A) := by
  exact map_convOne (ModuleCat.extendScalars.{u, u, u} σ)

/-- The native differential and the actual convolution equation transport curvature. -/
theorem extendScalars_twistingCurvature (σ : R →+* S) (τ : HomComplex.Cochain C A 1) :
    let F := ModuleCat.extendScalars.{u, u, u} σ
    let Q := F.mapHomologicalComplex (.up ℤ)
    letI := extendScalarsMapHomologicalComplexMonoidal σ
    letI : MonObj (Q.obj A) := Functor.monObjObj (F := Q) A
    letI : ComonObj (Q.obj C) := Functor.obj.instComonObj C Q
    twistingCurvature (τ.map F) = (twistingCurvature τ).map F := by
  exact map_twistingCurvature (ModuleCat.extendScalars.{u, u, u} σ) τ

/-- The scalar-extended Maurer–Cartan equation follows from the original source equation. -/
theorem extendScalars_twistingCurvature_eq_zero (σ : R →+* S)
    (τ : HomComplex.Cochain C A 1) (hτ : twistingCurvature τ = 0) :
    let F := ModuleCat.extendScalars.{u, u, u} σ
    let Q := F.mapHomologicalComplex (.up ℤ)
    letI := extendScalarsMapHomologicalComplexMonoidal σ
    letI : MonObj (Q.obj A) := Functor.monObjObj (F := Q) A
    letI : ComonObj (Q.obj C) := Functor.obj.instComonObj C Q
    twistingCurvature (τ.map F) = 0 := by
  exact map_twistingCurvature_eq_zero (ModuleCat.extendScalars.{u, u, u} σ) τ hτ

end CochainComplex.Convolution
