/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DGLargeModuleLift

@[expose] public section

/-!
# Tests for universe lifts of DG modules
-/

namespace MathlibExtTest.AlgebraicGeometry.DGLargeModuleLift

open _root_.CategoryTheory _root_.Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGEnvelopingSlice.Internal
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.ProperOrdinaryCoefficientTransport
open MathlibExt.AlgebraicGeometry.DGLargeModuleLift

universe u

variable {k : Type u} [CommRing k] (UL : CochainLiftModel k) {W W' : DGCat k}

/-- The values of the lift of a module are the lifts of its values. -/
example (M : RightModule k W) (x : W) :
    (liftModule UL M).toEnrichedFunctor.obj (op (ULift.up x : liftedDGCategory UL W)) =
      (largeCochainLift k).obj (M.toEnrichedFunctor.obj (op x)) := rfl

/-- If the extension of scalars of the lift of `P` is itself the lift of `P'`, then `P'` represents
the maps from `P` to restrictions in the homotopy category. -/
example (φ : W ⟶ W') {P : RightModule k W} {P' : RightModule k W'}
    (hP : IsCofibrantModule (liftModule UL P)) (R : RestrictionModel (liftSmallDGMap UL φ))
    (E : ExtensionModel (liftSmallDGMap UL φ) R)
    (h : (E.functor.obj ⟨liftModule UL P, hP⟩).obj = liftModule UL P') :
    ∃ (d : DGHom k 0 P (restrictModule φ P')) (hd : dgDifferential k 0 d = 0),
      Nonempty (StructuredArrow.mk (T := homotopyRestriction φ)
        (Y := DGHomotopyCategory.of k P') (closedClass d hd)).IsUniversal :=
  exists_isUniversal_of_liftModule φ R E ⟨liftModule UL P, hP⟩ (E.functor.obj _) rfl h (𝟙 _)
    fun x => by
      have e : moduleComponent (𝟙 (E.functor.obj ⟨liftModule UL P, hP⟩).obj) x = 𝟙 _ :=
        (moduleEvaluationFunctor x).map_id _
      rw [e]
      infer_instance

end MathlibExtTest.AlgebraicGeometry.DGLargeModuleLift
