/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGEnvelopingSlice.Extension

@[expose] public section

/-!
# Tests for slices of modules over an enveloping DG category
-/

namespace MathlibExtTest.CategoryTheory.DGEnvelopingSlice

open _root_.CategoryTheory _root_.Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGEnvelopingSlice

universe u

variable {k : Type u} [CommRing k] {C D D' : DGCat k}

/-- The value of the slice at `x` is the value at `(x, y)`. -/
example (M : RightModule k (enveloping C D)) (x : C) (y : Dᵒᵖ) :
    (slice M x).toEnrichedFunctor.obj y = M.toEnrichedFunctor.obj (moduleIndex C D x y) := rfl

/-- The DG functor `1 ⊗ g` fixes the first variable and applies `g` to the second. -/
example (g : D ⟶ D') (x : C) (y : D) :
    (mapRight g C).obj (op x, y) = ((op x, g.obj y) : Cᵒᵖ × D') := rfl

/-- The slices of a representable module are cofibrant if the first DG category is. -/
example (hC : IsCofibrant C) (X : enveloping C D) (x : C) :
    IsCofibrantModule (slice (⟨dgRepresentable k X⟩ : RightModule k (enveloping C D)) x) :=
  isCofibrantModule_slice hC (isCofibrantModule_dgRepresentable X) x

/-- Over a cofibrant first DG category, every cofibrant module has an extension of scalars along
`1 ⊗ g` whose slices are extensions of scalars along `g`. -/
example (hC : IsCofibrant C) (g : D ⟶ D') {P : RightModule k (enveloping C D)}
    (hP : IsCofibrantModule P) :
    ∃ (E : RightModule k (enveloping C D')) (u : DGHom k 0 P (restrictModule (mapRight g C) E)),
      dgDifferential k 0 u = 0 ∧ IsExtension (mapRight g C) u ∧
        ∀ x, IsExtension g (sliceHom g x u) :=
  exists_slicewise_extension g P (isCofibrantModule_slice hC hP)

end MathlibExtTest.CategoryTheory.DGEnvelopingSlice
