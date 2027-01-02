/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import MathlibExt.Algebra.Homology.DerivedCategory.ExactFunctorPlus

/-!
# Upper truncation after an exact functor on unbounded derived categories

An exact functor preserves the lower bound of a strictly bounded-below representative.
Applying the derived functor to the standard truncation triangle then shows that the upper
truncation inclusion induces an isomorphism on homology through the cutoff. Neither the
object being truncated nor its image is required to be bounded below.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- After an exact functor, the upper truncation inclusion induces an isomorphism on
cohomology in every degree through the cutoff, on the unbounded derived categories. -/
theorem isIso_homology_mapDerivedCategory_map_truncLEι (X : DerivedCategory C)
    (cutoff degree : ℤ) (hdegree : degree ≤ cutoff) :
    IsIso ((DerivedCategory.homologyFunctor D degree).map
      (F.mapDerivedCategory.map ((DerivedCategory.TStructure.t.truncLEι cutoff).app X))) := by
  let t := DerivedCategory.TStructure.t (C := C)
  let T := (t.triangleLEGT cutoff).obj X
  let S := F.mapDerivedCategory.mapTriangle.obj T
  have hS : S ∈ distTriang _ :=
    F.mapDerivedCategory.map_distinguished _ (t.triangleLEGT_distinguished cutoff X)
  have : T.obj₃.IsGE (cutoff + 1) := by
    change ((t.truncGT cutoff).obj X).IsGE (cutoff + 1)
    infer_instance
  have : S.obj₃.IsGE (cutoff + 1) := F.mapDerivedCategory_obj_isGE T.obj₃ _
  have hzero (j : ℤ) (hj : j < cutoff + 1) :
      IsZero ((DerivedCategory.homologyFunctor D j).obj S.obj₃) :=
    S.obj₃.isZero_of_isGE _ _ hj
  change IsIso ((DerivedCategory.homologyFunctor D degree).map S.mor₁)
  have : Mono ((DerivedCategory.homologyFunctor D degree).map S.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff S hS (degree - 1) degree).2
      ((hzero (degree - 1) (by omega)).eq_of_src _ _)
  have : Epi ((DerivedCategory.homologyFunctor D degree).map S.mor₁) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff S hS degree).2
      ((hzero degree (by omega)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end CategoryTheory.Functor
