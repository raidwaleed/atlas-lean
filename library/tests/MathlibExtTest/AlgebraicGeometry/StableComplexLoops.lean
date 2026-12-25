/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.StableComplexLoops

open CategoryTheory CategoryTheory.Limits DerivedCategory
open MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants

attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R]
  (A : MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants.Complex R)

example (f : A.obj ≅ A.obj) :
    ∃ (S : MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants.Complex R)
      (_ : IsZero S.obj) (e : (A.prod S).cochain ≅ (A.prod S).cochain),
      Q.map (A.incl S ≫ e.hom ≫ A.proj S) = f.hom := by
  obtain ⟨S, hS, e, he⟩ := A.stableLoop f
  refine ⟨S, hS, e, ?_⟩
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, he, Category.assoc,
    ← Functor.map_comp, Complex.incl_proj, CategoryTheory.Functor.map_id, Category.comp_id]
