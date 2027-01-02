/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.StableComplexIsomorphisms

open CategoryTheory CategoryTheory.Limits DerivedCategory
open MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants

attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R]
  (A B : MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants.Complex R)

example (f : A.obj ≅ B.obj) :
    ∃ (K : MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants.Complex R)
      (_ : IsZero K.obj) (e : (A.prod K).cochain ≅ (B.prod A.terms.disk).cochain),
      Q.map (B.incl A.terms.disk) ≫ Q.map e.inv = f.inv ≫ Q.map (A.incl K) := by
  obtain ⟨K, hK, e, he⟩ := A.stableComparison B f
  refine ⟨K, hK, e, ?_⟩
  apply (cancel_epi f.hom).mp
  rw [← Category.assoc, ← he, Category.assoc, ← Functor.map_comp, e.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id, f.hom_inv_id_assoc]
