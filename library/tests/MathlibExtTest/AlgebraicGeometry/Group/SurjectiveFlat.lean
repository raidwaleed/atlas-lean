/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Group.SurjectiveFlat

/-!
# Tests for flat surjections of group schemes

Over a field a surjective homomorphism of group schemes onto a reduced target is an epimorphism
of schemes. An isogeny of abelian varieties remains flat and surjective after any base change.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MathlibExt

universe u

variable {k : Type u} [Field k]

example {G H : Over (Spec (.of k))} [GrpObj G] [GrpObj H] (f : G ⟶ H) [IsMonHom f]
    [IsReduced H.left] [Surjective f.left] : Epi f.left := by
  have := flat_of_surjective_of_isMonHom f
  exact Flat.epi_of_flat_of_surjective f.left

example {A B : AbelianVarietyCat k} (φ : A ⟶ B) (h : AbelianSchemeCat.IsIsogeny φ)
    {S : Scheme.{u}} (p : S ⟶ B.obj.X.left) :
    Flat (pullback.snd φ.hom.hom.hom.left p) ∧ Surjective (pullback.snd φ.hom.hom.hom.left p) := by
  have := h.flat
  have := h.2
  exact ⟨inferInstance, inferInstance⟩
