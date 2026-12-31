/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.GenericFlatness
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Generic flatness over an affine neighbourhood

For a proper morphism to an integral Noetherian scheme, find an affine neighbourhood of the
generic point over which the morphism is proper and flat. The flat locus on the base can be
shrunk even if the original source is not affine.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

example {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [IsIntegral S] [IsNoetherian S] :
    ∃ U : S.Opens, genericPoint S ∈ U ∧ IsAffineOpen U ∧ IsProper (f ∣_ U) ∧ Flat (f ∣_ U) := by
  obtain ⟨V, hη, hV⟩ := exists_flat_restrict_of_finiteType f
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, hu⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open hη V.isOpen
  have hu' : U ≤ V := hu
  have h : Flat ((f ⁻¹ᵁ U).ι ≫ f) := by
    rw [← X.homOfLE_ι (f.preimage_mono hu'), Category.assoc, ← morphismRestrict_ι]
    infer_instance
  have sq : IsPullback (𝟙 _) (f ∣_ U) ((f ⁻¹ᵁ U).ι ≫ f) (Scheme.Opens.ι U) :=
    IsPullback.of_horiz_isIso_mono ⟨(Category.id_comp _).trans (morphismRestrict_ι f U).symm⟩
  exact ⟨U, hx, hU, inferInstance, MorphismProperty.of_isPullback (P := @Flat) sq h⟩
