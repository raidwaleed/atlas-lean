/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.LocalSmoothEmbeddings

/-!
# A smooth chart over the entire ambient scheme

For a smooth morphism `Y → X` and a closed immersion of `X` in an affine scheme `A`, test
that a neighbourhood of each point of `Y` is a base change from a smooth scheme over `A`
itself. The resulting square uses the original immersion, not a restriction to an open.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Smooth

universe u

example {X Y A : Scheme.{u}} [IsAffine A] (h : Y ⟶ X) [Smooth h]
    (i : X ⟶ A) [IsClosedImmersion i] (y : Y) :
    ∃ (V : Y.Opens) (D : Scheme.{u}) (j : V.toScheme ⟶ D) (g : D ⟶ A),
      y ∈ V ∧ IsAffineOpen V ∧ IsAffine D ∧ IsClosedImmersion j ∧ Smooth g ∧
        IsPullback (V.ι ≫ h) j i g := by
  obtain ⟨V, e, D, j, g, hy, hV, hD, hj, hg, hp⟩ :=
    exists_affine_local_closedImmersion_isPullback h i y (isAffineOpen_top A)
      (TopologicalSpace.Opens.mem_top _)
  have hpb := (hp.flip.paste_vert (isPullback_morphismRestrict i ⊤)).flip
  rw [Scheme.Hom.resLE_comp_ι] at hpb
  exact ⟨V, D, j, g ≫ (⊤ : A.Opens).ι, hy, hV, hD, hj, inferInstance, hpb⟩

end AlgebraicGeometry.Smooth
