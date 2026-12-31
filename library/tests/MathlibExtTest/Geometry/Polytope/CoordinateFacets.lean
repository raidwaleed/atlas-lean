/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Polytope.CoordinateFacets

open Set MathlibExt.Geometry.Polytope

noncomputable section

private def v (i : Option (Fin 2)) : Fin 2 → ℝ := i.elim 0 (fun j => Pi.single j 1)

private def triangle := convexHull ℝ (range v)

example : triangle = {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1} := by
  have he : triangle = {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} :=
    (coordinate_simplex_facets 2 le_rfl).1
  simpa only [Fin.forall_fin_two, Fin.sum_univ_two, and_assoc] using he

-- The edge opposite zero is the convex hull of the two unit vectors.
example : {x ∈ triangle | ∑ j, x j = 1} =
    convexHull ℝ (range fun i : Fin 2 => (Pi.single i (1 : ℝ))) := by
  have he : {x ∈ triangle | ∑ j, x j = 1} = convexHull ℝ (v '' {none}ᶜ) :=
    (coordinate_simplex_facets 2 le_rfl).2.2.2.1 none
  rw [he]
  congr 1
  ext x
  constructor
  · rintro ⟨_ | i, hi, rfl⟩
    · exact (hi rfl).elim
    · exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨some i, by simp, rfl⟩

-- Cutting out the first coordinate gives a one-dimensional face.
example :
    let S := {x ∈ triangle | x 0 = 0}
    S ∈ faces (finite_range v).toFinset ∧ S.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ S).direction = 1 :=
  ((coordinate_simplex_facets 2 le_rfl).2.2.2.2 _).mpr ⟨some 0, rfl⟩
