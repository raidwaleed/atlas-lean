/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

public section

universe u v w

open CategoryTheory

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {ι : Type w} {c : ComplexShape ι}

/-- Correct an actual homotopy lift to a strict lift through a degreewise
epimorphism. Projectivity lifts the homotopy components, and their native
null-homotopic map supplies the correction. -/
theorem exists_strict_lift_of_homotopy
    {I J K : HomologicalComplex C c} (g : J ⟶ K) (v : I ⟶ K) (w₀ : I ⟶ J)
    (h : Homotopy v (w₀ ≫ g))
    (hP : ∀ i : ι, Projective (I.X i)) (hE : ∀ i : ι, Epi (g.f i)) :
    ∃ w : I ⟶ J, w ≫ g = v := by
  letI : ∀ i : ι, Projective (I.X i) := hP
  letI : ∀ i : ι, Epi (g.f i) := hE
  let t : ∀ i j : ι, I.X i ⟶ J.X j := fun i j =>
    Projective.factorThru (h.hom i j) (g.f j)
  let w : I ⟶ J := w₀ + Homotopy.nullHomotopicMap t
  refine ⟨w, ?_⟩
  have heq : (fun i j => t i j ≫ g.f j) = h.hom := by
    funext i j
    exact Projective.factorThru_comp (h.hom i j) (g.f j)
  calc
    w ≫ g = w₀ ≫ g + Homotopy.nullHomotopicMap (fun i j => t i j ≫ g.f j) := by
      dsimp only [w]
      rw [Preadditive.add_comp, Homotopy.nullHomotopicMap_comp]
    _ = w₀ ≫ g + Homotopy.nullHomotopicMap h.hom := by rw [heq]
    _ = v := h.eq_add_nullHomotopicMap.symm

end HomologicalComplex
