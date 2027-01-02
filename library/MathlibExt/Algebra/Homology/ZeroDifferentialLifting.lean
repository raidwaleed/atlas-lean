/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

public section

universe u v w

open CategoryTheory
open CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {ι : Type w} {c : ComplexShape ι}

/-- Lift an actual map from a zero-differential projective-term complex
through the given epimorphisms on cycles. The lifted components land in
the target cycles, so they form a strict complex morphism. -/
theorem exists_lift_from_zero_differential
    {H J K : HomologicalComplex C c} (g : J ⟶ K) (v : H ⟶ K)
    (h₀ : ∀ i j : ι, H.d i j = 0)
    (hP : ∀ i : ι, Projective (H.X i))
    (hE : ∀ i : ι, Epi (cyclesMap g i)) :
    ∃ y : H ⟶ J, y ≫ g = v := by
  classical
  letI : ∀ i : ι, Projective (H.X i) := hP
  letI : ∀ i : ι, Epi (cyclesMap g i) := hE
  have hv (i : ι) : v.f i ≫ K.d i (c.next i) = 0 := by
    rw [v.comm i (c.next i), h₀ i (c.next i), zero_comp]
  let k : ∀ i : ι, H.X i ⟶ K.cycles i := fun i =>
    K.liftCycles (i := i) (v.f i) (c.next i) rfl (hv i)
  let l : ∀ i : ι, H.X i ⟶ J.cycles i := fun i =>
    Projective.factorThru (k i) (cyclesMap g i)
  let y : H ⟶ J :=
    { f := fun i => l i ≫ J.iCycles i
      comm' := by
        intro i j _
        change (l i ≫ J.iCycles i) ≫ J.d i j =
          H.d i j ≫ (l j ≫ J.iCycles j)
        rw [Category.assoc, J.iCycles_d i j, comp_zero, h₀ i j, zero_comp] }
  refine ⟨y, ?_⟩
  apply HomologicalComplex.hom_ext
  intro i
  change (l i ≫ J.iCycles i) ≫ g.f i = v.f i
  rw [Category.assoc, ← cyclesMap_i g i, ← Category.assoc]
  dsimp only [l]
  rw [Projective.factorThru_comp]
  exact K.liftCycles_i (i := i) (v.f i) (c.next i) rfl (hv i)

end HomologicalComplex
