/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.SupportHull
import Mathlib.MeasureTheory.Measure.Dirac.Def

open MeasureTheory SupportHull

/-- In dimension zero the ambient space is a singleton, but the zero measure has empty hull. -/
example : affineSpan ℝ (0 : Measure (EuclideanSpace ℝ (Fin 0))).support = ⊥ :=
  ((affineSpan_support_smallest 0 0).2.2 rfl).2

/-- A point mass has a singleton affine hull, not just a conull one. -/
example (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    affineSpan ℝ (Measure.dirac x).support = ({x} : AffineSubspace ℝ _) := by
  obtain ⟨hfull, hmin, _⟩ := affineSpan_support_smallest n (Measure.dirac x)
  refine le_antisymm (hmin _ (by simp)) ?_
  intro y hy
  have hyx : y = x := AffineSubspace.eq_of_mem_singleton hy
  subst y
  by_contra hx
  rw [Measure.dirac_apply_of_mem hx] at hfull
  exact one_ne_zero hfull
