/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Support

/-!
# The smallest conull affine subspace

`SupportHull.affineSpan_support_smallest` characterizes the affine span of the support
of a Borel measure on Euclidean space, including the zero measure.
-/

open MeasureTheory

namespace SupportHull

/-- **The affine span of the support of a measure.** For every natural number $n$ and every
Borel measure $\mu$ on $\mathbb R^n$, the affine span $A$ of its support has null complement.
Every affine subspace with $\mu$-null complement contains $A$. For the zero measure, both
the support and its affine span are empty. No finiteness assumption on $\mu$ is needed.

Source: Derived here. -/
public theorem affineSpan_support_smallest (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    let A := affineSpan ℝ μ.support
    μ (A : Set _)ᶜ = 0 ∧
      (∀ B : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)), μ (B : Set _)ᶜ = 0 → A ≤ B) ∧
      (μ = 0 → μ.support = ∅ ∧ A = ⊥) := by
  refine ⟨measure_mono_null (Set.compl_subset_compl.mpr (subset_affineSpan ℝ μ.support))
    Measure.measure_compl_support, ?_, ?_⟩
  · intro B hB
    exact affineSpan_le.mpr (Measure.support_subset_of_isClosed B.isClosed_of_finiteDimensional hB)
  · rintro rfl
    simp

end SupportHull
