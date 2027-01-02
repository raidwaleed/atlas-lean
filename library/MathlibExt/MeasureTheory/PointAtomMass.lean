/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Total mass of the point atoms

The ambient space need not be countable. Only singletons of positive measure enter the sums.
-/

open MeasureTheory Set

namespace PointAtomMass

/-- **Total mass of the point atoms.** For a finite positive measure $\mu$ on a measurable
space $X$ with measurable singletons, the set $A$ of points of positive mass is at most
countable. Their masses sum to $\mu(A)\le\mu(X)$, and the sum of their squared masses is
at most $\mu(X)^2$. These conclusions follow from countable additivity and monotonicity. -/
public theorem countable_and_tsum_sq_le {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsFiniteMeasure μ] :
    let A := {x : X | 0 < μ {x}}
    A.Countable ∧ (∑' x : A, μ {x.val}) = μ A ∧ μ A ≤ μ univ ∧
      (∑' x : A, (μ {x.val}) ^ 2) ≤ (μ univ) ^ 2 := by
  intro A
  have hA : A.Countable := Measure.countable_meas_level_set_pos measurable_id
  have hsum : (∑' x : A, μ {x.val}) = μ A :=
    tsum_measure_preimage_singleton (f := id) hA fun x _ => measurableSet_singleton x
  have hle : μ A ≤ μ univ := measure_mono (subset_univ A)
  refine ⟨hA, hsum, hle, ?_⟩
  calc
    (∑' x : A, (μ {x.val}) ^ 2) ≤ ∑' x : A, μ univ * μ {x.val} := by
      simp only [sq]
      exact tsum_le_tsum fun x => mul_le_mul_left (measure_mono (subset_univ _)) _
    _ = μ univ * μ A := by rw [ENNReal.tsum_mul_left, hsum]
    _ ≤ (μ univ) ^ 2 := by rw [sq]; exact mul_le_mul_right hle _

end PointAtomMass
