/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.TimeComparison

open MeasureTheory Filter Topology Set

-- Two closed levels overlap at the midpoint. The same levels serve all real shifts.
example {μ : Measure ℝ} [IsFiniteMeasure μ] (i : ℝ) :
    MonotoneOn (fun t : ℝ ↦ ∫ _x, t + i ∂μ) (Icc 0 2) := by
  let L (n : ℕ) := if n = 0 then Icc (0 : ℝ) 1 else Icc 1 2
  refine FluxLimitedChemotaxis.test_integrals_monotone (μ := μ)
    (f := fun (j : ℝ) t _ ↦ t + j) (L := L) ?_ ?_ ?_ ?_ ?_ ?_ i
  · intro n
    unfold L
    split <;> exact isClosed_Icc
  · intro t ht
    rcases le_total t 1 with h | h
    · exact ⟨0, by simpa [L] using And.intro ht.1 h⟩
    · exact ⟨1, by simpa [L] using And.intro h ht.2⟩
  · exact fun j x ↦ (continuous_id'.add continuous_const).continuousOn
  · exact fun _ _ _ ↦ continuous_const
  · refine fun j ↦ ⟨fun _ ↦ 2 + |j|, integrable_const _, fun t ht ↦
      Eventually.of_forall fun x ↦ ?_⟩
    rw [Real.norm_eq_abs]
    exact (abs_add_le t j).trans (add_le_add (by rw [abs_of_nonneg ht.1]; exact ht.2) le_rfl)
  · intro n j
    refine ⟨0, le_rfl, fun t _ _ ↦ ⟨fun _ ↦ 1, fun _ ↦
      ((hasDerivAt_id' t).add_const j).hasDerivWithinAt, continuous_const,
      integrable_const _, integral_nonneg (fun _ ↦ zero_le_one), by simp⟩, ?_⟩
    intro u _ v _ _ _ huv _
    simp [max_eq_right (sub_nonpos.mpr huv.le)]
