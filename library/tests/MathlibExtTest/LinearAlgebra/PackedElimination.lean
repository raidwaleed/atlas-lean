/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.PackedElimination

namespace MathlibExt.LinearAlgebra.PackedElimination

-- Rows (1, 1), (1, 0). Pivoting on the first column leaves (0, 0), (0, 1).
example : run 2 2 1 1 (1 <<< 20) ⟨7, 0, 0, 0⟩ 0 = some (⟨8, 0, 0, 0⟩, 1) := by
  decide +kernel

example : run 2 2 1 1 (2 <<< 20) ⟨7, 0, 0, 0⟩ 0 = none := by decide +kernel

example : run 2 2 1 1 ((1 <<< 20) + (1 <<< 10)) ⟨7, 0, 0, 0⟩ 0 = none := by
  decide +kernel

-- The single row (1) spans no nonzero vector invisible to the measurement.
example {V : Type} [AddCommGroup V] [Module Scalar V] (l : ℕ → V →ₗ[Scalar] Scalar)
    (f : ℕ → V) (h : Records 1 1 ⟨1, 0, 0, 0⟩ l f)
    (z : V) (hz : z ∈ rowSpan 1 f) (h0 : l 0 z = 0) : z = 0 := by
  have he : run 1 1 1 1 (1 <<< 20) ⟨1, 0, 0, 0⟩ 0 = some (⟨0, 0, 0, 0⟩, 1) := by
    decide +kernel
  obtain ⟨g, _, hg, hs⟩ := run_span le_rfl h (by simp) he
  have hle : rowSpan 1 g ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    exact (hg _ (by decide) (by decide))
  refine hle (hs z hz ?_)
  intro j hj
  obtain rfl : j = 0 := by omega
  exact h0

end MathlibExt.LinearAlgebra.PackedElimination
