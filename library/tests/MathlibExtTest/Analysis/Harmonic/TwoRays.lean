/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Harmonic.TwoRays

/-!
# Tests for harmonic sampling on two rays
-/

open HarmonicRays InnerProductSpace Metric

variable {R α : ℝ} {r s : ℕ → ℝ} {u v : ℂ → ℝ}

-- Values on the second ray alone determine its Taylor coefficients.
example (hr : radii R r) (hs : radii R s) (hu : HarmonicOnNhd u (ball 0 R))
    (hv : HarmonicOnNhd v (ball 0 R)) (h : ∀ k, u (ray α (s k)) = v (ray α (s k))) :
    coeff u α = coeff v α :=
  ((radial_taylor_from_samples R α r s u hr hs hu).1 v hv).2 h

-- Irrational angles give equality on the open disk, not outside it.
example (hr : radii R r) (hs : radii R s) (hα : Irrational (α / Real.pi))
    (hu : HarmonicOnNhd u (ball 0 R)) (hv : HarmonicOnNhd v (ball 0 R))
    (h : samples u α r s = samples v α r s) : Set.EqOn u v (ball 0 R) :=
  (injectivity_iff_and_rational_kernel R α r s hr hs).1.mpr hα u v hu hv h

-- At opposite rays the imaginary part itself is invisible.
example (hR : 0 < R) (hr : radii R r) (hs : radii R s) (hir : Function.Injective r)
    (his : Function.Injective s) : samples Complex.im Real.pi r s = (0, 0) := by
  have h := injectivity_iff_and_rational_kernel_of_distinct R Real.pi r s hR Real.pi_pos
    le_rfl hr hs hir his
  have hp := h.2.2 1 1 zero_lt_one zero_lt_one (by decide) (by simp [Real.pi_ne_zero])
  simpa using hp.2.2.1

-- For perpendicular rays, only even sine modes can survive in the kernel.
example (hr : radii R r) (hs : radii R s) (hu : HarmonicOnNhd u (ball 0 R))
    (h : samples u (Real.pi / 2) r s = (0, 0)) : sineCoeff u 3 = 0 := by
  have hk := (injectivity_iff_and_rational_kernel R (Real.pi / 2) r s hr hs).2.2
    1 2 (by decide) (by decide) (by rw [div_right_comm]; simp [Real.pi_ne_zero])
  exact ((hk.1 u hu).mp h).2.2 3 (by decide) (by decide)
