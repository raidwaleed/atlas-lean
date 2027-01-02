/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.ModifiedBesselScaled
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Tests for the scaled modified Bessel series -/

open MathlibExt MetaMathlibExt Filter
open scoped Topology

/-- The order-zero series is twice continuously differentiable across the axis and
has value one there for every positive scale parameter. -/
example (β : ℝ) (hβ : 0 < β) :
    ContDiff ℝ 2 (fun r ↦ modifiedBesselI 0 (Real.sqrt β * r)) ∧ modifiedBesselI 0 0 = 1 := by
  obtain ⟨_, hc, _, _, _, h0⟩ := scaled_modified_bessel_radial β 0 hβ
  exact ⟨hc, by simpa using h0⟩

/-- At order two the value vanishes, but the right limit after division by the square
of the radius retains the scale and the factorial. -/
example (β : ℝ) (hβ : 0 < β) :
    modifiedBesselI 2 0 = 0 ∧
      Tendsto (fun r ↦ modifiedBesselI 2 (Real.sqrt β * r) / r ^ 2) (𝓝[>] 0) (𝓝 (β / 8)) := by
  obtain ⟨_, _, _, _, hlim, h0⟩ := scaled_modified_bessel_radial β 2 hβ
  refine ⟨by simpa using h0, ?_⟩
  have he : (Real.sqrt β / 2) ^ 2 / (Nat.factorial 2 : ℝ) = β / 8 := by
    rw [div_pow, Real.sq_sqrt hβ.le]
    norm_num [Nat.factorial]
    ring
  rwa [he] at hlim

/-- At order one only the linear term contributes to the derivative at the axis. -/
example (β : ℝ) (hβ : 0 < β) :
    deriv (fun r ↦ modifiedBesselI 1 (Real.sqrt β * r)) 0 = Real.sqrt β / 2 := by
  obtain ⟨_, _, h, _⟩ := scaled_modified_bessel_radial β 1 hβ
  rw [(h 0).2.2.2.1, tsum_eq_single 0]
  · simp [deriv_div_const]
  intro k hk
  have hlin := ((hasDerivAt_id (0 : ℝ)).const_mul (Real.sqrt β)).div_const 2
  have hd := ((hlin.pow (2 * k + 1)).div_const ((k.factorial : ℝ) * (k + 1).factorial)).deriv
  simpa [Pi.pow_def, zero_pow (by omega : 2 * k ≠ 0)] using hd
