/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.CompMul

@[expose] public section

/-!
# Slow smooth transitions

For every `ε > 0` there is a smooth function on the line with values in `[0, 1]` that is `0` for
nonpositive arguments, is `1` for all sufficiently large arguments, and has a derivative of absolute
value at most `ε`.
-/

noncomputable section

open scoped ContDiff Topology
open Set

namespace Diffeomorph.Internal

/-- For `ε > 0`, there is a smooth function with values in `[0, 1]` that is `0` for nonpositive
arguments and `1` for large arguments and has a derivative of absolute value at most `ε`. -/
theorem exists_slow_transition {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ > 0, ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧ (∀ t ≤ 0, χ t = 0) ∧
      (∀ t, ℓ ≤ t → χ t = 1) ∧ ∀ t, |deriv χ t| ≤ ε := by
  have h1 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  -- the derivative of the standard transition is bounded
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, |deriv Real.smoothTransition x| ≤ C := by
    refine (HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun x hx ↦
      ?_).exists_bound_of_continuous (h1.continuous_deriv (by simp))
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · have h2 : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [h2.deriv_eq, deriv_const]
    · have h2 : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 1 := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [h2.deriv_eq, deriv_const]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨(C + 1) / ε, by positivity, fun t ↦ Real.smoothTransition (ε / (C + 1) * t),
    h1.comp (contDiff_const.mul contDiff_id),
    fun t ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun t ht ↦ Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) ht), fun t ht ↦ Real.smoothTransition.one_of_one_le ?_, fun t ↦ ?_⟩
  · rw [div_mul_eq_mul_div, one_le_div (by positivity)]
    rwa [div_le_iff₀ hε, mul_comm] at ht
  · rw [deriv_comp_mul_left, smul_eq_mul, abs_mul, abs_of_pos (by positivity),
      div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith [hC (ε / (C + 1) * t)]

end Diffeomorph.Internal
