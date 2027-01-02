/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.CremerCriticalPointAccessibleAMR52Problem0030

/-!
# Tests for the non-accessibility of the critical point of a Cremer quadratic polynomial
-/

open Complex Set
open MathlibExt.Dynamics.CremerCriticalPointAccessibleAMR52Problem0030Wanted

-- The theorem, with the statement written out.
example : ¬ ∃ α : ℝ, IsCremer α ∧ IsAccessible α (-(multiplier α) / 2) :=
  cremerCriticalPointAccessible_refuted

-- For a Cremer parameter every path that ends at the critical point meets the Julia set earlier.
example (α : ℝ) (hα : IsCremer α) (γ : ℝ → ℂ) (hγ : ContinuousOn γ (Icc 0 1))
    (h1 : γ 1 = -(multiplier α) / 2) : ∃ t ∈ Ico (0 : ℝ) 1, γ t ∈ juliaSet α := by
  by_contra h
  push Not at h
  exact cremerCriticalPointAccessible_refuted ⟨α, hα, γ, hγ, h, h1⟩

-- In particular the critical point of a Cremer polynomial lies in the Julia set (constant path).
example (α : ℝ) (hα : IsCremer α) : -(multiplier α) / 2 ∈ juliaSet α := by
  by_contra h
  exact cremerCriticalPointAccessible_refuted
    ⟨α, hα, fun _ => _, continuousOn_const, fun _ _ => h, rfl⟩

-- Contrapositive: an irrational parameter with an accessible critical point is linearizable at `0`.
example (α : ℝ) (hα : Irrational α) (h : IsAccessible α (-(multiplier α) / 2)) :
    ∃ (φ : ℂ → ℂ) (r : ℝ), 0 < r ∧ DifferentiableOn ℂ φ (Metric.ball 0 r) ∧ φ 0 = 0 ∧
      deriv φ 0 = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) r, quadMap α (φ z) = φ (multiplier α * z) := by
  by_contra hn
  exact cremerCriticalPointAccessible_refuted ⟨α, ⟨hα, hn⟩, h⟩

-- `IsAccessible` is not vacuous: a point off the Julia set is accessible, by a constant path.
example (α : ℝ) (z : ℂ) (hz : z ∉ juliaSet α) : IsAccessible α z :=
  ⟨fun _ => z, continuousOn_const, fun _ _ => hz, rfl⟩

-- The hypothesis of being Cremer cannot be dropped: for `α = 0` the point `-1/2` is accessible,
-- because it is interior to the filled Julia set of `z ^ 2 + z`.
example : IsAccessible 0 (-(multiplier 0) / 2) := by
  have hm : multiplier 0 = 1 := by simp [multiplier]
  have hball : Metric.ball (-1 / 2 : ℂ) (1 / 2) ⊆ filledJuliaSet 0 := by
    intro z hz
    refine ⟨1, fun k => ?_⟩
    have key : ∀ k : ℕ, (quadMap 0)^[k] z ∈ Metric.ball (-1 / 2 : ℂ) (1 / 2) := by
      intro k
      induction k with
      | zero => exact hz
      | succ k ih =>
        rw [Function.iterate_succ_apply', mem_ball_iff_norm]
        rw [mem_ball_iff_norm] at ih
        set w := (quadMap 0)^[k] z
        have h1 : quadMap 0 w - -1 / 2 = (w - -1 / 2) ^ 2 + 1 / 4 := by
          rw [quadMap, hm]; ring
        rw [h1]
        calc ‖(w - -1 / 2) ^ 2 + 1 / 4‖ ≤ ‖(w - -1 / 2) ^ 2‖ + ‖(1 / 4 : ℂ)‖ := norm_add_le _ _
          _ < 1 / 2 := by
            rw [norm_pow]
            have h2 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
            rw [h2]
            nlinarith [norm_nonneg (w - -1 / 2)]
    have h3 := key k
    rw [mem_ball_iff_norm] at h3
    calc ‖(quadMap 0)^[k] z‖ = ‖((quadMap 0)^[k] z - -1 / 2) + -1 / 2‖ := by ring_nf
      _ ≤ ‖(quadMap 0)^[k] z - -1 / 2‖ + ‖(-1 / 2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 := by
        have h2 : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [h2]; linarith
  refine ⟨fun _ => _, continuousOn_const, fun _ _ h => ?_, rfl⟩
  refine h.2 (mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset ?_ hball))
  rw [hm]
  exact Metric.ball_mem_nhds _ (by norm_num)
