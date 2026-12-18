/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.DarbouxBoundaryDecay
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-!
# Tests for `darboux_taylor_coefficient_isLittleO`
-/

namespace MathlibExtTest.Analysis.Complex.DarbouxBoundaryDecay

open Filter Topology
open WantedExt.Combinatorics.DarbouxBoundaryDecayWanted
open scoped Asymptotics

/-- Positive nonzero test for `F = Complex.exp` and `k = 2`: `exp` is entire with smooth boundary
trace and nonzero Taylor coefficient `wimanTaylorCoefficient Complex.exp 1 = 1`, and its Taylor
coefficients satisfy `a_{n+1} = o(1 / (n + 1)^2)`. -/
theorem darboux_positive_test_exp :
    Complex.wimanTaylorCoefficient Complex.exp 1 = 1 ∧
      (fun n : ℕ => Complex.wimanTaylorCoefficient Complex.exp (n + 1))
        =o[atTop] (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
  refine ⟨?_, ?_⟩
  · unfold Complex.wimanTaylorCoefficient
    simp [iteratedDeriv_one, Complex.deriv_exp]
  · refine darboux_taylor_coefficient_isLittleO Complex.exp 2
      Complex.differentiable_exp.differentiableOn
      Complex.continuous_exp.continuousOn ?_
    have harg : ContDiff ℝ 2 (fun θ : ℝ => (θ : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff (n := 2)).mul contDiff_const
    have hexpC : ContDiff ℂ 2 Complex.exp := Complex.contDiff_exp
    have hexp : ContDiff ℝ 2 Complex.exp := hexpC.restrict_scalars ℝ
    exact hexp.comp (hexp.comp harg)

/-- Negative boundary test when `hclosed` and `htrace` fail for `k = 0`: the geometric series
`F z = (1 - z)⁻¹` is holomorphic on the open unit disc `Metric.ball 0 1`, yet its Taylor
coefficients at `0` are identically `1` (`wimanTaylorCoefficient F (n + 1) = 1`), so
`a_{n+1} = o(1)` fails. -/
theorem darboux_fails_without_boundary_continuity :
    let F : ℂ → ℂ := fun z => (1 - z)⁻¹
    DifferentiableOn ℂ F (Metric.ball 0 1) ∧
      ¬ ((fun n : ℕ => Complex.wimanTaylorCoefficient F (n + 1))
        =o[atTop] (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 0)⁻¹)) := by
  intro F
  have hdiff : DifferentiableOn ℂ F (Metric.ball 0 1) := by
    intro z hz
    have hne : 1 - z ≠ 0 := by
      intro h
      have h1 : z = 1 := by linear_combination -h
      rw [Metric.mem_ball, dist_zero_right, h1, norm_one] at hz
      exact lt_irrefl 1 hz
    exact (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).inv
      hne).differentiableWithinAt
  refine ⟨hdiff, fun ho => ?_⟩
  have hiter : ∀ n : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv n F z = (n.factorial : ℂ) * (1 - z)⁻¹ ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro z _
      simp [F]
    | succ n ih =>
      intro z hz
      rw [iteratedDeriv_succ]
      have hEq : iteratedDeriv n F =ᶠ[𝓝 z]
          fun w => (n.factorial : ℂ) * (1 - w)⁻¹ ^ (n + 1) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
        exact ih w hw
      rw [hEq.deriv_eq]
      have hne : 1 - z ≠ 0 := by
        intro h
        have h1 : z = 1 := by linear_combination -h
        rw [Metric.mem_ball, dist_zero_right, h1, norm_one] at hz
        exact lt_irrefl 1 hz
      have h1 : HasDerivAt (fun w : ℂ => (1 - w)⁻¹) ((1 - z)⁻¹ ^ 2) z := by
        have hsub : HasDerivAt (fun w : ℂ => 1 - w) (-1) z :=
          (hasDerivAt_id z).const_sub (1 : ℂ)
        have hinv := hsub.inv hne
        refine hinv.congr_deriv ?_
        rw [neg_neg, one_div, inv_pow]
      have hpow : HasDerivAt (fun w : ℂ => (1 - w)⁻¹ ^ (n + 1))
          (((n + 1 : ℕ) : ℂ) * (1 - z)⁻¹ ^ n * (1 - z)⁻¹ ^ 2) z :=
        h1.pow (n + 1)
      have hmul := hpow.const_mul (n.factorial : ℂ)
      rw [hmul.deriv, Nat.factorial_succ]
      push_cast
      ring
  have hcoeff : ∀ n : ℕ, Complex.wimanTaylorCoefficient F n = 1 := fun n => by
    unfold Complex.wimanTaylorCoefficient
    rw [hiter n 0 (by simp)]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp [hfac]
  have hzero : Tendsto (fun n : ℕ => ‖Complex.wimanTaylorCoefficient F (n + 1)‖) atTop (𝓝 0) := by
    have h := (Asymptotics.isLittleO_norm_left.mpr ho).tendsto_div_nhds_zero
    simpa [pow_zero] using h
  have hone : Tendsto (fun n : ℕ => ‖Complex.wimanTaylorCoefficient F (n + 1)‖) atTop (𝓝 1) := by
    simp [hcoeff]
  exact zero_ne_one (tendsto_nhds_unique hzero hone)

end MathlibExtTest.Analysis.Complex.DarbouxBoundaryDecay
