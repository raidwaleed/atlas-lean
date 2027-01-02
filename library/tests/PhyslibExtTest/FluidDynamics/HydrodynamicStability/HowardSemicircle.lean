/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.FluidDynamics.HydrodynamicStability.HowardSemicircle
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for the semicircle bound

## i. Overview

The semicircle bound is applied to Taylor–Goldstein normal modes with nonnegative `N2` and values
of `U` in `[-1, 1]`, where it says `‖c‖ ≤ 1`, and to Rayleigh normal modes with values of `U` in
`[0, M]`, where it gives `c.im ≤ M / 2`. Both predicates require a non-real phase speed.

An explicit solution shows that the predicate `TaylorGoldsteinMode` is satisfiable and that the
hypothesis `0 ≤ N2` of the bound cannot be dropped: on `[0, π]`, with `U = 0`, `N2 = -1` and
`k = 0`, the amplitude `sin` solves the problem for `c = I`. This is a formal solution of the
equation at zero wavenumber. It is not a growing physical disturbance, because at `k = 0` the
factor `exp (i * k * (x - c * t))` is `1` for every `c`.

## ii. Key results

- `mode_sin`: the explicit normal mode with `N2 = -1`, `k = 0` and `c = I`.

## iii. Table of contents

- A. Applications of the bound
- B. The hypothesis on the squared buoyancy frequency
-/

open Set FluidDynamics.HydrodynamicStability

namespace PhyslibExtTest.FluidDynamics.HydrodynamicStability.HowardSemicircle

/-! ### A. Applications of the bound -/

/-- For a normal mode of the Taylor–Goldstein problem on `[a, b]`, whose phase speed `c` is not
real, if `0 ≤ N2` and `|U| ≤ 1` on `[a, b]`, then `‖c‖ ≤ 1`. -/
example {a b k : ℝ} {U N2 : ℝ → ℝ} {c : ℂ} {φ : ℝ → ℂ} (h : TaylorGoldsteinMode a b k U N2 c φ)
    (hN2 : ∀ y ∈ Icc a b, 0 ≤ N2 y) (hU : ∀ y ∈ Icc a b, |U y| ≤ 1) : ‖c‖ ≤ 1 := by
  have h1 := h.howard_semicircle hN2 (fun y hy => (abs_le.1 (hU y hy)).1)
    (fun y hy => (abs_le.1 (hU y hy)).2)
  rw [← sq_le_one_iff₀ (norm_nonneg c), Complex.sq_norm, Complex.normSq_apply]
  linarith

/-- For a normal mode of Rayleigh's problem on `[a, b]`, whose phase speed `c` is not real, if
`0 ≤ U ≤ M` on `[a, b]`, then `c.im ≤ M / 2`. -/
example {a b k M : ℝ} {U : ℝ → ℝ} {c : ℂ} {φ : ℝ → ℂ} (h : RayleighMode a b k U c φ)
    (h0 : ∀ y ∈ Icc a b, 0 ≤ U y) (hM : ∀ y ∈ Icc a b, U y ≤ M) : c.im ≤ M / 2 := by
  have h1 := RayleighMode.howard_semicircle h h0 hM
  have hM0 : 0 ≤ M := (h0 a (left_mem_Icc.2 h.lt.le)).trans (hM a (left_mem_Icc.2 h.lt.le))
  exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (c.re - (0 + M) / 2)]) (by linarith) |>.2

/-! ### B. The hypothesis on the squared buoyancy frequency -/

/-- For the constant profiles `U = 0` and `N2 = -1`, the real sine, taken as a complex-valued
function, satisfies `TaylorGoldsteinMode` on `[0, π]` with `k = 0` and `c = I`. -/
private lemma mode_sin : TaylorGoldsteinMode 0 Real.pi 0 (fun _ => 0) (fun _ => -1) Complex.I
    (fun y => ((Real.sin y : ℝ) : ℂ)) where
  lt := Real.pi_pos
  contDiffOn_U := contDiffOn_const
  continuousOn_N2 := continuousOn_const
  contDiffOn_φ := (Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).contDiffOn
  im_ne_zero := by simp
  equation y hy := by
    have hs : ContDiff ℝ 2 fun y : ℝ => ((Real.sin y : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp Real.contDiff_sin
    have h1 : deriv (fun y : ℝ => ((Real.sin y : ℝ) : ℂ)) = fun y => ((Real.cos y : ℝ) : ℂ) :=
      funext fun x => (Real.hasDerivAt_sin x).ofReal_comp.deriv
    have h2 : iteratedDerivWithin 2 (fun y : ℝ => ((Real.sin y : ℝ) : ℂ)) (Icc 0 Real.pi) y =
        ((-Real.sin y : ℝ) : ℂ) := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc Real.pi_pos) hs.contDiffAt hy,
        iteratedDeriv_succ, iteratedDeriv_one, h1]
      exact (Real.hasDerivAt_cos y).ofReal_comp.deriv
    rw [h2, iteratedDerivWithin_fun_const_zero]
    simp only [Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one, zero_sub, div_neg,
      Complex.div_I]
    ring
  left := by simp
  right := by simp
  exists_ne_zero := ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, by simp⟩

/-- The semicircle bound can fail when `0 ≤ N2` is not assumed: on `[0, π]`, for `U = 0` and
`k = 0`, there are `N2`, `c` and `φ` that satisfy `TaylorGoldsteinMode` and violate the inequality
for the bounds `m = M = 0` of `U`. The proof uses the mode `mode_sin`, where `N2 = -1` and
`c = I`. -/
example : ∃ (N2 : ℝ → ℝ) (c : ℂ) (φ : ℝ → ℂ),
    TaylorGoldsteinMode 0 Real.pi 0 (fun _ => 0) N2 c φ ∧
      ¬ (c.re - (0 + 0) / 2) ^ 2 + c.im ^ 2 ≤ (((0 : ℝ) - 0) / 2) ^ 2 :=
  ⟨_, _, _, mode_sin, by norm_num⟩

#print axioms TaylorGoldsteinMode.howard_semicircle
#print axioms RayleighMode.howard_semicircle
#print axioms TaylorGoldsteinMode.exists_quotient

end PhyslibExtTest.FluidDynamics.HydrodynamicStability.HowardSemicircle
