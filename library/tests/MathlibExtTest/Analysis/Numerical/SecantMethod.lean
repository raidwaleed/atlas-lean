/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.Analysis.Numerical.SecantMethod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Regression examples: the secant method for `x ^ 2 - 2` near `√2`, equal starting points, whose
iterates all equal the start, and the affine function `3 x - 6`, whose first computed iterate from
distinct starting points is its root. -/

open Filter Set MathlibExt.Analysis.Numerical.SecantMethod
open scoped Topology

private noncomputable def sq2 (x : ℝ) : ℝ := x ^ 2 - 2

private theorem deriv_sq2 : deriv sq2 = fun x => 2 * x := by
  funext x
  have h : HasDerivAt sq2 (2 * x) x := by
    refine ((hasDerivAt_pow 2 x).sub_const 2).congr_deriv ?_
    norm_num
  exact h.deriv

private theorem deriv_deriv_sq2 (x : ℝ) : deriv (deriv sq2) x = 2 := by
  rw [deriv_sq2]
  simp

private theorem sq2_contDiffAt : ContDiffAt ℝ 2 sq2 (Real.sqrt 2) := by
  unfold sq2
  fun_prop

private theorem sq2_sqrt_two : sq2 (Real.sqrt 2) = 0 := by
  simp [sq2]

private theorem deriv_sq2_ne : deriv sq2 (Real.sqrt 2) ≠ 0 := by
  rw [deriv_sq2]
  positivity

/-- For `x ^ 2 - 2` the secant iterates from distinct points close to `√2` converge to `√2`, with
the superlinear error bound. -/
example : ∃ δ > 0, ∃ C ≥ 0, ∀ x₀ ∈ Ioo (Real.sqrt 2 - δ) (Real.sqrt 2 + δ),
    ∀ x₁ ∈ Ioo (Real.sqrt 2 - δ) (Real.sqrt 2 + δ), x₀ ≠ x₁ →
      (∀ n, |secantSeq sq2 x₀ x₁ (n + 2) - Real.sqrt 2| ≤
        C * |secantSeq sq2 x₀ x₁ (n + 1) - Real.sqrt 2| * |secantSeq sq2 x₀ x₁ n - Real.sqrt 2|) ∧
      Tendsto (secantSeq sq2 x₀ x₁) atTop (𝓝 (Real.sqrt 2)) := by
  obtain ⟨δ, hδ, C, hC, h⟩ := secant_local_convergence sq2_contDiffAt sq2_sqrt_two deriv_sq2_ne
  exact ⟨δ, hδ, C, hC, fun x₀ h₀ x₁ h₁ h01 =>
    ⟨(h x₀ h₀ x₁ h₁ h01).2.2.1, (h x₀ h₀ x₁ h₁ h01).2.2.2.2⟩⟩

/-- For `x ^ 2 - 2`, iterates that converge to `√2` without reaching it have error ratio limit
`1 / (2 √2)` and order the golden ratio. -/
example {x₀ x₁ : ℝ} (hlim : Tendsto (secantSeq sq2 x₀ x₁) atTop (𝓝 (Real.sqrt 2)))
    (hne : ∀ n, secantSeq sq2 x₀ x₁ n ≠ Real.sqrt 2) :
    Tendsto (fun n => (secantSeq sq2 x₀ x₁ (n + 2) - Real.sqrt 2) /
      ((secantSeq sq2 x₀ x₁ (n + 1) - Real.sqrt 2) * (secantSeq sq2 x₀ x₁ n - Real.sqrt 2)))
      atTop (𝓝 (1 / (2 * Real.sqrt 2))) ∧
    Tendsto (fun n => |secantSeq sq2 x₀ x₁ (n + 1) - Real.sqrt 2| /
      |secantSeq sq2 x₀ x₁ n - Real.sqrt 2| ^ Real.goldenRatio) atTop
      (𝓝 ((1 / (2 * Real.sqrt 2)) ^ (Real.goldenRatio - 1))) := by
  have hval : deriv (deriv sq2) (Real.sqrt 2) / (2 * deriv sq2 (Real.sqrt 2)) =
      1 / (2 * Real.sqrt 2) := by
    rw [deriv_deriv_sq2, deriv_sq2]
    have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
  have h1 := secant_error_ratio sq2_contDiffAt sq2_sqrt_two deriv_sq2_ne hlim hne
  have h2 := secant_order sq2_contDiffAt sq2_sqrt_two deriv_sq2_ne
    (by rw [deriv_deriv_sq2]; norm_num) hlim hne
  rw [hval] at h1 h2
  rw [abs_of_pos (by positivity)] at h2
  exact ⟨h1, h2⟩

/-- From equal starting points `x₀ = x₁ = a` every iterate equals `a`, since Lean's `a / 0 = 0`
makes every step return the current point. So the sequence converges to a root only if `a` is
that root. -/
example (f : ℝ → ℝ) (a : ℝ) (n : ℕ) : secantSeq f a a n = a := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | n + 2, ih =>
      rw [secantSeq, ih n (by omega), ih (n + 1) (by omega)]
      simp [secantStep]

/-- For `f x = 3 x - 6` and distinct starting points, the first computed iterate is the root `2`.
A step from the root returns it, so all later iterates equal `2`, and the hypothesis "no iterate
equals the root" of the ratio and order theorems fails. -/
example (x₀ x₁ : ℝ) (h : x₀ ≠ x₁) : secantSeq (fun x => 3 * x - 6) x₀ x₁ 2 = 2 := by
  have h' : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr h.symm
  simp only [secantSeq, secantStep]
  have : 3 * x₁ - 6 - (3 * x₀ - 6) = 3 * (x₁ - x₀) := by ring
  rw [this]
  field_simp
  ring
