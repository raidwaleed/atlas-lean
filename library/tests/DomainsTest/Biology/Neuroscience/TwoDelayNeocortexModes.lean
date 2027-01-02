/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.TwoDelayNeocortexModes
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum

/-!
# Tests for the symmetric equilibria and modes of the two-delay neocortex model

All examples use the delays `τ₁ = 1` and `τ₂ = 2`.

* For the firing law `S(x) = x + x³`, strengths `1, 3/2` and input scales `1, 1`, the point `(1, 1)`
  is an equilibrium with `k₁ = 4` and `k₂ = 6`, and the linearization there has no nonzero constant
  solution.
* The condition `S' > 0` cannot be dropped: `S = sin` is smooth with `S(0) = 0` and `S'(0) = 1`, and
  for the strengths `1, 1` and input scales `π, 3π/2` the point `(1, -1)` is an equilibrium.
* For `k₁ = π/2` and `k₂ = 1`, the factor `Δ₊` vanishes at `iπ/2`.
* For all real `k₁, k₂`, neither factor vanishes at `iπ`.
-/

open Domains.Biology.Neuroscience.TwoDelayNeocortex MathlibExt.Analysis.ODE.DelayInstability

private def lags : Delays := ⟨1, 2, by norm_num, by norm_num⟩

private def firing (x : ℝ) : ℝ := x + x ^ 3

private theorem firing_deriv (x : ℝ) : deriv firing x = 1 + 3 * x ^ 2 := by
  have h := (hasDerivAt_id' x).add (hasDerivAt_pow 3 x)
  exact (h.congr_deriv (by norm_num)).deriv

private theorem firing_contDiff : ContDiff ℝ (⊤ : ℕ∞) firing :=
  contDiff_id.add (contDiff_id.pow 3)

private theorem firing_pos (x : ℝ) : 0 < deriv firing x := by rw [firing_deriv]; positivity

private theorem firing_zero : firing 0 = 0 := by norm_num [firing]

private theorem firing_one : deriv firing 0 = 1 := by rw [firing_deriv]; norm_num

-- the equilibrium `(1, 1)` and its linearization
example : field lags firing 1 (3 / 2) 1 1 (.const _ (1, 1)) = 0 ∧
    ∀ v : ℂ × ℂ, v ≠ 0 → ¬ IsSolution (max lags.selfLag lags.crossLag)
      (historyOperator lags ((4 : ℝ) : ℂ) ((6 : ℝ) : ℂ)) (expSolution 0 v) := by
  have h : field lags firing 1 (3 / 2) 1 1 (.const _ (1, 1)) = 0 := by norm_num [field, firing]
  have F := symmetric_equilibria_and_modes lags firing_contDiff firing_pos firing_zero firing_one
    (a₁ := 1) (a₂ := 3 / 2) (b₁ := 1) (b₂ := 1) one_pos (by norm_num) one_pos one_pos
  refine ⟨h, fun v hv hsol => ?_⟩
  have h2 := (F.2.1 1 h 4 6 (by rw [firing_deriv]; norm_num)
    (by rw [firing_deriv]; norm_num)).2.2.2.2.2 v hv
  have h3 := (h2.1 hsol).1
  norm_num at h3

-- an equilibrium with opposite coordinates for `S = sin`
example : ContDiff ℝ (⊤ : ℕ∞) Real.sin ∧ Real.sin 0 = 0 ∧ deriv Real.sin 0 = 1 ∧
    field lags Real.sin 1 1 Real.pi (3 * Real.pi / 2) (.const _ (1, -1)) = 0 := by
  refine ⟨Real.contDiff_sin, Real.sin_zero, by simp, ?_⟩
  have h : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  norm_num [field, h]

-- a zero of `Δ₊` on the imaginary axis
example : diagonal lags (Real.pi / 2) ((Real.pi / 2 : ℝ) * Complex.I) +
    (1 : ℝ) * crossTerm lags 1 ((Real.pi / 2 : ℝ) * Complex.I) = 0 := by
  have F := symmetric_equilibria_and_modes lags firing_contDiff firing_pos firing_zero firing_one
    (a₁ := 1) (a₂ := 3 / 2) (b₁ := 1) (b₂ := 1) one_pos (by norm_num) one_pos one_pos
  have hs : Real.sin (Real.pi / 2 * (lags.crossLag - lags.selfLag)) = 1 := by
    norm_num [lags]
  refine ((F.2.2 (Real.pi / 2) 1 (Real.pi / 2) 1 (by positivity) (Or.inl rfl)).1
    (by rw [hs]; exact one_ne_zero)).2 ?_
  rw [hs]
  norm_num [lags]

-- no zero at `iπ`
example (k₁ k₂ σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    diagonal lags k₁ (Real.pi * Complex.I) + σ * crossTerm lags k₂ (Real.pi * Complex.I) ≠ 0 := by
  have F := symmetric_equilibria_and_modes lags firing_contDiff firing_pos firing_zero firing_one
    (a₁ := 1) (a₂ := 3 / 2) (b₁ := 1) (b₂ := 1) one_pos (by norm_num) one_pos one_pos
  intro h
  have hs : Real.sin (Real.pi * (lags.crossLag - lags.selfLag)) = 0 := by norm_num [lags]
  have h1 := (((F.2.2 k₁ k₂ Real.pi σ Real.pi_ne_zero hσ).2 hs).1 h).1
  norm_num [lags, Real.pi_ne_zero] at h1
