/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.MinimumEffortInterceptComplete
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.NormNum

/-! # Tests for `Domains.Physics.MinimumEffortInterceptComplete` -/

open Set Filter MeasureTheory
open scoped Topology
open WantedExt.Physics

namespace DomainsTest.Physics.MinimumEffortInterceptComplete

/-- Positive nonzero test: for `t₀ = 0`, `tf = 2`, `y₀ = 1`, `v₀ = 1`, `aT = 2`, and `N = 3`
(so `z₀ = 7`), proportional navigation gives `uN t = (21 / 8) * (2 - t)`, achieves zero terminal
miss `y uN 2 = 0`, satisfies `z 1 = 7 / 8` and `uN 1 = 21 / 8`, and has `y' = v`, `v' = 2 - uN`
at `t = 1`. -/
example :
    let z₀ : ℝ := 1 + 1 * (2 - 0) + 1 / 2 * 2 * (2 - 0) ^ 2
    let uN : ℝ → ℝ := fun t => 3 * z₀ * (2 - t) ^ ((3 : ℝ) - 2) / (2 - 0) ^ (3 : ℝ)
    let y : (ℝ → ℝ) → ℝ → ℝ := interceptDisplacement 0 1 1 2
    let v : ℝ → ℝ := interceptVelocity 0 1 2 uN
    let z : ℝ → ℝ := interceptZeroEffortMiss 0 2 1 1 2 uN
    InterceptAdmissible 0 2 3 uN ∧
    y uN 2 = 0 ∧
    uN 1 = 21 / 8 ∧
    z 1 = 7 / 8 ∧
    HasDerivAt (y uN) (v 1) 1 ∧
    HasDerivAt v (2 - uN 1) 1 ∧
    Tendsto z (𝓝[<] 2) (𝓝 0) ∧
    Tendsto uN (𝓝[<] 2) (𝓝 0) := by
  intro z₀ uN y v z
  have h := minimumEffort_intercept_proportionalNavigation 0 2 1 1 2 3 (by norm_num) (by norm_num)
  have h1_Ioo : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h1_Ico : (1 : ℝ) ∈ Ico (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h1_Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hN3 := h.2.2.2.2.2.2.2.1 rfl
  have hu1 : uN 1 = 21 / 8 := by
    have hEq := hN3.2.2.1 1 h1_Icc
    dsimp only [uN, z₀] at hEq ⊢
    rw [hEq]
    norm_num
  have hz1 : z 1 = 7 / 8 := by
    have hEq := (h.2.2.2.2.2.1 1 h1_Ico).2.1
    dsimp only [z, uN, z₀]
    rw [hEq]
    have hpow : ((2 - 1 : ℝ) / (2 - 0)) ^ (3 : ℝ) = 1 / 8 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [hpow]
    norm_num
  exact ⟨h.1, h.2.1, hu1, hz1, (h.2.2.2.2.1 1 h1_Ioo).1, (h.2.2.2.2.1 1 h1_Ioo).2.1,
    h.2.2.2.2.2.2.1, hN3.2.2.2.2.2⟩

/-- Negative boundary test: dropping ONLY `hN : 0 < N` by setting `N = 0` with `t₀ = 0 < tf = 1`,
`y₀ = 1`, `v₀ = 0`, `aT = 0` (`z₀ = 1`) makes `uN = 0` and causes zero-miss interception to fail
(`y uN 1 ≠ 0`). -/
example :
    (0 : ℝ) < 1 ∧
    let z₀ : ℝ := 1 + 0 * (1 - 0) + 1 / 2 * 0 * (1 - 0) ^ 2
    let u0 : ℝ → ℝ := fun t => 0 * z₀ * (1 - t) ^ ((0 : ℝ) - 2) / (1 - 0) ^ (0 : ℝ)
    interceptDisplacement 0 1 0 0 u0 1 ≠ 0 := by
  refine ⟨by norm_num, ?_⟩
  intro z₀ u0
  have hu0_eq : u0 = fun _ => (0 : ℝ) := by
    ext t
    simp [u0]
  have h3 := minimumEffort_intercept_proportionalNavigation 0 1 1 0 0 3 (by norm_num) (by norm_num)
  have hN3 := h3.2.2.2.2.2.2.2.1 rfl
  have hadm : InterceptAdmissible 0 1 3 u0 := by
    rw [hN3.1 u0, hu0_eq]
    exact MemLp.zero
  intro hzero
  have hint := (h3.2.2.1 u0 hadm).mp hzero
  simp only [hu0_eq, mul_zero, integral_zero] at hint
  norm_num at hint

end DomainsTest.Physics.MinimumEffortInterceptComplete
