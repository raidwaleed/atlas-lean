/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.KerrMetricComplete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace DomainsTest.Physics.KerrMetricComplete

open Set Filter Topology Matrix Real WantedExt.Physics

/-- Positive nonzero Kerr test (`M = 5, a = 3`, outer/inner horizons at `r = 9` and `r = 1`):
verifies exact horizon roots `kerrDelta 5 3 r = 0 ↔ r = 9 ∨ r = 1`, positive frame-dragging
at `(0, 10, π/2, 0)`, Lorentzian signature on the Boyer–Lindquist chart, and Lorentzian
regularity of `kerrMetricIngoing 5 3` right on the outer horizon `r = 9` where `Δ = 0`. -/
theorem test_kerr_nonzero_positive :
    let x : Fin 4 → ℝ := ![0, 10, π / 2, 0]
    let y_hor : Fin 4 → ℝ := ![0, 9, π / 2, 0]
    (∀ r : ℝ, kerrDelta 5 3 r = 0 ↔ r = 9 ∨ r = 1) ∧
    0 < -(kerrMetric 5 3 x 0 3 / kerrMetric 5 3 x 3 3) ∧
    (∃ P : Matrix (Fin 4) (Fin 4) ℝ, IsUnit P ∧
      Pᵀ * kerrMetric 5 3 x * P = diagonal ![-1, 1, 1, 1]) ∧
    kerrDelta 5 3 (y_hor 1) = 0 ∧
    (∃ P : Matrix (Fin 4) (Fin 4) ℝ, IsUnit P ∧
      Pᵀ * kerrMetricIngoing 5 3 y_hor * P = diagonal ![-1, 1, 1, 1]) := by
  intro x y_hor
  have hmain := kerrMetric_boyerLindquist (M := 5) (by norm_num) 3
  have hx : x ∈ kerrChart 5 3 := by
    refine ⟨⟨by simp [x, Real.pi_pos], by simp [x, Real.pi_pos]⟩, ?_, ?_⟩
    · simp [x, kerrSigma, Real.cos_pi_div_two]
    · simp [x, kerrDelta]; norm_num
  have hhor_eq : ∀ r : ℝ, kerrDelta 5 3 r = 0 ↔ r = 9 ∨ r = 1 := by
    intro r
    have h1 := hmain.2.2.2.2.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num) r
    have hsq : √((5 : ℝ) ^ 2 - 3 ^ 2) = 4 := by
      rw [show (5 : ℝ) ^ 2 - 3 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq] at h1
    simpa [show (5 : ℝ) + 4 = 9 by norm_num, show (5 : ℝ) - 4 = 1 by norm_num] using h1
  have hfd : 0 < -(kerrMetric 5 3 x 0 3 / kerrMetric 5 3 x 3 3) :=
    (hmain.2.2.2.2.2.2.1 x hx (by simp [x])).1 (by norm_num)
  have hlor_x := hmain.2.2.1 x hx
  have hD_hor : kerrDelta 5 3 (y_hor 1) = 0 := by simp [y_hor, kerrDelta]; norm_num
  have hlor_hor := hmain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y_hor
    ⟨by simp [y_hor, Real.pi_pos], by simp [y_hor, Real.pi_pos]⟩
    (by simp [y_hor, kerrSigma, Real.cos_pi_div_two])
  exact ⟨hhor_eq, hfd, hlor_x, hD_hor, hlor_hor⟩

/-- Positive nonzero Schwarzschild test (`M = 2, a = 0`, `x = ![0, 6, π/2, 0]`):
verifies the exact Kretschmann scalar `48 * 2² / 6⁶ = 1 / 243`. -/
theorem test_schwarzschild_kretschmann_positive :
    coordKretschmann (kerrMetric 2 0) ![0, 6, π / 2, 0] = 1 / 243 := by
  have hmain := kerrMetric_boyerLindquist (M := 2) (by norm_num) 0
  have hx : ![0, 6, π / 2, 0] ∈ kerrChart 2 0 := by
    refine ⟨⟨by simp [Real.pi_pos], by simp [Real.pi_pos]⟩, ?_, ?_⟩
    · simp [kerrSigma]
    · simp [kerrDelta]; norm_num
  rw [(hmain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl).1 _ hx]
  norm_num

/-- Genuine negative boundary test: dropping ONLY `0 < M` by taking `M = 0` with `a = 1 > 0`
and `x = ![0, 2, π/2, 0] ∈ kerrChart 0 1` (`0 < x 1`) gives zero frame-dragging
`-(g₀₃ / g₃₃) = 0`, refuting `0 < -(g₀₃ / g₃₃)`. -/
theorem test_zero_mass_violates_frame_dragging :
    let x : Fin 4 → ℝ := ![0, 2, π / 2, 0]
    x ∈ kerrChart 0 1 ∧ 0 < x 1 ∧
      ¬ (0 < -(kerrMetric 0 1 x 0 3 / kerrMetric 0 1 x 3 3)) := by
  intro x
  refine ⟨⟨⟨by simp [x, Real.pi_pos], by simp [x, Real.pi_pos]⟩, ?_, ?_⟩, by simp [x], ?_⟩
  · simp [x, kerrSigma, Real.cos_pi_div_two]
  · simp [x, kerrDelta]; norm_num
  · simp [x, kerrMetric]

end DomainsTest.Physics.KerrMetricComplete
