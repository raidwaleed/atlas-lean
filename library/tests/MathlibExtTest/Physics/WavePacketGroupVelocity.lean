/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.WavePacketGroupVelocity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.NormNum

/-!
# Tests for group and phase velocity of a wave packet

In the first three items the amplitude is the indicator of `[1, 3]`, the band about `k₀ = 2` with
`δ = 1`, inside the open interval `(0, 4)`.

* The linear relation `ω k = 2 k` translates the packet at speed `2`, and both velocities are `2`.
* The affine relation `ω k = 3 + 5 (k - 2)` has group velocity `5` at `k₀ = 2`; the packet is the
  carrier times the envelope at `x - 5 t`, and the phase velocity is different from the group
  velocity.
* For the curved relation `ω k = k ^ 2`, the tangent-line packet is the carrier times the envelope
  at `x - 4 t`.
* Deep-water waves with `g = 9` at `k₀ = 1` have `v_g = v_p / 2`.
* For `ω k = √(k² + 1)` at `k₀ = 1`, `v_p v_g = 1`.
* For `ω k = √(k² + 1)` (`c = 1`, `μ = 1`) at `k₀ = 3`, `|v_g| < 1`.
* For `ω k = √(c² k² + 1)` (`μ = 1`) at `k₀ = 3`, the bound `|v_g| < c` fails for every `c ≤ 0`,
  so `c > 0` cannot be dropped.
* At `k₀ = 0` Lean's phase velocity of `ω k = 2 k` is not `2`, so `k₀ ≠ 0` cannot be dropped from
  the phase-velocity clause.
-/

open MeasureTheory Complex

namespace MathlibExtTest.Physics.WavePacketGroupVelocity

open MathlibExt.Physics

/-- The indicator of `[1, 3]`. -/
noncomputable def amp : ℝ → ℂ := Set.indicator (Set.Icc 1 3) fun _ ↦ 1

theorem amp_integrable : Integrable amp :=
  (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc

theorem amp_support : Function.support amp ⊆ Set.Icc (2 - 1) (2 + 1) := by
  norm_num [amp]

example : (∀ x t : ℝ, wavePacket amp (fun k ↦ 2 * k) x t =
      wavePacket amp (fun k ↦ 2 * k) (x - 2 * t) 0) ∧
    groupVelocity (fun k ↦ 2 * k) 2 = 2 ∧ phaseVelocity (fun k ↦ 2 * k) 2 = 2 :=
  wavePacket_of_linear amp (fun k ↦ 2 * k) 2 1 2 (by norm_num) (by norm_num)
    (k₁ := 0) (k₂ := 4) (by norm_num) (by norm_num) (by fun_prop) amp_integrable amp_support
    (fun _ _ ↦ rfl)

theorem groupVelocity_affine : groupVelocity (fun k ↦ 3 + 5 * (k - 2)) 2 = 5 := by
  have h : HasDerivAt (fun k : ℝ ↦ 3 + 5 * (k - 2)) (5 * 1) 2 :=
    (((hasDerivAt_id (2 : ℝ)).sub_const 2).const_mul 5).const_add 3
  exact h.deriv.trans (mul_one 5)

example : (∀ x t : ℝ, wavePacket amp (fun k ↦ 3 + 5 * (k - 2)) x t =
      exp (((2 * x - 3 * t : ℝ) : ℂ) * I) * packetEnvelope amp 2 (x - 5 * t)) ∧
    phaseVelocity (fun k ↦ 3 + 5 * (k - 2)) 2 ≠ groupVelocity (fun k ↦ 3 + 5 * (k - 2)) 2 := by
  have h := wavePacket_of_affine amp (fun k ↦ 3 + 5 * (k - 2)) 2 1 (by norm_num) (by norm_num)
    (k₁ := 0) (k₂ := 4) (by norm_num) (by norm_num) (by fun_prop) amp_integrable amp_support
    (fun k _ ↦ by rw [groupVelocity_affine]; ring)
  rw [groupVelocity_affine] at h
  refine ⟨fun x t ↦ by simpa using h.1 x t, ?_⟩
  rw [groupVelocity_affine, h.2.2.2]
  norm_num

theorem groupVelocity_sq : groupVelocity (fun k ↦ k ^ 2) 2 = 4 := by
  have h : HasDerivAt (fun k : ℝ ↦ k ^ 2) (↑(2 : ℕ) * 2 ^ (2 - 1)) 2 := hasDerivAt_pow 2 2
  rw [groupVelocity, h.deriv]
  norm_num

example (x t : ℝ) : wavePacket amp (fun k ↦ 2 ^ 2 + 4 * (k - 2)) x t =
    exp (((2 * x - 2 ^ 2 * t : ℝ) : ℂ) * I) * packetEnvelope amp 2 (x - 4 * t) := by
  have h := (linearisedPacket_eq amp (fun k ↦ k ^ 2) 2 1 (by norm_num) (by norm_num)
    (k₁ := 0) (k₂ := 4) (by norm_num) (by norm_num) (by fun_prop) amp_integrable
    amp_support).1 x t
  rw [groupVelocity_sq] at h
  exact h

example : groupVelocity (fun k ↦ √(9 * k)) 1 = phaseVelocity (fun k ↦ √(9 * k)) 1 / 2 :=
  groupVelocity_sqrt_mul 9 1 (by norm_num)

example : phaseVelocity (fun k ↦ √(1 ^ 2 * k ^ 2 + 1 ^ 2)) 1 *
    groupVelocity (fun k ↦ √(1 ^ 2 * k ^ 2 + 1 ^ 2)) 1 = 1 ^ 2 :=
  (phaseVelocity_mul_groupVelocity_sqrt 1 1 1 (by norm_num) (by norm_num)).2

example : |groupVelocity (fun k ↦ √(1 ^ 2 * k ^ 2 + 1 ^ 2)) 3| < 1 :=
  abs_groupVelocity_sqrt_lt 1 1 3 (by norm_num) (by norm_num)

example (c : ℝ) (hc : c ≤ 0) :
    ¬ |groupVelocity (fun k ↦ √(c ^ 2 * k ^ 2 + 1 ^ 2)) 3| < c :=
  fun h ↦ absurd (lt_of_lt_of_le h hc) (not_lt.mpr (abs_nonneg _))

example : phaseVelocity (fun k ↦ 2 * k) 0 ≠ 2 := by
  norm_num [phaseVelocity]

end MathlibExtTest.Physics.WavePacketGroupVelocity
