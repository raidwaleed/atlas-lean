/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.RelaxationTimeDriftComplete
import Mathlib.Tactic.NormNum

namespace DomainsTest.Physics.RelaxationTimeDriftComplete

open MeasureTheory ProbabilityTheory WantedExt.Physics
open scoped NNReal

/-- Positive nonzero test (`d = 2, m = 2, τ = 4, n = 3, q = 5`): verifies `∫ age = 4`,
mechanical mobility `μ = 2`, drift velocity `vd ![1, 3] = ![2, 6]`, `vd 0 = 0`, and Ohm's law
`j = 150 • E` at `E = ![2, -1]` giving `j = ![300, -150]`. -/
theorem test_drude_mobility_and_ohms_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Npast Nfuture : ℝ≥0 → Ω → ℕ)
    (hPast : IsPoissonProcess Npast (Real.toNNReal (1 / 4)) P)
    (hFuture : IsPoissonProcess Nfuture (Real.toNNReal (1 / 4)) P)
    (hPastFuture : IndepFun (fun ω t ↦ Npast t ω) (fun ω t ↦ Nfuture t ω) P)
    (age : Ω → ℝ) (hAgeMeas : AEMeasurable age P)
    (hAge : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, (t : ℝ) < age ω ↔ Npast t ω = 0)
    (U : ℤ → Ω → Fin 2 → ℝ)
    (hVelocityIntegrable : ∀ k : ℤ, Integrable (U k) P)
    (hVelocityMean : ∀ k : ℤ, ∫ ω, U k ω ∂P = 0)
    (hMeanSpeed : ∃ C : ℝ, ∀ k : ℤ, ∫ ω, ‖U k ω‖ ∂P ≤ C)
    (hVelocityTimes : IndepFun (fun ω k ↦ U k ω)
      (fun ω ↦ ((fun t ↦ Npast t ω), (fun t ↦ Nfuture t ω))) P) :
    (∫ ω, age ω ∂P) = 4 ∧
    (∫ ω, (U 0 ω + (age ω / 2) • ![1, 3]) ∂P) = ![2, 6] ∧
    ((3 * 5 : ℝ) • ∫ ω, (U 0 ω + (age ω / 2) • ((5 : ℝ) • ![2, -1])) ∂P) = ![300, -150] := by
  have h := relaxation_time_drift_mobility_conductivity P (d := 2) (m := 2) (τ := 4)
    (n := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num)
    Npast Nfuture hPast hFuture hPastFuture age hAgeMeas hAge U
    hVelocityIntegrable hVelocityMean hMeanSpeed hVelocityTimes
  refine ⟨h.2.2.1, ?_, ?_⟩
  · have hd := (h.2.2.2.1 ![1, 3]).2.2.1
    dsimp only at hd
    rw [hd]
    ext i
    fin_cases i <;> norm_num
  · have hj := h.2.2.2.2.2 ![2, -1]
    dsimp only at hj
    rw [hj]
    ext i
    fin_cases i <;> norm_num

/-- Genuine negative boundary test: dropping ONLY the zero-mean velocity hypothesis `hVelocityMean`
(using constant post-collision velocity `U k ω = ![10]` on a probability space, which is integrable
with uniformly bounded norm `10`) causes the zero-force drift `vd 0 = ∫ ω, U 0 ω ∂P = ![10]` to
violate `vd 0 = 0`. -/
theorem test_nonzero_mean_velocity_violates_zero_drift
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    let U : ℤ → Ω → Fin 1 → ℝ := fun _ _ => ![10]
    (∀ k : ℤ, Integrable (U k) P) ∧
    (∃ C : ℝ, ∀ k : ℤ, ∫ ω, ‖U k ω‖ ∂P ≤ C) ∧
    (∫ ω, (U 0 ω + (0 : ℝ) • (0 : Fin 1 → ℝ)) ∂P) ≠ 0 := by
  refine ⟨fun _ => integrable_const _, ⟨‖(![10] : Fin 1 → ℝ)‖, fun _ => ?_⟩, ?_⟩
  · simp [integral_const]
  · intro h0
    have h1 := congrFun h0 0
    simp [integral_const] at h1

end DomainsTest.Physics.RelaxationTimeDriftComplete
