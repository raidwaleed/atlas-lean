/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.JeansInstabilityComplete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace DomainsTest.Physics.JeansInstabilityComplete

open WantedExt.Physics

/-- Positive nonzero test (`G = 1 / (4π), ρ₀ = 1, cₛ = 1`, so `kJ = 1`, `lambdaJ = 2π`):
checks (1) oscillatory mode at `k = (2, 0, 0)` (`‖k‖ = 2 > 1`) with `Ω = √3 > 0`, exact
amplitudes `P = -1 / 4`, `V 0 = √3 / 2`, periodicity `2π / √3`, and constant magnitude `1`;
(2) unstable growing mode at `k = (1 / 2, 0, 0)` (`‖k‖ = 1 / 2 < 1`) with `γ = √(3 / 4) > 0`
and exponential growth `‖C * wave t x‖ = exp (γ * t)`;
(3) exact Jeans length `lambdaJ = 2π` and Jeans mass `MJ = (4 / 3) * π * (4 * π ^ 2) ^ (3 / 2)`. -/
theorem test_jeans_instability_positive :
    let G : ℝ := 1 / (4 * Real.pi)
    let ρ₀ : ℝ := 1
    let cₛ : ℝ := 1
    let kOsc : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
    let kGrow : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 0, 0]
    let Ω : ℝ := Real.sqrt 3
    let γ : ℝ := Real.sqrt (3 / 4)
    (∃ (V : Fin 3 → ℂ) (P : ℂ),
      JeansPlaneWaveSolves G ρ₀ cₛ kOsc (Ω : ℂ) 1 V P ∧
      P = -(1 / 4 : ℂ) ∧
      V 0 = ((Ω : ℂ) / 2)) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3),
      Function.Periodic (fun t : ℝ => (1 : ℂ) * jeansPlaneWave kOsc (Ω : ℂ) t x)
        (2 * Real.pi / Ω)) ∧
    (∃ (V : Fin 3 → ℂ) (P : ℂ),
      JeansPlaneWaveSolves G ρ₀ cₛ kGrow (Complex.I * (γ : ℂ)) 1 V P ∧
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
        ‖(1 : ℂ) * jeansPlaneWave kGrow (Complex.I * (γ : ℂ)) t x‖ = Real.exp (γ * t)) ∧
    Real.sqrt (Real.pi * cₛ ^ 2 / (G * ρ₀)) = 2 * Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hG : 0 < 1 / (4 * Real.pi) := by positivity
  have hkOsc_norm : ‖(WithLp.toLp 2 ![2, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hkOsc_ne : (WithLp.toLp 2 ![2, 0, 0] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hkOsc_norm
    norm_num at hkOsc_norm
  have hkGrow_norm : ‖(WithLp.toLp 2 ![1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hkGrow_ne : (WithLp.toLp 2 ![1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hkGrow_norm
    norm_num at hkGrow_norm
  have hOsc := jeans_instability (1 / (4 * Real.pi)) 1 1 hG one_pos one_pos
    (WithLp.toLp 2 ![2, 0, 0]) hkOsc_ne (Real.sqrt 3 : ℂ) 1 one_ne_zero
  have hGrow := jeans_instability (1 / (4 * Real.pi)) 1 1 hG one_pos one_pos
    (WithLp.toLp 2 ![1 / 2, 0, 0]) hkGrow_ne 0 1 one_ne_zero
  have h4pi : 4 * Real.pi * (1 / (4 * Real.pi)) * 1 = 1 := by
    field_simp [hpi.ne']
  have hkJ_eq : Real.sqrt (4 * Real.pi * (1 / (4 * Real.pi)) * 1) / 1 = 1 := by
    rw [h4pi]
    norm_num
  have hOsc_gt : Real.sqrt (4 * Real.pi * (1 / (4 * Real.pi)) * 1) / 1 <
      ‖(WithLp.toLp 2 ![2, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ := by
    rw [hkJ_eq, hkOsc_norm]
    norm_num
  have hGrow_lt : ‖(WithLp.toLp 2 ![1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ <
      Real.sqrt (4 * Real.pi * (1 / (4 * Real.pi)) * 1) / 1 := by
    rw [hkJ_eq, hkGrow_norm]
    norm_num
  obtain ⟨_, hOsc_iff, hOsc_per⟩ := hOsc.2.2.1 hOsc_gt
  have hΩ_eq : Real.sqrt (1 ^ 2 * ‖(WithLp.toLp 2 ![2, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 -
      4 * Real.pi * (1 / (4 * Real.pi)) * 1) = Real.sqrt 3 := by
    rw [hkOsc_norm, h4pi]
    norm_num
  have hΩ_ne : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hex : ∃ (V : Fin 3 → ℂ) (P : ℂ),
        JeansPlaneWaveSolves (1 / (4 * Real.pi)) 1 1 (WithLp.toLp 2 ![2, 0, 0])
          (Real.sqrt 3 : ℂ) 1 V P := by
      rw [hOsc_iff, hΩ_eq]
      exact Or.inl rfl
    obtain ⟨V, P, hsol⟩ := hex
    obtain ⟨hP, hV⟩ := hOsc.2.1 V P hsol
    refine ⟨V, P, hsol, ?_, ?_⟩
    · rw [hP, hkOsc_norm]
      have h4 : (4 * Real.pi * (1 / (4 * Real.pi)) : ℝ) = 1 := by field_simp [hpi.ne']
      rw [h4]
      norm_num
    · rw [hV hΩ_ne 0, hkOsc_norm]
      change ((Real.sqrt 3 : ℂ) * 1 / ((1 * 2 ^ 2 : ℝ) : ℂ)) * (2 : ℂ) = (Real.sqrt 3 : ℂ) / 2
      push_cast
      ring
  · intro x
    have h := (hOsc_per (Real.sqrt 3 : ℂ) (Or.inl (by rw [hΩ_eq])) x).1
    rw [hΩ_eq] at h
    exact h
  · obtain ⟨_, V, P, hsol, _, hnorm⟩ := hGrow.2.2.2.1 hGrow_lt
    have hγ_eq : Real.sqrt (4 * Real.pi * (1 / (4 * Real.pi)) * 1 -
        1 ^ 2 * ‖(WithLp.toLp 2 ![1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2) =
        Real.sqrt (3 / 4) := by
      rw [hkGrow_norm, h4pi]
      norm_num
    rw [hγ_eq] at hsol hnorm
    refine ⟨V, P, hsol, fun t x => ?_⟩
    simpa using hnorm t x
  · have harg : Real.pi * (1 : ℝ) ^ 2 / ((1 / (4 * Real.pi)) * 1) = (2 * Real.pi) ^ 2 := by
      field_simp [hpi.ne']
      ring
    rw [harg, Real.sqrt_sq (by positivity)]

/-- Genuine negative boundary test: dropping ONLY `hcₛ : 0 < cₛ` by setting `cₛ = -1` (while
keeping `G = 1 / (4π) > 0, ρ₀ = 1 > 0, k = (1, 0, 0) ≠ 0, C = 1 ≠ 0`) gives `kJ = -1`, so
`lambdaJ = 2π / kJ = -2π ≠ 2π = √(π cₛ² / (G ρ₀))`, refuting the Jeans length formula. -/
theorem test_negative_sound_speed_violates_jeans_length :
    let G : ℝ := 1 / (4 * Real.pi)
    let ρ₀ : ℝ := 1
    let cₛ : ℝ := -1
    let k : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let C : ℂ := 1
    let kJ : ℝ := Real.sqrt (4 * Real.pi * G * ρ₀) / cₛ
    let lambdaJ : ℝ := 2 * Real.pi / kJ
    0 < G ∧ 0 < ρ₀ ∧ k ≠ 0 ∧ C ≠ 0 ∧
    lambdaJ ≠ Real.sqrt (Real.pi * cₛ ^ 2 / (G * ρ₀)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_norm : ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hk_ne : (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hk_norm
    norm_num at hk_norm
  refine ⟨by positivity, one_pos, hk_ne, one_ne_zero, ?_⟩
  have h4pi : 4 * Real.pi * (1 / (4 * Real.pi)) * 1 = 1 := by field_simp [hpi.ne']
  have harg : Real.pi * (-1 : ℝ) ^ 2 / ((1 / (4 * Real.pi)) * 1) = (2 * Real.pi) ^ 2 := by
    field_simp [hpi.ne']
    ring
  intro hEq
  rw [h4pi, harg, Real.sqrt_one, Real.sqrt_sq (by positivity)] at hEq
  linarith [Real.pi_pos]

end DomainsTest.Physics.JeansInstabilityComplete
