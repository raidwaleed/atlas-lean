/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.ProjectedTotalMassComplete
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace DomainsTest.Physics.ProjectedTotalMassComplete

open Real WantedExt.Physics

private lemma circularOrbit_example :
    OrbitalPorts.IsCircularOrbit (1 * (1 + 2)) (2 + 1)
      (fun t : ℝ => (3 : ℂ) * Complex.exp ((t / 3 : ℝ) * Complex.I))
      (fun t : ℝ => Complex.I * Complex.exp ((t / 3 : ℝ) * Complex.I)) := by
  have hnorm : ∀ t : ℝ, ‖(3 : ℂ) * Complex.exp ((t / 3 : ℝ) * Complex.I)‖ = 2 + 1 := by
    intro t
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    norm_num
  have harg : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ((s / 3 : ℝ) : ℂ) * Complex.I)
      ((1 / 3 : ℂ) * Complex.I) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) / 3) (1 / 3 : ℂ) t := h1.div_const 3
    simpa [Complex.ofReal_div, Complex.ofReal_ofNat] using h2.mul_const Complex.I
  refine ⟨by norm_num, by norm_num, hnorm, ?_, ?_⟩
  · intro t
    have h := ((harg t).cexp).const_mul (3 : ℂ)
    convert h using 1
    ring
  · intro t
    have h := ((harg t).cexp).const_mul Complex.I
    convert h using 1
    rw [hnorm t]
    simp only [Complex.real_smul]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- Positive nonzero test for `projected_total_mass_circular_double_lined_binary`:
concrete circular double-lined binary with `m₁ = 1`, `m₂ = 2`, `G = 1`, `a₁ = 2`, `a₂ = 1`,
`a = 3`, `‖v t‖ = 1`, `P = 6 * π`, checked at both inclined (`i = π / 6`, projected mass `3 / 8`)
and edge-on (`i = π / 2`, projected mass `3`) orientations. -/
theorem projected_total_mass_positive_example :
    let r : ℝ → ℂ := fun t => (3 : ℂ) * Complex.exp ((t / 3 : ℝ) * Complex.I)
    let v : ℝ → ℂ := fun t => Complex.I * Complex.exp ((t / 3 : ℝ) * Complex.I)
    let P := 2 * π * (2 + 1) / ‖v 0‖
    let K₁ := 2 * π * 2 * sin (π / 6) / P
    let K₂ := 2 * π * 1 * sin (π / 6) / P
    let K₁e := 2 * π * 2 * sin (π / 2) / P
    let K₂e := 2 * π * 1 * sin (π / 2) / P
    P = 6 * π ∧ (2 : ℝ) / 1 = K₁ / K₂ ∧
      P * (K₁ + K₂) ^ 3 / (2 * π * 1) = 3 / 8 ∧
      P * (K₁e + K₂e) ^ 3 / (2 * π * 1) = 3 := by
  intro r v P K₁ K₂ K₁e K₂e
  have hInc := projected_total_mass_circular_double_lined_binary
    (m₁ := 1) (m₂ := 2) (G := 1) (a₁ := 2) (a₂ := 1) (i := π / 6)
    one_pos two_pos one_pos two_pos one_pos (by norm_num) r v circularOrbit_example 0
    (by positivity) (by linarith [Real.pi_pos])
  have hEdge := projected_total_mass_circular_double_lined_binary
    (m₁ := 1) (m₂ := 2) (G := 1) (a₁ := 2) (a₂ := 1) (i := π / 2)
    one_pos two_pos one_pos two_pos one_pos (by norm_num) r v circularOrbit_example 0
    (by positivity) le_rfl
  have hv0 : ‖v 0‖ = 1 := by
    simp [v]
  have hP : P = 6 * π := by
    simp only [P, hv0, div_one]
    ring
  have hProjInc : P * (K₁ + K₂) ^ 3 / (2 * π * 1) = 3 / 8 := by
    rw [← hInc.2.2.2.2.2.1, Real.sin_pi_div_six]
    norm_num
  have hProjEdge : P * (K₁e + K₂e) ^ 3 / (2 * π * 1) = 3 := by
    have h : P * (K₁e + K₂e) ^ 3 / (2 * π * 1) = 1 + 2 := hEdge.2.2.2.2.2.2.2 rfl
    linarith
  exact ⟨hP, hInc.2.2.2.2.1, hProjInc, hProjEdge⟩

/-- Genuine negative boundary test: dropping `hi₀ : 0 < i` (face-on orbit `i = 0`) while keeping
all positivity, barycentric balance, circular orbit, and `i ≤ π / 2` hypotheses makes both
semiamplitudes vanish (`K₁ = K₂ = 0`), violating `0 < K₁` and `m₂ / m₁ = K₁ / K₂`. -/
theorem projected_total_mass_fails_face_on :
    let r : ℝ → ℂ := fun t => (3 : ℂ) * Complex.exp ((t / 3 : ℝ) * Complex.I)
    let v : ℝ → ℂ := fun t => Complex.I * Complex.exp ((t / 3 : ℝ) * Complex.I)
    let P := 2 * π * (2 + 1) / ‖v 0‖
    let K₁ := 2 * π * 2 * sin 0 / P
    let K₂ := 2 * π * 1 * sin 0 / P
    OrbitalPorts.IsCircularOrbit (1 * (1 + 2)) (2 + 1) r v ∧
      (0 : ℝ) ≤ π / 2 ∧
      ¬ (0 < K₁) ∧
      (2 : ℝ) / 1 ≠ K₁ / K₂ := by
  intro r v P K₁ K₂
  refine ⟨circularOrbit_example, by positivity, ?_, ?_⟩
  · simp [K₁, Real.sin_zero]
  · simp [K₁, K₂, Real.sin_zero]

end DomainsTest.Physics.ProjectedTotalMassComplete
