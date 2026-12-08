/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhyslibExt.Mechanics.OrbitalPorts

/-! # Projected total mass of a circular double-lined binary -/

namespace WantedExt.Physics

open Real

/-- For a circular double-lined binary, let the positive masses and barycentric radii satisfy
`m₁ * a₁ = m₂ * a₂`. The relative planar position and velocity obey `IsCircularOrbit` with
radius `a₁ + a₂` and gravitational parameter `G * (m₁ + m₂)`. At any time `t`, the period is
`P = 2 * π * (a₁ + a₂) / ‖v t‖`, whose squared value is given by
`OrbitalPorts.IsCircularOrbit.period_sq`. For inclination `0 < i ≤ π / 2`, measured from the
orbit normal to the line of sight, the radial-velocity semiamplitudes after subtracting systemic
velocity are `Kⱼ = 2 * π * aⱼ * sin i / P`.

The period and both semiamplitudes are positive. Then `m₂ / m₁ = K₁ / K₂` and the projected total
mass is `(m₁ + m₂) * sin i ^ 3 = P * (K₁ + K₂) ^ 3 / (2 * π * G)`. This is a lower bound on total
mass, attained edge-on (`i = π / 2`).

Source: Andrew Fraknoi, David Morrison and Sidney C. Wolff, *Astronomy 2e* (OpenStax, 2022),
[§18.2, Measuring Stellar Masses][openstax]. The identities specialize its argument to circular
orbits.

[openstax]: https://openstax.org/books/astronomy-2e/pages/18-2-measuring-stellar-masses -/
public theorem projected_total_mass_circular_double_lined_binary
    {m₁ m₂ G a₁ a₂ i : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hG : 0 < G)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hBalance : m₁ * a₁ = m₂ * a₂)
    (r v : ℝ → ℂ) (hOrbit : OrbitalPorts.IsCircularOrbit (G * (m₁ + m₂)) (a₁ + a₂) r v)
    (t : ℝ) (hi₀ : 0 < i) (hiπ : i ≤ π / 2) :
    let a := a₁ + a₂
    let P := 2 * π * a / ‖v t‖
    let K₁ := 2 * π * a₁ * sin i / P
    let K₂ := 2 * π * a₂ * sin i / P
    0 < P ∧ 0 < K₁ ∧ 0 < K₂ ∧
      P ^ 2 = 4 * π ^ 2 * a ^ 3 / (G * (m₁ + m₂)) ∧
      m₂ / m₁ = K₁ / K₂ ∧
      (m₁ + m₂) * sin i ^ 3 = P * (K₁ + K₂) ^ 3 / (2 * π * G) ∧
      P * (K₁ + K₂) ^ 3 / (2 * π * G) ≤ m₁ + m₂ ∧
      (i = π / 2 → P * (K₁ + K₂) ^ 3 / (2 * π * G) = m₁ + m₂) := by
  intro a P K₁ K₂
  have hpi : 0 < π := Real.pi_pos
  have ha : 0 < a := add_pos ha₁ ha₂
  have hm : 0 < m₁ + m₂ := add_pos hm₁ hm₂
  have hv_pos : 0 < ‖v t‖ := by
    rw [hOrbit.norm_vel_eq t]
    exact Real.sqrt_pos.mpr (div_pos (mul_pos hG hm) ha)
  have hP_pos : 0 < P := div_pos (mul_pos (mul_pos two_pos hpi) ha) hv_pos
  have hsin_pos : 0 < sin i := Real.sin_pos_of_pos_of_lt_pi hi₀ (by linarith)
  have hsin_le : sin i ≤ 1 := Real.sin_le_one i
  have hK₁_pos : 0 < K₁ :=
    div_pos (mul_pos (mul_pos (mul_pos two_pos hpi) ha₁) hsin_pos) hP_pos
  have hK₂_pos : 0 < K₂ :=
    div_pos (mul_pos (mul_pos (mul_pos two_pos hpi) ha₂) hsin_pos) hP_pos
  have hPsq : P ^ 2 = 4 * π ^ 2 * a ^ 3 / (G * (m₁ + m₂)) := hOrbit.period_sq t
  have hRatio : m₂ / m₁ = K₁ / K₂ := by
    have hKratio : K₁ / K₂ = a₁ / a₂ := by
      simp only [K₁, K₂]
      field_simp [hpi.ne', hsin_pos.ne', hP_pos.ne', ha₂.ne']
    rw [hKratio, div_eq_div_iff hm₁.ne' ha₂.ne']
    linarith
  have hProj : (m₁ + m₂) * sin i ^ 3 = P * (K₁ + K₂) ^ 3 / (2 * π * G) := by
    have hKsum : K₁ + K₂ = 2 * π * a * sin i / P := by
      simp only [K₁, K₂, a]
      field_simp [hP_pos.ne']
    have hM : m₁ + m₂ = 4 * π ^ 2 * a ^ 3 / (G * P ^ 2) := by
      have h1 := congrArg (fun x => (G * (m₁ + m₂)) * x) hPsq
      have h2 : G * (m₁ + m₂) * P ^ 2 = 4 * π ^ 2 * a ^ 3 := by
        simpa [mul_div_cancel₀ _ (mul_pos hG hm).ne'] using h1
      rw [eq_div_iff (mul_pos hG (pow_pos hP_pos 2)).ne']
      linarith
    rw [hKsum, hM]
    field_simp [hpi.ne', hG.ne', hP_pos.ne']
    ring
  have hLower : P * (K₁ + K₂) ^ 3 / (2 * π * G) ≤ m₁ + m₂ := by
    rw [← hProj]
    have hsin3 : sin i ^ 3 ≤ 1 := by
      have : sin i ^ 3 ≤ (1 : ℝ) ^ 3 := pow_le_pow_left₀ hsin_pos.le hsin_le 3
      simpa using this
    nlinarith
  have hEdge : i = π / 2 → P * (K₁ + K₂) ^ 3 / (2 * π * G) = m₁ + m₂ := by
    intro hi
    rw [← hProj, hi, Real.sin_pi_div_two]
    ring
  exact ⟨hP_pos, hK₁_pos, hK₂_pos, hPsq, hRatio, hProj, hLower, hEdge⟩

end WantedExt.Physics
