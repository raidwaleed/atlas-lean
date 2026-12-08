/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhyslibExt.EarthScience.SeismicRays
public import PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Brewster's angle and Fresnel reflection -/

open PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves

namespace WantedExt.Physics

/-- For a planar interface between lossless nonmagnetic dielectrics with positive unequal
refractive indices, let the incidence and refraction angles, measured from the normal, lie in
`[0, π / 2)` and satisfy Snell's law without total internal reflection. With the Fresnel amplitude
coefficients `r_s` and `r_p` below, the perpendicular polarization always has nonzero reflection,
while the in-plane polarization has zero reflection exactly when `tan θ₁ = n₂ / n₁`, equivalently
when `θ₁ + θ₂ = π / 2`, so the reflected and refracted rays are perpendicular. At normal incidence
both reflectances, the squares of the real amplitude coefficients, equal `fresnelR n₁ n₂ ^ 2`.
The numerator convention for `r_p` is `n₂ * cos θ₁ - n₁ * cos θ₂`.

Snell's law from stationary travel time is provided by `EarthScience.snell_from_stationary`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, New
Millennium Edition (Basic Books, 2010), Vol. I, Section 33-6, and Vol. II, Section 33-4,
Eqs. (33.51), (33.53), (33.55); L. Lundström, P. Jansson and J. Larsson, *Formulas and theory
for SK2300 Optical Physics*, KTH (2 September 2014), Sessions 2 and 5. -/
public theorem brewsterAngle_fresnelReflection {n₁ n₂ θ₁ θ₂ : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hne : n₁ ≠ n₂)
    (hθ₁ : θ₁ ∈ Set.Ico 0 (Real.pi / 2)) (hθ₂ : θ₂ ∈ Set.Ico 0 (Real.pi / 2))
    (hsnell : snell n₁ n₂ θ₁ θ₂) (_htrans : n₁ * Real.sin θ₁ < n₂) :
    let r_s : ℝ := (n₁ * Real.cos θ₁ - n₂ * Real.cos θ₂) /
      (n₁ * Real.cos θ₁ + n₂ * Real.cos θ₂)
    let r_p : ℝ := (n₂ * Real.cos θ₁ - n₁ * Real.cos θ₂) /
      (n₂ * Real.cos θ₁ + n₁ * Real.cos θ₂)
    r_s ≠ 0 ∧
    (r_p = 0 ↔ Real.tan θ₁ = n₂ / n₁) ∧
    (Real.tan θ₁ = n₂ / n₁ ↔ θ₁ + θ₂ = Real.pi / 2) ∧
    (θ₁ = 0 → r_s ^ 2 = fresnelR n₁ n₂ ^ 2 ∧ r_p ^ 2 = fresnelR n₁ n₂ ^ 2) := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc₁ : 0 < Real.cos θ₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₁.1], hθ₁.2⟩
  have hc₂ : 0 < Real.cos θ₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₂.1], hθ₂.2⟩
  have hs₁ : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_mem_Icc ⟨hθ₁.1, by linarith [hθ₁.2]⟩
  have hs₂ : 0 ≤ Real.sin θ₂ := Real.sin_nonneg_of_mem_Icc ⟨hθ₂.1, by linarith [hθ₂.2]⟩
  have hd_s : 0 < n₁ * Real.cos θ₁ + n₂ * Real.cos θ₂ := by positivity
  have hd_p : 0 < n₂ * Real.cos θ₁ + n₁ * Real.cos θ₂ := by positivity
  have hsn : n₁ * Real.sin θ₁ = n₂ * Real.sin θ₂ := hsnell
  have hsc₁ : Real.sin θ₁ ^ 2 + Real.cos θ₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ₁
  have hsc₂ : Real.sin θ₂ ^ 2 + Real.cos θ₂ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ₂
  have hsq_ne : n₁ ^ 2 - n₂ ^ 2 ≠ 0 := by
    intro h
    have hmul : (n₁ - n₂) * (n₁ + n₂) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact hne (sub_eq_zero.mp h1)
    · linarith
  have h1 : (n₁ * Real.cos θ₁ - n₂ * Real.cos θ₂) / (n₁ * Real.cos θ₁ + n₂ * Real.cos θ₂) ≠ 0 := by
    intro h0
    have hnum : n₁ * Real.cos θ₁ = n₂ * Real.cos θ₂ :=
      sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hd_s.ne')
    have hsq : n₁ ^ 2 = n₂ ^ 2 := by
      have := congrArg (· ^ 2) hsn
      have := congrArg (· ^ 2) hnum
      nlinarith
    exact hsq_ne (sub_eq_zero.mpr hsq)
  have hrp_to_sum :
      (n₂ * Real.cos θ₁ - n₁ * Real.cos θ₂) / (n₂ * Real.cos θ₁ + n₁ * Real.cos θ₂) = 0 →
        θ₁ + θ₂ = Real.pi / 2 := by
    intro h0
    have hnum : n₂ * Real.cos θ₁ = n₁ * Real.cos θ₂ :=
      sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hd_p.ne')
    have hprod : (n₁ ^ 2 - n₂ ^ 2) * (Real.sin θ₁ ^ 2 - Real.cos θ₂ ^ 2) = 0 := by
      have := congrArg (· ^ 2) hsn
      have := congrArg (· ^ 2) hnum
      nlinarith
    have hsq : Real.sin θ₁ ^ 2 = Real.cos θ₂ ^ 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hsq_ne)
    have hsin_eq_cos : Real.sin θ₁ = Real.cos θ₂ := by nlinarith
    have hsin_eq : Real.sin θ₁ = Real.sin (Real.pi / 2 - θ₂) := by
      rw [Real.sin_pi_div_two_sub, hsin_eq_cos]
    have hθ₁_mem : θ₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hθ₁.1], le_of_lt hθ₁.2⟩
    have hθ₂_mem : Real.pi / 2 - θ₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hθ₂.2], by linarith [hθ₂.1]⟩
    have heq : θ₁ = Real.pi / 2 - θ₂ :=
      Real.strictMonoOn_sin.injOn hθ₁_mem hθ₂_mem hsin_eq
    linarith
  have hsum_to_tan : θ₁ + θ₂ = Real.pi / 2 → Real.tan θ₁ = n₂ / n₁ := by
    intro hsum
    have hθ₂_eq : θ₂ = Real.pi / 2 - θ₁ := by linarith
    have hs₂_eq : Real.sin θ₂ = Real.cos θ₁ := by rw [hθ₂_eq, Real.sin_pi_div_two_sub]
    rw [hs₂_eq] at hsn
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc₁.ne' hn₁.ne']
    linarith
  have htan_to_rp : Real.tan θ₁ = n₂ / n₁ →
      (n₂ * Real.cos θ₁ - n₁ * Real.cos θ₂) / (n₂ * Real.cos θ₁ + n₁ * Real.cos θ₂) = 0 := by
    intro htan
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc₁.ne' hn₁.ne'] at htan
    have hsin₂ : Real.sin θ₂ = Real.cos θ₁ := by nlinarith
    have hcos₂_sq : Real.cos θ₂ ^ 2 = Real.sin θ₁ ^ 2 := by nlinarith
    have hcos₂ : Real.cos θ₂ = Real.sin θ₁ := by nlinarith
    have hnum : n₂ * Real.cos θ₁ - n₁ * Real.cos θ₂ = 0 := by nlinarith
    rw [hnum, zero_div]
  refine ⟨h1, ⟨fun h => hsum_to_tan (hrp_to_sum h), htan_to_rp⟩,
    ⟨fun h => hrp_to_sum (htan_to_rp h), hsum_to_tan⟩, ?_⟩
  intro hθ₁0
  subst hθ₁0
  rw [Real.sin_zero, mul_zero] at hsn
  have hs₂0 : Real.sin θ₂ = 0 := by nlinarith
  have hc₂1 : Real.cos θ₂ = 1 := by nlinarith
  rw [Real.cos_zero, hc₂1, fresnelR]
  constructor <;> ring

end WantedExt.Physics
