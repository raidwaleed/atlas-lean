/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.DiffusionLimitedRateTheorem
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace WantedExt.Biology.Biophysics.DiffusionLimitedRateWanted.Test

open MeasureTheory Filter Topology Set

private lemma integrableOn_inv_sq (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun r : ℝ => (r ^ 2)⁻¹) (Ioi R) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR).congr_fun
    (fun x hx => by
      simp only [Real.rpow_neg (hR.trans hx).le, Real.rpow_two]) measurableSet_Ioi

/-- Positive test for `current_eq`: with no interaction potential (`U = 0`), combining the
theorem with Smoluchowski's `J = 4π D R n₀` (`current_eq_smoluchowski`) for the bulk density
`n₀ = 1` gives `1/β = 1/R`. -/
private theorem invBeta_zero (R : ℝ) (hR : 0 < R) : invBeta 1 R (fun _ => 0) = 1 / R := by
  obtain ⟨⟨n, J, hprof, hnR, hlim⟩, huniq⟩ := current_eq 1 1 R one_pos one_pos hR
    (fun _ => 0) (fun _ => 0) (fun r _ => hasDerivWithinAt_const r _ 0) tendsto_const_nhds
    (by simpa using integrableOn_inv_sq R hR) 1
  have h1 := huniq n J hprof hnR hlim
  have h2 := current_eq_smoluchowski 1 1 R one_pos one_pos hR 1 n J hprof hnR hlim
  have hI : invBeta 1 R (fun _ => 0) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at h1
    have : 0 < 4 * Real.pi * 1 * R * 1 := by positivity
    linarith
  rw [h1] at h2
  field_simp at h2 ⊢
  nlinarith [Real.pi_pos]

/-- Positive test for `current_eq` at `R = 2`: the potential-free value `1/β = 1/2`. -/
example : invBeta 1 2 (fun _ => 0) = 1 / 2 := invBeta_zero 2 two_pos

/-- Negative boundary test for `current_eq`: for the constant potential `U = 1` (with `kT = 1`),
which does not tend to `0` at infinity, the profile `n(r) = 1 - 1/r` is steady with current
`J = 4π` (here `D = R = 1`), has `n(1) = 0` and `n(r) → 1`, but `J ≠ 4π D n₀ / (1/β)`, since
`1/β = e`. -/
example : ¬ ∀ (n : ℝ → ℝ) (J : ℝ), IsSteadyProfile 1 1 1 (fun _ => 0) n J → n 1 = 0 →
    Tendsto n atTop (𝓝 1) → J = 4 * Real.pi * 1 * 1 / invBeta 1 1 (fun _ => 1) := by
  intro h
  have hI : invBeta 1 1 (fun _ => 1) = Real.exp 1 := by
    have h0 := invBeta_zero 1 one_pos
    unfold invBeta at h0 ⊢
    simp only [div_one, Real.exp_zero] at h0 ⊢
    simp_rw [div_eq_mul_inv] at h0 ⊢
    rw [integral_const_mul, one_mul] at h0
    rw [integral_const_mul, h0, mul_one]
  have hprof : IsSteadyProfile 1 1 1 (fun _ => 0) (fun r => 1 - r⁻¹) (4 * Real.pi) := by
    refine ⟨fun r => (r ^ 2)⁻¹, fun r hr => ⟨?_, ?_⟩⟩
    · have hr0 : r ≠ 0 := (one_pos.trans_le hr).ne'
      simpa using ((hasDerivAt_inv hr0).const_sub 1).hasDerivWithinAt
    · have hr0 : r ≠ 0 := (one_pos.trans_le hr).ne'
      field_simp
      ring
  have hlim : Tendsto (fun r : ℝ => 1 - r⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
  have hJ := h _ _ hprof (by norm_num) hlim
  rw [hI] at hJ
  have he := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
  field_simp at hJ
  nlinarith [Real.pi_pos]

end WantedExt.Biology.Biophysics.DiffusionLimitedRateWanted.Test
