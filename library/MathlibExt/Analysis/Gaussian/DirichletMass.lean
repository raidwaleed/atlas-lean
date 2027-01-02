/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral

/-! # Finite-time mass of the Dirichlet reflected heat kernel -/

namespace MathlibExt

open Real MeasureTheory Set

/-- For diffusivity `k > 0`, elapsed time `s > 0` and source position `y ≥ 0`, let
`H(z) = exp(-z² / (4ks)) / √(4πks)`. The Dirichlet reflected kernel `H(x-y) - H(x+y)` is
integrable for `x > 0` and has integral `1 - erfc(y / (2√(ks)))` there, where
`erfc(z) = 1 - (2/√π) ∫₀ᶻ exp(-t²) dt`. -/
public theorem reflected_gaussian_mass_halfline (k s y : ℝ) (hk : 0 < k) (hs : 0 < s)
    (hy : 0 ≤ y) :
    let H := fun z : ℝ ↦ (√(4 * π * k * s))⁻¹ * exp (-(z ^ 2) / (4 * k * s))
    let G := fun x : ℝ ↦ H (x - y) - H (x + y)
    let erfc := fun z : ℝ ↦ 1 - (2 / √π) * ∫ t in (0 : ℝ)..z, exp (-(t ^ 2))
    IntegrableOn G (Ioi 0) ∧ (∫ x in Ioi 0, G x) = 1 - erfc (y / (2 * √(k * s))) := by
  intro H G erfc
  have hH : Integrable H := by
    have he (z : ℝ) : -(z ^ 2) / (4 * k * s) = -(4 * k * s)⁻¹ * z ^ 2 := by
      rw [neg_div, div_eq_mul_inv, neg_mul, mul_comm]
    simp only [H, he]
    exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  -- The same restricted translation gives both integrability and the shifted lower limit.
  have shift (a : ℝ) : IntegrableOn (fun x ↦ H (x + a)) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), H (x + a)) = ∫ x in Ioi a, H x := by
    have hp := (measurePreserving_add_right volume a).restrict_preimage
      (s := Ioi a) measurableSet_Ioi
    rw [show (fun x : ℝ ↦ x + a) ⁻¹' Ioi a = Ioi 0 by ext; simp] at hp
    exact ⟨hp.integrable_comp_of_integrable hH.integrableOn,
      hp.integral_comp (MeasurableEquiv.addRight a).measurableEmbedding H⟩
  obtain ⟨hm, hminus⟩ := shift (-y)
  obtain ⟨hp, hplus⟩ := shift y
  rw [show G = fun x ↦ H (x + -y) - H (x + y) by simp only [G, sub_eq_add_neg]]
  refine ⟨hm.sub hp, ?_⟩
  -- The two translated half-lines share the tail starting at y.
  have heven : (∫ x in -y..0, H x) = ∫ x in (0 : ℝ)..y, H x := by
    simpa only [H, neg_zero, neg_sq] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := y) H).symm
  rw [integral_sub hm hp, hminus, hplus,
    intervalIntegral.integral_Ioi_sub_Ioi hH.integrableOn (neg_le_self hy),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) hH.intervalIntegrable
      hH.intervalIntegrable, heven, ← two_mul]
  -- Scale the remaining integral on [0,y] by the diffusion length.
  let d := 2 * √(k * s)
  have hd : 0 < d := by unfold d; positivity
  have hd₂ : d ^ 2 = 4 * k * s := by
    unfold d
    rw [mul_pow, sq_sqrt (mul_pos hk hs).le]
    ring
  have hn : √(4 * π * k * s) = d * √π := by
    rw [show 4 * π * k * s = d ^ 2 * π by rw [hd₂]; ring,
      sqrt_mul (sq_nonneg _), sqrt_sq hd.le]
  have hscale : H = fun x ↦ (d * √π)⁻¹ * exp (-((x / d) ^ 2)) := by
    funext x
    simp only [H, hn, div_pow, hd₂, neg_div]
  rw [hscale, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun t ↦ exp (-(t ^ 2))) hd.ne', zero_div,
    smul_eq_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hd.ne']
  simp only [erfc, sub_sub_cancel, div_eq_mul_inv, mul_assoc, d]

end MathlibExt
