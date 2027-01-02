/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv


/-!
# Orientation polarization of polar molecules

The spherical Boltzmann average and the Langevin function for positive molecular density,
dipole magnitude, Boltzmann constant, temperature, and vacuum permittivity.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 11-3, Eqs. (11.14)–(11.21). The exact Langevin properties and
cubic remainder are obtained from the same average; P. Langevin, *Sur la théorie du magnétisme*,
J. Phys. Théor. Appl. 4 (1905), 678–693, is cited for attribution and was not consulted.
-/

open Asymptotics Filter Topology Set MeasureTheory

namespace MathlibExt.Physics

open Real

private noncomputable def langevin (x : ℝ) : ℝ :=
  if x = 0 then 0 else cosh x / sinh x - 1 / x

private noncomputable def reducedSinh : ℝ → ℝ := dslope sinh 0

private lemma reducedSinh_zero : reducedSinh 0 = 1 := by
  simp [reducedSinh, dslope_same, Real.deriv_sinh]

private lemma reducedSinh_eq (x : ℝ) (hx : x ≠ 0) : reducedSinh x = sinh x / x := by
  simp [reducedSinh, dslope_of_ne _ hx, slope_def_field, div_eq_mul_inv]

private lemma reducedSinh_analytic (x : ℝ) : AnalyticAt ℝ reducedSinh x :=
  Real.analyticAt_sinh.dslope 0

private lemma reducedSinh_ne_zero (x : ℝ) : reducedSinh x ≠ 0 := by
  by_cases hx : x = 0
  · simp [hx, reducedSinh_zero]
  · rw [reducedSinh_eq x hx]
    exact div_ne_zero (mt Real.sinh_eq_zero.mp hx) hx

private lemma reducedSinh_even (x : ℝ) : reducedSinh (-x) = reducedSinh x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [reducedSinh_eq x hx, reducedSinh_eq (-x) (neg_ne_zero.mpr hx)]

private lemma reducedSinh_deriv_zero : deriv reducedSinh 0 = 0 := by
  have h := deriv_comp_neg reducedSinh 0
  simp only [reducedSinh_even, neg_zero] at h
  linarith

private lemma sinh_eq_mul_reducedSinh (x : ℝ) : sinh x = x * reducedSinh x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [reducedSinh_eq x hx]
    field_simp

private lemma cosh_eq_reducedSinh_add (x : ℝ) :
    cosh x = reducedSinh x + x * deriv reducedSinh x := by
  have hd : HasDerivAt (fun x : ℝ => x * reducedSinh x)
      (1 * reducedSinh x + x * deriv reducedSinh x) x :=
    (hasDerivAt_id x).mul (reducedSinh_analytic x).differentiableAt.hasDerivAt
  rw [← funext sinh_eq_mul_reducedSinh, one_mul] at hd
  exact (Real.hasDerivAt_sinh x).unique hd

private lemma langevin_eq_logDeriv :
    langevin = fun x : ℝ => deriv reducedSinh x / reducedSinh x := by
  funext x
  by_cases hx : x = 0
  · simp [langevin, hx, reducedSinh_deriv_zero]
  · rw [langevin, ite_eq_right hx, cosh_eq_reducedSinh_add, sinh_eq_mul_reducedSinh]
    field_simp [hx, reducedSinh_ne_zero x]
    ring

private lemma langevin_analytic (x : ℝ) : AnalyticAt ℝ langevin x := by
  rw [langevin_eq_logDeriv]
  exact (reducedSinh_analytic x).deriv.div (reducedSinh_analytic x) (reducedSinh_ne_zero x)

private lemma langevin_odd (x : ℝ) : langevin (-x) = -langevin x := by
  by_cases hx : x = 0
  · simp [langevin, hx]
  · simp [langevin, hx]
    ring

private lemma angular_denominator (x : ℝ) (hx : x ≠ 0) :
    (∫ θ in (0 : ℝ)..π, exp (x * cos θ) * sin θ) = 2 * sinh x / x := by
  have hd (θ : ℝ) : HasDerivAt (fun θ : ℝ => -exp (x * cos θ) / x)
      (exp (x * cos θ) * sin θ) θ := by
    convert (((Real.hasDerivAt_cos θ).const_mul x).exp.neg.div_const x) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [Real.sinh_eq]
  ring

private lemma angular_numerator (x : ℝ) (hx : x ≠ 0) :
    (∫ θ in (0 : ℝ)..π, cos θ * exp (x * cos θ) * sin θ) =
      2 * cosh x / x - 2 * sinh x / x ^ 2 := by
  have hd (θ : ℝ) :
      HasDerivAt (fun θ : ℝ => -exp (x * cos θ) * (cos θ / x - 1 / x ^ 2))
        (cos θ * exp (x * cos θ) * sin θ) θ := by
    convert (((Real.hasDerivAt_cos θ).const_mul x).exp.neg.mul
      ((Real.hasDerivAt_cos θ).div_const x |>.sub_const (1 / x ^ 2))) using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [Real.cosh_eq, Real.sinh_eq]
  ring

private lemma angular_average (x : ℝ) :
    (∫ θ in (0 : ℝ)..π, cos θ * exp (x * cos θ) * sin θ) /
      (∫ θ in (0 : ℝ)..π, exp (x * cos θ) * sin θ) = langevin x := by
  by_cases hx : x = 0
  · subst x
    have hd (θ : ℝ) : HasDerivAt (fun θ : ℝ => sin θ ^ 2 / 2) (cos θ * sin θ) θ := by
      convert ((Real.hasDerivAt_sin θ).pow 2).div_const 2 using 1
      ring
    have hn := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π)
      (fun θ _ => hd θ) (Continuous.intervalIntegrable (by fun_prop) _ _)
    simp [langevin, hn]
  · rw [angular_denominator x hx, angular_numerator x hx, langevin, ite_eq_right hx]
    field_simp [hx, mt Real.sinh_eq_zero.mp hx]

private lemma sinh_le_mul_cosh (x : ℝ) (hx : 0 < x) : sinh x ≤ x * cosh x := by
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope sinh cosh hx
    Real.continuous_sinh.continuousOn fun t _ => Real.hasDerivAt_sinh t
  rw [Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hx.ne'] at h
  rw [← h, mul_comm]
  gcongr
  exact Real.cosh_le_cosh.mpr (abs_le_abs_of_nonneg hc.1.le hc.2.le)

private lemma langevin_bounds (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ langevin x ∧ langevin x < 1 := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · norm_num [langevin]
  have hs := Real.sinh_pos_iff.mpr hx
  rw [langevin, ite_eq_right hx.ne']
  constructor
  · rw [sub_nonneg, div_le_div_iff₀ hx hs]
    simpa [mul_comm] using sinh_le_mul_cosh x hx
  · have hu : x * exp (-x) < sinh x :=
      (mul_lt_of_lt_one_right hx (by simpa using hx)).trans (Real.self_lt_sinh_iff.mpr hx)
    rw [← Real.cosh_sub_sinh] at hu
    rw [div_sub_div _ _ hs.ne' hx.ne', div_lt_one (mul_pos hs hx)]
    linarith

private lemma langevin_tendsto : Tendsto langevin atTop (𝓝 1) := by
  have hl : Tendsto (fun x : ℝ => 1 - 1 / x) atTop (𝓝 1) := by
    simpa using tendsto_inv_atTop_zero.const_sub (1 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [langevin, ite_eq_right hx.ne']
    gcongr
    exact (one_le_div (Real.sinh_pos_iff.mpr hx)).mpr (Real.sinh_lt_cosh x).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (langevin_bounds x hx).2.le

private lemma reducedSinh_second : deriv (deriv reducedSinh) 0 = 1 / 3 := by
  have he : sinh = fun x : ℝ => x ^ 1 * reducedSinh x := by
    funext x
    simpa using sinh_eq_mul_reducedSinh x
  have hp := iteratedDeriv_fun_mul (n := 3) (x := (0 : ℝ))
    (f := fun x : ℝ => x ^ 1) (g := reducedSinh)
    (by fun_prop) (reducedSinh_analytic 0).contDiffAt
  simp only [Finset.sum_range_succ, iteratedDeriv_pow] at hp
  norm_num at hp
  have hs : iteratedDeriv 3 sinh 0 = 1 := by
    simp
  simp only [pow_one] at he
  rw [he, hp] at hs
  rw [iteratedDeriv_succ, iteratedDeriv_one] at hs
  linarith

private lemma langevin_deriv_zero : HasDerivAt langevin (1 / 3) 0 := by
  rw [langevin_eq_logDeriv]
  simpa [reducedSinh_second, reducedSinh_zero, reducedSinh_deriv_zero] using!
    (reducedSinh_analytic 0).deriv.differentiableAt.hasDerivAt.div
      (reducedSinh_analytic 0).differentiableAt.hasDerivAt (reducedSinh_ne_zero 0)

private lemma langevin_second : iteratedDeriv 2 langevin 0 = 0 := by
  have he : (fun x : ℝ => langevin (-x)) = fun x : ℝ => -langevin x :=
    funext langevin_odd
  have h := congrArg (fun f : ℝ → ℝ => iteratedDeriv 2 f 0) he
  rw [iteratedDeriv_comp_neg, iteratedDeriv_fun_neg] at h
  norm_num at h
  linarith

private lemma langevin_cubic :
    (fun x : ℝ => langevin x - x / 3) =O[𝓝 0] (fun x : ℝ => x ^ 3) := by
  have h := (langevin_analytic 0).hasFPowerSeriesAt.isBigO_sub_partialSum_pow 3
  have hz : langevin 0 = 0 := by simp [langevin]
  have hh : (fun x : ℝ => langevin x - x / 3) =O[𝓝 0] (fun x : ℝ => ‖x ^ 3‖) := by
    simpa [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
      langevin_deriv_zero.deriv, langevin_second, hz, div_eq_mul_inv, mul_comm,
      norm_pow] using! h
  exact hh.of_norm_right

private lemma scaled_langevin_cubic (A c : ℝ) :
    (fun E : ℝ => A * langevin (c * E) - A * c / 3 * E) =O[𝓝 0]
      (fun E : ℝ => E ^ 3) := by
  have hc : Tendsto (fun E : ℝ => c * E) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_const.mul continuous_id).tendsto (0 : ℝ)
  have h := (langevin_cubic.comp_tendsto hc).const_mul_left A
  have hb := (isBigO_const_mul_self c (fun E : ℝ => E) (𝓝 0)).pow 3
  convert! h.trans hb using 1
  funext E
  simp only [Function.comp_apply]
  ring

private lemma scaled_langevin_susceptibility (A c ε : ℝ) (hε : ε ≠ 0) :
    Tendsto (fun E : ℝ => A * langevin (c * E) / (ε * E)) (𝓝[>] 0)
      (𝓝 (A * c / (3 * ε))) := by
  have hd : HasDerivAt (fun E : ℝ => A * langevin (c * E)) (A * c / 3) 0 := by
    convert! (langevin_deriv_zero.comp_of_eq 0
      ((hasDerivAt_id (0 : ℝ)).const_mul c) (by simp)).const_mul A using 1
    ring
  have hs := hd.tendsto_slope_zero_right.div_const ε
  convert! hs using 1
  · funext E
    simp only [zero_add, langevin, mul_zero, ite_eq_left, sub_zero, smul_eq_mul]
    ring
  · congr 1
    field_simp

/-- Let `N > 0` molecules per unit volume each carry a dipole of magnitude `p₀ > 0` with energy
`U = -p₀ * E * cos θ` in a uniform field `E ≥ 0`, where `θ` is the angle to the field, at
temperature `T > 0` with Boltzmann's constant `k > 0`, and let their directions be distributed on
the sphere with density proportional to the Boltzmann factor `exp (-U / (k * T))`. With
`x = p₀ * E / (k * T)`, the average `⟨cos θ⟩` is the ratio of
`∫ θ in 0..π, cos θ * exp (x * cos θ) * sin θ` to `∫ θ in 0..π, exp (x * cos θ) * sin θ`, and the
polarization along the field is `P = N * p₀ * ⟨cos θ⟩`. Let the Langevin function be
`L x = coth x - 1 / x = cosh x / sinh x - 1 / x` for `x ≠ 0` and `L 0 = 0`. Then:

1. `⟨cos θ⟩ = L x` for every `x ≥ 0`, so `P = N * p₀ * L x`;
2. `L` is odd and real-analytic on `ℝ`, `0 ≤ L x < 1` for `x ≥ 0`, `L x → 1` as `x → ∞`, and
   `L x = x / 3 + O (x ^ 3)` as `x → 0`;
3. `P = N * p₀ ^ 2 / (3 * k * T) * E + O (E ^ 3)` as `E → 0`, and `P / (ε₀ * E) → N * p₀ ^ 2 /
   (3 * ε₀ * k * T)` as `E → 0⁺`, which is the first-order value of `κ - 1 = P / (ε₀ * E)` for a
   dilute gas, where the local field is the applied field and `ε₀ > 0`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 11-3, for the model, Eqs. (11.14)–(11.16) and (11.19), and for the
weak-field results, Eqs. (11.20) and (11.21), which the source obtains after linearizing the
Boltzmann factor, Eq. (11.17). The closed form `L`, its properties and the cubic remainder are the
exact evaluation of the same average, by direct integration, and are not in that section; the
function is named after P. Langevin, *Sur la théorie du magnétisme*, J. Phys. Théor. Appl. 4 (1905),
678–693, which was cited for attribution and not consulted. -/
public theorem langevin_orientation_polarization {N p₀ k T ε₀ : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hε : 0 < ε₀) :
    let L : ℝ → ℝ := fun x => if x = 0 then 0 else cosh x / sinh x - 1 / x
    let avg : ℝ → ℝ := fun E =>
      (∫ θ in (0 : ℝ)..π, cos θ * exp (p₀ * E / (k * T) * cos θ) * sin θ) /
        ∫ θ in (0 : ℝ)..π, exp (p₀ * E / (k * T) * cos θ) * sin θ
    let P : ℝ → ℝ := fun E => N * p₀ * avg E
    (∀ E : ℝ, 0 ≤ E → avg E = L (p₀ * E / (k * T)) ∧ P E = N * p₀ * L (p₀ * E / (k * T))) ∧
    (AnalyticOn ℝ L univ ∧ (∀ x : ℝ, L (-x) = -L x) ∧ (∀ x : ℝ, 0 ≤ x → 0 ≤ L x ∧ L x < 1) ∧
      Tendsto L atTop (𝓝 1) ∧ ((fun x : ℝ => L x - x / 3) =O[𝓝 0] fun x : ℝ => x ^ 3)) ∧
    (((fun E : ℝ => P E - N * p₀ ^ 2 / (3 * k * T) * E) =O[𝓝 0] fun E : ℝ => E ^ 3) ∧
      Tendsto (fun E : ℝ => P E / (ε₀ * E)) (𝓝[>] 0) (𝓝 (N * p₀ ^ 2 / (3 * ε₀ * k * T))))
 := by
  have ha (E : ℝ) := angular_average (p₀ * E / (k * T))
  have hkt : k * T ≠ 0 := (mul_pos hk hT).ne'
  refine ⟨fun E _ => ⟨ha E, congrArg (N * p₀ * ·) (ha E)⟩,
    ⟨fun x _ => (langevin_analytic x).analyticWithinAt, langevin_odd,
      langevin_bounds, langevin_tendsto, langevin_cubic⟩, ?_, ?_⟩
  · convert! scaled_langevin_cubic (N * p₀) (p₀ / (k * T)) using 1
    funext E
    dsimp only
    rw [ha, mul_div_right_comm p₀]
    congr 1
    field_simp
  · convert! scaled_langevin_susceptibility (N * p₀) (p₀ / (k * T)) ε₀ hε.ne' using 1
    · funext E
      dsimp only
      rw [ha, mul_div_right_comm p₀]
    · congr 1
      field_simp

end MathlibExt.Physics
