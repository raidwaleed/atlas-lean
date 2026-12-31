/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.Residue
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Residue of the exponential of a reciprocal

The exponential series converges uniformly on each circle of positive radius about zero
after substituting `1 / z`. Only the term with exponent `-1` contributes to the integral.
-/

open Complex Filter Metric
open scoped Real Topology

namespace MathlibExt

private lemma integral_exp_reciprocal {r : ℝ} (hr : 0 < r) :
    (∮ z in C(0, r), exp (1 / z)) = 2 * π * I := by
  let term := fun n : ℕ => fun z : ℂ => (1 / z) ^ n / n.factorial
  have hc (n : ℕ) : ContinuousOn (term n) (sphere 0 r) := by
    have hne : ∀ z ∈ sphere (0 : ℂ) r, z ≠ 0 := fun _ hz => ne_of_mem_sphere hz hr.ne'
    exact ((continuousOn_const.div continuousOn_id hne).pow n).div_const _
  have hu : TendstoUniformlyOn (fun N z => ∑ n ∈ Finset.range N, term n z)
      (fun z => exp (1 / z)) atTop (sphere 0 r) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    refine tendstoUniformlyOn_tsum_nat (f := term) (Real.summable_pow_div_factorial (1 / r)) ?_
    intro n z hz
    simp [term, norm_pow, mem_sphere_zero_iff_norm.mp hz]
  have ht := hu.tendsto_circleIntegral_of_continuousOn hr.le
    (Eventually.of_forall fun _ => continuousOn_finsetSum _ fun n _ => hc n)
  apply tendsto_nhds_unique ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  rw [circleIntegral.integral_fun_sum (fun n _ => (hc n).circleIntegrable hr.le),
    Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr hN)]
  · simpa [term, one_div] using (circleIntegral.integral_sub_center_inv 0 hr.ne').symm
  · intro n _ hn
    have hterm : term n = fun z => (n.factorial : ℂ)⁻¹ * (z - 0) ^ (-(n : ℤ)) := by
      funext z
      simp [term, div_eq_mul_inv, zpow_neg, inv_pow, mul_comm]
    rw [hterm, circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_zpow_of_ne (by omega : -(n : ℤ) ≠ -1), mul_zero]

/-- For `g(z) = exp(1/z)` on `z ≠ 0`, the normalized circle integral about zero tends to one
as the positive radius decreases to zero. The value assigned at the center is never sampled. -/
public theorem residue_exponential_reciprocal :
    let g := fun z : ℂ => exp (1 / z)
    Tendsto (fun r : ℝ => (2 * (π : ℂ) * I)⁻¹ * (∮ z in C(0, r), g z))
      (𝓝[>] 0) (𝓝 1) := by
  intro g
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  dsimp only [g]
  rw [integral_exp_reciprocal hr, inv_mul_cancel₀ two_pi_I_ne_zero]

/-- The residue at zero of `z ↦ exp(1/z)`, considered on the punctured plane `z ≠ 0`, is one. -/
public theorem residue_exp_one_div_zero : residue (fun z => exp (1 / z)) 0 = 1 :=
  residue_exponential_reciprocal.limUnder_eq

end MathlibExt
