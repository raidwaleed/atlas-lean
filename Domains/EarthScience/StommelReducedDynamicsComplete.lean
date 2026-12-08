/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.Overturning
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

namespace EarthScience

/-- Nondimensional reduced dynamics of Stommel's equal-volume two-box model in the
fast-temperature-restoring limit, with fixed temperature contrast `DeltaT0 > 0`.
The closed-loop salt budgets include diffusive exchange at rate `d > 0` and
antisymmetric virtual salt forcing `±FS`, with `FS ≥ 0`. Their difference gives the
salinity-contrast equation. With `tau = d * t`, `y = beta * DeltaS / (alpha * DeltaT0)`,
`lambda = 2 * k * alpha * DeltaT0 / (V * d)` and
`mu = 2 * beta * FS / (V * d * alpha * DeltaT0)`, the reduced equation is
`dy/dtau = mu - y * (1 + lambda * |1 - y|)` on `y ≥ 0`.

This pointwise statement restricts to a nonnegative salinity contrast at the time under
consideration; it does not impose that restriction on other times. The normalized
transport is `qStar = q / (k * alpha * DeltaT0) = 1 - y`: `y < 1` is thermally driven
polar sinking, `y > 1` is salinity-driven reversed overturning, and `y = 1` is stagnation.
Total salt is conserved, consistently with `overturning_total_salt_deriv`, and the
transport regimes use the sign convention of `stommel_exchange_sign`.

Sources: H. Stommel, *Thermohaline convection with two stable regimes of flow*,
Tellus 13(2) (1961), 224–230, https://doi.org/10.3402/tellusa.v13i2.9491;
G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed. (2017), §21.3,
https://doi.org/10.1017/9781107588417. -/
theorem stommel_nondimensional_reduced_dynamics
    (V k alpha beta DeltaT0 d FS q t : ℝ) (S1 S2 : ℝ → ℝ)
    (hV : 0 < V) (hk : 0 < k) (halpha : 0 < alpha) (hbeta : 0 < beta)
    (hDeltaT0 : 0 < DeltaT0) (hd : 0 < d) (hFS : 0 ≤ FS)
    (hq : q = k * (alpha * DeltaT0 - beta * (S1 t - S2 t)))
    (hDeltaS : 0 ≤ S1 t - S2 t)
    (h1 : HasDerivAt S1
      ((FS - |q| * (S1 t - S2 t) - V * d / 2 * (S1 t - S2 t)) / V) t)
    (h2 : HasDerivAt S2
      ((-FS + |q| * (S1 t - S2 t) + V * d / 2 * (S1 t - S2 t)) / V) t) :
    let DeltaS := fun s => S1 s - S2 s
    let y := fun tau => beta * DeltaS (tau / d) / (alpha * DeltaT0)
    let lambda := 2 * k * alpha * DeltaT0 / (V * d)
    let mu := 2 * beta * FS / (V * d * alpha * DeltaT0)
    let tau := d * t
    let g := fun z : ℝ => mu - z * (1 + lambda * |1 - z|)
    let qStar := q / (k * alpha * DeltaT0)
    HasDerivAt DeltaS ((2 * FS - (2 * |q| + V * d) * DeltaS t) / V) t ∧
    HasDerivAt (fun s => V * S1 s + V * S2 s) 0 t ∧
    0 < lambda ∧
    0 ≤ mu ∧
    y tau = beta * DeltaS t / (alpha * DeltaT0) ∧
    0 ≤ y tau ∧
    HasDerivAt y (g (y tau)) tau ∧
    qStar = 1 - y tau ∧
    (y tau < 1 ↔ 0 < qStar) ∧
    (1 < y tau ↔ qStar < 0) ∧
    (y tau = 1 ↔ qStar = 0) := by
  intro DeltaS y lambda mu tau g qStar
  have hDeltaS_deriv : HasDerivAt DeltaS ((2 * FS - (2 * |q| + V * d) * DeltaS t) / V) t := by
    convert h1.sub h2 using 1
    simp only [DeltaS]
    ring
  have hTotalSalt : HasDerivAt (fun s => V * S1 s + V * S2 s) 0 t := by
    convert (h1.const_mul V).add (h2.const_mul V) using 1
    field_simp [hV.ne']
    ring
  have hlambda : 0 < lambda := by positivity
  have hmu : 0 ≤ mu := by positivity
  have htau_div : tau / d = t := mul_div_cancel_left₀ t hd.ne'
  have hy_tau : y tau = beta * DeltaS t / (alpha * DeltaT0) := by
    simp only [y, htau_div]
  have hy_nonneg : 0 ≤ y tau := by
    rw [hy_tau]
    exact div_nonneg (mul_nonneg hbeta.le hDeltaS) (mul_pos halpha hDeltaT0).le
  have hqStar : qStar = 1 - y tau := by
    rw [hy_tau]
    simp only [qStar, hq, DeltaS]
    field_simp [hk.ne', halpha.ne', hDeltaT0.ne']
  have hy_deriv : HasDerivAt y (g (y tau)) tau := by
    have hdiv : HasDerivAt (fun u : ℝ => u / d) (1 / d) tau :=
      (hasDerivAt_id tau).div_const d
    have hDeltaS_tau : HasDerivAt DeltaS
        ((2 * FS - (2 * |q| + V * d) * DeltaS t) / V) (tau / d) := by
      rwa [htau_div]
    have hcomp : HasDerivAt (fun u : ℝ => DeltaS (u / d))
        (((2 * FS - (2 * |q| + V * d) * DeltaS t) / V) * (1 / d)) tau := by
      simpa [Function.comp_def] using hDeltaS_tau.comp tau hdiv
    have hscaled : HasDerivAt y
        (beta * (((2 * FS - (2 * |q| + V * d) * DeltaS t) / V) * (1 / d)) /
          (alpha * DeltaT0)) tau :=
      (hcomp.const_mul beta).div_const (alpha * DeltaT0)
    have hq_abs : |q| = k * alpha * DeltaT0 * |1 - y tau| := by
      have hq_eq : q = (k * alpha * DeltaT0) * (1 - y tau) := by
        rw [← hqStar]
        simp only [qStar]
        field_simp [hk.ne', halpha.ne', hDeltaT0.ne']
      rw [hq_eq, abs_mul, abs_of_pos (by positivity)]
    convert hscaled using 1
    rw [hy_tau, hq_abs]
    simp only [g, mu, lambda, hy_tau]
    field_simp [hV.ne', hd.ne', halpha.ne', hDeltaT0.ne']
    ring
  refine ⟨hDeltaS_deriv, hTotalSalt, hlambda, hmu, hy_tau, hy_nonneg, hy_deriv, hqStar, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

end EarthScience
