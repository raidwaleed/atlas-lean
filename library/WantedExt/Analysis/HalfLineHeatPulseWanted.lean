/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.HeatKernel
public import PhyslibExt.CondensedMatter.Transport.FickDiffusion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The peak time of a boundary temperature pulse in a half-line

The temperature in the half-line `x > 0`, initially zero, whose endpoint is held at temperature one
for `0 < t < T` and at zero afterwards.
-/

open Filter MeasureTheory Set Topology
open CondensedMatter.Diffusion (erfc)
open MathlibExt.Analysis.PDE.HeatKernel (heatKernel)

namespace WantedExt.Analysis.HalfLineHeatPulse

/-- **When a finite boundary temperature pulse peaks inside a half-line.**

Let `k, T > 0`. For `x > 0` put `E(x, t) = erfc(x / (2 √(k t)))` when `t > 0` and `E(x, t) = 0` when
`t ≤ 0`, and let `u(x, t) = E(x, t) - E(x, t - T)`.

1. The function `u` is the response of the half-line `x > 0` to a boundary pulse. It is `C²` in
   `(x, t)` for `x > 0`, takes values in `[0, 1]`, is `0` at `t = 0`, and satisfies `u_t = k u_xx`
   for `x > 0` and `t > 0`. As `(x, t) → (0⁺, t₀)` it tends to `1` for `0 < t₀ < T` and to `0` for
   `t₀ > T`. It is given by the Dirichlet heat kernel: with the heat kernel
   `H(x, s) = (4 π k s)^(-1/2) e^(-x² / (4 k s))`,
   `u(x, t) = ∫₀ᵗ (-2 k ∂ₓH(x, t - τ)) h(τ) dτ` for all `x, t > 0` and every boundary function `h`
   equal to `1` on `(0, T)` and to `0` on `(T, ∞)`, whatever its values at `0` and at `T`.
2. For every `x > 0` there is a unique `t⋆` such that `t ↦ u(x, t)` is strictly increasing on
   `[0, t⋆]` and strictly decreasing on `[t⋆, ∞)`. With `t₀ = x² / (6 k)` it satisfies
   `max(T, t₀) < t⋆ < T + t₀`, and it is the only solution `s > T` of
   `(s (s - T) / T) log(s / (s - T)) = t₀`.
3. For every `x > 0`, `u(x, ·)` is integrable on `(0, ∞)` and `∫₀^∞ u(x, t) dt = T`.

Source: [V. Ivrii, *Partial Differential Equations* (Problems to Chapter 3, Problem 3, p. 121;
§3.2.2, (3.2.13)–(3.2.14), pp. 108–109)][ivrii2021pde], where the temperature for a pulse of unit
duration is asked for. The peak time and the time integral are derived here. -/
public theorem_wanted halfLineHeatPulse_peak {k T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    let E : ℝ → ℝ → ℝ := fun x t => if 0 < t then erfc (x / (2 * √(k * t))) else 0
    let u : ℝ → ℝ → ℝ := fun x t => E x t - E x (t - T)
    (ContDiffOn ℝ 2 (Function.uncurry u) {p : ℝ × ℝ | 0 < p.1} ∧
      (∀ x t, 0 < x → 0 ≤ u x t ∧ u x t ≤ 1) ∧
      (∀ x, 0 < x → u x 0 = 0) ∧
      (∀ x t, 0 < x → 0 < t →
        deriv (fun s => u x s) t = k * iteratedDeriv 2 (fun y => u y t) x) ∧
      (∀ t₀, 0 < t₀ → t₀ < T →
        Tendsto (Function.uncurry u) (𝓝[{p : ℝ × ℝ | 0 < p.1}] (0, t₀)) (𝓝 1)) ∧
      (∀ t₀, T < t₀ →
        Tendsto (Function.uncurry u) (𝓝[{p : ℝ × ℝ | 0 < p.1}] (0, t₀)) (𝓝 0)) ∧
      ∀ h : ℝ → ℝ, (∀ t, 0 < t → t < T → h t = 1) → (∀ t, T < t → h t = 0) →
        ∀ x t, 0 < x → 0 < t →
          u x t = ∫ τ in (0 : ℝ)..t,
            -(2 * k) * deriv (fun y => heatKernel ℝ (k * (t - τ)) y) x * h τ) ∧
    ∀ x, 0 < x →
      let t₀ : ℝ := x ^ 2 / (6 * k)
      (∃! tp : ℝ, max T t₀ < tp ∧ tp < T + t₀ ∧
        StrictMonoOn (u x) (Icc 0 tp) ∧ StrictAntiOn (u x) (Ici tp) ∧
        ∀ s, T < s → (s * (s - T) / T * Real.log (s / (s - T)) = t₀ ↔ s = tp)) ∧
      IntegrableOn (u x) (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), u x t = T

end WantedExt.Analysis.HalfLineHeatPulse
