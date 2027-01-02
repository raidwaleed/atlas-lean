/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open Filter MeasureTheory
open scoped Interval Topology

namespace WantedExt.Biology.FractionalSEIPAHRFExtinctionWanted

/-- **Extinction of infection below threshold in the fractional SEIPAHRF model.**
Let $\varpi_i=\gamma_a+\gamma_i+\delta_i$, $\varpi_p=\gamma_a+\gamma_i+\delta_p$
and $\varpi_h=\gamma_r+\delta_h$. If
$R_0=\frac{\beta\rho_1(\gamma_a l+\varpi_h)}{\varpi_i\varpi_h}
+\frac{(\beta\gamma_a l+\beta'\varpi_h)\rho_2}{\varpi_p\varpi_h}<1$,
then for every $0<\alpha<1$ and every solution in the nonnegative region of
total population at most $N$, the exposed, symptomatic, super-spreader and
hospitalized populations all tend to zero as $t\to\infty$.

Here $N>0$ normalizes transmission, the rates and $l$ are nonnegative, and
$\rho_1,\rho_2\geq 0$ with $\rho_1+\rho_2\leq 1$ give the exposed-class
splitting fractions. The four infected classes have positive exit rates
$\kappa,\varpi_i,\varpi_p,\varpi_h$. Each compartment is locally absolutely
continuous on $[0,\infty)$ and satisfies its Caputo equation at each $t>0$,
with integrable weighted derivative on $[0,t]$. The conclusion does not
specify a limiting value for any of the other four compartments.

Source: F. Ndaïrou and D. F. M. Torres, “Mathematical analysis of a fractional COVID-19
model applied to Wuhan, Spain and Portugal”, *Axioms* 10 (2021), 135; locations in
arXiv:2106.15407v1, §3 and §5, Theorem 2. -/
theorem_wanted infected_compartments_tendsto_zero_of_reproduction_lt_one
    (N β ℓ β' κ ρ₁ ρ₂ γa γi γr δi δp δh : ℝ)
    (_hN : 0 < N)
    (_hκ : 0 < κ)
    (_hRates : 0 ≤ β ∧ 0 ≤ ℓ ∧ 0 ≤ β' ∧ 0 ≤ γa ∧ 0 ≤ γi ∧
      0 ≤ γr ∧ 0 ≤ δi ∧ 0 ≤ δp ∧ 0 ≤ δh)
    (_hFractions : 0 ≤ ρ₁ ∧ 0 ≤ ρ₂ ∧ ρ₁ + ρ₂ ≤ 1) :
    ∀ (_hExit : 0 < γa + γi + δi ∧ 0 < γa + γi + δp ∧ 0 < γr + δh)
      (_hThreshold :
        β * ρ₁ * (γa * ℓ + (γr + δh)) / ((γa + γi + δi) * (γr + δh)) +
        (β * γa * ℓ + β' * (γr + δh)) * ρ₂ / ((γa + γi + δp) * (γr + δh)) < 1)
      (α : ℝ) (_hOrder : 0 < α ∧ α < 1) (S E I P A H R F : ℝ → ℝ),
      ∀ (_hΩ : ∀ t : ℝ, 0 ≤ t →
          (∀ x ∈ [S, E, I, P, A, H, R, F], 0 ≤ x t) ∧
          S t + E t + I t + P t + A t + H t + R t + F t ≤ N)
        (_hAC : ∀ x ∈ [S, E, I, P, A, H, R, F], ∀ t : ℝ, 0 < t →
          IntervalIntegrable (deriv x) volume 0 t ∧
          x t = x 0 + (∫ s in (0 : ℝ)..t, deriv x s))
        (_hKernel : ∀ x ∈ [S, E, I, P, A, H, R, F], ∀ t : ℝ, 0 < t →
          IntervalIntegrable (fun s : ℝ => (t - s) ^ (-α) * deriv x s) volume 0 t)
        (_hModel : ∀ t : ℝ, 0 < t →
          (∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * deriv S s) / Real.Gamma (1 - α) =
            -((S t / N) * (β * I t + ℓ * β * H t + β' * P t)) ∧
          (∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * deriv E s) / Real.Gamma (1 - α) =
            (S t / N) * (β * I t + ℓ * β * H t + β' * P t) - κ * E t ∧
          (∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * deriv I s) / Real.Gamma (1 - α) =
            κ * ρ₁ * E t - (γa + γi + δi) * I t ∧
          (∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * deriv P s) / Real.Gamma (1 - α) =
            κ * ρ₂ * E t - (γa + γi + δp) * P t ∧
          (∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * deriv A s) / Real.Gamma (1 - α) =
            κ * (1 - ρ₁ - ρ₂) * E t ∧
          (∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * deriv H s) / Real.Gamma (1 - α) =
            γa * (I t + P t) - (γr + δh) * H t ∧
          (∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * deriv R s) / Real.Gamma (1 - α) =
            γi * (I t + P t) + γr * H t ∧
          (∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * deriv F s) / Real.Gamma (1 - α) =
            δi * I t + δp * P t + δh * H t),
        Tendsto E atTop (𝓝 0) ∧ Tendsto I atTop (𝓝 0) ∧
        Tendsto P atTop (𝓝 0) ∧ Tendsto H atTop (𝓝 0)

end WantedExt.Biology.FractionalSEIPAHRFExtinctionWanted
