/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Moments.LipschitzVariance

/-!
# Tests for the variance of a Lipschitz function of a random variable

* a random variable with $|X| \le 1$ has $\mathrm{Var}(X^2) \le 4\mathrm{Var}(X)$;
* for two values with equal weights, with both absolute values at most $C$, the variance of the
  squares is at most $4C^2$ times the variance of the values;
* the absolute value is $1$-Lipschitz, so it does not increase the variance.
-/

namespace ProbabilityTheory.LipschitzVarianceTest

open MeasureTheory ProbabilityTheory Finset

/-- A random variable with $|X| \le 1$ has $\mathrm{Var}(X^2) \le 4\mathrm{Var}(X)$. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (h1 : ∀ᵐ ω ∂μ, |X ω| ≤ 1) :
    Var[fun ω ↦ X ω ^ 2; μ] ≤ 4 * Var[X; μ] := by
  simpa using variance_sq_le hX h1

/-- Two values with equal weights, with both absolute values at most $C$. -/
example (v : Fin 2 → ℝ) (C : ℝ) (hC : 0 ≤ C) (hv : ∀ i, |v i| ≤ C) :
    ∑ i, (1 / 2 : ℝ) * (v i ^ 2 - ∑ j, (1 / 2 : ℝ) * v j ^ 2) ^ 2 ≤
      4 * C ^ 2 * ∑ i, (1 / 2 : ℝ) * (v i - ∑ j, (1 / 2 : ℝ) * v j) ^ 2 :=
  sum_mul_sq_sub_sq_le univ (fun _ _ ↦ by norm_num) (by simp) hC fun i _ ↦ hv i

/-- The absolute value does not increase the variance of a square-integrable random variable. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) : Var[fun ω ↦ |X ω|; μ] ≤ Var[X; μ] := by
  have h := variance_comp_le_of_lipschitzWith hX (L := 1)
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y)
  simpa using h

end ProbabilityTheory.LipschitzVarianceTest
