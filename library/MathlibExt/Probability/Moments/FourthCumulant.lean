/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.BrownianMotion.BrownianMomentBound
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

/-!
# Fourth-order cumulant and excess kurtosis

For a real random variable `Y` with finite fourth moment under a probability measure `P`, with mean
`m = E[Y]` and variance `σ² = Var(Y) = E[(Y - m)²]`, the fourth-order cumulant (or unnormalized
excess kurtosis) is `κ₄(Y) = E[(Y - m)⁴] - 3 Var(Y)²`, and, when `σ² > 0`, the standardized excess
kurtosis is `γ₂(Y) = κ₄(Y) / σ⁴`. A law is called sub-Gaussian (platykurtic), mesokurtic or
super-Gaussian (leptokurtic) according as `κ₄(Y)` is negative, zero or positive; these names are not
defined in Lean, and refer to the sign of `κ₄` only, not to the sub-Gaussian tail bounds of
Mathlib's `ProbabilityTheory.HasSubgaussianMGF`.

## Main definitions

* `ProbabilityTheory.fourthCumulant`: `κ₄(Y) = E[(Y - E[Y])⁴] - 3 Var(Y)²`, written with
  Mathlib's `centralMoment` and `variance`.
* `ProbabilityTheory.standardizedExcessKurtosis`: `γ₂(Y) = κ₄(Y) / Var(Y)²`.

Both are total functions of `Y` and the measure; their docstrings say what they give outside the
range above (infinite fourth moment, zero variance).

## Main results

* `ProbabilityTheory.fourthCumulant_eq_and_standardizedExcessKurtosis_eq`: when `E[Y] = 0` and
  `Var(Y) = 1`, both `κ₄(Y)` and `γ₂(Y)` equal `E[Y⁴] - 3`.
* `ProbabilityTheory.fourthCumulant_id_gaussianReal`: every Gaussian law `N(m, v)` has
  `κ₄ = 0`, so it is mesokurtic.

## References

* P. Comon, "Independent component analysis, A new concept?", *Signal Processing* 36(3) (1994),
  287–314, Section 3.1 (not read; unverified).
* A. Hyvärinen, J. Karhunen and E. Oja, *Independent Component Analysis*, Wiley, 2001,
  Section 8.2.1 (not read; unverified).
* A. Stuart and J. K. Ord, *Kendall's Advanced Theory of Statistics*, Vol. 1: *Distribution
  Theory*, 6th ed., Arnold, 1994, Sections 3.13–3.14 (not read; unverified).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The **fourth-order cumulant** (or unnormalized excess kurtosis) of a real random variable `Y`
under `P`: `κ₄(Y) = E[(Y - E[Y])⁴] - 3 Var(Y)²`, where `E[(Y - E[Y])⁴]` is Mathlib's
`centralMoment Y 4 P` and `Var(Y)` is Mathlib's `variance Y P`, which equals `E[(Y - E[Y])²]` for
an almost everywhere measurable `Y` (`variance_eq_integral`).

The definition is meant for a probability measure `P` and a `Y` with finite fourth moment
(`MemLp Y 4 P`). It is total: for any other `Y` or `P` it is the same formula read with Lean's
conventions, under which the integral of a function that is not integrable is `0` and
`variance Y P` is the extended variance converted to a real number by `ENNReal.toReal`, hence `0`
when that is infinite. In particular, under a probability measure, a `Y` with finite positive
variance but infinite fourth moment has `fourthCumulant Y P = -3 * variance Y P ^ 2 < 0`. -/
noncomputable def fourthCumulant (Y : Ω → ℝ) (P : Measure Ω) : ℝ :=
  centralMoment Y 4 P - 3 * variance Y P ^ 2

/-- The **standardized excess kurtosis** `γ₂(Y) = κ₄(Y) / σ⁴` of a real random variable `Y` under
`P`, where `κ₄(Y)` is `fourthCumulant Y P` and `σ⁴ = Var(Y)²` is the square of Mathlib's
`variance Y P`.

It is meant for a probability measure `P` and a `Y` with finite fourth moment (`MemLp Y 4 P`)
and positive variance. Lean divides by zero to `0`, so `standardizedExcessKurtosis Y P = 0`
whenever `variance Y P = 0`; outside that range it follows the conventions recalled at
`fourthCumulant`. -/
noncomputable def standardizedExcessKurtosis (Y : Ω → ℝ) (P : Measure Ω) : ℝ :=
  fourthCumulant Y P / variance Y P ^ 2

/-- **Excess kurtosis of a standardized variable.** If a real random variable `Y` has mean
`E[Y] = 0` and variance `Var(Y) = 1` under `P`, then its fourth-order cumulant and its
standardized excess kurtosis both equal `E[Y⁴] - 3`, where `E[Y⁴]` is Mathlib's `moment Y 4 P`.
Lean proves this for every measure `P`, with no assumption beyond the two equalities. -/
theorem fourthCumulant_eq_and_standardizedExcessKurtosis_eq {Y : Ω → ℝ} {P : Measure Ω}
    (hmean : P[Y] = 0) (hvar : variance Y P = 1) :
    fourthCumulant Y P = moment Y 4 P - 3 ∧ standardizedExcessKurtosis Y P = moment Y 4 P - 3 := by
  have hc : fourthCumulant Y P = moment Y 4 P - 3 := by
    simp only [fourthCumulant, centralMoment, moment, hmean, hvar]
    norm_num
  exact ⟨hc, by rw [standardizedExcessKurtosis, hvar, hc]; norm_num⟩

/-- **The Gaussian law is mesokurtic.** For every mean `m` and variance `v ≥ 0`, the identity
random variable under the Gaussian law `N(m, v)` (`gaussianReal m v`) has fourth-order cumulant
`0`: its fourth central moment is `3 v²` and its variance is `v`. For `v = 0` the law is the
Dirac mass at `m`, and both terms are `0`. -/
theorem fourthCumulant_id_gaussianReal (m : ℝ) (v : ℝ≥0) :
    fourthCumulant id (gaussianReal m v) = 0 := by
  have hcm : centralMoment id 4 (gaussianReal m v) = 3 * (v : ℝ) ^ 2 := by
    have hmap : ∫ x, x ^ 4 ∂((gaussianReal m v).map (· - m)) =
        ∫ x, (x - m) ^ 4 ∂(gaussianReal m v) :=
      integral_map (by fun_prop) (by fun_prop)
    rw [gaussianReal_map_sub_const, sub_self, StatMech.SLE.integral_pow_four_gaussianReal] at hmap
    simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, id_eq]
    rw [integral_id_gaussianReal, ← hmap]
  rw [fourthCumulant, hcm, variance_id_gaussianReal, sub_self]

end ProbabilityTheory
