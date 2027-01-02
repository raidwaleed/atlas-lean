/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

public section

namespace WantedExt.Probability.ShiftedPowerIntegralRescalingWanted

open Filter MeasureTheory
open scoped NNReal Topology

/-- **Rescaling a shifted power integral of ladder renewal growth.**
Let $U:[0,\infty)\to[0,\infty)$ be Borel measurable and bounded on every compact
interval. These assumptions ensure measurability of the integrand and control it near
zero for each positive shift. Suppose $U(y)/y^b\to A$ as $y\to\infty$, where
$0<b<1$ and $A>0$ specify sublinear growth with positive leading coefficient.
The condition $q>1+b$ makes the tail integrable.

For every $\delta>0$, the Lebesgue integral of $U(y)/(\delta+y)^q$ over
$[0,\infty)$ is finite, and
$$
\lim_{\delta\to\infty}\delta^{q-1-b}\int_0^\infty\frac{U(y)}{(\delta+y)^q}\,dy
=A\int_0^\infty\frac{s^b}{(1+s)^q}\,ds
=A\frac{\Gamma(1+b)\Gamma(q-1-b)}{\Gamma(q)},
$$
where $\Gamma$ is Euler's gamma function. There is a single $C>0$ such that
$0\le \delta^{-b}U(\delta s)/(1+s)^q\le C(1+s)^{b-q}$ for all $\delta\ge 1$
and $s\ge 0$.

Source: S. N. Majumdar, P. Mounaix, and G. Schehr, *On the gap and time interval
between the first two maxima of long random walks*, J. Stat. Mech. (2014), no. 9,
§III.B, Eqs. (45) and (48), and §IV.A.1, Eq. (72); locations in arXiv:1405.1222v2. -/
theorem_wanted shiftedPowerIntegral_rescaling
    (b A q : ℝ) (U : ℝ≥0 → ℝ≥0)
    (_hb : 0 < b ∧ b < 1) (_hA : 0 < A) (_hq : 1 + b < q)
    (_hU_meas : Measurable U)
    (_hU_bdd : ∀ R : ℝ≥0, ∃ M : ℝ≥0, ∀ y : ℝ≥0, y ≤ R → U y ≤ M)
    (_hU_asymp : Tendsto (fun y : ℝ≥0 => (U y : ℝ) / (y : ℝ) ^ b) atTop (𝓝 A)) :
    (∀ δ : ℝ, 0 < δ →
      IntegrableOn (fun y : ℝ => (U y.toNNReal : ℝ) / (δ + y) ^ q) (Set.Ici 0)) ∧
    Tendsto
      (fun δ : ℝ => δ ^ (q - 1 - b) *
        (∫ y in Set.Ici (0 : ℝ), (U y.toNNReal : ℝ) / (δ + y) ^ q))
      atTop (𝓝 (A * (∫ s in Set.Ici (0 : ℝ), s ^ b / (1 + s) ^ q))) ∧
    A * (∫ s in Set.Ici (0 : ℝ), s ^ b / (1 + s) ^ q) =
      A * (Real.Gamma (1 + b) * Real.Gamma (q - 1 - b) / Real.Gamma q) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ δ s : ℝ, 1 ≤ δ → 0 ≤ s →
      δ ^ (-b) * (U (δ * s).toNNReal : ℝ) / (1 + s) ^ q ∈
        Set.Icc 0 (C * (1 + s) ^ (b - q)))

end WantedExt.Probability.ShiftedPowerIntegralRescalingWanted
