/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenModel
import MathlibExt.Probability.BerryEsseenConstant
import MathlibExt.Probability.BerryEsseenConstantXiaoLi2026UnverifiedUpperBoundHolds
import MathlibExt.Probability.BerryEsseenStructuralBound.Internal.Certificate
import Mathlib.Tactic.Linarith

/-!
# The structural Berry–Esseen bound of Korolev and Shevtsova

For every standardized law `μ` with third absolute moment `β₃` and every positive integer `n`, the
Kolmogorov distance between the law of the normalized sum of `n` independent copies and the standard
normal law is at most `0.34445 * (β₃ + 0.489) / √n`.

## Main definitions

* `BerryEsseenWanted.korolevShevtsova2009Structural`: the proposition that this bound holds.

## Main results

* `BerryEsseenWanted.korolevShevtsova2009Structural_holds`: this proposition is true.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory BerryEsseenModel BerryEsseenConstant

namespace BerryEsseenWanted

/-- **Statement of the Korolev–Shevtsova structural Berry–Esseen bound.** For a probability
measure $\mu$ on $\mathbb{R}$ and an integer $n \ge 1$, let $F_n$ be the distribution function of
$(X_1 + \dots + X_n)/\sqrt{n}$ for independent random variables $X_1, X_2, \dots$ each with law
$\mu$, let $\Delta_n(\mu) = \sup_{x \in \mathbb{R}} |F_n(x) - \Phi(x)|$, where $\Phi$ is the
standard normal distribution function, and let $\beta_3(\mu) = \int |x|^3 \, d\mu$. This is the
proposition that for every probability measure $\mu$ on $\mathbb{R}$ with mean $0$, variance $1$
and finite third absolute moment and every integer $n \ge 1$,
$$\Delta_n(\mu) \le \frac{0.34445\,(\beta_3(\mu) + 0.489)}{\sqrt{n}}.$$

Source: catalogue C19a, KS2009 upper-row comment, and the exact retained
Shevtsova2011 quotation at lines 141-148. The additive offset is 0.489, not 0.429. -/
def korolevShevtsova2009Structural : Prop :=
  ∀ μ : Measure ℝ, IsStandardizedLaw μ → ∀ n : ℕ+,
    kolmogorovError μ n ≤ (34445 / 100000 : ℝ) *
      (thirdMoment μ + 489 / 1000) / Real.sqrt (n.1 : ℝ)

/-- **Korolev–Shevtsova structural Berry–Esseen bound.** For a probability measure $\mu$ on
$\mathbb{R}$ and an integer $n \ge 1$, let $F_n$ be the distribution function of
$(X_1 + \dots + X_n)/\sqrt{n}$ for independent random variables $X_1, X_2, \dots$ each with law
$\mu$, let $\Delta_n(\mu) = \sup_{x \in \mathbb{R}} |F_n(x) - \Phi(x)|$, where $\Phi$ is the
standard normal distribution function, and let $\beta_3(\mu) = \int |x|^3 \, d\mu$. Then for every
probability measure $\mu$ on $\mathbb{R}$ with mean $0$, variance $1$ and finite third absolute
moment and every integer $n \ge 1$,
$$\Delta_n(\mu) \le \frac{0.34445\,(\beta_3(\mu) + 0.489)}{\sqrt{n}}.$$

Source: catalogue C19a, KS2009 structural comment; retained 2011 equation. -/
theorem korolevShevtsova2009Structural_holds : korolevShevtsova2009Structural := by
  intro μ hμ n
  rcases le_total (thirdMoment μ) (443 / 250) with hβ | hβ
  · refine ((isAdmissible_iff_value_le _).2 xiaoLi2026UnverifiedUpperBound_holds μ hμ n).trans
      (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    linarith
  · exact (error_le_iff μ n _).2
      (StructuralBound.Internal.cdf_error_le_of_thirdMoment_ge hμ hβ n)

end BerryEsseenWanted
