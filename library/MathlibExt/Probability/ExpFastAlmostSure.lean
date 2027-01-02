/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Exponentially fast almost sure decay

A family $(V_t)_{t \in T}$ of random elements of a real normed vector space on a probability space
tends to zero exponentially fast almost surely when one real number $\gamma > 1$, the same for every
sample point, makes $\gamma^t \|V_t\|$ tend to zero as $t \to +\infty$ at almost every point. The
index set is preordered and carries real powers $\gamma^t$, as $\{0, 1, \ldots\}$ and $\mathbb Z$
do.

## Main definition

* `MathlibExt.Probability.TendstoZeroExpFastAE`: exponentially fast almost sure decay to zero.

## References

* [D. Straumann and T. Mikosch, *Quasi-maximum-likelihood estimation in conditionally
  heteroscedastic time series: A stochastic recurrence equations approach* (§2.1, p. 5, definition
  immediately before Lemma 2.1)][straumann2007qmlev1] (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Probability

open MeasureTheory Filter Topology

/-- **Exponentially fast almost sure decay.** Let $(V_t)_{t \in T}$ be random elements of a normed
vector space $E$ on a common probability space $(\Omega, \mu)$, with $T = \{0, 1, \ldots\}$ or
$T = \mathbb Z$. The sequence tends to zero **exponentially fast almost surely** as $t \to +\infty$
if there exists a real number $\gamma > 1$ such that

$$
\gamma^t \|V_t\| \longrightarrow 0 \quad \text{almost surely}.
$$

The number $\gamma$ is chosen independently of the sample point.

The hypothesis that $\mu$ is a probability measure is the page's assumption; the formula does not
use it. The hypothesis that each $V_t$ is measurable, for the Borel $\sigma$-algebra on $E$, is the
page's assumption; the formula does not use it. The hypothesis that $E$ is a normed vector space,
here over $\mathbb R$, is the page's assumption; the formula uses only its norm. Allowing any
preordered index type with real powers $\gamma^t$ in place of $\{0, 1, \ldots\}$ and $\mathbb Z$
is introduced here; the ranges above are the intended ones.

Source: as defined on the repository page
`graph/roadmap/Probability/laws-of-large-numbers/exponentially-fast-almost-sure-decay.md`,
which credits [D. Straumann and T. Mikosch, *Quasi-maximum-likelihood estimation in conditionally
heteroscedastic time series: A stochastic recurrence equations approach* (§2.1, p. 5, definition
immediately before Lemma 2.1)][straumann2007qmlev1] (not read; unverified). -/
@[nolint unusedArguments]
def TendstoZeroExpFastAE {Ω E T : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [Preorder T] [HPow ℝ T ℝ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (V : T → Ω → E) (_hV : ∀ t, Measurable (V t)) :
    Prop :=
  ∃ γ : ℝ, 1 < γ ∧ ∀ᵐ ω ∂μ, Tendsto (fun t ↦ γ ^ t * ‖V t ω‖) atTop (𝓝 0)

end MathlibExt.Probability
