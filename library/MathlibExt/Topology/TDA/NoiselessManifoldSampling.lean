/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.LeftRightLim

/-!
# Noiseless manifold sampling conditions

The conditions on an independent sample `X₁, …, Xₙ` that describe noiseless sampling from a manifold
in the work of B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan and A. Singh on
confidence sets for persistence diagrams. The common law `P` of the sample is a Borel probability
measure on `ℝ^D`. Its support is a compact embedded manifold without boundary, of a given dimension
`d ≥ 1` and of positive reach. The mass that `P` gives to a small ball centred on the support,
divided by the `d`-th power of the diameter of the ball, is a regular function of the diameter and
stays away from zero.

* `HasPositiveReach M`: close enough to `M`, the nearest point of `M` is unique.
* `localMassRatio P d x`: the ratio `ρ_x(t) = P (closedBall x (t / 2)) / t ^ d`.
* `infLocalMassRatio P d`: the infimum `ρ_*(t)` of `ρ_x(t)` over the support of `P`.
* `localMassLimit P d`: the limit `ρ` of `ρ_*(t)` as `t` decreases to zero.
* `LocalMassRegular P d`: the local mass regularity condition.
* `NoiselessManifoldSamplingConditions d P μ X`: all the conditions on the sample together, the
  positive mass condition `0 < ρ` included.

## Conventions

* The values of `ρ_x` and `ρ_*` at zero are right limits, `Function.rightLim`. Where there is no
  finite limit, `Function.rightLim` keeps the value of the quotient at `t = 0`, which is zero for
  `d ≥ 1`. If `ρ_x` has no finite limit at zero, then `ρ_x` is not continuous there. If `ρ_*` has no
  finite limit at zero, then `ρ = 0` for `d ≥ 1`, so `ρ` is not positive.
* The derivatives of `ρ_x` and `ρ_*` are those of functions on `[0, ∞)`: the right derivative at
  zero, and the usual derivative at `t > 0`. A bound on a derivative includes that the derivative
  exists. This is said separately in Lean, where the derivative of a function that has none is zero.
* The derivatives are asked to exist and to be bounded on a closed interval `[0, t₀]`. Asking this
  on `[0, t₀)` for some `t₀ > 0` is the same condition, as `t₀` can be made smaller.

## References

* [B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, *Confidence sets
  for persistence diagrams* (§3, pp. 8–9)][fasy2014confidencereprint]
-/

@[expose] public section

open MeasureTheory Metric ProbabilityTheory Set
open scoped Manifold

namespace MathlibExt.Topology.TDA

/-- **Positive reach.** A subset $M$ of a pseudometric space has positive reach when, at
sufficiently small distance from $M$, the nearest point in $M$ is unique: there is $\varepsilon > 0$
such that every point $x$ at distance less than $\varepsilon$ from $M$ has exactly one nearest point
in $M$, that is, exactly one $y \in M$ whose distance from $x$ is the distance from $x$ to $M$. The
empty set has positive reach, since no point is close to it.

Source: [B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, *Confidence
sets for persistence diagrams* (§3, A1, p. 9)][fasy2014confidencereprint]. -/
def HasPositiveReach {E : Type*} [PseudoMetricSpace E] (M : Set E) : Prop :=
  ∃ ε > 0, ∀ x ∈ thickening ε M, ∃! y, y ∈ M ∧ dist x y = infDist x M

section LocalMass

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (P : Measure E) (d : ℕ)

/-- **Local mass ratio.** Let $P$ be a measure on a pseudometric space, $d$ a natural number and
$x$ a point. For $t > 0$ the local mass ratio at $x$ is

$$\rho_x(t) = \frac{P(\overline B(x, t/2))}{t^d},$$

where $\overline B(x, t/2)$ is the closed ball of radius $t/2$ about $x$. Its value at $t = 0$ is
the right limit $\rho_x(0) = \lim_{t \downarrow 0} \rho_x(t)$. By convention $\rho_x(0) = 0$ if this
limit does not exist and $d \ge 1$, a ball of infinite mass counts as $0$, and $\rho_x(t) = 0$ for
$t < 0$.

Source: [B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, *Confidence
sets for persistence diagrams* (§3, (6)–(8), pp. 8–9)][fasy2014confidencereprint]. -/
noncomputable def localMassRatio (x : E) (t : ℝ) : ℝ :=
  if t = 0 then Function.rightLim (fun s => P.real (closedBall x (s / 2)) / s ^ d) 0
  else P.real (closedBall x (t / 2)) / t ^ d

/-- **Limit of the infimum of the local mass ratios.** Let $P$ be a measure on a pseudometric space
and $d$ a natural number. Let $M$ be the support of $P$, the set of the points all of whose
neighbourhoods have positive mass. This is the number

$$\rho = \lim_{t \downarrow 0} \inf_{x \in M} \frac{P(\overline B(x, t/2))}{t^d},$$

where $\overline B(x, t/2)$ is the closed ball of radius $t/2$ about $x$. By convention $\rho = 0$
if the limit does not exist and $d \ge 1$, a ball of infinite mass counts as $0$, and the infimum is
$0$ if $M$ is empty.

Source: [B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, *Confidence
sets for persistence diagrams* (§3, (6)–(8), pp. 8–9)][fasy2014confidencereprint]. -/
noncomputable def localMassLimit : ℝ :=
  Function.rightLim (fun s => ⨅ x : P.support, P.real (closedBall (x : E) (s / 2)) / s ^ d) 0

/-- **Infimum of the local mass ratios.** Let $P$ be a measure on a pseudometric space and $d$ a
natural number. Let $M$ be the support of $P$, the set of the points all of whose neighbourhoods
have positive mass. For $t > 0$ this is the infimum

$$\rho_*(t) = \inf_{x \in M} \rho_x(t)$$

of the local mass ratios $\rho_x(t) = P(\overline B(x, t/2)) / t^d$ at the points of $M$. Its value
at $t = 0$ is the right limit $\rho_*(0) = \lim_{t \downarrow 0} \rho_*(t)$, also written $\rho$. By
convention $\rho_*(0) = 0$ if this limit does not exist and $d \ge 1$, a ball of infinite mass
counts as $0$, the infimum is $0$ if $M$ is empty, and $\rho_*(t) = 0$ for $t < 0$.

Source: [B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, *Confidence
sets for persistence diagrams* (§3, (6)–(8), pp. 8–9)][fasy2014confidencereprint]. -/
noncomputable def infLocalMassRatio (t : ℝ) : ℝ :=
  if t = 0 then localMassLimit P d else ⨅ x : P.support, localMassRatio P d x t

/-- **Local mass regularity condition.** Let $P$ be a measure on a pseudometric space, with support
$M$, and let $d$ be a natural number. For $x \in M$ let $\rho_x(t) = P(\overline B(x, t/2)) / t^d$
be the local mass ratio at $x$, and let $\rho_*(t) = \inf_{x \in M} \rho_x(t)$, both for $t > 0$ and
with their right limits as values at $t = 0$. The condition asks the following:

* for each $x \in M$, the function $\rho_x$ is bounded and continuous on $[0, \infty)$;
* there are $t_0 > 0$ and real numbers $C_1, C_2$ such that, at every $t \in [0, t_0]$, the function
  $\rho_*$ and all the functions $\rho_x$ with $x \in M$ are differentiable, with
  $|\rho_x'(t)| \le C_1$ and $|\rho_*'(t)| \le C_2$. The numbers $t_0$ and $C_1$ are the same for
  all $x \in M$. At $t = 0$ differentiability and the derivative are from the right.

The source also asks the derivative of $\rho_x$ to be bounded away from zero near zero. That
requirement is left out here. The uniform law on the unit circle does not meet it, as
$\rho_x'(t) \to 0$ for $t \downarrow 0$ there.

Source: [B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, *Confidence
sets for persistence diagrams* (§3, A2, p. 9)][fasy2014confidencereprint]. -/
structure LocalMassRegular : Prop where
  /-- Each local mass ratio is bounded. -/
  isBounded : ∀ x ∈ P.support, Bornology.IsBounded (localMassRatio P d x '' Ici 0)
  /-- Each local mass ratio is continuous. -/
  continuousOn : ∀ x ∈ P.support, ContinuousOn (localMassRatio P d x) (Ici 0)
  /-- Near zero the local mass ratios, and their infimum, have uniformly bounded derivatives. -/
  exists_deriv_bounds : ∃ t₀ > 0, ∃ C₁ C₂ : ℝ,
    (∀ x ∈ P.support, ∀ t ∈ Icc 0 t₀,
      DifferentiableWithinAt ℝ (localMassRatio P d x) (Ici 0) t ∧
        |derivWithin (localMassRatio P d x) (Ici 0) t| ≤ C₁) ∧
    ∀ t ∈ Icc 0 t₀,
      DifferentiableWithinAt ℝ (infLocalMassRatio P d) (Ici 0) t ∧
        |derivWithin (infLocalMassRatio P d) (Ici 0) t| ≤ C₂

end LocalMass

/-- **Noiseless manifold sampling conditions.** Let $P$ be a Borel measure on $\mathbb R^D$ with
support $M$, let $d$ be a natural number, and let $X_1, \ldots, X_n$, with $n \ge 0$, be functions
with values in $\mathbb R^D$ on a measurable space with a measure $\mu$. The conditions are the
following:

* $P$ is a probability measure, and $X_1, \ldots, X_n$ are independent under $\mu$ with common law
  $P$. This makes $\mu$ a probability measure too. The $X_i$ need to be measurable only up to a null
  set;
* $d \ge 1$, and $M$ is a compact embedded manifold of dimension $d$ without boundary: with the
  topology of $\mathbb R^D$ it is a $C^1$ manifold without boundary, with charts in $\mathbb R^d$,
  and its inclusion in $\mathbb R^D$ is a $C^1$ embedding;
* $M$ has positive reach: at sufficiently small distance from $M$ the nearest point in $M$ is
  unique;
* the local mass regularity condition: the local mass ratios
  $\rho_x(t) = P(\overline B(x, t/2)) / t^d$ of the points $x \in M$, with closed Euclidean balls,
  are bounded and continuous in $t \ge 0$, and on an interval $[0, t_0]$ with $t_0 > 0$ they and
  their infimum $\rho_*(t) = \inf_{x \in M} \rho_x(t)$ are differentiable, with
  $|\rho_x'(t)| \le C_1$ for all $x \in M$ and $|\rho_*'(t)| \le C_2$ for some constants $C_1, C_2$.
  The values at $t = 0$ are right limits, and the derivatives there are right derivatives;
* the positive mass condition: $\rho > 0$, where $\rho = \lim_{t \downarrow 0} \rho_*(t)$.

No smoothness beyond $C^1$ is asked of $M$. The source also asks the derivative of $\rho_x$ to be
bounded away from zero near zero. That requirement is left out here, as the uniform law on the unit
circle does not meet it.

Source: [B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, *Confidence
sets for persistence diagrams* (notation and (1)–(2), p. 4; §3, (6)–(8), A1 and A2, pp. 8–9; the
positivity hypothesis of Theorem 3, p. 11)][fasy2014confidencereprint]. -/
structure NoiselessManifoldSamplingConditions {Ω : Type*} [MeasurableSpace Ω] {n D : ℕ} (d : ℕ)
    (P : Measure (EuclideanSpace ℝ (Fin D))) (μ : Measure Ω)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin D)) : Prop where
  /-- The law `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- Every observation has law `P`. -/
  hasLaw : ∀ i, HasLaw (X i) P μ
  /-- The observations are independent. -/
  iIndepFun : iIndepFun X μ
  /-- The dimension is at least one. -/
  one_le_dim : 1 ≤ d
  /-- The support is compact. -/
  isCompact_support : IsCompact P.support
  /-- The support is an embedded manifold of dimension `d` without boundary. -/
  exists_chartedSpace_support :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) P.support,
      IsManifold (𝓡 d) 1 P.support ∧ BoundarylessManifold (𝓡 d) P.support ∧
        Manifold.IsSmoothEmbedding (𝓡 d) (𝓡 D) 1
          (Subtype.val : P.support → EuclideanSpace ℝ (Fin D))
  /-- The support has positive reach. -/
  hasPositiveReach_support : HasPositiveReach P.support
  /-- The local mass regularity condition. -/
  localMassRegular : LocalMassRegular P d
  /-- The positive mass condition. -/
  localMassLimit_pos : 0 < localMassLimit P d

end MathlibExt.Topology.TDA
