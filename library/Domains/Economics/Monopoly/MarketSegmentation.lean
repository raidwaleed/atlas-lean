/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Segmentations of a monopoly market with finitely many values

A monopolist sells a good to consumers whose values for it take finitely many levels. The aggregate
market is divided into finitely many segments, and the monopolist sets a price in each segment,
possibly at random.

## Main definition

* `Segmentation`: the segmentations of an aggregate market. Its docstring also describes the
  revenues, the optimal prices, the pricing strategies, the surpluses and the extremal markets.

## Implementation notes

The values are indexed by `Fin K`, so that `0` is the index of the lowest value. The auxiliary
definitions have no docstrings.

## References

* D. Bergemann, B. Brooks and S. Morris, *The limits of price discrimination*,
  American Economic Review 105(3) (2015), 921–957, Sections I and II (not read; unverified).
-/

@[expose] public section

namespace Domains.Economics.MarketSegmentation

open Finset

variable {K : ℕ}

-- `x` is a market: `x k` is the proportion of consumers with the value of index `k`.
def IsMarket (x : Fin K → ℝ) : Prop := (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1

-- The values `0 < v_1 < … < v_K` of the consumers.
structure Values (K : ℕ) where
  v : Fin K → ℝ
  pos : ∀ i, 0 < v i
  strictMono : StrictMono v

/-- **Segmentations of a monopoly market with finitely many values.** A monopolist with zero
marginal cost sells a good to a unit mass of consumers, each of whom demands one unit. A consumer's
value for the good is one of $K$ numbers $0 < v_1 < \dots < v_K$ (`Values`). A market is a vector
$x \in \mathbb{R}^K$ with $x_k \ge 0$ for all $k$ and $\sum_k x_k = 1$ (`IsMarket`), where $x_k$ is
the proportion of consumers with value $v_k$; its support is $\operatorname{supp}(x) = \{k : x_k >
0\}$. The revenue of the price $v_i$ is $R_i(x) = v_i \sum_{j \ge i} x_j$ (`Values.revenue`). The
price $v_k$ is optimal for the market $x$ if $R_k(x) \ge R_i(x)$ for all $i$, and $X_k$ is the set
of the markets for which $v_k$ is optimal (`Values.optimalMarkets`).

Let $x^*$ be a market, the aggregate market. A segmentation of $x^*$ is a probability distribution
$\sigma$ with finite support on the set of markets such that

$$\sum_{x \in \operatorname{supp}(\sigma)} \sigma(x)\, x = x^*;$$

$\sigma(x)$ is the proportion of the population in the segment $x$.

A pricing strategy for $\sigma$ assigns to each $x \in \operatorname{supp}(\sigma)$ a probability
vector $\phi(x)$, where $\phi_k(x)$ is the probability of charging $v_k$ in the segment $x$. It is
optimal if $\phi_k(x) > 0$ implies $x \in X_k$ (`Values.IsOptimalPricing`). Its consumer surplus,
producer surplus and output are

$$U(\sigma, \phi) = \sum_{x \in \operatorname{supp}(\sigma)} \sigma(x)
  \sum_k \sum_{j \ge k} \phi_k(x)\, x_j (v_j - v_k), \qquad
\Pi(\sigma, \phi) = \sum_{x \in \operatorname{supp}(\sigma)} \sigma(x) \sum_k \phi_k(x) R_k(x),$$

$$Q(\sigma, \phi) = \sum_{x \in \operatorname{supp}(\sigma)} \sigma(x)
  \sum_k \sum_{j \ge k} \phi_k(x)\, x_j$$

(`Values.consumerSurplus`, `Values.producerSurplus`, `Segmentation.output`).

Let $v_{i^*}$ be optimal for $x^*$; it is the uniform price. The maximum feasible surplus, the
uniform-price producer surplus and the uniform-price consumer surplus are

$$w^* = \sum_j x_j^* v_j, \qquad \pi^* = R_{i^*}(x^*) = \max_i R_i(x^*), \qquad
u^* = \sum_{j \ge i^*} x_j^* (v_j - v_{i^*})$$

(`Values.maxSurplus`, `Values.revenue`, `Values.uniformConsumerSurplus`).

For a nonempty set $S \subseteq \{1, \dots, K\}$ and $i \in S$ with $i \ne \max S$, let $\mu(i, S)$
be the least element of $S$ greater than $i$. The extremal market $x^S$ (`Values.extremalMarket`)
has the entries $x^S_i = v_{\min S} / v_{\max S}$ for $i = \max S$,
$x^S_i = v_{\min S} (1 / v_i - 1 / v_{\mu(i, S)})$ for the other $i \in S$, and $x^S_i = 0$ for
$i \notin S$. A segmentation of $x^*$ is extremal if every market in its support is $x^S$ for some
$S$ that contains $i^*$ (`Values.IsExtremal`). In a segment $x$, the minimum pricing rule charges
$v_{\min \operatorname{supp}(x)}$ and the maximum pricing rule charges
$v_{\max \operatorname{supp}(x)}$, each with probability one (`minimumPricing`, `maximumPricing`).

Source: [D. Bergemann, B. Brooks and S. Morris, *The limits of price discrimination* (Sections I,
IIA, IIB and IID)](https://doi.org/10.1257/aer.20130848) (not read; unverified). -/
@[ext]
structure Segmentation (aggregate : Fin K → ℝ) where
  weight : (Fin K → ℝ) →₀ ℝ
  weight_nonneg : ∀ x, 0 ≤ weight x
  sum_weight : weight.sum (fun _ s => s) = 1
  isMarket : ∀ x ∈ weight.support, IsMarket x
  mean : weight.sum (fun x s => s • x) = aggregate

-- The fields are described in the docstring of `Segmentation`.
attribute [nolint docBlame] Segmentation.weight

namespace Segmentation

variable {aggregate : Fin K → ℝ} (σ : Segmentation aggregate)

-- `φ` is a pricing strategy for `σ`: for each segment, a probability vector over the prices.
def IsPricingStrategy (φ : (Fin K → ℝ) → Fin K → ℝ) : Prop :=
  ∀ x ∈ σ.weight.support, (∀ k, 0 ≤ φ x k) ∧ ∑ k, φ x k = 1

-- The output `Q(σ, φ)`.
def output (φ : (Fin K → ℝ) → Fin K → ℝ) : ℝ :=
  σ.weight.sum fun x s => s * ∑ k, ∑ j ∈ Ici k, φ x k * x j

end Segmentation

namespace Values

variable (M : Values K)

-- The revenue `R_i(x)` of the price `v_i` in the market `x`.
def revenue (x : Fin K → ℝ) (i : Fin K) : ℝ := M.v i * ∑ j ∈ Ici i, x j

-- The set `X_k` of the markets for which the price `v_k` is optimal.
def optimalMarkets (k : Fin K) : Set (Fin K → ℝ) :=
  {x | IsMarket x ∧ ∀ i, M.revenue x i ≤ M.revenue x k}

-- The maximum feasible surplus `w*` of the aggregate market `x`.
def maxSurplus (x : Fin K → ℝ) : ℝ := ∑ j, x j * M.v j

-- The consumer surplus `u*` of the aggregate market `x` at the uniform price `v_i`.
def uniformConsumerSurplus (x : Fin K → ℝ) (i : Fin K) : ℝ := ∑ j ∈ Ici i, x j * (M.v j - M.v i)

-- The least element `μ(i, S)` of `S` greater than `i`, and `i` if there is none.
def nextIn (S : Finset (Fin K)) (i : Fin K) : Fin K :=
  if h : (S.filter (i < ·)).Nonempty then (S.filter (i < ·)).min' h else i

-- The extremal market `x^S`.
noncomputable def extremalMarket (S : Finset (Fin K)) (hS : S.Nonempty) (i : Fin K) : ℝ :=
  if i ∈ S then
    if i = S.max' hS then M.v (S.min' hS) / M.v (S.max' hS)
    else M.v (S.min' hS) * (1 / M.v i - 1 / M.v (nextIn S i))
  else 0

variable {aggregate : Fin K → ℝ} (σ : Segmentation aggregate)

-- `φ` is an optimal pricing strategy for `σ`.
def IsOptimalPricing (φ : (Fin K → ℝ) → Fin K → ℝ) : Prop :=
  σ.IsPricingStrategy φ ∧ ∀ x ∈ σ.weight.support, ∀ k, 0 < φ x k → x ∈ M.optimalMarkets k

-- The consumer surplus `U(σ, φ)`.
def consumerSurplus (φ : (Fin K → ℝ) → Fin K → ℝ) : ℝ :=
  σ.weight.sum fun x s => s * ∑ k, ∑ j ∈ Ici k, φ x k * x j * (M.v j - M.v k)

-- The producer surplus `Π(σ, φ)`.
def producerSurplus (φ : (Fin K → ℝ) → Fin K → ℝ) : ℝ :=
  σ.weight.sum fun x s => s * ∑ k, φ x k * M.revenue x k

-- `σ` is extremal, for the uniform price `v_i`.
def IsExtremal (i : Fin K) : Prop :=
  ∀ x ∈ σ.weight.support, ∃ S, ∃ hS : S.Nonempty, i ∈ S ∧ x = M.extremalMarket S hS

end Values

open Classical in
-- The minimum pricing rule: in the market `x` it charges the lowest value in the support of `x`.
noncomputable def minimumPricing (x : Fin K → ℝ) (k : Fin K) : ℝ :=
  if IsLeast {j | 0 < x j} k then 1 else 0

open Classical in
-- The maximum pricing rule: in the market `x` it charges the highest value in the support of `x`.
noncomputable def maximumPricing (x : Fin K → ℝ) (k : Fin K) : ℝ :=
  if IsGreatest {j | 0 < x j} k then 1 else 0

end Domains.Economics.MarketSegmentation
