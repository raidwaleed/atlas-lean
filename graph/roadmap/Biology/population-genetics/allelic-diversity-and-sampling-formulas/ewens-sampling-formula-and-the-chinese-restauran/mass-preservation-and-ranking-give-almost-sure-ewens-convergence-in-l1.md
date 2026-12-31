# Mass preservation and ranking give almost sure Ewens convergence in ℓ¹

Fix $\theta>0$. In [one nested seating process](residual-restaurants-and-independent-breaks-in-the-nested-seating-process.md),
write $p^{(n)}$ for the block sizes in order of appearance divided by
$n\ge1$ and padded with zeros. Let $P_k=W_k\prod_{1\le j < k}(1-W_j)$
be their simultaneous coordinate limits, with independent
$W_k\sim\operatorname{Beta}(1,\theta)$ on the same space. Both $p^{(n)}$
and $P$ are nonnegative with total mass one almost surely.

Write $x^\downarrow$ for the nonincreasing rearrangement of a nonnegative
summable sequence, counting multiplicities and padding with zeros if
there are finitely many positive entries. Index the largest entry by one.
For $\|x\|_1=\sum_{k\ge1}|x_k|$, almost surely

$$
\|p^{(n)}-P\|_1\longrightarrow0,\qquad
\|(p^{(n)})^\downarrow-P^\downarrow\|_1\longrightarrow0.
$$

The law of $P$ is $\operatorname{GEM}(\theta)$. The law of
$P^\downarrow$ is $\operatorname{PD}(\theta)=\operatorname{PD}(0,\theta)$,
defined by ranking GEM weights, without a gamma-process assumption.

For samples specified only by the corresponding marginal laws, the
conclusions are convergence in distribution in $\ell^1$ with its norm
topology. The partition of labeled customers with the Chinese restaurant
law gives the appearance order by the least label in each block. The
Ewens law on integer partitions alone specifies only the ranked version.

## Proof sketch

For any nonnegative mass-one vectors $x^{(n)},x$ with coordinatewise
convergence, choose a finite prefix whose $x$ tail has mass below
$\varepsilon$. The prefix error tends to zero and the $x^{(n)}$ tail mass
tends to the $x$ tail mass. Splitting the $\ell^1$ norm into prefix and
tails proves $\|x^{(n)}-x\|_1\to0$.
Ranking is a contraction: for nonnegative summable $x,y$ and $t>0$ the
counts $N_x(t)=\#\{i:x_i>t\}$ are finite, and layer-cake/Tonelli gives

$$
\|x^\downarrow-y^\downarrow\|_1
 =\int_0^\infty|N_x(t)-N_y(t)|\,dt
 \le\sum_i\int_0^\infty
 |\mathbf1_{x_i>t}-\mathbf1_{y_i>t}|\,dt
 =\|x-y\|_1.
$$

Apply both to $p^{(n)},P$, with the coordinate limits and total mass one
of the [nested seating process](residual-restaurants-and-independent-breaks-in-the-nested-seating-process.md),
to obtain convergence in order of appearance and after ranking.
The GEM and PD laws are taken as given. The almost sure convergence uses
the nested coupling.

## Depends on

- [Nested frequencies and independent residual breaks](residual-restaurants-and-independent-breaks-in-the-nested-seating-process.md)
- [The GEM law](../../../../Probability/bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/gem-measure.md), [ranking with multiplicity](../../../../Probability/bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/rank-desc.md) and [the Poisson–Dirichlet law](../../../../Probability/bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/pd-measure.md)
- [Chinese restaurant marginal laws](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/crp.md) and [the Ewens sampling formula](ewens-prob.md)
- [Convergence in distribution](../../../../Probability/convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/tendsto-in-distribution.md)

## Proof depends on

- [Simultaneous coordinate convergence and total mass one](residual-restaurants-and-independent-breaks-in-the-nested-seating-process.md)
- [Scheffé's lemma](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/scheff-s-lemma/scheffe-lemma.md) for counting measure.
- [Ranking preserves total mass](../../../../Probability/bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/has-sum-rank-desc.md), [preserves nonnegativity](../../../../Probability/bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/rank-desc-nonneg.md) and [gives a nonincreasing sequence](../../../../Probability/bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/antitone-rank-desc.md).
- [Ranking preserves the threshold counts](../../../../Probability/bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/encard-lt-rank-desc.md)
- [Integrating a countable sum of nonnegative functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md)
- [Measurability of ranking](../../../../Probability/bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/measurable-rank-desc-seq.md) and [measurability of pointwise limits](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Ewens law of the block sizes](crp-map-block-sizes.md)
- [Dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md) for bounded continuous tests.

## Expansion

Separate control of the tail mass from the contraction of ranking in
$\ell^1$. The threshold counts used for the contraction are finite at
positive thresholds, not necessarily at zero.

## Sources

- [N. Berestycki, *Recent progress in coalescent theory* (2009, Definition 1.3 and Theorem 1.5)][berestycki2009coalescent] (not read; unverified), for the GEM and PD conventions. The norm convergence and ranking comparison are derived here.

[berestycki2009coalescent]: https://arxiv.org/abs/0909.3985v1
