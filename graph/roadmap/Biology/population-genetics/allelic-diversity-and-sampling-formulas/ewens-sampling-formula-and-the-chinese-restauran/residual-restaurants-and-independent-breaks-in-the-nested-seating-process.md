# Residual restaurants and independent breaks in the nested seating process

Fix $\theta>0$. Start with an empty partition and seat customers
$1,2,\ldots$ in one nested Chinese restaurant process. Given the entire
history through customer $n$, the next customer starts a new block with
probability $\theta/(n+\theta)$ or joins a particular block of size $m$
with probability $m/(n+\theta)$. Earlier assignments do not change.

Number the blocks from one in order of appearance. Write $N_{n,k}$ for
the size of block $k$ after $n\ge1$ arrivals, zero before it appears. Set

$$
p^{(n)}_k=\frac{N_{n,k}}{n},\qquad
R_{n,k}=n-\sum_{1\le j < k}N_{n,j}.
$$

On this probability space there are independent random variables
$W_k\sim\operatorname{Beta}(1,\theta)$ for $k\ge1$. Almost surely,
simultaneously for every $k\ge1$,

$$
R_{n,k}\longrightarrow\infty,\qquad
\frac{N_{n,k}}{R_{n,k}}\longrightarrow W_k,\qquad
p^{(n)}_k\longrightarrow P_k=W_k\prod_{1\le j < k}(1-W_j).
$$

The ratio is taken only once $R_{n,k}>0$. The empty product is one.
Thus $W_k$ measures the fraction of the remaining mass, not the fraction
of the whole sample. The sequence $P=(P_k)_{k\ge1}$ has the
$\operatorname{GEM}(\theta)$ law and $\sum_{k\ge1}P_k=1$ almost surely.
Index $k$ here corresponds to index $k-1$ in the zero-based convention.

## Proof sketch

Separate each seating decision into first-block membership and, when it
is outside that block, a decision in the residual restaurant. Write
$J_n=N_{n,1}$ for the size of the first block after $n$ arrivals.
The outside probability is $(n-J_n+\theta)/(n+\theta)$; conditional on
being outside, a new residual block has probability
$\theta/(n-J_n+\theta)$ and an existing residual block of size $m$ has
probability $m/(n-J_n+\theta)$.
Independent uniform streams therefore realize the membership urn and an
independent residual Chinese restaurant process. Its number of customers,
$n-J_n=R_{n,2}$, tends to infinity because the first-block limit is
strictly less than one almost surely.
Repeat the construction in the residual restaurant. Induction gives
independent Beta breaks and coordinatewise convergence, simultaneously
for all coordinates by a countable intersection of probability-one events.
The residual stick $\prod_{1\le j\le k}(1-W_j)$ has expectation
$(\theta/(1+\theta))^k\to0$, so the linked criterion for total mass one
applies. The GEM law and the fact that GEM weights sum to one almost
surely are taken as given.

## Depends on

- [Chinese restaurant marginal laws](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/crp.md) and [one-step transition](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/crp-step.md)
- [Seating probabilities](../../../../Probability/bayesian-statistics/blackwell-macqueen-urn/seat-weight.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md) and [the Beta distribution](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/beta-measure.md)
- [Stick-breaking weights](../../../../Probability/bayesian-statistics/dirichlet-process/stick-weight.md) and [the GEM law](../../../../Probability/bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/gem-measure.md)

## Proof depends on

- [First-block frequency and its Beta limit](size-biased-allele-frequency-in-an-ewens-sample.md)
- [Product probability measures](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/infinite-pi.md) and [independence of product coordinates](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-infinite-pi.md)
- [Equality of process laws from finite-dimensional distributions](../../../../Probability/stochastic-processes/finite-dimensional-marginals-determine-the-proce/testing-equality-on-finite-time-sets.md)
- [Measurability of pointwise limits](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Mean of the Beta law](../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/beta-distribution/integral-id-beta-measure.md)
- [Stick-breaking process](../../../../Probability/bayesian-statistics/dirichlet-process/stick-breaking-process.md) and [the criterion for total mass one](../../../../Probability/bayesian-statistics/dirichlet-process/ae-has-sum-weight.md)
- [Nonnegativity and total mass one under GEM](../../../../Probability/bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/ae-has-sum-gem-measure.md), for the mass assertion once the limit law is identified.

## Expansion

Separate first-block membership from the seating of the remaining
customers in their own arrival order. The joint law must account for
independence of the breaks and divergence of each residual sample size.

## Sources

- [N. Berestycki, *Recent progress in coalescent theory* (2009, Definition 1.3 and Theorem 1.5)][berestycki2009coalescent] (not read; unverified), for the seating and frequency conventions. The residual construction and joint limits are derived here.

[berestycki2009coalescent]: https://arxiv.org/abs/0909.3985v1
