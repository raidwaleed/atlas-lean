# Long-run expected calendar-time rate of neutral substitution

Use the [neutral infinite-sites copying model](neutral-substitution-expected-eventual-fixer-ori.md)
with constant integer size $M\ge1$. Start at time zero with finitely many
segregating sites. Count mutation births in generations $1,\ldots,T$;
let $K_T$ count those already fixed by time $T$, plus initially segregating
sites that first fix in this interval. Already fixed initial sites are not
new substitutions. Then

$$\frac{\mathbb E K_T}{T}\longrightarrow u.$$

## Proof sketch

Let $A_T$ count eventual fixers born in generations $1,\ldots,T$, and
$B_T$ count those still segregating at $T$.
Then $K_T=A_T-B_T+I_T$, where $0\le I_T\le J_0$, the finite number
of initially segregating sites, and $\mathbb E A_T=uT$.
If $\tau$ is the absorption delay of a single newly born copy and $F$
is eventual fixation, stationarity of the single-site birth law gives

$$\mathbb E B_T=u\sum_{k=0}^{T-1}\mathbb P(\tau>k\mid F)
\le u\,\mathbb E[\tau\mid F]<\infty.$$

Indeed $\mathbb P(F)=1/M$ and the geometric absorption tail from the neutral model implies
$\mathbb P(\tau>k\mid F)\le M(1-M^{-M})^k$, so
$\mathbb E[\tau\mid F]\le M^{M+1}$ suffices.
For $M=1$, every mutation is fixed at birth and the delay is zero.
The bounded expectation of the backlog proves the limit. Independence
between sites' fates is not used. A large-population diffusion estimate
of a delay near $2M$ is not assumed as an exact finite-size identity.

## Depends on

- [Neutral origination flux and finite absorption](neutral-substitution-expected-eventual-fixer-ori.md)
- [Expected value of a random variable](../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Convergence to a real limit](../../Analysis/sequences-and-series/limits-of-real-sequences/limit.md)

## Proof depends on

- [Neutral fixation at bounded, varying population sizes](origination-fixation-dynamics/mutation-rates-and-generation-time/neutral-fixation-at-bounded-varying-sizes.md)
- [Neutral Wright–Fisher transition matrix](../population-genetics/wright-fisher-markov-chain/wright-fisher.md)
- [Finite-state Markov chain with a given transition matrix](../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Law of a finite Markov chain at a fixed time](../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/absorption-probabilities-of-finite-markov-chains/measure-real-eq-mat-pow.md)
- [Additivity of the integral of integrable functions](../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Expectation of a sum of indicators](../../Probability/laws-of-large-numbers/strong-law-of-large-numbers/indicator-sums/integral-partial-sum-indicators.md)
- [Normalizing a measure on an event](../../Probability/foundations/conditional-expectation-and-conditioning/the-measure-conditioned-on-an-event/normalizing-a-measure-on-an-event.md)
- [Tail-sum formula for a random time](../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/lintegral-enat-eq-tsum.md)
- [Closed form of the discounted geometric sum](../../Analysis/sequences-and-series/convergence/discounted-geometric-sums/discounted-geometric-sum-eq.md)

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics*, University of Washington (2019 edition), <https://felsenst.github.io/pgbook/pgbook.pdf>, Section VI.5, "Rate of substitution of alleles" (prospective and retrospective arguments for rate $u$).
