# Simultaneous conditional increment tests for stopped continuous paths

Let $E$ be Polish and $A$ a set of pairs of bounded real Borel functions on $E$. Let $X$ solve the $(A,\mu)$ martingale problem on a filtered probability space $(\Omega,\mathcal F,(\mathcal F_t),\mathbb P)$ with continuous paths. Take a countable bounded-pointwise core $\mathcal G=\{(f_k,g_k)\}\subseteq A$ with every $f_k$ continuous. Each $g_k$ need only be Borel and bounded.

Let $\tau$ be an almost surely finite stopping time. Put $W=C([0,\infty),E)$ with the topology of uniform convergence on compact intervals. Write $Y_t=X_{\tau+t}$ for the shifted path and $Z_t(w)=w(t)$ for the coordinate on $W$. On $\{\tau=\infty\}$ use a fixed constant path for $Y$ and its initial point for $X_\tau$.

For each rational $u\ge0$ fix a countable algebra over $\mathbb Q$ of bounded continuous cylinder functions $H$ of the coordinates at rational times in $[0,u]$. Require that it contain $1$ and generate the past $\mathcal H_u=\sigma(Z_r:0\le r\le u)$. Time zero is included.

A regular conditional distribution $P_\omega$ of $Y$ given $\mathcal F_\tau$ exists. For any such version there is one set of full $\mathbb P$-measure on which $P_\omega$ is a probability law,

$$
P_\omega(Z_0=X_\tau(\omega))=1,
$$

and simultaneously for every core pair, all rational $0\le u < v$ and every $H$ in the chosen algebra at $u$,

$$
\mathbb E_{P_\omega}\!\left[H\left(f_k(Z_v)-f_k(Z_u)-\int_u^v g_k(Z_r)\,dr\right)\right]=0.
$$

The inclusion $\mathcal G\subseteq A$ may be replaced by the explicit assumption that $X$ satisfies the martingale identities for all core pairs. Approximation of $A$ by the core alone does not impose these identities on $X$.

## Depends on

- [Martingale problems](martingale-problems-generic-definition.md)
- [Countable bounded-pointwise cores](countable-bounded-pointwise-graph-core-for-marti.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Regular conditional distribution in kernel form](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md), conditioning on the identity into $(\Omega,\mathcal F_\tau)$.
- [Regular conditional distribution as a measure-valued family](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md)

## Proof depends on

- [Strong progressivity of continuous adapted processes](strong-progressivity-from-continuous-paths.md)
- [Measurability of a nonnegative parameter integral](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/measurability-of-a-nonnegative-parameter-integral.md)
- [Existence of regular conditional distributions given a sub-σ-algebra](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution-2.md)
- [Optional stopping theorem in continuous time](../../martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md), for bounded stopping times.
- [Integrals of conditional expectations over conditioning events](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

The simultaneous increment tests are derived here. The references give context for conditioning and martingale problems.

- D. W. Stroock and S. R. S. Varadhan, [*Multidimensional Diffusion Processes*](https://books.google.com/books?id=vKC1BwAAQBAJ), Grundlehren 233, Springer (1979), on conditioning at stopping times (not read; unverified).
- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658), Wiley (1986), Ch. 4 (not read; unverified).
