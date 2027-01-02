# From a countable stopped-path test family to the full martingale problem

Let $E$ be Polish and $A$ a set of pairs of bounded Borel functions $E\to\mathbb R$. Suppose $\mathcal G=\{(f_k,g_k)\}\subseteq A$ is countable, every $f_k$ is continuous, and each $(f,g)\in A$ is a pointwise limit of a sequence in $\mathcal G$ uniformly bounded in both coordinates. The bound may depend on $(f,g)$.

Let $X$ solve the $(A,\mu)$ martingale problem with respect to $(\mathcal F_t)$ with continuous paths, and let $\tau$ be an almost surely finite stopping time. Let $P_\omega$ be any regular conditional law of $(X_{\tau+t})_{t\ge0}$ on $W=C([0,\infty),E)$ given $\mathcal F_\tau$. Use the topology of uniform convergence on compact time intervals. On the null event $\{\tau=\infty\}$ take the shifted path to be constant at a fixed point of $E$.

For $\mathbb P$-almost every $\omega$, the coordinate process $Z$ under $P_\omega$ solves the $(A,\delta_{X_\tau(\omega)})$ martingale problem in its natural filtration $\mathcal H_s=\sigma(Z_r:0\le r\le s)$. On the same set of conditioning points, $Z_0=X_\tau(\omega)$ almost surely under $P_\omega$, and for every $(f,g)\in A$,

$$
M_t^{f,g}=f(Z_t)-f(Z_0)-\int_0^t g(Z_r)\,dr,\qquad t\ge0,
$$

is a martingale under $P_\omega$ for all real times. The functions $f$ outside the core need not be continuous. It suffices in place of $\mathcal G\subseteq A$ to assume explicitly that $X$ satisfies the core martingale identities.

For real Brownian motion and an almost surely finite hitting time of a fixed point, this gives the shifted tests $(f,f''/2)$ for $f\in C_c^2(\mathbb R)$, starting at the point hit. The result concerns continuous paths only. It asserts neither uniqueness in law nor the strong Markov property.

## Depends on

- [Martingale problems](martingale-problems-generic-definition.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Regular conditional distribution as a measure-valued family](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md)

## Proof depends on

- [Simultaneous conditional increment tests for stopped continuous paths](simultaneous-conditional-increment-tests-for-stopped-continuous-paths.md)
- [Monotone class theorem](../../../MeasureTheory/measurable-spaces/monotone-class-theorem/generate-monotone-class-eq.md), for the past at a rational time.
- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [A countable bounded-pointwise core suffices for the full graph](countable-bounded-pointwise-graph-core-for-marti.md)
- [Solutions of a stochastic differential equation solve the martingale problem](strong-solutions-solve-the-martingale-problem.md), for the Brownian example.

## Sources

The conditional martingale-problem result is derived here. The references give context for conditioning and martingale problems.

- D. W. Stroock and S. R. S. Varadhan, [*Multidimensional Diffusion Processes*](https://books.google.com/books?id=vKC1BwAAQBAJ), Grundlehren 233, Springer (1979), on conditioning at stopping times (not read; unverified).
- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658), Wiley (1986), Ch. 4 (not read; unverified).
