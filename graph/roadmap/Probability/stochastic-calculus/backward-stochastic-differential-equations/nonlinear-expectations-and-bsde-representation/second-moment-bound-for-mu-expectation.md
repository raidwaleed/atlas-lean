# A second-moment bound for the g-expectation with driver $\mu|z|$

Let $(\Omega,\mathcal F,P)$ be a probability space with the augmented filtration
$(\mathcal F_t)$ of a real Brownian motion. For $T>0$ and $\mu>0$ let
$\mathcal E_\mu$ be the g-expectation on $[0,T]$ with driver $\mu|z|$.
Write $E$ for ordinary expectation under $P$.

For every $H\in L^2(\Omega,\mathcal F_T,P)$ and $0\le t\le T$,

$$
E\big[(\mathcal E_\mu[H\mid\mathcal F_t])^2\big]
\le e^{\mu^2(T-t)} E[H^2].
$$

In particular, there is a constant $C>0$ such that for all $H\in L^2(\Omega,\mathcal F_T,P)$,

$$
\mathcal E_\mu[H]\le C\|H\|_{L^2(P)}.
$$

## Depends on

- [Augmented Brownian filtration](../is-augmented-brownian-filtration.md): the initial field is trivial up to null sets.
- [g-expectation](g-expectation.md): the solution value at time $t$ and its initial value.

## Proof depends on

- [Solution of a one-dimensional BSDE](../is-bsdesolution.md): the equation and square integrability in time and probability of the solution pair $(Y,Z)$.
- [Itô isometry for progressive integrands](../../it-integral/lintegral-ito-integral-sq-of-is-progress.md): square integrability of the stochastic integral at each fixed time.
- [Localized Itô integral and integrals up to stopping times](../../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md): agreement of the continuous localized integral with the square-integrable one.
- [Itô's formula for Itô processes with locally integrable coefficients](../../it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md): the energy identity.
- [Martingale property for progressive integrands](../../it-integral/martingale-ito-integral-of-is-progressiv.md): the stochastic term.
- [Dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): limits in expectation.
- [Fubini's theorem](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): time integrals of moments.
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md): the exponential bound.

## Expansion

Formalise the second-moment estimate for the BSDE solution and its consequence at time zero.

## Sources

- The estimate is derived here from the linked BSDE and stochastic integral results.
- ATLAS, [Conditional domination of F-expectations](conditional-domination-of-f-expectations.md), Expansion, the estimate for part 4. It attributes the second-moment bound to F. Coquet, Y. Hu, J. Mémin and S. Peng, *Filtration-consistent nonlinear expectations and related g-expectations*, Probability Theory and Related Fields 123 (2002), 1–27, <https://doi.org/10.1007/s004400100172>, Lemma 2.2 (not read; unverified).
