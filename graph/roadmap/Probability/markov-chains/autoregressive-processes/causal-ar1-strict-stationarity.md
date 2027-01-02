# Strict stationarity of the causal AR(1) process

Let $(\varepsilon_t)_{t\in\mathbb Z}$ be independent, identically distributed real random variables on a probability space $(\Omega,\mathcal F,P)$ with mean zero and variance $0<\sigma^2<\infty$. Fix $\phi\in\mathbb R$ with $|\phi|<1$. For $t\in\mathbb Z$, put $X_t=\sum_{j=0}^{\infty}\phi^j\varepsilon_{t-j}$, with $\phi^0=1$ even for $\phi=0$ and value zero where the series is not unconditionally summable.

The process is strictly stationary: for every positive integer $m$, every list of times $t_1,\ldots,t_m\in\mathbb Z$ and every shift $s\in\mathbb Z$, the two random vectors

$$
(X_{t_1},\ldots,X_{t_m})\quad\text{and}\quad(X_{t_1+s},\ldots,X_{t_m+s})
$$

have the same law on $\mathbb R^m$. This statement concerns the specified moving average, not uniqueness among stationary solutions.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Expected value](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Causal moving-average sum](../../point-processes/causal-ar-1-moving-average-representation/ar1-ma.md)

## Proof depends on

- [Truncated moving-average sum](../../point-processes/causal-ar-1-moving-average-representation/ar1-mapartial.md)
- [Joint law of a finite independent family](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Almost-sure summability of the causal AR(1) series](../../point-processes/causal-ar-1-moving-average-representation/ar1-ma-representation.md)
- [Change of variables for expected values](../../foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md)
- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Finite measures are determined by integrals of bounded continuous functions](../../../MeasureTheory/measures/regular-measures/measures-determined-by-continuous-integrals.md)

## Expansion

Specify and link the common-shift invariance of the joint laws of finite moving-average truncations, including overlapping innovation indices.

## Sources

- Strict stationarity is derived here from the linked definitions and results. No external source is followed.
