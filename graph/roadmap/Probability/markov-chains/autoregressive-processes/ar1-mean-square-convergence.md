# Mean-square convergence of the causal AR(1) series

Let $(\varepsilon_t)_{t\in\mathbb Z}$ be independent, identically distributed real random variables on a probability space $(\Omega,\mathcal F,P)$ with mean zero and variance $0<\sigma^2<\infty$. Let $\phi\in\mathbb R$ satisfy $|\phi|<1$. For $t\in\mathbb Z$ and $N\ge 0$ an integer, put

$$
S_N(t)=\sum_{j=0}^{N-1}\phi^j\varepsilon_{t-j},\qquad
X_t=\sum_{j=0}^{\infty}\phi^j\varepsilon_{t-j}.
$$

Here $S_0(t)=0$, $\phi^0=1$ even for $\phi=0$, and the infinite sum is taken pointwise, with value zero where it is not unconditionally summable.

For every $t$, the truncations $S_N(t)$ and the sum $X_t$ belong to $L^2(P)$, and

$$
\lim_{N\to\infty}\|S_N(t)-X_t\|_{L^2(P)}=0.
$$

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Expected value](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Truncated moving-average sum](../../point-processes/causal-ar-1-moving-average-representation/ar1-mapartial.md)
- [Causal moving-average sum](../../point-processes/causal-ar-1-moving-average-representation/ar1-ma.md)

## Proof depends on

- [Almost-sure summability of the causal AR(1) series](../../point-processes/causal-ar-1-moving-average-representation/ar1-ma-representation.md)
- [Variance of the difference of two moving-average truncations](../../point-processes/causal-ar-1-moving-average-representation/ar1-ma-partial-sub-variance.md)
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Tail of a geometric series](../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md)

## Sources

- ATLAS, `MathlibExt.Probability.TimeSeries.AR1MovingAverage`, private lemmas `ar1MAPartial_memLp`, `ar1MA_memLp` and `ar1MA_tendsto_eLpNorm` for square integrability and convergence, specialised here to i.i.d. innovations. No external source is followed.
