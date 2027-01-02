# Autocovariance of the causal AR(1) process

Let $(\varepsilon_t)_{t\in\mathbb Z}$ be independent, identically distributed real random variables on a probability space $(\Omega,\mathcal F,P)$ with mean zero and variance $0<\sigma^2<\infty$. Fix $\phi\in\mathbb R$ with $|\phi|<1$. For each integer $t$, let $X_t=\sum_{j=0}^{\infty}\phi^j\varepsilon_{t-j}$, with value zero where the series is not unconditionally summable.

For every $t\in\mathbb Z$ and every lag $h\in\mathbb Z$,

$$
\operatorname{Cov}(X_t,X_{t+h})=\frac{\sigma^2\phi^{|h|}}{1-\phi^2}.
$$

The convention $\phi^0=1$ applies also when $\phi=0$.

The formula follows by matching innovations. Let $h\ge0$. Keep the first $N$ terms of the series for $X_t$ and the first $N+h$ terms of the series for $X_{t+h}$. The innovations are independent with mean zero, so a pair of terms contributes only if both contain the same innovation. The indices $t-j$ and $t+h-k$ agree exactly when $k=j+h$, and for $0\le j<N$ this $k$ occurs in the second sum. Hence

$$
\operatorname{Cov}\Bigl(\sum_{j=0}^{N-1}\phi^j\varepsilon_{t-j},\ \sum_{k=0}^{N+h-1}\phi^k\varepsilon_{t+h-k}\Bigr)=\sigma^2\sum_{j=0}^{N-1}\phi^j\phi^{j+h}.
$$

Both truncated sums converge in $L^2$, to $X_t$ and $X_{t+h}$, and covariance is continuous in $L^2$. Letting $N\to\infty$ gives $\operatorname{Cov}(X_t,X_{t+h})=\sigma^2\phi^h\sum_{j=0}^{\infty}\phi^{2j}=\sigma^2\phi^h/(1-\phi^2)$. For $h<0$, exchange the two times.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Expected value](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Causal moving-average sum](../../point-processes/causal-ar-1-moving-average-representation/ar1-ma.md)
- [Covariance as an integral of centred real variables](../../moments/variances-and-covariances/covariance-as-a-centred-product-integral/covariance-as-an-integral-of-centred-real-variab.md)

## Proof depends on

- [Almost-sure summability, AR(1) recursion, mean and variance](../../point-processes/causal-ar-1-moving-average-representation/ar1-ma-representation.md)
- [Truncated moving-average sum](../../point-processes/causal-ar-1-moving-average-representation/ar1-mapartial.md)
- [Mean-square convergence of the causal AR(1) series](ar1-mean-square-convergence.md)
- [Pairwise independence within an independent family](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-indep-fun.md)
- [Zero covariance of independent square-integrable variables](../../moments/variances-and-covariances/covariance-of-random-variables/covariance-correlation-eq-zero-of-indep.md)
- [Continuity of the second moment pairing in $L^2$](../../distributions/continuous/gaussian-and-log-normal-laws/closure-of-gaussian-laws-under-l-limits/tendsto-integral-mul-of-tendsto-e-lp-nor.md)

## Expansion

State and link the orthogonality of the causal sum at time $t$ to innovations at times $s>t$.

## Related topics

- [Strict stationarity of the causal AR(1) process](causal-ar1-strict-stationarity.md)

## Sources

- The autocovariance formula is derived here from the linked definitions and results. No external source is followed.
