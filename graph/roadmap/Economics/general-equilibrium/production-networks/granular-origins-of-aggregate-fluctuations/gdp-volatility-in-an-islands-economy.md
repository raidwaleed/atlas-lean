# GDP volatility in an islands economy

In an *islands economy*, firm $i = 1, \dots, N$ (with $N \ge 1$) has size (production) $S_{it} > 0$ in year $t$ and a random size $S_{i,t+1}$ in year $t+1$, with growth

$$\frac{S_{i,t+1} - S_{it}}{S_{it}} = \sigma_i\varepsilon_{i,t+1}.$$

The volatilities $\sigma_i \ge 0$ are fixed numbers. The shocks $\varepsilon_{1,t+1}, \dots, \varepsilon_{N,t+1}$ are square-integrable, pairwise uncorrelated random variables on a probability space, each with mean $0$ and variance $1$. GDP is $Y_t = \sum_iS_{it}$ in year $t$ and $Y_{t+1} = \sum_iS_{i,t+1}$ in year $t+1$.

**Theorem.**

1. Let the year-$t$ sizes $S_{1t}, \dots, S_{Nt}$ be fixed positive numbers. Then GDP growth $(Y_{t+1} - Y_t)/Y_t$ has standard deviation

    $$\sigma_{GDP} = \Bigl(\sum_{i=1}^N\sigma_i^2\Bigl(\frac{S_{it}}{Y_t}\Bigr)^2\Bigr)^{1/2}.$$

    When all $\sigma_i = \sigma$, this is $\sigma_{GDP} = \sigma h$, where $h = \bigl(\sum_i(S_{it}/Y_t)^2\bigr)^{1/2}$ is the *Herfindahl root* of the sizes, the square root of the sales Herfindahl.

2. Let $S_1, S_2, \dots$ be positive random variables on one probability space, pairwise independent and identically distributed (for example i.i.d.), with $E[S_1^2] < \infty$. For $N \ge 1$ let

    $$h_N = \Bigl(\sum_{i=1}^N\Bigl(\frac{S_i}{S_1 + \dots + S_N}\Bigr)^2\Bigr)^{1/2}$$

    be the Herfindahl root of the first $N$. Then, almost surely, as $N \to \infty$,

    $$\sqrt N\,h_N \to \frac{E[S_1^2]^{1/2}}{E[S_1]},$$

    and, for every real number $\sigma$,

    $$\sigma h_N \sim \frac{E[S_1^2]^{1/2}}{E[S_1]}\,\frac{\sigma}{\sqrt N}.$$

    For $\sigma \ne 0$ the sign $\sim$ means that the ratio of the two sides tends to $1$; for $\sigma = 0$ both sides are $0$.

## Remarks

*Random sizes.* Part 1 has a version for random sizes in year $t$. Let the $S_{it}$ be positive random variables, and let each $\sigma_i \ge 0$ be a number or a bounded measurable function of the year-$t$ sizes. Suppose that, conditional on the year-$t$ sizes, the shocks have mean $0$, variance $1$ and zero covariances. This is so, for example, when the shocks are independent of the sizes and satisfy the hypotheses above. Then the formula of part 1 gives the standard deviation of GDP growth conditional on the year-$t$ sizes, almost surely, by the same computation. When also all $\sigma_i$ equal one number $\sigma \ge 0$ and the sizes are $S_1, \dots, S_N$ as in part 2, this conditional standard deviation is $\sigma h_N$, and part 2 describes how it behaves as $N$ grows. This is not part of the formal statement.

*Dependence between sizes and shocks.* For random sizes it is not enough that the shocks have mean $0$ and variance $1$ and are uncorrelated without the conditioning. Let $N = 1$ and $\sigma_1 > 0$, let $\varepsilon_{1,t+1}$ be $1$ or $-1$ with probability $\frac12$ each, and let $S_{1t} = 2 + \varepsilon_{1,t+1}$. Then the size determines the growth, so the conditional standard deviation is $0$, while the formula gives $\sigma_1$. This is not part of the formal statement.

## Proof sketch

1. GDP growth is

    $$\frac{Y_{t+1} - Y_t}{Y_t} = \sum_i\sigma_i\frac{S_{it}}{Y_t}\varepsilon_{i,t+1}.$$

    The shocks are uncorrelated with unit variance and their coefficients are fixed numbers, so the variance of this sum is $\sum_i\sigma_i^2(S_{it}/Y_t)^2$.

2. $E[S_1] \le E[S_1^2]^{1/2} < \infty$, and $E[S_1] > 0$ since $S_1 > 0$. By the strong law of large numbers for pairwise independent, identically distributed, integrable variables, applied to $S_i^2$ and to $S_i$, $\frac1N\sum_{i\le N}S_i^2 \to E[S_1^2]$ and $\frac1N\sum_{i\le N}S_i \to E[S_1]$ almost surely. Then

    $$\sqrt N\,h_N = \frac{\bigl(\frac1N\sum_{i\le N}S_i^2\bigr)^{1/2}}{\frac1N\sum_{i\le N}S_i} \to \frac{E[S_1^2]^{1/2}}{E[S_1]}.$$

    The limit is positive. For $\sigma \ne 0$, dividing by it gives the last claim.

## Sources

- X. Gabaix, "The granular origins of aggregate fluctuations", *Econometrica* 79(3):733–772, 2011, <https://doi.org/10.3982/ECTA8769>: Section 2.1, equations (1)–(5), and Section 2.2, Proposition 1 with equation (6). Locators are to NBER Working Paper 15286 (August 2009), with page numbers as printed; the published numbering was not checked. Pages 6–7.
