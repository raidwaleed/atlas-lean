# Perpetual American put in the Black–Scholes model

Let $r, \sigma, K, x > 0$. On a probability space with a filtration $(\mathcal{F}_t)_{t \ge 0}$ let $W$ be a standard Brownian motion for this filtration, with $W_0 = 0$ and all paths continuous, and let

$$S_t = x \exp\bigl( (r - \tfrac12 \sigma^2)\, t + \sigma W_t \bigr), \qquad t \ge 0,$$

be the price of a stock without dividends under the pricing measure. Put

$$\gamma = \frac{2r}{\sigma^2}, \qquad b = \frac{\gamma}{1 + \gamma}\, K = \frac{2rK}{2r + \sigma^2}.$$

Among all [stopping times](../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) $\tau$ of the filtration with values in $[0, \infty]$, the expected discounted payoff

$$E\bigl[ e^{-r\tau} (K - S_\tau)^+ \bigr],$$

in which the payoff is read as $0$ on $\{\tau = \infty\}$, is largest for $\tau^* = \inf \{ t \ge 0 : S_t \le b \}$, with $\inf \emptyset = \infty$; this is $0$ if $x \le b$. The largest value, the price of the perpetual American put with strike $K$ at the stock price $x$, is

$$K - x \quad \text{if } x \le b, \qquad (K - b) \Bigl( \frac{x}{b} \Bigr)^{-\gamma} \quad \text{if } x > b.$$

## Expansion

Put $h(y) = (K - b)(y / b)^{-\gamma}$ for $y > 0$. By the choice of $\gamma$ the process $e^{-rt} h(S_t)$ is a positive martingale. The function $h$ is convex, and by the choice of $b$ it is tangent to $y \mapsto K - y$ at $b$, so $h(y) \ge (K - y)^+$ for all $y > 0$. This gives the upper bound $h(x)$. For $x > b$ the time $\tau^*$ attains it, because until $\tau^*$ the martingale is at most $e^{-rt}(K - b)$, which tends to $0$. If $x \le b$, let $\rho$ be the first time at which the price is $b$. After $\rho$, the martingale bounds the expected discounted payoff by $e^{-r\rho}(K - b)$. Before $\rho$ the discounted payoff is $e^{-rt}(K - S_t)$, whose expectation does not increase, since $e^{-rt} S_t$ is a martingale. So no stopping time gives more than $K - x$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Merton's article for the value of the perpetual put without dividends and its exercise boundary, compare the statement with it and give the place.

## Depends on

- [Filtrations and stopping times](../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Multidimensional Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Exponential martingale for bounded integrands](../../../Probability/stochastic-calculus/it-s-formula/exponential-martingale-for-bounded-integrands.md)
- [Optional stopping for right-continuous martingales](../../../Probability/martingales/stopping-times-and-martingale-problems/optional-stopping-right-continuous.md)
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)

## Sources

- R. C. Merton, Theory of rational option pricing, *The Bell Journal of Economics and Management Science* 4 (1973), 141–183 (not read; unverified).
- S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*, Springer, 2004 (not read; unverified).
