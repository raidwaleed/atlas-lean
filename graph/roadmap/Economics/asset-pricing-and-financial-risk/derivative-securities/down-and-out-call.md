# Down-and-out call with barrier at or below the strike

Let $S_0, K, \sigma, T > 0$ and $r \in \mathbb{R}$, and let the barrier $H$ satisfy $0 < H \le K$ and $H \le S_0$. Let $W$ be a [real Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/real-brownian-motion/real-brownian-motion-brownian-finite-dimensional.md) with $W_0 = 0$ and continuous paths, and let

$$S_t = S_0 \exp\bigl( (r - \tfrac12 \sigma^2)\, t + \sigma W_t \bigr), \qquad 0 \le t \le T,$$

be the price of a stock without dividends under the pricing measure. The down-and-out call with strike $K$, barrier $H$ and maturity $T$ pays $(S_T - K)^+$ at time $T$ if $S_t > H$ for all $t \in [0, T]$, and nothing otherwise. For $s > 0$ let $C(s)$ be the [Black–Scholes price of a European call](../part-01/black-scholes-formula/black-scholes-call.md) with spot $s$, strike $K$, interest rate $r$, volatility $\sigma$ and maturity $T$. Then the discounted expected payoff of the down-and-out call is

$$e^{-rT} E\Bigl[ (S_T - K)^+ \, \mathbf{1}_{\{\min_{0 \le t \le T} S_t > H\}} \Bigr] = C(S_0) - \Bigl( \frac{H}{S_0} \Bigr)^{2r/\sigma^2 - 1} C\Bigl( \frac{H^2}{S_0} \Bigr).$$

## Expansion

Put $\nu = r - \sigma^2 / 2$ and $a = \log(S_0 / H) \ge 0$. A constant change of drift turns $\log(S_t / H)$ into $a + \sigma \hat W_t$ with a Brownian motion $\hat W$, and the density depends on the path only through its value at time $T$. The payoff is $0$ where $S_T \le K$, so where $S_T \le H$. Put $X_t = a + \sigma \hat W_t$. By the reflection principle, for every Borel set $B \subseteq (0, \infty)$ the probability that $\min_{0 \le t \le T} X_t \le 0$ and $X_T \in B$ is equal to the probability that $-a + \sigma \hat W_T \in B$. Changing the drift back gives the factor $e^{-2a\nu/\sigma^2} = (H / S_0)^{2r/\sigma^2 - 1}$ and the start $H e^{-a} = H^2 / S_0$. So the last term of the formula is the discounted expected payoff on the paths that reach the barrier. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Shreve's book for the prices of barrier options and in Merton's article for the down-and-out call, compare the statement with them and give the places.

## Depends on

- [Black–Scholes price of a European call](../part-01/black-scholes-formula/black-scholes-call.md)
- [Real Brownian motion: Brownian finite-dimensional laws and almost surely continuous paths](../../../Probability/stochastic-calculus/construction-of-brownian-motion/real-brownian-motion/real-brownian-motion-brownian-finite-dimensional.md)
- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Girsanov's theorem for a constant drift](../../../Probability/stochastic-calculus/has-law-sub-drift-with-density.md)
- [Reflection principle](../../../Probability/stochastic-calculus/markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/reflection-principle.md)
- [Black–Scholes price as the discounted expected call payoff](../part-01/black-scholes-formula/discounted-integral-call-risk-neutral-la.md)

## Sources

- R. C. Merton, Theory of rational option pricing, *The Bell Journal of Economics and Management Science* 4 (1973), 141–183 (not read; unverified).
- S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*, Springer, 2004 (not read; unverified).
