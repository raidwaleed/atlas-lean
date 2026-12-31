# Black–Scholes implied volatility of a European call

Let $S_0, K, T > 0$ and $r \in \mathbb{R}$. For $\sigma > 0$ let $C(\sigma)$ be the [Black–Scholes price of a European call](../part-01/black-scholes-formula/black-scholes-call.md) with spot $S_0$, strike $K$, interest rate $r$, volatility $\sigma$ and maturity $T$, that is,

$$C(\sigma) = S_0 \, \Phi(d_1) - K e^{-rT} \, \Phi(d_2), \qquad d_1 = \frac{\log(S_0 / K) + (r + \sigma^2 / 2)\, T}{\sigma \sqrt{T}}, \qquad d_2 = d_1 - \sigma \sqrt{T},$$

where $\Phi$ is the standard normal distribution function. Let $c$ be a real number. There is a number $\sigma > 0$ with $C(\sigma) = c$ if and only if

$$\max\bigl(S_0 - K e^{-rT},\, 0\bigr) < c < S_0,$$

and in this case there is only one such $\sigma$. It is called the implied volatility of the call price $c$.

## Expansion

The derivative of $C$ in $\sigma$ is the vega, which is positive, so $C$ is continuous and strictly increasing on $(0, \infty)$. As $\sigma \to 0^+$, the price tends to $\max(S_0 - K e^{-rT}, 0)$. As $\sigma \to \infty$, $d_1 \to \infty$ and $d_2 \to -\infty$, so the price tends to $S_0$. By the intermediate value theorem, $C$ takes exactly the values strictly between the two limits, each of them once. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Musiela and Rutkowski's book for the definition of the implied volatility of a call and the range of prices for which it exists, compare the statement with it and give the place.

## Depends on

- [Black–Scholes price of a European call](../part-01/black-scholes-formula/black-scholes-call.md)

## Proof depends on

- [The volatility derivative of the Black–Scholes call is S0 φ(d₁) √T](../part-01/black-scholes-delta-and-vega/has-deriv-at-black-scholes-call-sigma.md)
- [Black–Scholes vega is positive](../part-01/black-scholes-delta-and-vega/black-scholes-vega-pos.md)
- [As σ → 0⁺ the Black–Scholes call price tends to max(S0 − K e⁻ʳᵀ, 0)](../part-02/tendsto-black-scholes-call-zero-vol.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Sources

- M. Musiela and M. Rutkowski, *Martingale Methods in Financial Modelling*, 2nd ed., Springer, 2005 (not read; unverified).
