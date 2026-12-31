# Forward solution for the price level in Cagan's model

Let $(\mathcal F_t)_{t \ge 0}$ be a filtration on a probability space, and write $E_t$ for the conditional expectation given $\mathcal F_t$. Let $m_t$, for integers $t \ge 0$, be the logarithm of the money supply, an adapted sequence of integrable random variables. Let $\alpha > 0$ and $\beta = \alpha / (1 + \alpha)$, and suppose that

$$
\sum_{j=0}^\infty \beta^j \, E|m_j| < \infty .
$$

In Cagan's model with rational expectations, the logarithm of the price level is an adapted sequence of integrable random variables $p_t$ such that real balances fall with expected inflation:

$$
m_t - p_t = -\alpha \, (E_t p_{t+1} - p_t) \quad \text{almost surely, for every } t \ge 0 .
$$

Then the *forward solution*

$$
p^*_t = (1 - \beta) \sum_{j=0}^\infty \beta^j \, E_t m_{t+j} \qquad (t \ge 0),
$$

whose series converges almost surely and in $L^1$, satisfies this equation. The solutions of the equation are exactly the sequences

$$
p_t = p^*_t + \beta^{-t} M_t \qquad (t \ge 0),
$$

where $(M_t)_{t \ge 0}$ is a martingale for $(\mathcal F_t)$. The forward solution is the only solution with $\beta^t E|p_t| \to 0$ as $t \to \infty$.

## Expansion

The equation is the same as $p_t = (1 - \beta) m_t + \beta E_t p_{t+1}$. The forward solution satisfies it by the tower property, where the conditional expectation passes the sum because the series converges in $L^1$. The difference $c_t$ of two solutions satisfies $c_t = \beta E_t c_{t+1}$, which says that $\beta^t c_t$ is a martingale. The forward solution satisfies $\beta^t E|p^*_t| \to 0$, because $\beta^t E|p^*_t| \le (1 - \beta) \sum_{k \ge t} \beta^k E|m_k|$. If $E|M_t| \to 0$ for a martingale $M$, then $M = 0$, because $E|M_t|$ does not decrease in $t$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Blanchard and Fischer's book for the forward solution of Cagan's equation and for the other solutions, called bubbles, compare the statement with it and give the places. Compare the money demand equation with Cagan's article and give the place.

## Depends on

- [Conditional expectation given a σ-field](../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Martingales, submartingales and supermartingales](../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

- [Tower property of conditional expectation](../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md)

## Sources

- O. J. Blanchard and S. Fischer, *Lectures on Macroeconomics*, MIT Press, 1989 (not read; unverified).
- P. Cagan, "The monetary dynamics of hyperinflation", in M. Friedman (ed.), *Studies in the Quantity Theory of Money*, University of Chicago Press, 1956, 25–117, for the demand for money (not read; unverified).
