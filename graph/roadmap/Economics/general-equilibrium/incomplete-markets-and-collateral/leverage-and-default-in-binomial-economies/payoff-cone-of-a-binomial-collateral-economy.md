# Payoff cone of a binomial collateral economy

Consider a binomial [two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md), with the states labelled so that $0 < d_D < d_U$, as the source assumes. Its contracts $j \in J$ are positive numbers, and one unit of contract $j$ delivers $\min\{j, d_s\}$ in state $s \in \{U, D\}$.

For an asset holding $y \in \mathbb{R}$ and contract trades $\varphi \in \mathbb{R}^J$:

- if the families $\bigl(\varphi_j \min\{j, d_U\}\bigr)_{j \in J}$ and $\bigl(\varphi_j \min\{j, d_D\}\bigr)_{j \in J}$ are summable, the *payoff* of the portfolio $(y, \varphi)$ is the vector $w = (w_U, w_D)$ with

    $$w_s = y\, d_s - \sum_{j \in J} \varphi_j \min\{j, d_s\};$$

- the portfolio is *collateralized* if the family $\bigl(\max\{0, \varphi_j\}\bigr)_{j \in J}$ is summable and $\sum_{j \in J} \max\{0, \varphi_j\} \le y$.

**Theorem.** Let $(y, \varphi)$ be a collateralized portfolio for which the families $\bigl(\varphi_j \min\{j, d_U\}\bigr)_{j \in J}$ and $\bigl(\varphi_j \min\{j, d_D\}\bigr)_{j \in J}$ are summable. Then its payoff $w$ satisfies

$$w_U \ge w_D \ge 0.$$

For a finite set $J$ the three families are always summable.

## Remarks

The source's claims beyond the statement above. With $j^* = d_D$, the condition $w_U \ge w_D \ge 0$ is equivalent to this one: $w$ lies in the cone spanned by $(d_U - j^*, 0)$ and $(j^*, j^*)$.

## Proof sketch

Write $\delta(j) = \bigl(\min\{j, d_U\}, \min\{j, d_D\}\bigr)$ and $\sigma = \sum_j \max\{0, \varphi_j\} \le y$. Then

$$w = (y - \sigma)\,(d_U, d_D) + \sum_{\varphi_j > 0} \varphi_j \bigl((d_U, d_D) - \delta(j)\bigr) + \sum_{\varphi_j < 0} |\varphi_j|\, \delta(j).$$

Each of the three kinds of vectors has first coordinate at least its second, and second coordinate nonnegative:

- The vector $(d_U, d_D)$: immediate.
- The vector $\delta(j)$: immediate, as $j > 0$.
- The vector $(d_U, d_D) - \delta(j)$: it equals $(d_U - j, d_D - j)$ if $j \le d_D$, $(d_U - j, 0)$ if $d_D < j \le d_U$, and $(0, 0)$ if $j > d_U$.

Convergent sums with nonnegative coefficients keep both properties.

## Sources

- A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete characterization", *Econometrica* 83(6):2191–2229, 2015, <https://doi.org/10.3982/ECTA11618>: Section 3.2.1, the proof of the Binomial No-Default Theorem, step 1 (Payoff Cone Lemma), within pp. 2204–2206.

## Related topics

- [State prices of a binomial collateral equilibrium](state-prices-of-a-binomial-collateral-equilibrium.md)
