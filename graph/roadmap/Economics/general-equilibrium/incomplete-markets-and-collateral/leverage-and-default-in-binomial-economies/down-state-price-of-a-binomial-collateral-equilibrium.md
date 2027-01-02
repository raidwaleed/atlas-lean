# Sign of the down-state price in a binomial collateral equilibrium

Consider a binomial [two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md), with the states labelled so that $0 < d_D < d_U$, as the source assumes. Then the max min contract is $j^* = d_D$; suppose that $j^* \in J$. Let $\bigl((p, \pi), (c^h, y^h, \varphi^h)_{h \in H}\bigr)$ be a collateral equilibrium, and let $a, b$ be its [state prices](state-prices-of-a-binomial-collateral-equilibrium.md), the unique real numbers with $p = a d_U + b d_D$ and $\pi_{j^*} = (a + b)\, j^*$.

**Theorem.** If $\beta_h \gamma^h_U > 0$ and $\beta_h \gamma^h_D > 0$ for every investor $h$, and $\sum_{h \in H} y^h_{0*} > 0$, then $b > 0$.

## Proof sketch

Suppose $b \le 0$. Let $w^h$ be the payoff of the portfolio $(y^h, \varphi^h)$. By market clearing, $\sum_h y^h = \sum_h y^h_{0*}$ and $\sum_h \varphi^h_j = 0$ for every $j \in J$, so $\sum_h w^h = \bigl(\sum_h y^h_{0*}\bigr)(d_U, d_D)$. Hence some investor $h$ has $w^h_U > w^h_D$, and $w^h_D \ge 0$ by the [payoff cone](payoff-cone-of-a-binomial-collateral-economy.md). Let $h$ instead hold no asset and buy $w^h_U / j^*$ units of $j^*$.

- This portfolio is collateralized.
- It pays $(w^h_U, w^h_U)$.
- It costs $(a + b)\, w^h_U \le a w^h_U + b w^h_D$, the old cost by [portfolio costs](portfolio-costs-in-a-binomial-collateral-equilibrium.md).
- Keeping $c^h_0$ and $c^h_U$ and raising $c^h_D$ by $w^h_U - w^h_D > 0$ is affordable and raises $U_h$, since $\beta_h \gamma^h_D > 0$.

This contradicts optimality, so $b > 0$.

## Sources

- A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete characterization", *Econometrica* 83(6):2191–2229, 2015, <https://doi.org/10.3982/ECTA11618>: Section 3.2.1, the proof of the Binomial State Pricing Corollary (positivity of the state prices), p. 2208. The source states neither the condition on the weights $\beta_h \gamma^h_s$ nor the one on the total asset endowment $\sum_h y^h_{0*}$; this page assumes both.

## Related topics

- [State prices of a binomial collateral equilibrium](state-prices-of-a-binomial-collateral-equilibrium.md)
- [Sign of the up-state price in a binomial collateral equilibrium](up-state-price-of-a-binomial-collateral-equilibrium.md)
