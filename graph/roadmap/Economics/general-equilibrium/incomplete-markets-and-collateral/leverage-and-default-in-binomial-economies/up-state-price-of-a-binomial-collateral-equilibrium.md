# Sign of the up-state price in a binomial collateral equilibrium

Consider a binomial [two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md), with the states labelled so that $0 < d_D < d_U$, as the source assumes. Then the max min contract is $j^* = d_D$; suppose that $j^* \in J$. Let $\bigl((p, \pi), (c^h, y^h, \varphi^h)_{h \in H}\bigr)$ be a collateral equilibrium, and let $a, b$ be its [state prices](state-prices-of-a-binomial-collateral-equilibrium.md), the unique real numbers with $p = a d_U + b d_D$ and $\pi_{j^*} = (a + b)\, j^*$.

**Theorem.** If $\beta_h \gamma^h_U > 0$ and $\beta_h \gamma^h_D > 0$ for every investor $h$, then $a > 0$.

## Proof sketch

Suppose $a \le 0$. There is an investor $h$, since $\sum_h e^h_0 > 0$. Let $h$ buy one more unit of the asset and sell one more unit of $j^*$ against it.

- The portfolio stays collateralized.
- The date-$0$ cost changes by $p - \pi_{j^*} = a (d_U - d_D) \le 0$.
- The [payoff](payoff-cone-of-a-binomial-collateral-economy.md) rises by $(d_U - d_D, 0)$.
- Keeping $c^h_0$ and $c^h_D$ and raising $c^h_U$ by $d_U - d_D$ is affordable and raises $U_h$ by

    $$\beta_h \gamma^h_U \bigl(u_h(c^h_U + d_U - d_D) - u_h(c^h_U)\bigr) > 0.$$

This contradicts optimality, so $a > 0$.

## Sources

- A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete characterization", *Econometrica* 83(6):2191–2229, 2015, <https://doi.org/10.3982/ECTA11618>: Section 3.2.1, the proof of the Binomial State Pricing Corollary (positivity of the state prices), p. 2208. The source does not state the condition on the weights $\beta_h \gamma^h_s$, which this page assumes.

## Related topics

- [State prices of a binomial collateral equilibrium](state-prices-of-a-binomial-collateral-equilibrium.md)
- [Sign of the down-state price in a binomial collateral equilibrium](down-state-price-of-a-binomial-collateral-equilibrium.md)
