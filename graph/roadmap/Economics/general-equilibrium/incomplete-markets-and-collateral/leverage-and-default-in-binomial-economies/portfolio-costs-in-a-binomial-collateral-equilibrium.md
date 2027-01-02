# Portfolio costs in a binomial collateral equilibrium

Consider a binomial [two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md), with the states labelled so that $0 < d_D < d_U$, as the source assumes. Then the max min contract is $j^* = d_D$; suppose that $j^* \in J$. Let $\bigl((p, \pi), (c^h, y^h, \varphi^h)_{h \in H}\bigr)$ be a collateral equilibrium, and let $a, b$ be its [state prices](state-prices-of-a-binomial-collateral-equilibrium.md), the unique real numbers with $p = a d_U + b d_D$ and $\pi_{j^*} = (a + b)\, j^*$.

For each investor $h$, the *payoff* $w^h = (w^h_U, w^h_D)$ and the *cost* of the equilibrium portfolio $(y^h, \varphi^h)$ are

$$w^h_s = y^h d_s - \sum_{j \in J} \varphi^h_j \min\{j, d_s\} \quad (s \in \{U, D\}), \qquad p\, y^h - \sum_{j \in J} \varphi^h_j \pi_j.$$

**Theorem.** For every investor $h$,

$$p\, y^h - \sum_{j \in J} \varphi^h_j \pi_j = a w^h_U + b w^h_D.$$

## Proof sketch

Every $j$ with $\varphi^h_j \ne 0$ is traded, so $\pi_j = a \min\{j, d_U\} + b \min\{j, d_D\}$ by [prices of traded contracts](prices-of-traded-contracts-in-a-binomial-collateral-equilibrium.md). With $p = a d_U + b d_D$,

$$p\, y^h - \sum_j \varphi^h_j \pi_j = a \Bigl(y^h d_U - \sum_j \varphi^h_j \min\{j, d_U\}\Bigr) + b \Bigl(y^h d_D - \sum_j \varphi^h_j \min\{j, d_D\}\Bigr) = a w^h_U + b w^h_D.$$

## Sources

- A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete characterization", *Econometrica* 83(6):2191–2229, 2015, <https://doi.org/10.3982/ECTA11618>: Section 3.2.1, the proof of the Binomial No-Default Theorem, steps 1 (Payoff Cone Lemma) and 2 (State Pricing Lemma), pp. 2204–2206.

## Related topics

- [State prices of a binomial collateral equilibrium](state-prices-of-a-binomial-collateral-equilibrium.md)
- [Payoff cone of a binomial collateral economy](payoff-cone-of-a-binomial-collateral-economy.md)
