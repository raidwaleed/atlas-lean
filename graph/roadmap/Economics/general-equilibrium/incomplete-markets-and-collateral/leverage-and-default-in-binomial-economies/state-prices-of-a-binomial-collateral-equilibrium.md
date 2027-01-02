# State prices of a binomial collateral equilibrium

Consider a binomial [two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md), with the states labelled so that $0 < d_D < d_U$, as the source assumes. Then the max min contract is $j^* = d_D$; suppose that $j^* \in J$. Let $\bigl((p, \pi), (c^h, y^h, \varphi^h)_{h \in H}\bigr)$ be a collateral equilibrium.

**Theorem.** There are unique real numbers $a, b$ with

$$p = a d_U + b d_D \qquad\text{and}\qquad \pi_{j^*} = (a + b)\, j^*.$$

The numbers $a$ and $b$ are called the *state prices* of the equilibrium.

## Proof sketch

The matrix $\begin{pmatrix} d_U & d_D \\ j^* & j^* \end{pmatrix}$ has determinant $j^*(d_U - d_D) > 0$. So the system has the unique solution

$$a = \frac{p - \pi_{j^*}}{d_U - d_D}, \qquad b = \frac{\pi_{j^*}}{j^*} - a.$$

## Sources

- A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete characterization", *Econometrica* 83(6):2191–2229, 2015, <https://doi.org/10.3982/ECTA11618>: Section 3.2.1, the proof of the Binomial No-Default Theorem, steps 1 (Payoff Cone Lemma) and 2 (State Pricing Lemma), pp. 2204–2206, and the proof of the Binomial State Pricing Corollary (positivity of the state prices), p. 2208.

## Related topics

- [Payoff cone of a binomial collateral economy](payoff-cone-of-a-binomial-collateral-economy.md)
- [Prices of traded contracts in a binomial collateral equilibrium](prices-of-traded-contracts-in-a-binomial-collateral-equilibrium.md)
- [Portfolio costs in a binomial collateral equilibrium](portfolio-costs-in-a-binomial-collateral-equilibrium.md)
- [Sign of the up-state price in a binomial collateral equilibrium](up-state-price-of-a-binomial-collateral-equilibrium.md)
- [Sign of the down-state price in a binomial collateral equilibrium](down-state-price-of-a-binomial-collateral-equilibrium.md)
