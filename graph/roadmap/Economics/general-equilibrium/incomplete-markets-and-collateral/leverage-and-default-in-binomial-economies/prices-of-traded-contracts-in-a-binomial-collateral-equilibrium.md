# Prices of traded contracts in a binomial collateral equilibrium

Consider a binomial [two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md), with the states labelled so that $0 < d_D < d_U$, as the source assumes. Then the max min contract is $j^* = d_D$; suppose that $j^* \in J$. Let $\bigl((p, \pi), (c^h, y^h, \varphi^h)_{h \in H}\bigr)$ be a collateral equilibrium, and let $a, b$ be its [state prices](state-prices-of-a-binomial-collateral-equilibrium.md), the unique real numbers with $p = a d_U + b d_D$ and $\pi_{j^*} = (a + b)\, j^*$. A contract $j \in J$ is *traded* if $\varphi^h_j \ne 0$ for some investor $h$.

**Theorem.** Every traded contract $j$ has price

$$\pi_j = a \min\{j, d_U\} + b \min\{j, d_D\}.$$

## Proof sketch

The *payoff* of a portfolio $(y, \varphi)$ and the condition that it is *collateralized* are as on the page [payoff cone](payoff-cone-of-a-binomial-collateral-economy.md); its *cost* is $p\, y - \sum_{j \in J} \varphi_j \pi_j$ when the family $(\varphi_j \pi_j)_{j \in J}$ is summable.

*Replicating portfolio.* For $w = (w_U, w_D)$ with $w_U \ge w_D \ge 0$, let $R(w) = (\hat y, \hat\varphi)$ with

$$\hat y = \frac{w_U - w_D}{d_U - d_D} \ge 0, \qquad \hat\varphi_{j^*} = \hat y - \frac{w_D}{j^*}, \qquad \hat\varphi_j = 0 \text{ for } j \ne j^*.$$

- It is collateralized, since $\hat\varphi_{j^*} \le \hat y$ and $\hat y \ge 0$.
- Its payoff is $w$, since $\hat y d_D - \hat\varphi_{j^*} j^* = w_D$ and $\hat y d_U - \hat\varphi_{j^*} j^* = \hat y (d_U - d_D) + w_D = w_U$.
- Its cost is $a w_U + b w_D$: indeed

    $$p \hat y - \hat\varphi_{j^*} \pi_{j^*} = \hat y\,\bigl(p - (a + b) j^*\bigr) + (a + b) w_D,$$

    and $p - (a + b) j^* = a (d_U - d_D)$.

For $j = j^*$ the theorem is the equation for $\pi_{j^*}$. Let $j \ne j^*$ be traded, $v = \bigl(\min\{j, d_U\}, \min\{j, d_D\}\bigr)$ and $P_j = a v_U + b v_D$. Since $\sum_h \varphi^h_j = 0$, some investor sells $j$ and some investor buys it. The argument replaces part of an investor's portfolio by a replicating portfolio with the same payoff. If the replacement were strictly cheaper, the investor could keep every date-$1$ consumption and raise $c_0$ by the saving. That is strictly better because $u_h$ is strictly increasing on $\mathbb{R}_+$, which contradicts optimality.

- *Upper bound.* Let $h$ buy $t = -\varphi^h_j > 0$ units of $j$. Replace these purchases by $R(t v)$, where $v_U \ge v_D \ge 0$: the asset holding becomes $y^h + \hat y$, the trade in $j$ becomes $0$, and the trade in $j^*$ becomes $\varphi^h_{j^*} + \hat\varphi_{j^*}$.
    - The new portfolio is collateralized, since dropping a purchase does not raise the number of contracts sold and $\max\{0, \cdot\}$ is subadditive.
    - Its payoff is unchanged.
    - Its cost changes by $t (P_j - \pi_j)$.

    Hence $\pi_j \le P_j$.

- *Lower bound.* Let $h$ sell $t = \varphi^h_j > 0$ units of $j$. Since $\sum_{k \in J} \max\{0, \varphi^h_k\} \le y^h$, the investor holds at least $t$ units of the asset. Holding $t$ units of the asset while selling the $t$ contracts pays $t (d_U - v_U)$ in state $U$ and $t (d_D - v_D)$ in state $D$, with $d_U - v_U \ge d_D - v_D \ge 0$, at the net cost $t (p - \pi_j)$. Replace this bundle by $R\bigl(t ((d_U, d_D) - v)\bigr)$:
    - The new portfolio is collateralized: the asset holding falls by $t$ and rises by $\hat y$, the contracts sold fall by $t$ and rise by at most $\hat y$, since $\hat\varphi_{j^*} \le \hat y$.
    - Its payoff is unchanged.
    - The replacement costs $t\,\bigl(a (d_U - v_U) + b (d_D - v_D)\bigr) = t\,(p - P_j)$.

    Hence $p - \pi_j \le p - P_j$, that is, $\pi_j \ge P_j$.

So $\pi_j = P_j$. This argument combines the three cases of the source into one.

## Sources

- A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete characterization", *Econometrica* 83(6):2191–2229, 2015, <https://doi.org/10.3982/ECTA11618>: Section 3.2.1, the proof of the Binomial No-Default Theorem, step 2 (State Pricing Lemma), within pp. 2204–2206.

## Related topics

- [State prices of a binomial collateral equilibrium](state-prices-of-a-binomial-collateral-equilibrium.md)
- [Payoff cone of a binomial collateral economy](payoff-cone-of-a-binomial-collateral-economy.md)
- [Portfolio costs in a binomial collateral equilibrium](portfolio-costs-in-a-binomial-collateral-equilibrium.md)
