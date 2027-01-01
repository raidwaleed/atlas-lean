# Binomial no-default theorem

In a binomial [two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md), with the states labelled so that $0 < d_D < d_U$, as the source assumes, so that the max min contract is $j^* = \min\{d_U, d_D\} = d_D$, suppose that $j^*$ belongs to $J$, and let $\bigl((p, \pi), (c^h, y^h, \varphi^h)_{h \in H}\bigr)$ be a collateral equilibrium.

**Theorem.** There are $\bar y^h \ge 0$ and $\bar\varphi^h \in \mathbb{R}^J$ with $\bar\varphi^h_j = 0$ for every $j \ne j^*$ such that $\bigl((p, \pi), (c^h, \bar y^h, \bar\varphi^h)_{h \in H}\bigr)$ is a collateral equilibrium. In it only the contract $j^*$, which never defaults, is traded, and prices and consumptions are those of the given equilibrium.

**Proof.** Let

$$w^h = y^h (d_U, d_D) - \sum_j \varphi^h_j \bigl(\min\{j, d_U\}, \min\{j, d_D\}\bigr)$$

be the net payoff of investor $h$'s portfolio.

1. *Payoff cone and state prices.* By the [payoff cone](payoff-cone-of-a-binomial-collateral-economy.md), $w^h_U \ge w^h_D \ge 0$. Let $a, b$ be the [state prices](state-prices-of-a-binomial-collateral-equilibrium.md) of the given equilibrium, the unique numbers with $p = a d_U + b d_D$ and $\pi_{j^*} = (a + b) j^*$. By [portfolio costs](portfolio-costs-in-a-binomial-collateral-equilibrium.md), the portfolio of investor $h$ costs $a w^h_U + b w^h_D$.
2. *Construction.* Put $\bar y^h = (w^h_U - w^h_D)/(d_U - d_D) \ge 0$ and $\bar\varphi^h_{j^*} = \bar y^h - w^h_D / j^* \le \bar y^h$, with $\bar\varphi^h_j = 0$ for $j \ne j^*$. The new portfolio satisfies the collateral constraint, pays $\bar y^h d_D - \bar\varphi^h_{j^*} j^* = w^h_D$ and $\bar y^h d_U - \bar\varphi^h_{j^*} j^* = w^h_U$, and by step 1 costs what the old one did. So $c^h$ stays affordable, and since utility depends only on consumption, it remains optimal. Summing over investors and using $\sum_h \varphi^h_j = 0$ gives

    $$\sum_h (\bar y^h - y^h)(d_U, d_D) - \sum_h \bar\varphi^h_{j^*} (j^*, j^*) = 0.$$

    As $(d_U, d_D)$ and $(j^*, j^*)$ are linearly independent, $\sum_h \bar y^h = \sum_h y^h$ and $\sum_h \bar\varphi^h_{j^*} = 0$, so markets clear.

Default may occur in equilibrium, but it is irrelevant for prices and consumptions: by the theorem, these are always those of an equilibrium without default. For an equilibrium with default, take two investors with $u_h(x) = x$, $\beta_h = 1$ and $\gamma^h_U = \gamma^h_D = \tfrac12$, each with two units of the good at date $0$ and none at date $1$. The first investor owns the only unit of the asset, with dividends $(d_U, d_D) = (2, 1)$. Let $J = \{1, 2\}$, $p = \tfrac32$, $\pi_1 = 1$ and $\pi_2 = \tfrac32$, the expected deliveries. The first investor keeps the asset and sells one unit of the contract $2$ to the second. They consume $\tfrac72$ and $\tfrac12$ at date $0$, and $(0, 0)$ and $(2, 1)$ in the states $(U, D)$. Markets clear, and the collateral covers the sale. For every plan in the budget set, adding the date-$0$ inequality to the mean of the two date-$1$ inequalities bounds the utility by the wealth $e^h_0 + p\, y^h_{0*}$, that is $\tfrac72$ and $2$, and both plans attain it. In state $D$ the contract $2$ delivers only $1$.

Collateral still limits borrowing, also in contracts that never default: every plan satisfies $\sum_j \max\{0, \varphi_j\} \le y$, and for an infinite set $J$ this sum must converge.

## Depends on

- [Two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md)

## Proof depends on

- [State prices of a binomial collateral equilibrium](state-prices-of-a-binomial-collateral-equilibrium.md)
- [Payoff cone of a binomial collateral economy](payoff-cone-of-a-binomial-collateral-economy.md)
- [Portfolio costs in a binomial collateral equilibrium](portfolio-costs-in-a-binomial-collateral-equilibrium.md)

## Sources

- A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete characterization", *Econometrica* 83(6):2191–2229, 2015, <https://doi.org/10.3982/ECTA11618>: Section 3.1 (the two-period model of debt: assets, investors, debt contracts, leverage (3), deliveries (6), the budget set and collateral equilibrium) and Section 3.2 (the Binomial No-Default Theorem with its proof, and the Binomial State Pricing Corollary). The source states the theorem for $0 < d_D < d_U$, its footnote 13 noting that the cases $d_D = 0$ and $d_D = d_U$ make trade in the contracts pointless; the proof's step 1 cites the source's Payoff Cone and State Pricing Lemmas.
