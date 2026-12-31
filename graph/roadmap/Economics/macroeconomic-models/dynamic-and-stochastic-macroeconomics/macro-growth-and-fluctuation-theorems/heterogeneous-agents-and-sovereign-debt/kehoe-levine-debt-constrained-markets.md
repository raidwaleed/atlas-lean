# Kehoe-Levine debt-constrained equilibrium

In economies where agents may default to autarky, a debt-constrained equilibrium at summable positive prices is efficient relative to the allocations that satisfy every agent's participation constraint at every history. Such an equilibrium exists if the agents have constant shares of the aggregate endowment and the same power utility, and an interior efficient allocation with summable multipliers is an equilibrium after transfers.

**Setting.** Take the [Limited-commitment risk-sharing economy](limited-commitment-risk-sharing-economy.md) with finitely many agents and states. A debt-constrained equilibrium consists of date-zero prices $p(s^t)>0$ for history-contingent goods and an allocation such that each agent maximizes utility over plans satisfying the date-zero budget and the participation constraints at every history, and markets clear. Prices are summable: $\sum_t\sum_{s^t}p(s^t)Y(s_t)<\infty$.

**Theorem (Kehoe and Levine 1993).**

In the one-good specialization in which the post-default spot-market option reduces to consuming the protected endowment, any debt-constrained equilibrium at summable positive prices is constrained efficient. This conditional welfare conclusion does not assert existence at summable prices or price support for every interior efficient allocation; those claims require separate hypotheses and statements. Here are two cases, in which $\mathbb{P}(s^t)$ is the probability of the history $s^t$.

- (a) Existence. Let $y_i(s)=\theta_iY(s)$ with constants $\theta_i>0$, and let every agent have the utility $u(c)=c^a$ with the same $a\in(0,1)$. Then the endowments and the prices $p(s^t)=\beta^t\mathbb{P}(s^t)Y(s_t)^{a-1}$, which are summable, are a debt-constrained equilibrium.
- (b) Prices for an efficient allocation. Let the $u_i$ be differentiable on $(0,\infty)$, and let $c^*$ satisfy the participation constraints and $\sum_ic^*_i(s^t)=Y(s_t)$, with all $c^*_i(s^t)>0$. Suppose that there are weights $\alpha_i>0$, summable prices $p(s^t)>0$ and multipliers $\mu_i(s^t)\ge0$ with $\sum_t\beta^t\mathbb{E}[\mu_i(s^t)]<\infty$ such that $\mu_i(s^t)=0$ wherever the constraint of $i$ is slack, and

    $$
    \beta^t\,\mathbb{P}(s^t)\Big(\alpha_i+\sum_{r\le t}\mu_i(s^r)\Big)\,u_i'\big(c^*_i(s^t)\big)=p(s^t)
    $$

    for all $i$ and all histories. Then $c^*$ is a debt-constrained equilibrium at the prices $p$ after transfers of the values $\sum_{t,s^t}p(s^t)\,(c^*_i(s^t)-y_i(s_t))$ at date $0$, whose sum over the agents is $0$.

## Expansion

- A constrained improvement would violate some agent's budget; summability of the prices allows aggregation of the budget inequalities.
- Existence is a separate question. One can truncate to finite horizons, apply a fixed-point theorem with the participation constraints as convex restrictions on each agent's choice set, and pass to the limit using bounded endowments. Which additional hypotheses make this work and give summable prices? In case (a) this is not needed: at the endowments the discounted marginal utilities $\beta^t\mathbb{P}(s^t)\,a\,\theta_i^{a-1}Y(s_t)^{a-1}$ of each agent are proportional to $p$, so every agent's endowment is optimal in its budget, and it satisfies the participation constraints.
- Price support is another one. One can separate the constrained-feasible upper contour set of an interior constrained-efficient allocation by a hyperplane. When does this give summable supporting prices? In case (b) the prices are given. Let $c\ge0$ satisfy the participation constraints and the budget of $i$ after the transfer. By concavity $u_i(c)-u_i(c^*_i)\le u_i'(c^*_i)(c-c^*_i)$ at every history. Multiply by $\beta^t\mathbb{P}(s^t)(\alpha_i+\sum_{r\le t}\mu_i(s^r))$ and add up; all sums converge absolutely, because $u_i(0)$ is finite, $c^*_i$ is bounded and the multipliers and the expenditure are summable. The right side becomes the difference of the expenditures, which is at most $0$. The left side becomes $\alpha_i$ times the difference of the utilities at date $0$ plus the sum over all histories $s^r$ of $\beta^r\mathbb{P}(s^r)\mu_i(s^r)$ times the difference of the continuation utilities at $s^r$. Where $\mu_i(s^r)>0$, the continuation utility of $c^*$ is the autarky value, so this second sum is nonnegative. Hence $c$ is not better than $c^*_i$.

## Depends on

- [Limited-commitment risk-sharing economy](limited-commitment-risk-sharing-economy.md)

## Proof depends on

- [Limited-commitment risk-sharing economy](limited-commitment-risk-sharing-economy.md)

## Sources

- [Kehoe and Levine (1993), Debt-Constrained Asset Markets, Review of Economic Studies 60(4), 865-888](https://doi.org/10.2307/2298103)
