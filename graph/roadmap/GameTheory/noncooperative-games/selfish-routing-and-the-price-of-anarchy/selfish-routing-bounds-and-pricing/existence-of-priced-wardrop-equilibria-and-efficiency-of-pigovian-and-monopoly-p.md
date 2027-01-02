# Existence of priced Wardrop equilibria and efficiency of Pigovian and monopoly prices

Consider finitely many parallel links with latencies $\ell_i : \mathbb{R} \to \mathbb{R}$ that are continuous and nondecreasing on $[0, \infty)$, a demand $d \ge 0$ and a reservation utility $R \in \mathbb{R}$. A flow $x$ is *feasible* if $x_i \ge 0$ for every $i$ and $\sum_i x_i \le d$. A *social optimum* is a feasible flow that maximizes the [social surplus](../priced-social-surplus.md) $\sum_i x_i\,(R - \ell_i(x_i))$ over the feasible flows.

1. For every price vector $p$ with $p_i \ge 0$ for every $i$, the [priced Wardrop equilibria](../is-priced-wardrop.md) are exactly the feasible flows that minimize the potential $\sum_i \int_0^{x_i} (\ell_i(t) + p_i)\,dt - R \sum_i x_i$ over the feasible flows, and there is at least one.
2. If every $\ell_i$ is differentiable at every point of $[0, \infty)$, then every social optimum $x$ is a priced Wardrop equilibrium at its marginal-cost (Pigovian) prices $p_i = x_i\,\ell_i'(x_i)$.
3. Let one monopolist own all links and set prices $p^M$, let $x^M$ be a priced Wardrop equilibrium at $p^M$, and suppose that no prices $p$ with a priced Wardrop equilibrium $x$ at $p$ give a larger [profit](../priced-provider-profit.md) $\sum_i p_i x_i$ than $p^M$ with $x^M$. Then $x^M$ is a social optimum, and the monopolist's profit plus the [consumer surplus](../priced-consumer-surplus.md) equals the optimal social surplus. The consumer surplus is zero, and $p^M_i = R - \ell_i(x^M_i)$ for every link $i$ with $x^M_i > 0$.

## Remarks

The source's claims beyond the statement above. Item 1 holds for every price vector $p$, also with negative prices (subsidies), if the conditions of a priced Wardrop equilibrium are read for such prices. Derived here: adding one constant to every price and to $R$ changes neither these conditions nor the potential, and a large constant makes every price nonnegative.

In item 3 the equilibrium $x^M$ has to be one with the largest profit. Derived here: for one link with $\ell = 0$ and $d = R = 1$, the price $1$ is profit-maximizing, with the equilibrium $1$. The flow $0$ is an equilibrium at the same price too, but its social surplus is $0$ and the optimal one is $1$.

## Proof sketch

*Item 1.* The unused demand $d - \sum_i x_i$ can be seen as the flow on one more link of constant cost $R$. Then the priced Wardrop equilibria are the Wardrop equilibria of one commodity with demand $d$. The Beckmann potential of this instance is the potential above plus the constant $Rd$, it is convex, and [Wardrop equilibria are the minimizers of the Beckmann potential](../wardrop-equilibria-minimize-the-beckmann-potential.md). The feasible set is compact, so there is a minimizer.

*Item 2.* For $d = 0$ the only feasible flow is $0$, and it is an equilibrium. For $d > 0$ the derivatives of the active constraints are linearly independent, so the [Karush–Kuhn–Tucker conditions](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/karush-kuhn-tucker-inequality.md) at a social optimum $x$ give $\mu \ge 0$ and $\lambda_i \ge 0$ with $\ell_i(x_i) + x_i\ell_i'(x_i) = R - \mu + \lambda_i$, $\lambda_i x_i = 0$ and $\mu\,(\sum_i x_i - d) = 0$. These are the conditions of an equilibrium at the prices $x_i\ell_i'(x_i)$, and these prices are nonnegative because $\ell_i$ is nondecreasing.

*Item 3.* At an equilibrium a link with positive flow costs at most $R$, so the profit is at most the social surplus. Let $y$ be any feasible flow. Put $y'_i = y_i$ if $\ell_i(y_i) \le R$ and $y'_i = 0$ otherwise. With the price $R - \ell_i(y'_i)$ if $y'_i > 0$ and $\max(R - \ell_i(0), 0)$ if $y'_i = 0$, the flow $y'$ is an equilibrium, and its profit is at least the social surplus of $y$. So the largest profit is at least the social surplus of every feasible flow. Hence $x^M$ is a social optimum, its profit is its whole social surplus, and the consumer surplus is zero. It is the sum of the nonnegative terms $x^M_i\,(R - \ell_i(x^M_i) - p^M_i)$, so each of them is zero, which gives the prices on the links with positive flow. For differentiable latencies, $x^M$ therefore satisfies the first-order conditions of the social problem in item 2.

## Sources

- Asuman Ozdaglar and R. Srikant, "Incentives and Pricing in Communications Networks", Algorithmic Game Theory, Cambridge University Press, 2007.
- Daron Acemoglu and Asuman Ozdaglar, "Competition and Efficiency in Congested Markets", Mathematics of Operations Research, 2007.
