# Holmström's sufficient statistic principle

In a [principal–agent moral hazard problem](principal-agent-first-order-model.md) with a risk-neutral principal, suppose that the density $f(x,y\mid a)$ with respect to $\nu$ is differentiable in $a$, that $u$ is differentiable, that $c$ is differentiable with $c'\gt 0$ on $A$, that for every contract $s$ the agent's expected utility may be differentiated under the integral sign, $\partial_a U(s,a)=\int u(s)\,f_a(\cdot\mid a)\,d\nu-c'(a)$ (as it may when there are only finitely many outcome–signal pairs), and that the relaxed problem has a solution and the first-order approach is valid both for contracts depending on $x$ alone and for contracts depending on $(x,y)$. Then the following hold.

1. (Characterization.) Let $s$ be an optimal contract implementing an action $a^*$ in the interior of $A$. There are multipliers $\lambda\ge 0$ and $\mu\gt 0$ such that, for $\nu$-almost every $(x,y)$ with $f(x,y\mid a^*)\gt 0$ at which the lower bound on wages does not bind,

    $$
    \frac{1}{u'\bigl(s(x,y)\bigr)}=\lambda+\mu\,\frac{f_a(x,y\mid a^*)}{f(x,y\mid a^*)}.
    $$

2. (Informativeness.) Let $s(x)$ be an optimal contract among the contracts that depend on the outcome $x$ alone, implementing an action $a^*$ in the interior of $A$, and suppose that wages are not bounded below. If $y$ is [informative about $a$ at $a^*$](sufficient-statistic-and-informativeness.md), that is, $f_a(x,y\mid a^*)/f(x,y\mid a^*)$ is not almost everywhere under the action law $f(\cdot\mid a^*)\,d\nu$ a function of $x$ alone, then there is a contract $s'(x,y)$ that makes both parties weakly better off and one of them strictly better off. Conversely, if such a contract $s'(x,y)$ exists, then $y$ is informative about $a$, that is, $x$ is not a sufficient statistic for $(x,y)$ with respect to $a$.

Thus a signal that is informative about the action the contract implements belongs in an optimal contract, and a signal that the outcome renders uninformative at every action is worthless.

## Depends on

- [Principal–agent problem and the first-order approach](principal-agent-first-order-model.md)
- [Sufficient statistics and informative signals](sufficient-statistic-and-informativeness.md)

## Informally uses

- [Karush–Kuhn–Tucker conditions](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)

## Expansion

A proof must derive the pointwise characterization from the Lagrangian of the relaxed problem, a condition imposed separately at each $(x,y)$ on wage functions, and show, using the differentiability of $u$ and $c$, the inequality $c'\gt 0$ and the interiority of $a^*$, that the multiplier $\mu$ of the agent's first-order condition is strictly positive. When $y$ is informative about $a$ at $a^*$, the likelihood ratio $f_a(x,y\mid a^*)/f(x,y\mid a^*)$ is not almost everywhere a function of $x$ alone, so the optimal contract among those depending on $x$ alone violates the characterization of the optimum of the relaxed problem over contracts depending on $(x,y)$; validity of the first-order approach then yields a contract depending on $(x,y)$ that the agent accepts and the principal strictly prefers. When $x$ is a sufficient statistic, the conditional law of $y$ given $x$ does not depend on the action, so replacing a contract $s'(x,y)$ by the contract that pays the agent the conditional expectation of $u\bigl(s'(x,y)\bigr)$ given $x$ in utility terms gives the agent the same expected utility at every action and, by concavity of $u$, costs the principal no more.

## Related topics

- [Holmström optimal risk-sharing rule under moral hazard](../holmstrom-moral-hazard-and-agency/holmstrom-optimal-sharing-rule.md): the condition in part 1 for finitely many outcomes, with a proof sketch.
- [Holmström's informativeness principle](../holmstrom-moral-hazard-and-agency/holmstrom-informativeness-principle.md): part 2 for finitely many outcomes and signals, with a proof sketch.

## Sources

- Bengt Holmström, "Moral Hazard and Observability", *The Bell Journal of Economics* 10(1):74–91, 1979, [doi:10.2307/3003320](https://doi.org/10.2307/3003320), Section 4, condition (13) and Proposition 1 (strict positivity of the multiplier of the agent's first-order condition), and Section 5, Proposition 3.
