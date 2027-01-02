# Equilibrium of the closed monocentric city

Take the closed city with absentee landlords of the [monocentric city model](monocentric-city-model.md), under the following assumptions.

- **Preferences.** The utility $U : (0, \infty)^2 \to \mathbb{R}$, a function of the amount $z$ of the composite good and the lot size $s$, is continuous, strictly increasing in each variable and [strictly quasiconcave](../../../consumer-theory/marshallian-demand/strict-quasiconcave-on.md). Let $J$ be the set of its values. Every level is reached at every lot size and at every amount of the composite good: for $u \in J$ and $s > 0$ there is $z > 0$ with $U(z, s) = u$, and for $u \in J$ and $z > 0$ there is $s > 0$ with $U(z, s) = u$.
- **Land is a normal good.** Let $Z(s, u)$ be the amount $z$ with $U(z, s) = u$. For $\rho > 0$ and $u \in J$ the function $s \mapsto Z(s, u) + \rho s$ has exactly one minimiser on $(0, \infty)$ (this follows from the assumptions on $U$), the compensated demand $h(\rho, u)$ for land. Suppose that $h(\rho, u) \le h(\rho, u')$ for all $\rho > 0$ and all $u < u'$ in $J$.
- **Commuting.** The income is $Y > 0$. The commuting cost $T : [0, \infty) \to [0, \infty)$ is continuous and strictly increasing with $T(0) = 0$, and $T(\bar x) = Y$ for some $\bar x > 0$.
- **Land.** The density $L$ of land is measurable, positive on $(0, \bar x)$ and has a finite integral over $(0, \bar x)$. The agricultural rent is $R_A > 0$.

For $u \in J$ and $0 \le x < \bar x$ let

$$\psi(x, u) = \sup_{s > 0} \frac{Y - T(x) - Z(s, u)}{s}$$

be the bid rent. Under these assumptions the supremum is positive and attained at exactly one lot size $s(x, u)$.

Then for every population $N > 0$ there are exactly one utility level $u^* \in J$ and exactly one distance $x_f \in (0, \bar x)$ with

$$\psi(x_f, u^*) = R_A \qquad \text{and} \qquad \int_0^{x_f} \frac{L(x)}{s(x, u^*)} \, dx = N.$$

So the closed city has exactly one equilibrium with its boundary in $(0, \bar x)$: the land rent is $\max\{\psi(x, u^*), R_A\}$ for $0 \le x < \bar x$, and the density of households is $L(x)/s(x, u^*)$ for $0 \le x \le x_f$.

## Expansion

The bid rent is continuous, strictly decreasing in the distance and in the utility level, and it tends to $\infty$ and to $0$ as $u$ tends to the lower and the upper end of $J$. So the condition $\psi(x_f, u) = R_A$ defines a boundary $x_f(u) > 0$ for all $u$ below some level, and this boundary moves inwards as $u$ grows. A higher level $u$ lowers the bid rent at each distance, and because land is a normal good, the lot size does not fall. So the population that the city can hold at the level $u$ is a continuous and strictly decreasing function of $u$. It tends to $0$ when the boundary reaches the centre, and to $\infty$ at the lower end of $J$, where lot sizes tend to $0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Fujita's book for the existence and uniqueness of the equilibrium of the closed city with absentee landlords, compare the assumptions on preferences, commuting costs and land with it and give the place.

## Depends on

- [Monocentric city model](monocentric-city-model.md)
- [Strict quasiconcavity on a convex set](../../../consumer-theory/marshallian-demand/strict-quasiconcave-on.md)

## Proof depends on

- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md), for the continuity of the population in the utility level
- [Fatou's lemma](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md), for the unbounded population at low utility levels

## Sources

- M. Fujita, *Urban Economic Theory: Land Use and City Size*, Cambridge University Press, 1989, [doi:10.1017/cbo9780511625862](https://doi.org/10.1017/cbo9780511625862) (not read; unverified).
