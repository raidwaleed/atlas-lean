# Optimal relational contracts under moral hazard pay two levels

In [relational contracts](relational-contracts-between-a-principal-and-an-agent.md), suppose the agent's cost parameter $\theta_t$ is observed by both parties but his action $e_t$ is not, so that a stationary contract pays $W(\theta, y) = w + b(\theta, y)$ and specifies an effort schedule $e(\theta)$; effort is a continuous choice with $c_e, c_{ee} > 0$; the density $f(y \mid e)$ of $F(y \mid e)$ is positive for $\underline y < y < \bar y$, is continuously differentiable in $e$ as a map into $L^1(\mathcal Y)$, with one-sided derivatives at the ends of the effort interval, and has the monotone likelihood ratio property; and $F(y \mid e = c^{-1}(x; \theta))$ is convex in $x$ for every $\theta$, where $c^{-1}(\cdot\,; \theta)$ inverts $c(\cdot, \theta)$. Then, if some optimal contract is bounded in the sense of [dynamic enforcement](stationary-relational-contracts-are-limited-by-dynamic-enforcement.md) and the agent accepts its first offer, some optimal stationary contract implements an effort schedule $e(\theta) \le e^{FB}(\theta)$, with expected surplus $s$, such that for each $\theta$, either $e(\theta) = e^{FB}(\theta)$, or $e(\theta) < e^{FB}(\theta)$ and the payments are one-step: $W(\theta, y) = \underline W$ for all $y < \hat y(\theta)$ and $W(\theta, y) = \bar W$ for all $y \ge \hat y(\theta)$, where $\bar W = \underline W + \frac{\delta}{1 - \delta}(s - \bar s)$ and $\hat y(\theta)$ is a point below which the likelihood ratio $(f_e/f)(y \mid e(\theta))$ is at most $0$ and above which it is at least $0$.

The smoothness of the density and the conditions on the optimal contract are added here. An optimal contract may involve no trade at all and so implement no effort schedule, and without the smoothness the likelihood ratio need not change sign.

## Depends on

- [Stationary relational contracts are limited by dynamic enforcement](stationary-relational-contracts-are-limited-by-dynamic-enforcement.md)

## Proof depends on

None.

## Sources

- J. Levin, "Relational incentive contracts", *American Economic Review* 93(3) (2003), 835–857: Section III.B, the assumptions (the Mirrlees–Rogerson conditions) and Theorem 6, with the proof in the Appendix. The source's proof replaces incentive compatibility by its first-order condition under these conditions.
