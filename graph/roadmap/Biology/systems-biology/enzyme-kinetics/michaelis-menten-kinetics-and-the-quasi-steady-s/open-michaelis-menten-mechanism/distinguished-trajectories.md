# Distinguished trajectories of the open Michaelis–Menten mechanism

Let $k_0, k_{-1}, e_T \ge 0$ and $k_1, k_2 > 0$ be real numbers with $k_2e_T \ne k_0$. Consider the [open Michaelis–Menten mechanism](../open-michaelis-menten-mechanism-with-substrate-inflow.md)

$$
\dot s = k_0 - k_1(e_T - c)s + k_{-1}c, \qquad \dot c = k_1(e_T - c)s - (k_{-1} + k_2)c .
$$

Let

$$
P_0 = \Bigl(\frac{(k_{-1} + k_2)k_0}{k_1(k_2 e_T - k_0)},\ \frac{k_0}{k_2}\Bigr)
$$

be the [stationary point](stationary-point.md).

**Theorem.**

1. Suppose that $k_2e_T > k_0$. There is a solution $(s,c)$ on $\mathbb R$ with values in the first quadrant $\{s \ge 0,\ c \ge 0\}$ and with $s(t) \to \infty$ as $t \to -\infty$. Any two such solutions differ by a translation of time. Each of them satisfies $c(t) \to e_T$ as $t \to -\infty$ and $(s(t),c(t)) \to P_0$ as $t \to \infty$.
2. Suppose that $k_2e_T < k_0$. There is a solution $(s,c)$ on $\mathbb R$ with $(s(t),c(t)) \to P_0$ as $t \to -\infty$ that has a value in the first quadrant. Any two such solutions differ by a translation of time. Each of them satisfies $s(t) \to \infty$ and $c(t) \to e_T$ as $t \to \infty$.

## Remarks

The source's claims beyond the statement above. On the Poincaré sphere the trajectory of item 1 comes from a saddle at infinity. In each of the two cases the trajectory is a natural candidate for a global slow manifold.

## Depends on

- [Open Michaelis–Menten mechanism with substrate inflow](../open-michaelis-menten-mechanism-with-substrate-inflow.md)
- [Stationary point of the open Michaelis–Menten mechanism](stationary-point.md)

## Proof depends on

- [Global solutions of the open Michaelis–Menten mechanism](global-solutions-in-the-first-quadrant.md)
- [The strip c ≤ e_T for the open Michaelis–Menten mechanism](strip-below-the-total-enzyme.md)
- [Eigenvalues at the stationary point of the open Michaelis–Menten mechanism for an inflow above the maximal clearance rate](eigenvalues-above-the-maximal-clearance-rate.md)
- [Long-time behaviour of the open Michaelis–Menten mechanism for an inflow below the maximal clearance rate](long-time-behaviour-below-the-maximal-clearance-rate.md)
- [Long-time behaviour of the open Michaelis–Menten mechanism for an inflow above the maximal clearance rate](long-time-behaviour-above-the-maximal-clearance-rate.md)
- [Continuous dependence on initial data for a $C^1$ field](../../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/continuous-on-solutions-of-cont-diff-on.md)
- [Local stable and unstable manifold graphs for a hyperbolic map](../../../../../Dynamics/smooth-dynamics/stable-manifold-theorem/homoclinic-points-and-the-two-shift/local-stable-and-unstable-manifold-graphs.md), for the unstable manifold of the saddle, applied to the time-one map after the right-hand side is cut off away from $P_0$

## Expansion

Compare the two items, and the two remarks, with Propositions 2 and 3 of the source.

## Sources

- J. Eilertsen, M. R. Roussel, S. Schnell, S. Walcher, "On the quasi-steady-state approximation in an open Michaelis–Menten reaction mechanism", *AIMS Mathematics* (2021), Propositions 2 and 3 (not read; unverified), <https://doi.org/10.3934/math.2021398> (PMC8208640).
- The form in which the two items are stated here, and their proof, are derived here.
