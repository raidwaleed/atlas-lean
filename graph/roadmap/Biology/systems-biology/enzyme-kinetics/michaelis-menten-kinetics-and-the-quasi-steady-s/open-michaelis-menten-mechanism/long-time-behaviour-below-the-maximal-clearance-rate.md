# Long-time behaviour of the open Michaelis–Menten mechanism for an inflow below the maximal clearance rate

Let $k_0, k_{-1} \ge 0$ and $k_1, k_2 > 0$ be real numbers, and let $e_T$ be a real number with $k_2e_T > k_0$: the inflow $k_0$ is less than the maximal clearance rate $k_2e_T$. Consider the [open Michaelis–Menten mechanism](../open-michaelis-menten-mechanism-with-substrate-inflow.md)

$$
\dot s = k_0 - k_1(e_T - c)s + k_{-1}c, \qquad \dot c = k_1(e_T - c)s - (k_{-1} + k_2)c .
$$

A solution on $[0,\infty)$ is a pair of real functions $(s,c)$ that satisfies both equations at every $t\ge0$, with two-sided derivatives.

**Theorem.** For every solution $(s,c)$ on $[0,\infty)$ with $s(0) \ge 0$ and $c(0) \ge 0$,

$$
(s(t), c(t)) \to P_0 = \Bigl(\frac{(k_{-1} + k_2)k_0}{k_1(k_2 e_T - k_0)},\ \frac{k_0}{k_2}\Bigr) \qquad (t \to \infty).
$$

See [Stationary point of the open Michaelis–Menten mechanism](stationary-point.md) and [Long-time behaviour of the open Michaelis–Menten mechanism for an inflow above the maximal clearance rate](long-time-behaviour-above-the-maximal-clearance-rate.md).

## Proof sketch

The solution is bounded. It enters the strip $0 \le c \le e_T$ and stays there. Choose $\eta > 0$ with $k_2(e_T - \eta) > k_0$. While $s$ is large enough and $c < e_T - \eta$, $\dot c$ is at least $1$, so $c$ reaches $e_T - \eta$ in a bounded time, in which $s$ grows by a bounded amount. After that, as long as $s$ stays large, $c \ge e_T - \eta$ and $\dot s + \dot c = k_0 - k_2c \le k_0 - k_2(e_T - \eta) < 0$. There are [no non-constant periodic orbits](periodic-solutions.md) in the first quadrant, and $P_0$ is the only stationary point and an [attracting node](eigenvalues-below-the-maximal-clearance-rate.md). So the Poincaré–Bendixson theorem gives the convergence to $P_0$.

## Sources

- J. Eilertsen, M. R. Roussel, S. Schnell, S. Walcher, "On the quasi-steady-state approximation in an open Michaelis–Menten reaction mechanism", *AIMS Mathematics* (2021), Proposition 2 (not read; unverified), <https://doi.org/10.3934/math.2021398> (PMC8208640).
