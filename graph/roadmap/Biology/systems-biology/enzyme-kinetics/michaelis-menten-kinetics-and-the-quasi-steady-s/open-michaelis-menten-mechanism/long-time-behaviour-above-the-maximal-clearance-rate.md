# Long-time behaviour of the open Michaelis–Menten mechanism for an inflow above the maximal clearance rate

Let $k_0, k_{-1}, e_T \ge 0$ and $k_1, k_2 > 0$ be real numbers with $k_2e_T < k_0$: the inflow $k_0$ exceeds the maximal clearance rate $k_2e_T$. Consider the [open Michaelis–Menten mechanism](../open-michaelis-menten-mechanism-with-substrate-inflow.md)

$$
\dot s = k_0 - k_1(e_T - c)s + k_{-1}c, \qquad \dot c = k_1(e_T - c)s - (k_{-1} + k_2)c .
$$

A solution on $[0,\infty)$ is a pair of real functions $(s,c)$ that satisfies both equations at every $t\ge0$, with two-sided derivatives.

**Theorem.** For every solution $(s,c)$ on $[0,\infty)$ with $s(0) \ge 0$ and $c(0) \ge 0$,

$$
s(t) \to \infty \quad\text{and}\quad c(t) \to e_T \qquad (t \to \infty).
$$

So the substrate accumulates without bound while the enzyme saturates.

See [Long-time behaviour of the open Michaelis–Menten mechanism for an inflow below the maximal clearance rate](long-time-behaviour-below-the-maximal-clearance-rate.md) and [Long-time behaviour of the open Michaelis–Menten mechanism without binding or without product formation](long-time-behaviour-without-binding-or-product-formation.md).

## Proof sketch

If $e_T > 0$, the solution is in the strip $0 \le c \le e_T$ from some time on, and there $\dot s + \dot c = k_0 - k_2c \ge k_0 - k_2e_T > 0$. So $s + c \to \infty$, and $s \to \infty$ since $c$ is bounded. If $e_T = 0$, then $\dot c \le -(k_{-1} + k_2)c$, so $c \to 0$ and $\dot s + \dot c \to k_0 > 0$, and again $s \to \infty$. Finally $\dot c = (k_1s + k_{-1} + k_2)(w(s) - c)$ with $w(s) = k_1e_Ts/(k_1s + k_{-1} + k_2) \to e_T$, which gives $c \to e_T$. On the Poincaré sphere this says that the point at infinity in the direction of the $s$-axis attracts the first quadrant, along the line $c = e_T$.

## Sources

- J. Eilertsen, M. R. Roussel, S. Schnell, S. Walcher, "On the quasi-steady-state approximation in an open Michaelis–Menten reaction mechanism", *AIMS Mathematics* (2021), Proposition 3 (not read; unverified), <https://doi.org/10.3934/math.2021398> (PMC8208640).
