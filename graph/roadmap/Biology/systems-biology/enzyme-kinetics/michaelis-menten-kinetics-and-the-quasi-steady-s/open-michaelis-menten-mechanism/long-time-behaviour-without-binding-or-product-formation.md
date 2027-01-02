# Long-time behaviour of the open Michaelis–Menten mechanism without binding or without product formation

Let $k_0 > 0$ and $k_1, k_{-1}, k_2, e_T \ge 0$ be real numbers with $k_1 = 0$ or $k_2 = 0$. Consider the [open Michaelis–Menten mechanism](../open-michaelis-menten-mechanism-with-substrate-inflow.md)

$$
\dot s = k_0 - k_1(e_T - c)s + k_{-1}c, \qquad \dot c = k_1(e_T - c)s - (k_{-1} + k_2)c .
$$

A solution on $[0,\infty)$ is a pair of real functions $(s,c)$ that satisfies both equations at every $t\ge0$, with two-sided derivatives.

**Theorem.** Let $(s,c)$ be a solution on $[0,\infty)$ with $s(0) \ge 0$ and $c(0) \ge 0$.

1. If $k_2 = 0$ and $k_1 > 0$, then $s(t) \to \infty$ and $c(t) \to e_T$ as $t \to \infty$.
2. If $k_1 = 0$, then $s(t) \to \infty$ as $t \to \infty$ and $c(t) = c(0)e^{-(k_{-1}+k_2)t}$ for every $t \ge 0$. So $c(t)$ need not tend to $e_T$, for instance if $c(0) = 0 < e_T$.

## Proof sketch

The solution stays in the first quadrant.

Let $k_2 = 0$ and $k_1 > 0$. Then $\dot s + \dot c = k_0$, and $\dot c \le 0$ whenever $c \ge e_T$, so $c \le \max(c(0), e_T)$. Hence $s \to \infty$. Since $\dot c = (k_1s + k_{-1})(w(s) - c)$ for $s > 0$, with $w(s) = k_1e_Ts/(k_1s + k_{-1}) \to e_T$ as $s \to \infty$, also $c \to e_T$.

Let $k_1 = 0$. Then $\dot s = k_0 + k_{-1}c \ge k_0 > 0$, so $s \to \infty$, and $\dot c = -(k_{-1} + k_2)c$ gives the formula for $c$.

## Depends on

- [Open Michaelis–Menten mechanism with substrate inflow](../open-michaelis-menten-mechanism-with-substrate-inflow.md)

## Proof depends on

- [Global solutions of the open Michaelis–Menten mechanism](global-solutions-in-the-first-quadrant.md), for the first quadrant
- [Long-time behaviour of the open Michaelis–Menten mechanism for an inflow above the maximal clearance rate](long-time-behaviour-above-the-maximal-clearance-rate.md), whose proof gives the last step of item 1

## Expansion

Check whether Proposition 3 of the source covers $k_1 = 0$ or $k_2 = 0$, and write out the convergence of $c$ in item 1.

## Sources

- J. Eilertsen, M. R. Roussel, S. Schnell, S. Walcher, "On the quasi-steady-state approximation in an open Michaelis–Menten reaction mechanism", *AIMS Mathematics* (2021), Proposition 3 (not read; unverified), <https://doi.org/10.3934/math.2021398> (PMC8208640), for the limits when $k_2e_T < k_0$.
- The result is derived here. It covers the cases $k_1 = 0$ and $k_2 = 0$, which the theorem of the page on the inflow above the maximal clearance rate leaves out.
