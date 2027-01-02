# The strip c ≤ e_T for the open Michaelis–Menten mechanism

Let $k_0, k_1, k_{-1}, k_2 \ge 0$ be real numbers with $k_{-1} + k_2 > 0$, and let $e_T > 0$. Consider the [open Michaelis–Menten mechanism](../open-michaelis-menten-mechanism-with-substrate-inflow.md)

$$
\dot s = k_0 - k_1(e_T - c)s + k_{-1}c, \qquad \dot c = k_1(e_T - c)s - (k_{-1} + k_2)c .
$$

A solution on $[0,\infty)$ is a pair of real functions $(s,c)$ that satisfies both equations at every $t\ge0$, with two-sided derivatives.

**Theorem.** For every solution $(s,c)$ on $[0,\infty)$ with $s(0) \ge 0$ and $c(0) \ge 0$ there is a time $T > 0$ with $c(t) \le e_T$ for all $t \ge T$.

See [Global solutions of the open Michaelis–Menten mechanism](global-solutions-in-the-first-quadrant.md).

## Remarks

The source's claims beyond the statement above. The strip $\{s \ge 0,\ 0 \le c \le e_T\}$ is positively invariant.

## Proof sketch

In the first quadrant $\dot c \le -(k_{-1} + k_2)e_T$ whenever $c \ge e_T$. The right-hand side is at most $0$, so $c$ does not rise above $e_T$ once it is at most $e_T$. For $k_{-1} + k_2 > 0$ and $e_T > 0$ it is negative: if $c(0) > e_T$, then $c$ falls to $e_T$ by the time $(c(0) - e_T)/((k_{-1} + k_2)e_T)$; if $c(0) \le e_T$, every $T > 0$ will do.

## Sources

- J. Eilertsen, M. R. Roussel, S. Schnell, S. Walcher, "On the quasi-steady-state approximation in an open Michaelis–Menten reaction mechanism", *AIMS Mathematics* (2021), Lemma 1(c) (not read; unverified), <https://doi.org/10.3934/math.2021398> (PMC8208640).
