# Global solutions of the open Michaelis–Menten mechanism

Let $k_0, k_1, k_{-1}, k_2, e_T \ge 0$ be real numbers. Consider the [open Michaelis–Menten mechanism](../open-michaelis-menten-mechanism-with-substrate-inflow.md)

$$
\dot s = k_0 - k_1(e_T - c)s + k_{-1}c, \qquad \dot c = k_1(e_T - c)s - (k_{-1} + k_2)c .
$$

A solution on $[0,\infty)$ is a pair of real functions $(s,c)$ that satisfies both equations at every $t\ge0$, with two-sided derivatives.

**Theorem.** For all real $s_0 \ge 0$ and $c_0 \ge 0$ there is a solution $(s,c)$ on $[0,\infty)$ with $s(0) = s_0$ and $c(0) = c_0$, and with $s(t) \ge 0$ and $c(t) \ge 0$ for all $t \ge 0$.

See [The strip c ≤ e_T for the open Michaelis–Menten mechanism](strip-below-the-total-enzyme.md).

## Remarks

The source's claims beyond the statement above. The first quadrant $\{s \ge 0,\ c \ge 0\}$ is positively invariant: every solution on $[0,\infty)$ that starts in it stays in it. This follows from the theorem, since the right-hand sides are polynomials in $(s,c)$, so that a solution on $[0,\infty)$ is determined there by its initial values.

## Proof sketch

In the first quadrant one has $\dot s = k_0 + k_{-1}c \ge 0$ where $s = 0$, and $\dot c = k_1e_Ts \ge 0$ where $c = 0$, so solutions do not leave it. Adding the two equations gives $\dot s + \dot c = k_0 - k_2c \le k_0$ there, so solutions stay bounded on finite intervals.

## Sources

- J. Eilertsen, M. R. Roussel, S. Schnell, S. Walcher, "On the quasi-steady-state approximation in an open Michaelis–Menten reaction mechanism", *AIMS Mathematics* (2021), Lemma 1(c) (not read; unverified), <https://doi.org/10.3934/math.2021398> (PMC8208640).
