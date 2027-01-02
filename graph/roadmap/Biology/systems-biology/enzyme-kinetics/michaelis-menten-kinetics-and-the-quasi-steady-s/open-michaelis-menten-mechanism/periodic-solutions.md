# Periodic solutions of the open Michaelis–Menten mechanism

Let $k_0, k_1, k_{-1}, k_2, e_T \ge 0$ be real numbers. Consider the [open Michaelis–Menten mechanism](../open-michaelis-menten-mechanism-with-substrate-inflow.md)

$$
\dot s = k_0 - k_1(e_T - c)s + k_{-1}c, \qquad \dot c = k_1(e_T - c)s - (k_{-1} + k_2)c .
$$

A solution on $[0,\infty)$ is a pair of real functions $(s,c)$ that satisfies both equations at every $t\ge0$, with two-sided derivatives.

**Theorem.** Let $(s,c)$ be a solution on $[0,\infty)$ with $s(0) \ge 0$ and $c(0) \ge 0$, and let $T > 0$ be such that $s(t + T) = s(t)$ and $c(t + T) = c(t)$ for all $t \ge 0$. Then $s$ and $c$ are constant on $[0,\infty)$.

So there are no non-constant periodic orbits in the first quadrant.

## Proof sketch

Suppose that $k_{-1} + k_2 > 0$ and $e_T > 0$. A periodic solution that starts in the first quadrant lies in the strip $0 \le c \le e_T$, which it enters and does not leave; see [The strip c ≤ e_T for the open Michaelis–Menten mechanism](strip-below-the-total-enzyme.md). In the strip the divergence $-(k_1(e_T - c) + k_1s + k_{-1} + k_2)$ of the right-hand side is negative, so Bendixson's criterion excludes non-constant periodic orbits. If $k_{-1} + k_2 = 0$ or $e_T = 0$, then $|e_T - c|$ or $c$, respectively, is nonincreasing along the solution, so $c$ is constant. Since $s + c$ is periodic with the then constant derivative $k_0 - k_2c$, this derivative is $0$, and $s$ is constant too.

## Sources

- J. Eilertsen, M. R. Roussel, S. Schnell, S. Walcher, "On the quasi-steady-state approximation in an open Michaelis–Menten reaction mechanism", *AIMS Mathematics* (2021), Lemma 1(d) (not read; unverified), <https://doi.org/10.3934/math.2021398> (PMC8208640).
