# Eigenvalues at the stationary point of the open Michaelis–Menten mechanism for an inflow below the maximal clearance rate

Let $k_0, k_{-1} \ge 0$ and $k_1, k_2 > 0$ be real numbers, and let $e_T$ be a real number with $k_2e_T > k_0$. Consider the [open Michaelis–Menten mechanism](../open-michaelis-menten-mechanism-with-substrate-inflow.md)

$$
\dot s = k_0 - k_1(e_T - c)s + k_{-1}c, \qquad \dot c = k_1(e_T - c)s - (k_{-1} + k_2)c .
$$

The Jacobian matrix of the right-hand side at a state $(s,c)$ is

$$
J(s,c) = \begin{pmatrix} -k_1(e_T - c) & k_1s + k_{-1} \\ k_1(e_T - c) & -(k_1s + k_{-1} + k_2) \end{pmatrix}.
$$

Let

$$
P_0 = \Bigl(\frac{(k_{-1} + k_2)k_0}{k_1(k_2 e_T - k_0)},\ \frac{k_0}{k_2}\Bigr)
$$

be the [stationary point](stationary-point.md).

**Theorem.** There are real numbers $\mu_1 < 0$ and $\mu_2 < 0$ such that the characteristic polynomial of $J(P_0)$ is $(X - \mu_1)(X - \mu_2)$.

So both eigenvalues of $J(P_0)$ are real and negative, and $P_0$ is an attracting node, an improper one if $\mu_1 = \mu_2$.

See [Long-time behaviour of the open Michaelis–Menten mechanism for an inflow below the maximal clearance rate](long-time-behaviour-below-the-maximal-clearance-rate.md).

## Proof sketch

At $P_0$ one has $k_1(e_T - c) = k_1(k_2e_T - k_0)/k_2 > 0$ and $s \ge 0$. So $J(P_0)$ has negative trace and the determinant $k_1(k_2e_T - k_0) > 0$, and the product of its entries off the diagonal is at least $0$, which makes the eigenvalues real.

## Sources

- J. Eilertsen, M. R. Roussel, S. Schnell, S. Walcher, "On the quasi-steady-state approximation in an open Michaelis–Menten reaction mechanism", *AIMS Mathematics* (2021), Lemma 1(b) (not read; unverified), <https://doi.org/10.3934/math.2021398> (PMC8208640).
