# Stationary point of the open Michaelis–Menten mechanism

Let $k_0, k_1, k_{-1}, k_2, e_T$ be real numbers with $k_1 \ne 0$, $k_2 \ne 0$ and $k_2e_T \ne k_0$. Consider the [open Michaelis–Menten mechanism](../open-michaelis-menten-mechanism-with-substrate-inflow.md)

$$
\dot s = k_0 - k_1(e_T - c)s + k_{-1}c, \qquad \dot c = k_1(e_T - c)s - (k_{-1} + k_2)c .
$$

**Theorem.** The two right-hand sides vanish at a state $(s,c) \in \mathbb R^2$ if and only if $(s,c) = P_0$, where

$$
P_0 = \Bigl(\frac{(k_{-1} + k_2)k_0}{k_1(k_2 e_T - k_0)},\ \frac{k_0}{k_2}\Bigr).
$$

See [Eigenvalues at the stationary point of the open Michaelis–Menten mechanism for an inflow below the maximal clearance rate](eigenvalues-below-the-maximal-clearance-rate.md) and [Eigenvalues at the stationary point of the open Michaelis–Menten mechanism for an inflow above the maximal clearance rate](eigenvalues-above-the-maximal-clearance-rate.md).

## Remarks

The source's claims beyond the statement above. Suppose in addition that $k_0, k_{-1}, e_T \ge 0$ and $k_1, k_2 > 0$. Then $P_0$ lies in the first quadrant $\{s \ge 0,\ c \ge 0\}$ if and only if $k_2e_T > k_0$, and in the second quadrant $\{s < 0,\ c > 0\}$ if and only if $k_2e_T < k_0$.

## Proof sketch

If both right-hand sides vanish, their sum $k_0 - k_2c$ vanishes, so $c = k_0/k_2$. Then $e_T - c = (k_2e_T - k_0)/k_2 \ne 0$, and $k_1(e_T - c)s = (k_{-1} + k_2)c$ gives $s$.

## Sources

- J. Eilertsen, M. R. Roussel, S. Schnell, S. Walcher, "On the quasi-steady-state approximation in an open Michaelis–Menten reaction mechanism", *AIMS Mathematics* (2021), Lemma 1(b) and Eqs. (3.1)–(3.3) (not read; unverified), <https://doi.org/10.3934/math.2021398> (PMC8208640).
