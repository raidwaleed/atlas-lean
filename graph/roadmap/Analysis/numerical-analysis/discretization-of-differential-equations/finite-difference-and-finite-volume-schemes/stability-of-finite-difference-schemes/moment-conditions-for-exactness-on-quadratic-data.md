# Moment conditions for exactness on quadratic data

Let $r \ge 0$ be an integer, let $c_{-r}, \dots, c_r$ be real numbers, and let $h \ne 0$ and $\nu$ be real numbers. Then the three moment conditions

$$
\sum_{m=-r}^{r} c_m = 1, \qquad \sum_{m=-r}^{r} m\, c_m = -\nu, \qquad \sum_{m=-r}^{r} m^2 c_m = \nu^2
$$

hold if and only if

$$
\sum_{m=-r}^{r} c_m\, q(x + mh) = q(x - \nu h)
$$

for every real polynomial $q$ of degree at most $2$, the zero polynomial included, and every $x \in \mathbb{R}$.

See [Godunov's order barrier for linear monotone schemes](godunov-order-barrier-for-linear-monotone-schemes.md) and [Godunov's order barrier in terms of moments](godunov-order-barrier-in-terms-of-moments.md) for a theorem that assumes the second condition and its form with the moment conditions.

## Remarks

- The second condition says that the [explicit linear scheme](explicit-linear-scheme-on-the-integer-grid.md) with the coefficients $c_m$, applied to the values of $q$ on a grid $x + h\mathbb{Z}$, gives the values of the shifted function $q(\,\cdot - \nu h)$ on this grid.
- For $h = 0$ the second condition says only that $\sum_{m=-r}^{r} c_m = 1$, so the equivalence fails in general.

These remarks are not part of the formal statement.
