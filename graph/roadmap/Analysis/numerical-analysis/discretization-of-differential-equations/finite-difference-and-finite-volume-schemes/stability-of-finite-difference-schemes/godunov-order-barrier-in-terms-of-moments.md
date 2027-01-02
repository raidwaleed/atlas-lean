# Godunov's order barrier in terms of moments

Let $r \ge 0$ be an integer, let $c_{-r}, \dots, c_r$ be real numbers, and let $S$ be the [explicit linear scheme](explicit-linear-scheme-on-the-integer-grid.md) with these coefficients, $(SU)_j = \sum_{m=-r}^{r} c_m U_{j+m}$ for $U : \mathbb{Z} \to \mathbb{R}$ and $j \in \mathbb{Z}$. Let $\nu$ be a real number with

$$
\sum_{m=-r}^{r} c_m = 1, \qquad \sum_{m=-r}^{r} m\, c_m = -\nu, \qquad \sum_{m=-r}^{r} m^2 c_m = \nu^2,
$$

and suppose that $S$ maps every nondecreasing sequence $\mathbb{Z} \to \mathbb{R}$ to a nondecreasing sequence. Then $\nu$ is an integer with $|\nu| \le r$, the coefficients are $c_{-\nu} = 1$ and $c_m = 0$ for every other $m$ with $-r \le m \le r$, and $(SU)_j = U_{j-\nu}$ for all $U : \mathbb{Z} \to \mathbb{R}$ and $j \in \mathbb{Z}$.

See [Godunov's order barrier for linear monotone schemes](godunov-order-barrier-for-linear-monotone-schemes.md) for the form in which the scheme is exact on quadratic data.

## Proof sketch

By [monotonicity preservation](monotonicity-preservation-by-explicit-linear-schemes.md) all $c_m$ are nonnegative. The [Cauchy–Schwarz inequality](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md) for the vectors $(\sqrt{c_m})_m$ and $(m\sqrt{c_m})_m$ gives

$$
\nu^2 = \Bigl(\sum_m m\, c_m\Bigr)^2 \le \Bigl(\sum_m c_m\Bigr)\Bigl(\sum_m m^2 c_m\Bigr) = \nu^2 .
$$

So equality holds and the second vector is a multiple of the first, which is not zero. Hence $m$ takes a single value $m_0$ on the indices with $c_m \ne 0$. The first two conditions then give $c_{m_0} = 1$ and $m_0 = -\nu$.
