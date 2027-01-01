# Rosenthal's inequality

**Theorem (Rosenthal).** For every real $p \ge 2$ there are constants $k_p > 0$ and $K_p > 0$, depending only on $p$, such that the following holds for every integer $n \ge 0$, where an empty sum is $0$, and all independent real random variables $X_1, \dots, X_n$ with $E X_i = 0$ and $E|X_i|^p < \infty$. Put

$$
T = \sum_{i=1}^n E|X_i|^p, \qquad U = \sum_{i=1}^n E X_i^2 .
$$

Then

$$
k_p \max\bigl(T, U^{p/2}\bigr) \le E\Big|\sum_{i=1}^n X_i\Big|^p \le K_p \bigl(T + U^{p/2}\bigr) .
$$

In particular, $E|\sum_{i=1}^n X_i|^p \le 2 K_p \max(T, U^{p/2})$.

See [Order of the best constant in Rosenthal's inequality](order-of-the-best-constant-in-rosenthals-inequality.md).

## Proof sketch

If $n = 0$, all three terms are $0$. Let $n \ge 1$. By the [Marcinkiewicz-Zygmund inequality](marcinkiewicz-zygmund-inequality.md), $E|\sum_{i=1}^n X_i|^p$ lies between two positive constants, depending only on $p$, times

$$
W = E\Big(\sum_{i=1}^n X_i^2\Big)^{p/2} .
$$

For the lower bound, $W \ge T$, since $(\sum_{i=1}^n y_i)^{p/2} \ge \sum_{i=1}^n y_i^{p/2}$ for nonnegative $y_i$ and $p/2 \ge 1$, and $W \ge U^{p/2}$ by Jensen's inequality. For the upper bound, $W$ is at most a constant depending only on $p$ times $T + U^{p/2}$, by a moment bound for sums of independent nonnegative random variables, applied to the $X_i^2$.

There are other ways to both bounds. The lower bound combines $E|\sum_{i=1}^n X_i|^p \ge (E(\sum_{i=1}^n X_i)^2)^{p/2} = U^{p/2}$ with the symmetrization bound $E|\sum_{i=1}^n X_i|^p \ge c \sum_{i=1}^n E|X_i|^p$, where $c > 0$ depends only on $p$. The upper bound follows from the Marcinkiewicz-Zygmund inequality together with a decoupling estimate for $W$, or from the Hoffmann-Jørgensen inequality applied to truncated sums.

## Sources

- H. P. Rosenthal, On the subspaces of L^p (p > 2) spanned by sequences of independent random variables, Israel Journal of Mathematics 8 (1970), 273-303, main moment inequality, <https://doi.org/10.1007/BF02771562>
