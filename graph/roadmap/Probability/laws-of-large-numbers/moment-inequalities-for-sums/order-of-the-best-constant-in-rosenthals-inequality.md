# Order of the best constant in Rosenthal's inequality

For a real number $p \ge 2$ let $C_p$ be the least constant such that

$$
E\Big|\sum_{i=1}^n X_i\Big|^p \le C_p \max\Big(\sum_{i=1}^n E|X_i|^p, \Big(\sum_{i=1}^n E X_i^2\Big)^{p/2}\Big)
$$

for all $n \ge 1$ and all independent real random variables $X_1, \dots, X_n$ with $E X_i = 0$ and $E|X_i|^p < \infty$. It is finite by [Rosenthal's inequality](rosenthal-inequality.md).

**Theorem (Johnson, Schechtman and Zinn).** The number $C_p^{1/p}$ is of exact order $p/\log p$ as $p \to \infty$: there are constants $0 < a \le b < \infty$ and $p_0 \ge 2$ such that

$$
a\, \frac{p}{\log p} \le C_p^{1/p} \le b\, \frac{p}{\log p} \qquad \text{for every real } p \ge p_0 .
$$

Here $C_p^{1/p}$ is the least constant in the $L^p$-norm form of the inequality, in which $p$-th roots are taken on both sides.

## Depends on

- [Rosenthal's inequality](rosenthal-inequality.md)

## Proof depends on

None.

## Expansion

- Compare the statement with the main theorem of the 1985 paper by Johnson, Schechtman and Zinn: the definition of the best constant, the form of the inequality with $p$-th roots, and the range of $p$.
- State the upper bound and the lower bound for $C_p^{1/p}$ on pages of their own.

## Sources

- W. B. Johnson, G. Schechtman and J. Zinn, Best constants in moment inequalities for linear combinations of independent and exchangeable random variables, Annals of Probability 13(1) (1985), 234-253, main theorem on the order of the best constants (not read; unverified), <https://doi.org/10.1214/aop/1176993078>
