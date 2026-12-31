# Hackbusch's approximation property

Consider a [family of two-grid problems](family-of-two-grid-problems.md): real symmetric positive definite system matrices $A_\ell$ of size $n_\ell \times n_\ell$ on the levels $\ell \ge 0$, and for $\ell \ge 1$ real matrices, namely a smoother error matrix $S_\ell$ of size $n_\ell \times n_\ell$, a prolongation $I_{\ell-1}^\ell$ and a restriction $I_\ell^{\ell-1}$ between the levels $\ell - 1$ and $\ell$. Let $\|\cdot\|_2$ be the matrix norm induced by the Euclidean norms. The family has the approximation property when there is a constant $C_A > 0$ such that

$$
\bigl\| A_\ell^{-1} - I_{\ell-1}^\ell A_{\ell-1}^{-1} I_\ell^{\ell-1} \bigr\|_2 \le \frac{C_A}{\|A_\ell\|_2} \qquad \text{for all } \ell \ge 1 .
$$

The same constant $C_A$ serves all levels $\ell$. If $n_\ell = 0$, then $\|A_\ell\|_2 = 0$ and the right-hand side is read as $0$ by convention; the left-hand side is $0$ as well.

See [Hackbusch's smoothing property](hackbusch-smoothing-and-approximation-properties.md) for the condition on the smoother, and [Two-grid error bound from the smoothing and approximation properties](two-grid-error-bound-from-smoothing-and-approximation.md) for a consequence of both.

## Remarks

For $\ell \ge 1$ the property compares the exact solution $A_\ell^{-1} f$ on level $\ell$ with the result of restricting $f$, solving on level $\ell - 1$ and prolongating. It measures how well the coarse grid represents the solution. This is not part of the definition.

## Sources

- [W. Hackbusch, *Multi-Grid Methods and Applications*, Springer, 1985](https://doi.org/10.1007/978-3-662-02427-0), Section 6.1, Sections 6.1.2–6.1.3, pp. 113–114.
- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 6, Sections 6.4–6.5, pp. 161–165.
