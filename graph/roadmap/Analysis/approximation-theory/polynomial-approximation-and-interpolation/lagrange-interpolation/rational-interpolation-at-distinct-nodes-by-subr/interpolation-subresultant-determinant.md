# The interpolation subresultant with fixed degree slots

Let $K$ be a field, $\ell\ge0$ an integer, $X\subseteq K$ a set of $\ell+1$ distinct nodes
and $y_x\in K$ the data at $x\in X$. Let $f(t)=\prod_{x\in X}(t-x)$ and let $g$ interpolate
the data with $\deg g\le\ell$, where $\deg 0=-\infty$.

For $0\le j\le\ell$ put $m=\ell-j$. The interpolation subresultant $S_j(t)$ is the
determinant over $K[t]$ obtained from the [interpolation cofactor matrix](interpolation-cofactor-determinant.md)
by changing only its last column. In the row indexed by the shifted polynomial $h$, put
$h(t)$ itself in that column. Thus the new entries, from top to bottom, are

$$
t^{m-1}f,\ldots,f;\qquad t^m g,\ldots,g.
$$

The first list is empty when $m=0$, giving $S_\ell=g$. The coefficient columns keep their
slots for degrees $\ell+m$ down to $j+1$, even if $g$ is zero or has degree below $j$.

## Depends on

- [The interpolation cofactor determinant](interpolation-cofactor-determinant.md), for the ordered rows and the fixed coefficient columns.
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

None.

## Related results

- [The subresultant determinant of two univariate polynomials](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/univariate-polynomial-subresultants/shifted-determinant.md), for the matching case $\deg g=\ell$ and $j<\ell$.

## Sources

The slots are those of [the interpolation reconstruction](subresultant-reconstruction.md). The convention for all orders and data is the one used in [the single-sum identity](subresultant-single-sum.md).
