# Sylvester’s single sum for the interpolation subresultant

Let $K$ be a field, $\ell\ge 0$ an integer and $X\subseteq K$ a set of $\ell+1$ distinct nodes with arbitrary values $y_x\in K$ for $x\in X$. Put $f(t)=\prod_{x\in X}(t-x)$ and let $g\in K[t]$ be the polynomial of degree at most $\ell$ satisfying $g(x)=y_x$ for all $x\in X$. Take $\deg 0=-\infty$ and empty products to be $1$.

Fix an integer $0\le j\le\ell$ and put $m=\ell-j$. Define $S_j(t)$ as the determinant over $K[t]$ with the following rows, in order:

- $h=t^k f$ for $k=m-1,\ldots,0$;
- $h=t^k g$ for $k=m,\ldots,0$.

Each row begins with the $2m$ coefficients of $h$ in descending degrees $\ell+m,\ldots,j+1$, including zeros, and ends with $h(t)$. When $m=0$ there are no first-block rows or coefficient columns, so the matrix is $[g(t)]$.

For each $U\subseteq X$ write $V=X\setminus U$. Define the numerator sum

$$
A_j(t)=\sum_{\substack{U\subseteq X\\ |U|=j}}
\frac{\displaystyle\prod_{u\in U}(t-u)\prod_{v\in V}y_v}
     {\displaystyle\prod_{v\in V}\prod_{u\in U}(v-u)}.
$$

All denominators are nonzero scalars. For the order $j$ selected in the [node test](subset-sum-node-test.md), D’Andrea, Krick and Szanto state that $S_j=A_j$ in $K[t]$ (not read; unverified). The equality holds for every $0\le j\le\ell$, including $\deg g<j$ and the case of all-zero data.

## Depends on

- [The interpolation subresultant with fixed degree slots](interpolation-subresultant-determinant.md)
- [The numerator sum over node subsets](interpolation-numerator-sum.md)
- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Finite set](../../../../../SetTheory/finite-sets/finite-set.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Degree from the largest exponent](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/degree-from-the-largest-exponent/statement.md)
- [Lagrange interpolation over a field](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Node values of the interpolation numerator sum](node-values-of-the-interpolation-numerator-sum.md)
- [The interpolation cofactor determinant](interpolation-cofactor-determinant.md), for the last column at each node after factoring out $y_x$.
- [Sylvester’s single sum for the interpolation cofactor at every order](cofactor-identity-at-every-order.md), to identify $G_j$ with $B_j$ even for zero data.
- [Evaluation at a point as a linear map on polynomials](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/evaluation-at-a-point-as-a-linear-map.md), for the last column with all other columns constant.
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for linearity in the last column. A coefficient above degree $j$ gives a repeated column and hence zero by [the homogeneous system criterion](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/zero-determinant-and-nonzero-solutions.md).
- [Natural degree of a product](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/natural-degree-of-a-product/statement.md), for the degree bound on the nonzero summands of $A_j$. A sum cannot introduce a power absent from every summand.
- [Polynomial equality from agreement at distinct nodes](polynomial-equality-at-distinct-nodes.md), since both degrees are at most $j<|X|$ (also counting the zero polynomial as degree zero).
- [Degree gives Euclidean division over a field](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/euclidean-division-over-a-field.md)
- [The factor theorem for a linear polynomial](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/factor-theorem.md)
- [First barycentric formula](../../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/barycentric-interpolation/first-barycentric-formula.md), for the Lagrange basis sum.
- [Rows of successive powers](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/vandermonde-matrices/rows-of-successive-powers.md), for the Vandermonde matrix.

## Expansion

Extend the [coefficient-minor argument](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/univariate-polynomial-subresultants/coefficient-minors.md) to padded slots when $\deg g<\ell$. Check the one-column case $j=\ell$ separately. The node comparison does not divide by an interpolated value or by a cofactor.

## Sources

- C. D’Andrea, T. Krick and A. Szanto, [*Subresultants, Sylvester sums and the rational interpolation problem*](https://arxiv.org/pdf/1211.6895v3), arXiv:1211.6895v3 (22 March 2014), proof of Theorem 3.1, pp. 5–6 (not read; unverified), for the subresultant identity. They attribute the formula to Sylvester (1853), Art. 21 (not read; unverified), as credited there.
- The degree slots and row order follow [the reconstruction convention](subresultant-reconstruction.md). The extension to arbitrary orders and data, including $j=\ell$ and $g=0$, is derived here.
