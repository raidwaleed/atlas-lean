# A sufficient condition for the span of Cauchy kernels to be dense in $C_0(\mathbb R)$

Let $U\subset\mathbb C\setminus\mathbb R$ be invariant under complex conjugation, and let $a\in\mathbb C\setminus\mathbb R$; the point $a$ need not belong to $U$. Suppose that a sequence of points of $U$ converges to $a$ and that infinitely many of its terms differ from $a$. Equivalently, $a$ is an accumulation point of $U$.

For $z\in U$ set $k_z(t)=(t-z)^{-1}$ for real $t$. Then the complex linear span of the functions $k_z$, $z\in U$, is dense for the supremum norm in the space $C_0(\mathbb R)$ of continuous functions $\mathbb R\to\mathbb C$ that tend to zero at both ends of the line. In other words, every such function is a uniform limit of finite complex linear combinations of the $k_z$. No products of kernels and no higher powers of a kernel are needed.

## Remarks

The source's claims beyond the statement above. With the supremum norm and pointwise conjugation, $C_0(\mathbb R)$ is a [C-star algebra](cstar-algebra.md). The dense subspace is only a linear span; it is not claimed to be an algebra. The condition on the sequence holds when its terms are distinct points of $U$, since then at most one of them equals $a$.

## Proof sketch

Let $V$ be the uniform closure of the span. For $d\ge1$ and distinct poles $z_1,\ldots,z_d$ in $U$, the product of the $k_{z_j}$ is a linear combination of these same kernels, by [partial fractions](../../../Algebra/polynomials/partial-fraction-decomposition/rat-func-partial-fractions-complex.md): the coefficient of $k_{z_j}$ is $1/\prod_{i\ne j}(z_j-z_i)$. After clearing denominators, the two sides are polynomials of degree at most $d-1$ that agree at the $d$ poles. So such products lie in the span.

The points of $U$ accumulate at $a$ and, by conjugation, at $\bar a\ne a$. For $m+n\ge1$ choose $m$ distinct poles near $a$ and $n$ distinct poles near $\bar a$, all different. Since $\|k_z-k_a\|_\infty\le |z-a|/(|\operatorname{Im}z|\,|\operatorname{Im}a|)$, and likewise at $\bar a$, the products of their kernels converge uniformly to $k_a^m k_{\bar a}^n$ as the poles approach $a$ and $\bar a$. Hence every such monomial belongs to $V$. This does not assume that $V$ is an algebra.

Compactify $\mathbb R$ by one point at infinity, whose basic neighborhoods contain both tails outside an interval $[-R,R]$; the resulting space is compact because [closed bounded intervals are](../../../Topology/metric-spaces/heine-borel.md). Extend $k_a$, $k_{\bar a}=\overline{k_a}$ and a given target function by zero there. The function $k_a$ separates the points of the compactification: it is injective on $\mathbb R$ and is not zero there. By the [Stone–Weierstrass theorem for star subalgebras](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md), polynomials in $k_a$ and $k_{\bar a}$, constants included, approximate the target uniformly. Subtracting from an approximant its value at infinity removes the constant term and at most doubles the error. What remains belongs to $V$, so the target does as well.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=73), AMS Graduate Studies in Mathematics 157 (2014), §1.7. Density of this linear span is posed as an exercise in Problem 1.23, printed p. 61; Theorem 1.17 and Corollary 1.18, p. 60, supply the approximation result.
