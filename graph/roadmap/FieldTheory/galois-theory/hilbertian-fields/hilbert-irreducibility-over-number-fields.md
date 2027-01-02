# Hilbert's irreducibility theorem over number fields for one parameter

Let $K$ be a number field, that is, a field extension of $\mathbb{Q}$ of finite degree. Let $f_1, \dots, f_m$ be polynomials in $K[T][X]$ that are irreducible in $K(T)[X]$. Then there are infinitely many rational numbers $a$ such that each of the polynomials $f_1(a, X), \dots, f_m(a, X)$ is irreducible in $K[X]$ and has the same degree in $X$ as the polynomial $f_i(T, X)$ from which it comes.

## Expansion

By the theorem on finite separable extensions it is enough to treat $K = \mathbb{Q}$, and by the criterion with roots it is enough to show the following. Let $f \in \mathbb{Z}[T][X]$ be monic in $X$, irreducible over $\mathbb{Q}(T)$ and of degree at least $2$ in $X$. Then the number of integers $t$ with $1 \le t \le N$ for which $f(t, X)$ has a rational root, which is then an integer, divided by $N$, tends to $0$ as $N \to \infty$. For large real $t$ the complex roots of $f(t, X)$ are convergent series in decreasing powers of $t^{1/e}$ for some $e \ge 1$. A series $\varphi$ that takes integral values at infinitely many positive integers has real coefficients and is not a polynomial in $t$. So for some $r \ge 1$ its $r$-th derivative has size about a constant times $t^{-\mu}$ with $\mu > 0$, and it is not $0$ for large $t$. If $\varphi$ is integral at integers $t_0 < \dots < t_r$, the divided difference of order $r$ of $\varphi$ at these points, multiplied by the product of the differences $t_j - t_i$ with $i < j$, is an integer, and for large $t_0$ it is not $0$. So $t_r - t_0$ is at least a constant times a positive power of $t_0$, which gives the claim. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Lang's book for Hilbert's irreducibility theorem over number fields and its proof with Puiseux series, compare the statement with it and give the place.

## Depends on

- [Integral closure of ℤ in a field and the ring of integers of a number field](../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md), for number fields
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Two criteria for Hilbertian fields: roots and irreducible specialisations](criteria-for-hilbertian-fields.md)
- [Hilbertian fields and finite separable extensions](finite-separable-extensions-of-hilbertian-fields.md)

## Sources

- S. Lang, *Fundamentals of Diophantine Geometry*, Springer, 1983 (not read; unverified).
- J.-P. Serre, *Topics in Galois Theory*, Research Notes in Mathematics 1, Jones and Bartlett, 1992 (not read; unverified).
