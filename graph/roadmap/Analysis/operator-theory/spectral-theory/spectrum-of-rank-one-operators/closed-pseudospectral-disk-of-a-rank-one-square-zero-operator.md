# Closed pseudospectral disk of a rank-one square-zero operator on a complex Hilbert space

Let $T$ be a [bounded](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md) rank-one operator on a complex [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) with $T^2=0$, and write $a=\|T\|>0$. Its spectrum is $\{0\}$, and for $z\in\mathbb C\setminus\{0\}$,

$$
\|(T-zI)^{-1}\|=\frac{2}{\sqrt{a^2+4|z|^2}-a}.
$$

For every $\varepsilon>0$ the closed $\varepsilon$-[pseudospectrum](../../../numerical-analysis/discretization-of-differential-equations/finite-difference-and-finite-volume-schemes/stability-of-finite-difference-schemes/pseudospectrum.md) is

$$
\sigma(T)\cup\{z\notin\sigma(T):\|(T-zI)^{-1}\|\ge 1/\varepsilon\}
=\{z\in\mathbb C:|z|\le\sqrt{\varepsilon(a+\varepsilon)}\}.
$$

The norm equals $1/\varepsilon$ on the boundary circle. The radius is [asymptotic](../../../asymptotic-analysis/asymptotic-equivalence/relative-error-of-smaller-order.md) to $\sqrt{a\varepsilon}$ as $\varepsilon\downarrow0$.

## Proof sketch

Let $z\ne0$. In an orthonormal basis of a two-dimensional subspace the inverse of $T-zI$ acts by $-z^{-2}B$, where $B=\begin{pmatrix}z&a\\0&z\end{pmatrix}$, and on the orthogonal complement by $-1/z$. The matrix $B^*B$ has trace $2|z|^2+a^2$ and determinant $|z|^4$, so the largest singular value of $B$ is $(\sqrt{a^2+4|z|^2}+a)/2$. This is $\|B\|$ by [The spectral norm is the largest singular value](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/op-norm-eq-singular-values-zero.md). The norm $b=\|B\|/|z|^2$ of the inverse on the plane is at least $1/|z|$. By [Orthogonal decomposition and best approximation along an orthonormal family](../../../hilbert-spaces/separable-hilbert-spaces/orthogonal-decomposition-along-an-orthonormal-family.md), applied to the orthonormal basis of the plane, the squared norm of a vector is the sum of the squared norms of its parts in the plane and in the complement. Adding the bounds on the two parts bounds the full norm above by $b$, even if the complement is zero.

Reversing the sign of the shifted operator negates its inverse without changing the norm. The ratio of the radius to $\sqrt{a\varepsilon}$ is $\sqrt{1+\varepsilon/a}$.

The proof uses [Rank-one square-zero resolvent block](rank-one-square-zero-resolvent-block.md).

## Sources

The resolvent norm on the full Hilbert space, the closed disk including its boundary, and the radius asymptotic are derived here.

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), (2.69)–(2.71), printed p. 83 (not read; unverified): the resolvent convention only.
- F. Gong, O. Meyerson, J. Meza, M. Stoiciu and A. Ward, *Explicit bounds for the pseudospectra of various classes of matrices and operators*, Involve 9 (2016), 517–540, Proposition 3.1 and (3-1), pp. 523–524, and Definition 2.1, p. 518 (not read; unverified): the open disk for a nondiagonalizable two-dimensional block under the strict convention.
