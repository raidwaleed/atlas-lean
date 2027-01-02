# An injective binary multiplier supported spectrally on a compact null set

Let $H=L^2((0,1),dx;\mathbb C)$ with Lebesgue measure. For $x\in(0,1)$
let $d_j(x)$ be its $j$th binary digit after the binary point, using
the terminating expansion at every dyadic rational. Put

$$
b_j=2^{2^j}\quad(j\ge 1),\qquad a(x)=\sum_{j\ge 1}\frac{d_j(x)}{b_j},
\qquad K=\left\{\sum_{j\ge 1}\frac{e_j}{b_j}:e_j\in\{0,1\}\right\}.
$$

The function $a$ is bounded, Borel and injective. Its values lie in
the compact Lebesgue-null set $K$. For every $n\ge 1$ and every
sequence of bits $e_j$,

$$
0\le\sum_{j>n}\frac{e_j}{b_j}\le\frac{1}{b_n(b_n-1)}.
$$

Multiplication by $a$ defines a bounded self-adjoint operator $A$ on
$H$. For every bounded Borel function $\phi:\mathbb R\to\mathbb C$,
$\phi(A)$ is multiplication by $\phi\circ a$. For every $f\in H$ the
scalar spectral measure of $A$ at $f$ is

$$
\mu_f(B)=\int_{a^{-1}(B)} |f(x)|^2\,dx
\qquad (B\subseteq\mathbb R\text{ Borel}).
$$

All these measures are atomless and carried by the same set $K$,
including the zero measure when $f=0$. Thus $A$ has purely singular
continuous spectral type.

## Depends on

- [Multiplication operator on $L^2$](../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)
- [Projection-valued measures on a Hilbert space](../spectral-measures-and-integrals/projection-valued-measures.md)
- [Scalar spectral measure of a vector](exists-spectral-measure.md)
- [Absolutely continuous, singular continuous and pure point spectral subspaces](../spectrum-of-self-adjoint-operators/spectral-subspaces-of-the-three-measure-types.md)

## Proof depends on

- [Convergence of a geometric series](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)
- [Tychonoff's theorem](../../../../Topology/compactness/tychonoff-theorem.md)
- [The continuous image of a compact space is compact](../../../../Topology/compactness/compact-image.md)
- [Spectral theorem for bounded self-adjoint operators, multiplication form](bounded-self-adjoint-spectral-multiplica.md)
- [Spectral resolution and measurable calculus](../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Expansion

Separate the tail bound, uniqueness of the digit sum and the null cover
by prefix intervals from the identification of spectral projections
for a real multiplier.

## Sources

The binary construction and its spectral type are derived here.

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), AMS Graduate Studies in Mathematics 157 (2014), §3.2, (3.64)–(3.69), printed p. 113 (not read; unverified), and (3.75)–(3.77), p. 115 (not read; unverified), for scalar spectral measures and their types.
