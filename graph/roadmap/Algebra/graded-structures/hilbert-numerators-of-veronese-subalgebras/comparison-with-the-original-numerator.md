# Which coefficients of a Veronese numerator dominate the original ones

Let $k$ be a field and $A=\bigoplus_{n\ge 0}A_n$ a commutative standard graded $k$-algebra of Krull dimension $d\ge 0$. Thus $A_0=k$ and finitely many elements of $A_1$ generate $A$ over $k$. For a formal variable $t$ and a nonnegative integer $s$, write its Hilbert series as

$$
\sum_{n\ge 0}(\dim_k A_n)t^n=\frac{h(t)}{(1-t)^d},\qquad h(t)=\sum_{j=0}^s h_jt^j.
$$

Suppose $h_j\ge 0$ for every $0\le j\le s$. For each positive integer $r$, the Veronese subalgebra $A^{\langle r\rangle}$ has $A_{rn}$ in degree $n$. Use the same denominator for its Hilbert series:

$$
\sum_{n\ge 0}(\dim_k A_{rn})t^n=\frac{h^{\langle r\rangle}(t)}{(1-t)^d}.
$$

Let $h_i^{\langle r\rangle}$ be the coefficient of $t^i$ in the new numerator. Read coefficients beyond the degree of either polynomial as zero. The comparison is with the original numerator, not with the preceding value of $r$:

$$
h_i^{\langle r\rangle}\ge h_i\qquad (0\le i\le d).
$$

If $r\ge d$, the interior coefficients satisfy

$$
h_i^{\langle r\rangle}>h_i\qquad (1\le i<d).
$$

There are no interior indices when $d=0$ or $d=1$. Both bounds also hold without a separate sign assumption if $A$ is Cohen–Macaulay, that is, if it has a homogeneous regular sequence of length $d$.

## Depends on

- [The Veronese subalgebra](veronese-subalgebra.md)
- [Field](../../rings-and-fields/field.md)
- [Standard Graded Presentation](../../../RingTheory/syzygies-and-resolutions/multigraded-betti-numbers-and-poincar-series/finite-degree-one-presentations-of-graded-algebr/standard-graded-presentation.md)
- [Krull dimension of a commutative semiring](../../../RingTheory/local-rings/krull-dimension/krull-dimension.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Poincaré series for an additive function on graded pieces](../../../RingTheory/local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/poincare-series-of-a-graded-module.md), with dimension over $k$ as the additive function.
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Regular sequence on a module](../../../RingTheory/local-rings/regular-sequence.md), for the Cohen–Macaulay case, with $A$ as the module.

## Proof depends on

- [The Hilbert numerator after taking every r-th graded piece](coefficient-formula.md), for the expansion in the original coefficients.
- [Weak composition](../../../Combinatorics/integer-partitions/young-diagrams-statistics/compositions-conjugate-partitions-and-dominance/weak-composition.md), with the parts bounded by $r-1$.
- [Two positive weights in the Veronese coefficient formula](positive-coefficient-weights.md), for the summand with $j=i$ when $i\le s$ and the separate summand with $j=0$ in the strict range.
- [Termwise comparison of finite sums](../../big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md)
- [Nonnegativity of a Cohen–Macaulay Hilbert numerator](cohen-macaulay-nonnegativity.md), for the last case.

## Related results

- [Hilbert polynomial of a finitely generated graded module](../../../RingTheory/local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-polynomial-graded-module.md)

## Sources

- Francesco Brenti and Volkmar Welker, [*The Veronese construction for formal power series and graded algebras*](https://arxiv.org/pdf/0712.2645v1), *Advances in Applied Mathematics* **42** (2009), 545–556. In arXiv:0712.2645v1, see §1, p. 1, for the grading conventions, Corollary 1.2, pp. 2–3, for the numerator, and Corollary 1.3 and its proof, p. 3, for both comparisons, the use of $h_0=1$ and the Cohen–Macaulay case.
- Richard P. Stanley, [*Hilbert Functions of Graded Algebras*](https://math.mit.edu/~rstan/pubs/pubfiles/30.pdf), *Advances in Mathematics* **28** (1978), 57–83, p. 66, paragraph immediately before Corollary 3.11, for the graded Cohen–Macaulay criterion.
