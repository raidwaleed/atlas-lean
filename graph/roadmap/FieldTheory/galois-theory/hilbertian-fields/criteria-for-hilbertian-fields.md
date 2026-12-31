# Two criteria for Hilbertian fields: roots and irreducible specialisations

Let $K$ be a field. In this page an admissible polynomial is a polynomial $f(T, X) \in K[T][X]$ that is irreducible in $K(T)[X]$ and separable in $X$, that is, without multiple roots in an algebraic closure of $K(T)$. The following two conditions on $K$ are equivalent:

1. (Thin-set condition.) For every finite set of admissible polynomials $f$ of degree at least $2$ in $X$ and every finite set $S \subseteq K$ there is $a \in K \setminus S$ such that none of the polynomials $f(a, X)$ has a root in $K$.
2. (Simultaneous irreducible specialisation.) For every finite set of admissible polynomials $f$ and every finite set $S \subseteq K$ there is $a \in K \setminus S$ such that each $f(a, X)$ is irreducible in $K[X]$ and has the same degree in $X$ as $f$.

## Expansion

Assume the second condition, and add to $S$ the zeros of the leading coefficients: an irreducible polynomial of degree at least $2$ over $K$ has no root in $K$. For the converse, one may assume that each $f$ is monic in $X$, with roots $y_1, \dots, y_n$ in an algebraic closure of $K(T)$. For each nonempty proper subset $I$ of $\{1, \dots, n\}$, some coefficient of $\prod_{i \in I} (X - y_i)$ is not in $K(T)$. Let $p_I$ be the minimal polynomial over $K(T)$ of such a coefficient. It is monic with coefficients in $K[T]$, it is separable, and its degree is at least $2$. Choose $a$ such that no $p_I(a, X)$ has a root in $K$. If $f(a, X)$ had a factor over $K$ of smaller positive degree, then a ring homomorphism that extends $T \mapsto a$ to $K[T][y_1, \dots, y_n]$ would send one of the chosen coefficients to an element of $K$, which would be a root of $p_I(a, X)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Serre's book and in the book of Fried and Jarden for the two descriptions of Hilbertian fields, compare the statement and the separability condition with them and give the places.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Lying over for injective integral ring maps](../../../RingTheory/integral-extensions/krull-cohen-seidenberg-theory/lying-over.md)

## Related topics

- [The thin-set Hilbertian condition on a field](../../../NumberTheory/algebraic-number-theory/galois-representations/arboreal-galois-representations/is-hilbertian.md), stated there without the separability condition

## Sources

- J.-P. Serre, *Topics in Galois Theory*, Research Notes in Mathematics 1, Jones and Bartlett, 1992 (not read; unverified).
- M. D. Fried and M. Jarden, *Field Arithmetic*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 11, Springer, 1986 (not read; unverified).
