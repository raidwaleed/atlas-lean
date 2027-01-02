# The Hilbert polynomial of a three-variable polynomial ring modulo one form

Give $P=k[X,Y,Z]$ the total-degree grading over a field $k$. Take a nonzero form $f$ of degree $d\ge 1$: every monomial occurring in $f$ has total degree $d$. Write $B=P/(f)$ with the quotient grading. The Hilbert polynomial of $B$, the rational polynomial that agrees with $\dim_k B_n$ for all sufficiently large integers $n$, is

$$h_B(T)=dT+\frac{d(3-d)}{2}.$$

The variable $T$ records the degree of a graded piece. The coefficients in this formula lie in $\mathbb Q$, regardless of the characteristic of $k$.

## Proof sketch

By Example (20.4) of the source (Altman and Kleiman, p. 117), $\dim_k P_n=\binom{n+2}{2}$ for $n\ge0$. Multiplication by the nonzero form gives the injective first map in the sequence $0\to P(-d)\to P\to B\to0$. The source's solution to Exercise (20.9), p. 227, subtracts the dimension in degree $n-d$ from that in degree $n$ for large $n$.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Quotient ring of a commutative ring by an ideal](../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Graded Algebra](../../../../commutative-rings/homogeneous-ideals-and-their-radicals/graded-algebra.md), for the grading inherited from a homogeneous ideal.
- [Image of a homogeneous component in a quotient of a polynomial ring](../../../../../AlgebraicGeometry/schemes-and-morphisms/projective-schemes-and-adic-thickenings/points-of-the-hilbert-functor/piece.md), for the meaning of $B_n$.
- [Hilbert function as the dimension of a graded piece](../../../../../AlgebraicGeometry/not-yet-classified/projective-hilbert-growth/hilbert-function-eq-finrank-piece.md), for the dimension that defines the Hilbert function.
- [Hilbert polynomial of a finitely generated graded module](../hilbert-polynomial-graded-module.md), specialized to a field in degree zero.

## Proof depends on

- [Shift](../../../../../Algebra/graded-structures/integer-graded-modules-and-degree-zero-homogeneo/shift.md), for the convention $P(-d)_n=P_{n-d}$.
- [Exact pair of maps and exact sequences of groups](../../../../../Algebra/modules/exact-sequence-groups.md), applied to multiplication by $f$ and the quotient map in each degree.
- [Length of a module](../module-length.md), for additivity on short exact sequences; over a field this is additivity of dimension.
- [Image of a homogeneous component in a quotient of a polynomial ring](../../../../../AlgebraicGeometry/schemes-and-morphisms/projective-schemes-and-adic-thickenings/points-of-the-hilbert-functor/piece.md), for the image of the degree-$n$ piece in the quotient.
- [Number of multisets of a fixed size](../../../../../Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/number-of-multisets-of-a-fixed-size.md), for the number $\binom{n+2}{2}$ of monomials of degree $n$ in three variables.
- [Products of nonzero multivariate polynomials over a semiring without zero divisors](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/no-zero-divisors-in-polynomial-rings.md), for the injectivity of multiplication by $f$.

## Sources

- Computing these coefficients is posed as an exercise in Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Exercise (20.9), p. 118; its solution on p. 227 gives the displayed polynomial. Example (20.4), p. 117, counts the monomials in the polynomial ring.
