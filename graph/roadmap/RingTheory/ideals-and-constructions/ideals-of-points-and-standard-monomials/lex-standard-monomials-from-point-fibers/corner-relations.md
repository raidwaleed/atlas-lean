# Vanishing polynomials at the exterior corners

Let $A\subset k^n$ be a nonempty finite set of distinct $k$-rational points over a field $k$, with $n\ge2$. Use lexicographic order with $X_1<X_2<\cdots<X_n$. For an exterior corner $\beta=(b,\gamma)\in E(D(A))$, form the set $S(\beta)$ of first coordinates $c$ for which $\gamma\in D(A_c)$. Then $b=|S(\beta)|$. There is a polynomial vanishing at all points of $A$ with leading term $X^\beta$.

No assertion is made that the corner polynomials form a reduced basis.

## Proof sketch

The source's construction (Lederer, §5, pp. 9–10) separates two sorts of fibers: the factor $\prod_{c\in S(\beta)}(X_1-c)$ vanishes on the first sort, and interpolation of coefficients in $X_1$ imposes vanishing on the other fibers.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Evaluation of a multivariate polynomial in its coefficient semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/multivariate-evaluation.md): vanishing at the points of $A$.
- [Lexicographic monomial order](../../gr-bner-bases/lexicographic-monomial-order.md): the priority order of the indices is $n,n-1,\ldots,1$.
- [Leading term of a multivariate polynomial](../../gr-bner-bases/leading-term.md): the coefficient of $X^\beta$ is $1$.
- [The staircase assigned to a finite set of rational points](fiber-recursion.md)
- [Outside corners of a finite staircase](outside-corners.md)
- [Monomial order](../../gr-bner-bases/monomial-order.md)

## Proof depends on

- [Column heights of a finite staircase](columns.md)
- [The staircase assigned to a finite set of rational points](fiber-recursion.md)
- [Finite exponent staircases and their outside corners](staircases-and-corners.md), for the description of the complement in lower dimensions.
- [Lagrange interpolation over a field](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md): the characteristic polynomials at the distinct complementary first coordinates and uniqueness of the interpolant.
- [Evaluating after substitution in the first variable](../../../../Algebra/polynomials/evaluating-after-fixing-the-first-variable.md): restriction to a fiber $X_1=c$.

## Related results

- [Generator minus its representation in a monomial basis](../interpolation-defect.md)

## Sources

- Mathias Lederer, [*The vanishing ideal of a finite set of closed points in affine space*](https://arxiv.org/pdf/math/0604133v2), J. Pure Appl. Algebra 212 (2008), 1116–1133; arXiv:math/0604133v2, §5, definition of the two sets of fibers and construction of the vanishing polynomial, pp. 9–10, especially the leading-term and vanishing assertions.
