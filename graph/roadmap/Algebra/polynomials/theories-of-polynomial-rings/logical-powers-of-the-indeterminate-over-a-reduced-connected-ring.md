# Logical powers of the indeterminate over a reduced connected ring

Let $R$ be a commutative ring with identity and $0\ne 1$. Assume that $R$ is reduced (its only nilpotent is $0$) and indecomposable, also called connected (its only idempotents are $0,1$). Put $S=R[X]$ in one indeterminate. In the language $(0,1,+,\cdot)$ with equality, write $a\mid b$ for $\exists u\;(b=au)$ and define

$$
\beta(t,p)\;\longleftrightarrow\;
(\exists z\;(t+z=1+pz))\land
\forall d\;\big(d\mid t\to (d\mid 1\lor p\mid d)\big).
$$

All variables range over $S$. The first condition says $p-1\mid t-1$ without using a subtraction symbol.

With $p=X$, the elements satisfying $\beta(t,p)$ are exactly the powers $X^j$ for $j\in\mathbb N=\{0,1,\ldots\}$. The map $j\mapsto X^j$ is a bijection onto this set. For $u=X^j$ and $v=X^k$ it satisfies

$$
uv=X^{j+k},\qquad j\mid k\quad\Longleftrightarrow\quad
\exists z\;(v+z=1+uz).
$$

In particular $0$ is represented by $1$, and $0\mid k$ holds exactly when $k=0$. The parameter $X$ here is an element of the ring, not a constant in the language.

## Depends on

- [Commutative ring with identity](../../rings-and-fields/commutative-ring-with-identity.md)
- [Idempotent element](../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotent-element.md)
- [Polynomials in one variable](../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Definability with parameters](../../../Logic/model-theory/first-order-structures-and-their-theories/definability-with-parameters/a-set-presented-by-a-formula-with-named-paramete.md), here with $X$.

## Proof depends on

- [Prime ideals and quotient domains](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal-iff-quotient-domain.md)
- [The nilradical as the intersection of prime ideals](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical-intersection-of-primes.md)
- [Natural degree of a product](../univariate-polynomial-arithmetic/natural-degree-of-a-product/statement.md), over each quotient domain.
- [Polynomial units over a reduced ring](../multivariate-polynomials-and-their-coefficients/units-and-nilpotents-in-multivariate-polynomials/unit-test-over-a-reduced-ring.md), in one variable.
- [Uniqueness of the remainder for a monic divisor](../univariate-polynomial-arithmetic/monic-division-uniqueness.md)

## Expansion

Characterize the divisors of a power of $X$ when the coefficient ring can have zero divisors. Separate the recognition of powers from the test for divisibility of exponents.

## Sources

The formula and its properties at $X$ are derived here. The linked definitions fix the ring and language conventions.
