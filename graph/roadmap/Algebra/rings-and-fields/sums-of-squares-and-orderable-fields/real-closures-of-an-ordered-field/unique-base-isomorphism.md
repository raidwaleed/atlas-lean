# Two real closures of the same ordered field are uniquely isomorphic over the base

Let $R_1$ and $R_2$ be real closures of the same ordered field $(K,P)$. There is exactly one field isomorphism $R_1\to R_2$ over $K$: it identifies the two copies of each element of $K$.

The uniqueness here is among all field isomorphisms over $K$, not just isomorphisms separately required to respect the orders.

## Depends on

- [Real closure of a field with a specified order](definition.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md), for the bijectivity required of a field isomorphism.

## Proof depends on

- [Extending an ordered field embedding to an algebraic ordered extension](extending-an-ordered-embedding.md), applied with each real closure in turn as target.
- [Nonnegative elements are exactly the squares](../../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/squares-and-powers-in-real-closed-fields/nonnegative-squares.md), for why a field isomorphism between real closed fields respects their orders.

## Proof sketch

By the [extension theorem](extending-an-ordered-embedding.md) there are unique order-preserving embeddings $R_1\to R_2$ and $R_2\to R_1$ over $K$. Each composite is an order-preserving embedding of a real closure into itself over $K$, so by uniqueness it is the identity (Schweighofer, proof of Corollary 1.7.6, p. 30, with Theorem 1.7.5) (not read; unverified).

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1, Corollary 1.7.6, printed p. 29, with proof p. 30.
