# The colon by a product of two ideals is a successive colon

Let $R$ be a commutative ring with identity and $U,I,J$ ideals of $R$. Then

$$
(U:_R IJ)=\big((U:_R I):_R J\big).
$$

In particular, by commutativity of the product, this also equals $((U:_RJ):_RI)$.

## Depends on

- [Colon of two ideals](../operations-on-ideals/colon-ideal.md): the colon of two ideals.
- [Sum, intersection and product of two ideals](../operations-on-ideals/sum-intersection-product-of-ideals.md): the product of two ideals.

## Proof depends on

- The product $IJ$ lies in an ideal exactly when every product $ij$ with $i\in I$, $j\in J$ does (Mathlib, `Ideal.mul_le`).
- Membership in a colon: $x\in(U:S)$ exactly when $xs\in U$ for every $s\in S$ (Mathlib, `Submodule.mem_colon`); for a single element, $x\in(U:\{y\})$ exactly when $xy\in U$ (Mathlib, `Submodule.mem_colon_singleton`).
- Multiplication in $R$ is associative and commutative, so $x(ij)=(xi)j$ and $(xj)i=(xi)j$ (Mathlib, `mul_assoc`, `mul_comm`).

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
