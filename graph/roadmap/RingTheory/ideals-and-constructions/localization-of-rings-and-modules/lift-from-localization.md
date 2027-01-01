# Lifting a homomorphism through a localization

Let $R$, $S$ and $T$ be commutative semirings with identity. Let $M$ be a multiplicative submonoid of $R$ and $S$ an $R$-algebra that is a localization of $R$ at $M$, with structure map $\iota:R\to S$. Suppose $g:R\to T$ is a unital semiring homomorphism and $g(m)$ is a unit for every $m\in M$.

The **lift** of $g$ is the unital semiring homomorphism $S\to T$ given on fractions by

$$
\iota(a)\,\iota(m)^{-1}\longmapsto g(a)\,g(m)^{-1}
\qquad(a\in R,\ m\in M).
$$

Here the inverses are those of units. If $0\in M$, both $S$ and $T$ are zero semirings.

## Remarks

**Universal property.** The lift of $g$ is the only unital semiring homomorphism $h:S\to T$ with $h\circ\iota=g$. It has this property because $\iota(a)=\iota(a)\,\iota(1)^{-1}$ goes to $g(a)\,g(1)^{-1}=g(a)$. It is the only one because [homomorphisms out of a localization are determined on the base](ring-hom-ext.md).

For algebras over a ring this reads as follows. Let $A$ be a commutative ring with identity, $C$ a commutative $A$-algebra with identity, and $U\subseteq C$ a subset that contains $1$ and is closed under multiplication. Then $U^{-1}C$ is an $A$-algebra through the composite $A\to C\to U^{-1}C$. Every unital ring homomorphism $g:C\to T$ to a commutative ring $T$ with identity that sends the elements of $U$ to units factors through the canonical map $C\to U^{-1}C$ in exactly one way. Here $g$ need not be a homomorphism of $A$-algebras, and the canonical map need not be injective.

## Sources

- Mathlib, [`IsLocalization.lift`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Defs.lean#L485-L507 "IsLocalization.lift").
