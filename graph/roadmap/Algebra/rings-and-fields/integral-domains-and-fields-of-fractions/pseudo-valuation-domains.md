# Three equivalent conditions that define pseudo-valuation domains among local domains

Let $R$ be an integral domain with field of fractions $K$, and suppose that $R$ is local, that is, that it has exactly one maximal ideal $\mathfrak m$. Call a prime ideal $\mathfrak p$ of $R$ strongly prime if, for all $x, y \in K$ with $xy \in \mathfrak p$, one has $x \in \mathfrak p$ or $y \in \mathfrak p$. The following conditions are equivalent:

1. every prime ideal of $R$ is strongly prime;
2. the maximal ideal $\mathfrak m$ is strongly prime;
3. there is a [valuation subring](../../../RingTheory/valuation-rings/discrete-valuation-rings/valuation-subring.md) $V$ of $K$ that contains $R$ and whose maximal ideal is $\mathfrak m$, the same subset of $K$ as the maximal ideal of $R$.

A local domain with these properties is called a pseudo-valuation domain.

## Expansion

For the step from 2 to 3 one takes $V = \{x \in K : x \mathfrak m \subseteq \mathfrak m\}$. If $x \in K$ is not in $R$ and $a \in \mathfrak m$, then $x \cdot (x^{-1} a) = a \in \mathfrak m$ gives $x^{-1} a \in \mathfrak m$; so $x^{-1} \in V$. Hence $V$ is a valuation subring, and the elements of $V$ outside $\mathfrak m$ are units of $V$, so that $\mathfrak m$ is the maximal ideal of $V$. For the step from 3 to 1, let $xy \in \mathfrak p$. If $x \notin V$, then $x^{-1} \in \mathfrak m \subseteq R$ and $y = x^{-1} (xy) \in \mathfrak p$. If $x$ is a unit of $V$, then $y \in \mathfrak m$ and $y^2 = (x^{-1} y)(xy) \in \mathfrak p$, so $y \in \mathfrak p$. The same holds with $x$ and $y$ exchanged, and otherwise $x$ and $y$ are both in $\mathfrak m \subseteq R$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Hedstrom and Houston's article for the definition of pseudo-valuation domains and for these equivalent conditions, compare the statement with them and give the place.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../domain.md)
- [Fraction classes of an integral domain form a field](fraction-classes-form-a-field.md)
- [The canonical map into the field of fractions is injective](embedding-in-the-fraction-field.md)
- [Prime ideal of a commutative ring](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Maximal ideal of a commutative ring](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)
- [Valuation subrings of a field](../../../RingTheory/valuation-rings/discrete-valuation-rings/valuation-subring.md)

## Proof depends on

- [Valuation rings are local](../../../RingTheory/valuation-rings/discrete-valuation-rings/valuation-ring-local.md)

## Sources

- J. R. Hedstrom and E. G. Houston, "Pseudo-valuation domains", *Pacific Journal of Mathematics* 75 (1978), no. 1, 137–147 (not read; unverified).
