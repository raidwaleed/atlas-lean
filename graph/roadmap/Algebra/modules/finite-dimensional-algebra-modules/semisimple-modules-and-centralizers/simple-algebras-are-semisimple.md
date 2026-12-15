# A simple ring is semisimple exactly when it is left Artinian

Let $R$ be a [ring with identity](../../../rings-and-fields/ring-with-identity.md) that is [simple](../../../associative-algebras/simple-and-semisimple-rings/simple-ring.md). Then $R$ is [semisimple](../../simple-and-semisimple-modules/semisimple-ring.md) if and only if it is left Artinian: every descending chain of left ideals stabilizes.

In particular, let $F$ be a [field](../../../rings-and-fields/field.md), and let $A$ be a ring with identity containing $F$ in its centre and [finite-dimensional](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) as an $F$-vector space. If $A$ is simple, then $A$ is semisimple: its left ideals are $F$-subspaces, so $A$ is left Artinian.

## Sources

- J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), version 4.01, Chapter 7, conventions on p. 101, definition of a semisimple algebra on p. 108, and Proposition 7.26 and its proof, p. 111, for simple finite-dimensional algebras over a field; the formal statement covers general simple rings.
- Pinned formal statement: [IsSimpleRing.isSemisimpleRing_iff_isArtinianRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/SimpleModule/WedderburnArtin.lean#L62 "IsSimpleRing.isSemisimpleRing_iff_isArtinianRing").
