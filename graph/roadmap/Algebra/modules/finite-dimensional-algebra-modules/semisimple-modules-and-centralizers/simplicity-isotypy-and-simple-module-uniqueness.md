# Simplicity, isotypy and uniqueness of simple modules

Let $F$ be a [field](../../../rings-and-fields/field.md), and let $A$ be a [ring with identity](../../../rings-and-fields/ring-with-identity.md) containing $F$ in its centre and [finite-dimensional](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) as an $F$-vector space. Suppose that $A$ is [semisimple](../../simple-and-semisimple-modules/semisimple-ring.md). The following conditions are equivalent:

1. $A$ is [simple](../../../associative-algebras/simple-and-semisimple-rings/simple-ring.md).
2. The left $A$-[module](../../module.md) ${}_AA$ ($A$ acting on itself by left multiplication) is isotypic: it is isomorphic to a direct sum of copies of one simple module.
3. Any two [simple](../../simple-module.md) left $A$-modules of finite dimension over $F$ are isomorphic as $A$-modules.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Ring with identity](../../../rings-and-fields/ring-with-identity.md)
- [Module over a semiring](../../module.md)
- [Simple module over a ring](../../simple-module.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Simplicity of a ring and its two-sided ideals](../../../associative-algebras/simple-and-semisimple-rings/simple-ring.md)
- [Semisimplicity of the left regular module](../../simple-and-semisimple-modules/semisimple-ring.md)

## Proof depends on

- [Decomposition of a semisimple module into simple modules](../../simple-and-semisimple-modules/decomposition.md), for the step from 3 to 2

## Informally uses

- [Isotypic components and minimal two-sided ideals](isotypic-components-of-the-regular-module.md), for the source's proof

## Sources

- J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), version 4.01, Chapter 7, conventions on p. 101, isotypic modules on p. 107, definition of a semisimple algebra on p. 108, and Theorem 7.27 and its proof, p. 111.
- Pinned formal statements for simple left Artinian rings: [isSimpleRing_isArtinianRing_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/SimpleModule/WedderburnArtin.lean#L65 "isSimpleRing_isArtinianRing_iff"), for the equivalence of 1 and 2, and [IsSimpleRing.nonempty_linearEquiv_of_isSimpleModule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/SimpleModule/WedderburnArtin.lean#L84 "IsSimpleRing.nonempty_linearEquiv_of_isSimpleModule"), for the step from 1 to 3.
