# Generic freeness of finite modules over finitely generated algebras

Let $A$ be a [Noetherian](../../../RingTheory/noetherian-and-artinian-rings/noetherian-ring.md) [integral domain](../../../Algebra/rings-and-fields/domain.md), let $B$ be a commutative $A$-algebra that is [finitely generated](../../../RingTheory/algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md) as an algebra, and let $M$ be a [finitely generated](../../../RingTheory/modules/finitely-generated-module.md) $B$-module. The structure map $A \to B$ need not be injective.

For $f \in A$ let $A_f$ and $M_f$ be the [localizations](../../../Algebra/modules/module-localization.md) of the ring $A$ and of the $A$-module $M$ at the powers of $f$. Then there is an element $f \ne 0$ of $A$ such that $M_f$ is a [free](../../../LinearAlgebra/bases-and-dimension/free-module.md) $A_f$-module.

The basis may be infinite, and the zero module is free, with the empty basis.

## Expansion

The module $M$ has a finite filtration whose quotients have the form $B/\mathfrak p$ with $\mathfrak p$ a prime ideal of $B$. An extension of a free module by a free module is free, and finitely many nonzero elements of $A$ have a nonzero product, so it is enough to treat $M = B/\mathfrak p$; that is, one may assume that $B$ is an integral domain and $M = B$. If $A \to B$ is not injective, then $M_f = 0$ for a nonzero $f$ in its kernel. If it is injective, let $K$ be the field of fractions of $A$ and use induction on the Krull dimension $d$ of the nonzero $K$-algebra $K \otimes_A B$. By Noether normalization over $K$, and after a nonzero element of $A$ is inverted, $B$ is a finitely generated module over a polynomial ring $P = A[y_1, \dots, y_d] \subseteq B$. This ring is free as an $A$-module. A maximal family of elements of $B$ that is linearly independent over $P$ is finite and spans a free submodule $F$ of $B$, and $B/F$ is annihilated by a nonzero element of $P$. So $B/F$ has a finite filtration with quotients $P/\mathfrak q$ for nonzero prime ideals $\mathfrak q$ of $P$. For each of them either $A \to P/\mathfrak q$ is not injective, or $K \otimes_A P/\mathfrak q$ is not zero and has dimension less than $d$, so that the induction hypothesis applies. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Eisenbud's book for Grothendieck's generic freeness lemma, compare the statement with it and give the place.

## Depends on

- [Noetherian ring](../../../RingTheory/noetherian-and-artinian-rings/noetherian-ring.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md)
- [Finitely generated algebra](../../../RingTheory/algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md)
- [Finitely generated module](../../../RingTheory/modules/finitely-generated-module.md)
- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Proof depends on

- [A finitely generated commutative algebra over a Noetherian commutative ring is Noetherian](../../../RingTheory/algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra-noetherian.md)
- [Prime filtration of a finitely generated module over a Noetherian commutative ring](../../../RingTheory/noetherian-and-artinian-rings/associated-primes-of-modules/prime-filtration-existence.md)
- [Noether normalization for nonzero finite-type commutative algebras over a field](../../../RingTheory/integral-extensions/noether-normalization.md)
- [The number of variables of a Noether normalization is the dimension](../../../RingTheory/local-rings/krull-dimension/noether-normalization-determines-dimension.md)
- [A polynomial ring in n variables over a field has dimension n](../../../RingTheory/local-rings/krull-dimension/dimension-of-polynomial-ring-over-field.md)
- [A finite-type integral commutative algebra over a commutative ring is module-finite](../../../RingTheory/integral-extensions/integral-algebra-finite.md)
- [Localizing a Noetherian commutative semiring preserves Noetherianity](../../../RingTheory/noetherian-and-artinian-rings/noetherian-modules-and-rings-basics/localizations.md)

## Sources

- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in Mathematics 150, Springer-Verlag, 1995 (not read; unverified).
