# An integral domain is coherent if and only if the intersection of any two finitely generated ideals is finitely generated

Let $R$ be an integral domain. The following conditions are equivalent:

1. $R$ is a [coherent ring](../../../RingTheory/noetherian-and-artinian-rings/coherent-rings-and-modules/coherent-ring.md): every finitely generated ideal of $R$ is finitely presented as an $R$-module;
2. for all finitely generated ideals $I$ and $J$ of $R$, the ideal $I \cap J$ is finitely generated.

By induction, condition 2 says that every intersection of finitely many, at least one, finitely generated ideals is finitely generated.

## Expansion

The map $I \oplus J \to R$, $(x, y) \mapsto x - y$, has the image $I + J$ and a kernel that is isomorphic to $I \cap J$. If $R$ is coherent, this kernel is finitely generated. Conversely one proves by induction on the number of generators that a finitely generated ideal is finitely presented. An ideal with one generator is zero or free of rank one, because $R$ is a domain. For $I = I' + aR$, the module $I$ is the quotient of the finitely presented module $I' \oplus aR$ by a submodule that is isomorphic to $I' \cap aR$, which is finitely generated. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Glaz's book for the characterization of coherent domains by finite intersections of finitely generated ideals, compare the statement with it and give the place.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../domain.md)
- [Coherent commutative ring and its finitely generated ideals](../../../RingTheory/noetherian-and-artinian-rings/coherent-rings-and-modules/coherent-ring.md)
- [Ideal of a ring](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Finite presentation of a module](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md)

## Proof depends on

- [Maps from a finite module into a coherent module](../../../RingTheory/noetherian-and-artinian-rings/coherent-rings-and-modules/finite-source.md)
- [Extensions of finitely presented modules](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation-extension.md), for the direct sum of two finitely presented modules

## Sources

- S. Glaz, *Commutative Coherent Rings*, Lecture Notes in Mathematics 1371, Springer, 1989 (not read; unverified).
- S. U. Chase, "Direct products of modules", *Transactions of the American Mathematical Society* 97 (1960), 457–473 (not read; unverified).
