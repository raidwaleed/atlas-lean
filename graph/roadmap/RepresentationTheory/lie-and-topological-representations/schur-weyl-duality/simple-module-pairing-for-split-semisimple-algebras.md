# Simple modules paired by a split semisimple algebra and its commutant

Let $k$ be a field and $E$ a finite-dimensional $k$-vector space. Let $A \subseteq \operatorname{End}_k(E)$ be a unital semisimple $k$-subalgebra whose simple modules $S$ all satisfy $\operatorname{End}_A(S) = k$, and let $B = \operatorname{End}_A(E)$ be its commutant. Let $S_1, \dots, S_m$ represent the simple $A$-modules up to isomorphism and put $T_i = \operatorname{Hom}_A(S_i, E)$, a $B$-module by composition. Then

$$
E \cong \bigoplus_{i=1}^m S_i \otimes_k T_i
$$

as modules over $A \otimes_k B$, every nonzero $T_i$ is a simple $B$-module, and $T_i \not\cong T_j$ for $i \ne j$ when both are nonzero.

Over an algebraically closed field the condition on $A$ always holds, and the [pairing of simple modules by a semisimple algebra and its commutant](../../../Algebra/modules/finite-dimensional-algebra-modules/semisimple-modules-and-centralizers/double-centralizer-and-simple-types.md) gives these conclusions; it also states that the $T_i$ represent every simple $B$-module exactly once.

## Expansion

The result is derived here. A good expansion has pages for

- the evaluation map $\bigoplus_i S_i\otimes_k T_i\to E$, $s\otimes f\mapsto f(s)$, as an isomorphism when the endomorphisms of each $S_i$ are the scalars;
- the commutant $B$ as the product of the algebras $\operatorname{End}_k(T_i)$ over the nonzero $T_i$, each acting on its own $T_i$.

## Depends on

- [Simple module over a ring](../../../Algebra/modules/simple-module.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)

## Proof depends on

- [Matrix decomposition of the endomorphism algebra of a semisimple module](../../../Algebra/modules/finite-dimensional-algebra-modules/semisimple-modules-and-centralizers/endomorphism-algebra-of-a-semisimple-module.md)
- [Schur's lemma](../../finite-group-representations/schur-s-lemma-and-multiplicities/schur-lemma.md), for the absence of nonzero maps between non-isomorphic simple modules

## Sources

- P. Etingof et al., *Introduction to Representation Theory*, Student Mathematical Library 59, authors’ book copy, §5.18, Theorem 5.18.1(iii), pp. 122–123, for an algebraically closed field (not read; unverified). The form for split semisimple algebras over any field is derived here.
