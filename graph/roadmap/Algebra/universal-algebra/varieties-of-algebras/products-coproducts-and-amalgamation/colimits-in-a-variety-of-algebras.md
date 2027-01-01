# Colimits in a variety of algebras

Let $\tau$ be a set of operation symbols, each with a finite arity $n \ge 0$. The set $\tau$ may be infinite. An algebra of type $\tau$ is here a set $A$ with an operation $\omega^A \colon A^n \to A$ for each symbol $\omega \in \tau$ of arity $n$. The set $A$ may be empty if $\tau$ has no symbol of arity $0$. Let $\mathcal V$ be a variety of type $\tau$, the class of all algebras of type $\tau$ that satisfy a given set of identities between terms, regarded as a category with all homomorphisms as arrows.

Let $D \colon J \to \mathcal V$ be a functor from a small category $J$. Then $D$ has a colimit in $\mathcal V$: there are an algebra $C \in \mathcal V$ and homomorphisms $\kappa_j \colon D(j) \to C$, one for each object $j$ of $J$, with $\kappa_{j'} \circ D(\alpha) = \kappa_j$ for every arrow $\alpha \colon j \to j'$ of $J$, such that for every algebra $B \in \mathcal V$ and all homomorphisms $f_j \colon D(j) \to B$ with $f_{j'} \circ D(\alpha) = f_j$ for every arrow $\alpha \colon j \to j'$ there is exactly one homomorphism $f \colon C \to B$ with $f \circ \kappa_j = f_j$ for every $j$. Moreover, the smallest subalgebra of $C$ that contains the images of all the $\kappa_j$ is $C$ itself.

In particular every family of algebras of $\mathcal V$ indexed by a set has a coproduct in $\mathcal V$, and every pair of homomorphisms $A \to B_1$ and $A \to B_2$ of $\mathcal V$ has a pushout in $\mathcal V$. If at least one of the algebras $D(j)$ is nonempty, then $C$ is nonempty, so that $C$ is also a colimit in the category of the nonempty algebras of $\mathcal V$ when all the $D(j)$ are nonempty and $J$ has at least one object.

## Expansion

Let $X$ be the disjoint union of the sets $D(j)$, and let $F$ be the algebra of all terms of type $\tau$ over $X$, the free algebra of type $\tau$ on $X$. Consider the congruences $\varphi$ of $F$ for which $F / \varphi$ lies in $\mathcal V$ and the maps $D(j) \to F / \varphi$, which send an element to the class of its variable, are homomorphisms compatible with the arrows of $J$. The relation $F \times F$ is one of them. The intersection $\theta$ of all of them has the same properties, because $F / \theta$ embeds in the product of the algebras $F / \varphi$. Put $C = F / \theta$. Homomorphisms $f_j$ as in the statement extend to a homomorphism $F \to B$, whose kernel is one of the congruences $\varphi$ and so contains $\theta$. This gives $f$, and $f$ is unique because the images of the maps $\kappa_j$ generate $C$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Adámek, Rosický and Vitale for colimits in a variety of algebras, compare the statement and its convention on empty algebras with it and give the place.

## Depends on

- [Algebras of a finite type](../../../algebraic-identities/undecidable-properties-of-finite-algebras/algebras-of-a-finite-type.md), for nonempty algebras and a finite set of symbols; the conventions of this page are wider and are stated above
- [Varieties of algebras](../../../algebraic-identities/undecidable-properties-of-finite-algebras/varieties-of-algebras.md), with the same difference
- [Terms of a first-order language](../../../algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)
- [Category](../../../../CategoryTheory/categories-and-functors/category.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)

## Proof depends on

- [Terms form the free algebra of a signature](../../../../Logic/first-order-logic/equational-logic/terms-form-the-free-algebra-of-a-signature.md)
- [Homomorphisms commute with the values of terms](../../../algebraic-identities/undecidable-properties-of-finite-algebras/homomorphisms-commute-with-term-values.md)
- [Equivalence relation](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md)

## Related topics

- [Free product of monoids and groups](../../../../GroupTheory/free-groups/free-products/free-product.md)
- [Amalgamated free product (pushout of groups)](../../../../GroupTheory/free-groups/free-products/amalgamated-free-product.md)

## Sources

- J. Adámek, J. Rosický and E. M. Vitale, *Algebraic Theories: A Categorical Introduction to General Algebra*, Cambridge Tracts in Mathematics 184, Cambridge University Press, 2011 (not read; unverified).
- G. Grätzer, *Universal Algebra*, 2nd edition, Springer, 1979 (not read; unverified).
