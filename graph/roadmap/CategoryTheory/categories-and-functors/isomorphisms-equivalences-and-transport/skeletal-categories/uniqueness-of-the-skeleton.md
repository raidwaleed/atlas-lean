# Uniqueness of the skeleton of a category

Let $C$ be a category in which the arrows between two objects form a set. The axiom of choice is assumed for families of nonempty sets indexed by the objects of $C$; if the objects of $C$ form a set, this follows from the usual axiom of choice. A *skeleton* of $C$ is a full subcategory $S$ of $C$ that is [skeletal](statement.md) and such that every object of $C$ is isomorphic in $C$ to an object of $S$. So every object of $C$ is isomorphic to exactly one object of $S$.

Let $S$ and $S'$ be skeletons of $C$. Then there is a functor $F \colon S \to S'$ with the following two properties.

1. $F$ is a [strict isomorphism of categories](../strict-isomorphisms-of-categories/statement.md): there is a functor $G \colon S' \to S$ such that $G \circ F$ and $F \circ G$ are the identity functors of $S$ and of $S'$.
2. There are isomorphisms $\theta_X \colon X \to F(X)$ in $C$, one for each object $X$ of $S$, with $\theta_Y \circ f = F(f) \circ \theta_X$ for every arrow $f \colon X \to Y$ of $S$.

## Expansion

For each object $X$ of $S$ let $F(X)$ be the object of $S'$ that is isomorphic to $X$ in $C$; there is exactly one. This is a bijection from the objects of $S$ to the objects of $S'$, because it has an inverse of the same kind. Choose an isomorphism $\theta_X \colon X \to F(X)$ for each $X$, and put $F(f) = \theta_Y \circ f \circ \theta_X^{-1}$ for $f \colon X \to Y$. This is an arrow of $S'$, since $S'$ is a full subcategory. The rule respects identities and composites, and $g \mapsto \theta_Y^{-1} \circ g \circ \theta_X$ is its inverse on arrows. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Mac Lane's book for the uniqueness of the skeleton of a category, compare the statement with it and give the place.

## Depends on

- [Category](../../category.md)
- [Functor](../../functor.md)
- [Skeletal categories: definition](statement.md)
- [Isomorphisms between objects: definition](../isomorphisms-between-objects/statement.md)
- [Strict isomorphisms of categories: definition](../strict-isomorphisms-of-categories/statement.md)

## Proof depends on

- [Axiom of choice for indexed families of sets](../../../../SetTheory/sets-functions-relations/axiom-of-choice/choice-for-indexed-families.md), if the objects of $C$ form a set

## Sources

- S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics 5, Springer, 1998 (not read; unverified).
