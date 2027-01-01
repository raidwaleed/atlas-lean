# Vertex groups and fibres of a covering of groupoids

Let $p \colon \mathsf E \to \mathsf B$ be a functor between small groupoids that is a covering: for every object $e$ of $\mathsf E$ and every arrow $\beta \colon p(e) \to b$ of $\mathsf B$ there is exactly one arrow of $\mathsf E$ with source $e$ that $p$ sends to $\beta$. Suppose that $\mathsf E$ is connected, so that it is not empty. Let $e$ be an object of $\mathsf E$ and $b = p(e)$. Let $\mathsf E(e)$ and $\mathsf B(b)$ be the groups of the arrows $e \to e$ and $b \to b$, in which the product $\alpha \beta$ is the composite $\alpha \circ \beta$.

Then $p$ induces an injective group homomorphism $\mathsf E(e) \to \mathsf B(b)$. Let $H$ be its image. For $\beta \in \mathsf B(b)$ let $t(\beta)$ be the target of the arrow of $\mathsf E$ with source $e$ that $p$ sends to $\beta$. Then $\beta H \mapsto t(\beta)$ is a well-defined bijection from the set of left cosets of $H$ in $\mathsf B(b)$ onto the set of the objects $e'$ of $\mathsf E$ with $p(e') = b$. In particular, if this set of objects is finite, then the number of its elements is the index of $H$ in $\mathsf B(b)$.

## Expansion

For $\beta \in \mathsf B(b)$ let $\tilde\beta$ be the arrow with source $e$ over $\beta$. Two elements of $\mathsf E(e)$ with the same image have the same source and are equal. If $\beta = \beta' p(\gamma)$ with $\gamma \in \mathsf E(e)$, then $\tilde\beta = \tilde\beta' \circ \gamma$ by uniqueness, and the targets agree. Conversely, if $\tilde\beta$ and $\tilde\beta'$ have the same target, then $\gamma = \tilde\beta'^{-1} \circ \tilde\beta$ lies in $\mathsf E(e)$ and $\beta = \beta' p(\gamma)$. If $p(e') = b$, then there is an arrow $e \to e'$, as $\mathsf E$ is connected, and $e'$ is $t(\beta)$ for its image $\beta$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Brown's book for the vertex groups of a covering of groupoids, compare the statement with it and give the place.

## Depends on

- [Groupoid](groupoid.md)
- [Connected category](connected-category.md)
- [Functor](../../categories-and-functors/functor.md)
- [Endomorphism monoid of an object](../../categories-and-functors/endomorphism-monoid.md)
- [Index of a subgroup](../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)

## Proof depends on

- [In a preconnected groupoid any two objects are joined by a morphism](preconnected-groupoid-hom-nonempty.md)

## Related topics

- [Sheets of a path-connected cover correspond to cosets of the image subgroup](../../../Topology/algebraic-topology/covering-spaces-and-quotient-coverings/number-of-sheets-equals-index-of-image-subgroup.md)
- [Coverings of a groupoid and its actions on sets](coverings-and-actions-on-sets.md)

## Sources

- R. Brown, *Topology and Groupoids*, BookSurge, 2006 (not read; unverified).
- P. J. Higgins, *Notes on Categories and Groupoids*, Van Nostrand Reinhold Mathematical Studies 32, Van Nostrand Reinhold, 1971 (not read; unverified).
