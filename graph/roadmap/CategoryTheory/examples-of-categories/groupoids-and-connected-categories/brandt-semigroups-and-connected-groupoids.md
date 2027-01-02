# Brandt semigroups and connected groupoids

For a small groupoid $\mathsf G$ let $S(\mathsf G)$ be the set of all arrows of $\mathsf G$ together with one more element $0$. For arrows $\alpha$ and $\beta$ let $\alpha \beta$ be the composite $\alpha \circ \beta$ if the source of $\alpha$ is the target of $\beta$, and $0$ otherwise, and put $0 \alpha = \alpha 0 = 0 0 = 0$.

For a group $\Gamma$ and a nonempty set $I$ the *Brandt semigroup* $B(\Gamma, I)$ is the set $(I \times \Gamma \times I) \cup \{0\}$ with the multiplication

$$(i, g, j)(k, h, l) = (i, gh, l) \ \text{ if } j = k, \qquad (i, g, j)(k, h, l) = 0 \ \text{ if } j \ne k,$$

in which every product with a factor $0$ is $0$.

Up to isomorphism, the Brandt semigroups are exactly the semigroups $S(\mathsf G)$ of the connected small groupoids $\mathsf G$; a connected groupoid is not empty. More precisely:

1. Let $\mathsf G$ be a connected small groupoid, $I$ its set of objects, $x \in I$, and $\Gamma$ the group of the arrows $x \to x$ with the composite as the product. For each $i \in I$ let $t_i \colon x \to i$ be an arrow. Then the map that sends $0$ to $0$ and an arrow $\alpha \colon j \to i$ to $(i, t_i^{-1} \circ \alpha \circ t_j, j)$ is an isomorphism of semigroups from $S(\mathsf G)$ onto $B(\Gamma, I)$.
2. For every group $\Gamma$ and every nonempty set $I$ there is a connected small groupoid $\mathsf G$ for which $S(\mathsf G)$ is isomorphic to $B(\Gamma, I)$.

## Expansion

For three arrows $\alpha$, $\beta$ and $\gamma$ both bracketings of the product are $\alpha \circ \beta \circ \gamma$ if the composites $\alpha \circ \beta$ and $\beta \circ \gamma$ are defined, and $0$ otherwise, and a product of three elements with a factor $0$ is $0$. Thus the operation of $S(\mathsf G)$ is associative. For connected $\mathsf G$ the map has an inverse, which sends $(i, g, j)$ to $t_i \circ g \circ t_j^{-1}$. For arrows $\alpha \colon j \to i$ and $\beta \colon l \to j$ the elements $t_i^{-1} \alpha t_j$ and $t_j^{-1} \beta t_l$ have the product $t_i^{-1} \alpha \beta t_l$, and the products that are $0$ correspond to each other. Conversely, take the groupoid with the set of objects $I$ whose arrows $j \to i$ are the triples $(i, g, j)$ with $g \in \Gamma$, composed as in $B(\Gamma, I)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the first volume of Clifford and Preston for Brandt semigroups and Brandt groupoids, compare the statement with it and give the place.

## Depends on

- [Groupoid](groupoid.md)
- [Connected category](connected-category.md)
- [Endomorphism monoid of an object](../../categories-and-functors/endomorphism-monoid.md)
- [Group](../../../GroupTheory/group-basics/group.md)
- [An associative binary operation on a set](../../../GroupTheory/semigroups-and-monoids/monoid-structure-and-transport/semigroups/an-associative-binary-operation-on-a-set.md)

## Proof depends on

- [In a preconnected groupoid any two objects are joined by a morphism](preconnected-groupoid-hom-nonempty.md), for the arrows $t_i$

## Related topics

- [Connected groupoids are equivalent to their automorphism groups](connected-groupoid-equivalent-to-automorphism-group.md)
- [Group embeddings give Brandt semigroup embeddings of rank-four amalgams](../../../Algebra/rings-and-fields/amalgams-of-finite-rings/group-to-brandt-amalgam-embedding.md)

## Sources

- A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups*, Volume I, Mathematical Surveys 7, American Mathematical Society, 1961 (not read; unverified).
- H. Brandt, *Über eine Verallgemeinerung des Gruppenbegriffes*, *Mathematische Annalen* 96 (1927), 360–366 (not read; unverified).
