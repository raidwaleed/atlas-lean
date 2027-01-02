# The bicategory of relations in a regular category

Let $\mathcal C$ be a regular category. A *relation* $R \colon X \nrightarrow Y$ is a subobject of the product $X \times Y$, represented by a monomorphism $(r_1, r_2) \colon R \to X \times Y$. For two relations $R, R' \colon X \nrightarrow Y$, write $R \le R'$ if the monomorphism of $R$ factors through that of $R'$. Let $\Delta_X \colon X \nrightarrow X$ be the relation represented by the diagonal $X \to X \times X$.

For relations $R \colon X \nrightarrow Y$ and $S \colon Y \nrightarrow Z$, let $P$ be the pullback of $r_2 \colon R \to Y$ and $s_1 \colon S \to Y$, with projections $p \colon P \to R$ and $q \colon P \to S$. The *composite* $S \circ R \colon X \nrightarrow Z$ is the image of the arrow

$$(r_1 p, s_2 q) \colon P \longrightarrow X \times Z,$$

that is, the least subobject of $X \times Z$ through which this arrow factors.

Then the composite exists and does not depend on the choice of the representing monomorphisms and of the pullback, and the following hold.

1. For $R \colon X \nrightarrow Y$, $S \colon Y \nrightarrow Z$ and $T \colon Z \nrightarrow W$, one has $T \circ (S \circ R) = (T \circ S) \circ R$ and $R \circ \Delta_X = R = \Delta_Y \circ R$.
2. If $R \le R'$ and $S \le S'$, then $S \circ R \le S' \circ R'$.

So the objects of $\mathcal C$, the relations as 1-cells and the inequalities $R \le R'$ as 2-cells form a bicategory, in which the associativity and unit isomorphisms are identities.

## Expansion

For arrows $x \colon T \to X$ and $y \colon T \to Y$, write $(x, y) \in R$ if the arrow $(x, y) \colon T \to X \times Y$ factors through the monomorphism of $R$. The relation $R$ is determined by these pairs, and it is enough to test $(x, y) \in R$ after composition with a regular epimorphism $T' \to T$. In a regular category each arrow is a regular epimorphism followed by a monomorphism, and regular epimorphisms are stable under pullback. Hence $(x, z) \in S \circ R$ if and only if there are a regular epimorphism $e \colon T' \to T$ and an arrow $y \colon T' \to Y$ with $(x e, y) \in R$ and $(y, z e) \in S$. With this description the two sides of the associative law have the same pairs, and the unit laws and the second item are read off. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Freyd and Scedrov for the composition of relations in a regular category, compare the statement with it and give the place.

## Depends on

- [Regular categories: definition](../../regular-and-extensive-categories/regular-categories/statement.md)
- [Subobjects of an object: definition](../../morphism-and-object-properties/subobjects-and-subfunctors/subobjects-of-an-object/statement.md)
- [Existence of a pullback](../../limits-and-colimits/shapes-of-limits/pullbacks-pushouts-and-cartesian-squares/pullbacks-of-cospans/existence-of-a-pullback.md)
- [The universal mono factorisation](../../limits-and-colimits/shapes-of-limits/equalizers-kernels-and-images/categorical-images/the-universal-mono-factorisation.md), for the image of an arrow

## Proof depends on

- [Strong epimorphisms: definition](../../morphism-and-object-properties/generators-and-special-epimorphisms/strong-epimorphisms/statement.md)

## Related topics

- [Sets with relations as arrows: definition](../../examples-of-categories/the-category-of-sets/sets-with-relations-as-arrows/statement.md)
- [Maps in the bicategory of relations of a regular category](maps-in-the-bicategory-of-relations.md)

## Sources

- P. J. Freyd and A. Scedrov, *Categories, Allegories*, North-Holland Mathematical Library 39, North-Holland, 1990 (not read; unverified).
- A. Carboni and R. F. C. Walters, *Cartesian bicategories I*, *Journal of Pure and Applied Algebra* 49 (1987), 11–32 (not read; unverified).
