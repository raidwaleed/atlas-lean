# Maps in the bicategory of relations of a regular category

Let $\mathcal C$ be a regular category. For objects $X$ and $Y$, let a relation $R \colon X \nrightarrow Y$, the order $\le$ on relations, the relation $\Delta_X$ and the composite $S \circ R$ of $R \colon X \nrightarrow Y$ and $S \colon Y \nrightarrow Z$ be as on the page [The bicategory of relations in a regular category](bicategory-of-relations-in-a-regular-category.md). A relation $R \colon X \nrightarrow Y$ is called a *map* if it has a right adjoint, that is, if there is a relation $S \colon Y \nrightarrow X$ with

$$\Delta_X \le S \circ R \qquad \text{and} \qquad R \circ S \le \Delta_Y.$$

For an arrow $f \colon X \to Y$ of $\mathcal C$, the *graph* $\Gamma_f \colon X \nrightarrow Y$ is the relation represented by the monomorphism $(1_X, f) \colon X \to X \times Y$.

1. A relation $R \colon X \nrightarrow Y$ is a map if and only if $R = \Gamma_f$ for some arrow $f \colon X \to Y$. This arrow $f$ is then unique, and the right adjoint of $\Gamma_f$ is the relation $Y \nrightarrow X$ represented by $(f, 1_X) \colon X \to Y \times X$.
2. For arrows $f \colon X \to Y$ and $g \colon Y \to Z$, one has $\Gamma_{g \circ f} = \Gamma_g \circ \Gamma_f$, and $\Gamma_{1_X} = \Delta_X$.

## Expansion

Write $(x, y) \in R$ if the arrow $(x, y) \colon T \to X \times Y$ factors through the monomorphism of $R$. Then $(x, y) \in \Gamma_f$ means $y = f x$, and the inequalities for $\Gamma_f$ and its opposite relation follow from the description of composites by such pairs. Conversely, let $R$ be represented by $(r_1, r_2) \colon R \to X \times Y$ and have the right adjoint $S$. The first inequality gives a regular epimorphism onto $X$ that factors through $r_1$. The two inequalities together show that $(x, y) \in R$ and $(x, y') \in R$ imply $y = y'$, so $r_1$ is a monomorphism. A monomorphism through which a regular epimorphism factors is an isomorphism, and $R$ is the graph of $f = r_2 \circ r_1^{-1}$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Carboni and Walters for the maps in a bicategory of relations, compare the statement with it and give the place.

## Depends on

- [Regular categories: definition](../../regular-and-extensive-categories/regular-categories/statement.md)
- [Subobjects of an object: definition](../../morphism-and-object-properties/subobjects-and-subfunctors/subobjects-of-an-object/statement.md)
- [The bicategory of relations in a regular category](bicategory-of-relations-in-a-regular-category.md)

## Proof depends on

- [Strong epimorphisms: definition](../../morphism-and-object-properties/generators-and-special-epimorphisms/strong-epimorphisms/statement.md)
- [Isomorphisms between objects: definition](../../categories-and-functors/isomorphisms-equivalences-and-transport/isomorphisms-between-objects/statement.md)

## Sources

- A. Carboni and R. F. C. Walters, *Cartesian bicategories I*, *Journal of Pure and Applied Algebra* 49 (1987), 11–32 (not read; unverified).
- P. J. Freyd and A. Scedrov, *Categories, Allegories*, North-Holland Mathematical Library 39, North-Holland, 1990 (not read; unverified).
