# The coend formula for pointwise left Kan extensions

Fix a universe of small sets. Let $\mathsf{A}$ be a small category, let $\mathsf{B}$ and $\mathsf{C}$ be categories with small hom-sets, and suppose that $\mathsf{C}$ has all small colimits. Let $K \colon \mathsf{A} \to \mathsf{B}$ and $F \colon \mathsf{A} \to \mathsf{C}$ be functors. For a small set $S$ and an object $X$ of $\mathsf{C}$ let $S \cdot X$ be the coproduct of copies of $X$ indexed by $S$.

For every object $b$ of $\mathsf{B}$ the coend

$$L(b) = \int^{a \in \mathsf{A}} \mathsf{B}(Ka, b) \cdot Fa$$

of the functor $(a', a) \mapsto \mathsf{B}(Ka', b) \cdot Fa$ on $\mathsf{A}^{\mathrm{op}} \times \mathsf{A}$ exists in $\mathsf{C}$. For $u \colon Ka \to b$ let $\iota_{a,u} \colon Fa \to L(b)$ be the map from the copy of $Fa$ with index $u$. Then $L(b)$ with the maps $\iota_{a,u}$ is a colimit of the diagram $(a, u) \mapsto Fa$ on the category of pairs of an object $a$ of $\mathsf{A}$ and a morphism $u \colon Ka \to b$. Moreover, there is exactly one way to make $L$ a functor $\mathsf{B} \to \mathsf{C}$ with $L(w) \circ \iota_{a,u} = \iota_{a,\, w \circ u}$ for all $u \colon Ka \to b$ and $w \colon b \to b'$, and $L$ with the natural transformation $F \Rightarrow L \circ K$ whose component at $a$ is $\iota_{a,\, 1_{Ka}}$ is a left Kan extension of $F$ along $K$.

## Expansion

The coend is a coequalizer of two maps between small coproducts. A map from $L(b)$ to an object $c$ is a family of maps $g_{a,u} \colon Fa \to c$, one for each $a$ and each $u \colon Ka \to b$, and the condition of the coend is that $g_{a,\, u \circ Kh} = g_{a',u} \circ Fh$ for every $h \colon a \to a'$ and every $u \colon Ka' \to b$. This is exactly the condition for a cocone on the diagram $(a, u) \mapsto Fa$. So the coend and the colimit have the same universal property. For a functor $G \colon \mathsf{B} \to \mathsf{C}$ and a natural transformation $\beta \colon F \Rightarrow G \circ K$, the maps $G(u) \circ \beta_a$ are such a family for $c = G(b)$. They define the only natural transformation $\gamma \colon L \Rightarrow G$ with $\gamma_{Ka} \circ \iota_{a,\, 1_{Ka}} = \beta_a$ for all $a$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Mac Lane's book for the formula of a left Kan extension as a coend, compare the statement and its size conditions with it and give the place.

## Depends on

- [Pointwise left Kan extensions](pointwise-left-kan-extensions/statement.md), for the diagram whose colimit is $L(b)$
- [Left Kan extensions in a bicategory: definition](../../higher-categories/adjunctions-monads-and-kan-extensions-in-bicategories/left-kan-extensions-in-a-bicategory/statement.md), for left Kan extensions, in the case of functors and natural transformations
- [Ends and coends in an enriched category](../../enriched-categories/development-route/coends-in-an-enriched-category.md), for coends, in the case of sets as the base

## Proof depends on

None.

## Related topics

- [Pointwise enriched Kan extensions](../../enriched-categories/development-route/pointwise-enriched-kan-extensions.md)
- [Enriched weighted colimits as coends](../../enriched-categories/development-route/enriched-weighted-colimits.md)

## Sources

- S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics 5, Springer, 1998 (not read; unverified).
- F. Loregian, *(Co)end Calculus*, London Mathematical Society Lecture Note Series 468, Cambridge University Press, 2021 (not read; unverified).
