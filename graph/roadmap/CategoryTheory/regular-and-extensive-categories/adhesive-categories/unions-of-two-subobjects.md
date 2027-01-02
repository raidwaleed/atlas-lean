# Unions of two subobjects in an adhesive category

Let $\mathcal C$ be an adhesive category, and let $a \colon A \to X$ and $b \colon B \to X$ be monomorphisms of $\mathcal C$. Let $C$ with the arrows $p \colon C \to A$ and $q \colon C \to B$ be a pullback of $a$ and $b$. The arrow $p$ is a monomorphism, so $p$ and $q$ have a pushout $D$, with arrows $c \colon A \to D$ and $d \colon B \to D$ such that $cp = dq$. Let $u \colon D \to X$ be the arrow with $uc = a$ and $ud = b$.

Then $u$ is a monomorphism. So the subobject of $X$ that is represented by $u$ is the join of the subobjects represented by $a$ and $b$ in the partially ordered set of the subobjects of $X$.

## Expansion

In an adhesive category a pushout along a monomorphism is stable under pullback. Pull back the pushout $D$ along the projection $A \times_X D \to D$. Since $a$ is a monomorphism, $A \times_X A$ is $A$, $A \times_X B$ is $C$ and $A \times_X C$ is $C$. So $A \times_X D$ is a pushout of $p \colon C \to A$ and the identity of $C$, and its projection to $A$ is an isomorphism. In the same way the projections of $B \times_X D$ to $B$ and of $C \times_X D$ to $C$ are isomorphisms. Now pull back the pushout $D$ along the first projection $D \times_X D \to D$. This shows that $D \times_X D$ is a pushout of $C \times_X D \to A \times_X D$ and $C \times_X D \to B \times_X D$, and that its first projection to $D$ is induced by the three isomorphisms. So this projection is an isomorphism, which means that $u$ is a monomorphism. A subobject of $X$ that contains $a$ and $b$ contains $u$ by the universal property of the pushout. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Lack and Sobociński for the unions of subobjects in an adhesive category, compare the statement with it and give the place.

## Depends on

- [Adhesive categories: definition](statement.md)
- [Subobjects of an object: definition](../../morphism-and-object-properties/subobjects-and-subfunctors/subobjects-of-an-object/statement.md)
- [Existence of a pullback](../../limits-and-colimits/shapes-of-limits/pullbacks-pushouts-and-cartesian-squares/pullbacks-of-cospans/existence-of-a-pullback.md)

## Proof depends on

- [Van Kampen cocones](../van-kampen-cocones/statement.md)
- [The pullback of a monomorphism is a monomorphism](../../limits-and-colimits/shapes-of-limits/pullbacks-pushouts-and-cartesian-squares/pullback-of-a-monomorphism-is-a-monomorphism.md)
- [A limiting cone for the pasted rectangle](../../limits-and-colimits/shapes-of-limits/pullbacks-pushouts-and-cartesian-squares/horizontal-pasting-of-pullback-squares/a-limiting-cone-for-the-pasted-rectangle.md)
- [When the diagonal is invertible](../../limits-and-colimits/shapes-of-limits/pullbacks-pushouts-and-cartesian-squares/monomorphisms-and-the-self-pullback-diagonal/when-the-diagonal-is-invertible.md)

## Related topics

- [Binary joins of subobjects](../../morphism-and-object-properties/subobjects-and-subfunctors/binary-meets-and-joins-of-subobjects/binary-joins.md), from images and coproducts

## Sources

- S. Lack and P. Sobociński, *Adhesive and quasiadhesive categories*, *RAIRO – Theoretical Informatics and Applications* 39 (2005), 511–545 (not read; unverified).
