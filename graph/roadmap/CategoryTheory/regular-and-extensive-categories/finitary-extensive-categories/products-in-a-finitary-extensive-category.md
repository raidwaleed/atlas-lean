# Products in a finitary extensive category

Let $\mathcal C$ be a finitary extensive category with finite products. Let $X$, $A$ and $B$ be objects of $\mathcal C$, and let $i \colon A \to A + B$ and $j \colon B \to A + B$ be the injections of a coproduct. Then the arrows

$$1_X \times i \colon X \times A \to X \times (A + B) \qquad \text{and} \qquad 1_X \times j \colon X \times B \to X \times (A + B)$$

are the injections of a coproduct, and so are the arrows $i \times 1_X \colon A \times X \to (A + B) \times X$ and $j \times 1_X \colon B \times X \to (A + B) \times X$. So $\mathcal C$ is cartesian distributive.

## Expansion

The square formed by $1_X \times i$, $i$ and the two projections $X \times A \to A$ and $X \times (A + B) \to A + B$ is a pullback, and the same holds for $j$ and $B$. So the two arrows $1_X \times i$ and $1_X \times j$ form a cocone over the coproduct cocone of $A + B$ whose two component squares are pullbacks. Since the coproduct cocone is van Kampen, they are the injections of a coproduct. The isomorphisms that exchange the factors of a product give the statement for the other side. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Carboni, Lack and Walters for the distributivity of extensive categories with products, compare the statement with it and give the place.

## Depends on

- [Finitary extensive categories: definition](statement.md)
- [Cartesian distributive categories: definition](../cartesian-distributive-categories/statement.md)

## Proof depends on

- [Van Kampen cocones](../van-kampen-cocones/statement.md)
- [The pullback condition for a commutative square](../../limits-and-colimits/shapes-of-limits/pullbacks-pushouts-and-cartesian-squares/the-pullback-condition-for-a-commutative-square/statement.md)

## Sources

- A. Carboni, S. Lack and R. F. C. Walters, *Introduction to extensive and distributive categories*, *Journal of Pure and Applied Algebra* 84 (1993), 145–158 (not read; unverified).
