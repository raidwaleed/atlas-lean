# Coproduct injections and the initial object in a distributive category

Let $\mathcal C$ be a category with finite products and finite coproducts that is cartesian distributive: for all objects $X$, $A$ and $B$ the arrows $1_X \times i$ and $1_X \times j$, for the injections $i \colon A \to A + B$ and $j \colon B \to A + B$ of a coproduct, are the injections of a coproduct of $X \times A$ and $X \times B$. Then the following hold.

1. The injections $i \colon A \to A + B$ and $j \colon B \to A + B$ of every binary coproduct are monomorphisms.
2. Let $0$ be an initial object. Then every arrow $X \to 0$ of $\mathcal C$ is an isomorphism, and $X \times 0$ is an initial object for every object $X$.

## Expansion

For the first item let $f, g \colon T \to A$ be arrows with $if = ig$. The object $T \times (A + B)$ is a coproduct of $T \times A$ and $T \times B$. The injection of $T \times A$ into it has a left inverse, which is given on $T \times A$ by the identity and on $T \times B$ by the projection to $T$ followed by $(1_T, f) \colon T \to T \times A$. The composites of this injection with $(1_T, f)$ and with $(1_T, g)$ are equal, so $(1_T, f) = (1_T, g)$ and $f = g$. For $j$ one exchanges $A$ and $B$. For the second item, $0$ with two copies of the identity is a coproduct of $0$ and $0$. So $X \times 0$ with two copies of the identity is a coproduct of $X \times 0$ and $X \times 0$, and hence any two arrows from $X \times 0$ to the same object are equal. Since $X \times 0$ has an arrow to $0$, it is initial. An arrow $h \colon X \to 0$ gives $(1_X, h) \colon X \to X \times 0$, which has the projection to $X$ as a left inverse, and as an inverse because $X \times 0$ is initial. So $X$ is initial and $h$ is an isomorphism. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Carboni, Lack and Walters for the injections and the initial object in a distributive category, compare the statement with it and give the place.

## Depends on

- [Cartesian distributive categories: definition](statement.md)
- [Strict initial objects](../../limits-and-colimits/shapes-of-limits/strict-initial-objects/statement.md)

## Proof depends on

None.

## Related topics

- [Products in a finitary extensive category](../finitary-extensive-categories/products-in-a-finitary-extensive-category.md)
- [Disjoint coproducts: definition](../disjoint-coproducts/statement.md)

## Sources

- A. Carboni, S. Lack and R. F. C. Walters, *Introduction to extensive and distributive categories*, *Journal of Pure and Applied Algebra* 84 (1993), 145–158 (not read; unverified).
