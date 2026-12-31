# The integral closure of a valuation ring in an algebraic field extension

Let $K$ be a field, let $A$ be a valuation subring of $K$, and let $L$ be an algebraic field extension of $K$. Let $B$ be the integral closure of $A$ in $L$, and let $\mathcal{V}$ be the set of the valuation subrings $O$ of $L$ with $O \cap K = A$. Then:

1. $B$ is the intersection of all $O \in \mathcal{V}$.
2. The map $\mathfrak{m} \mapsto B_{\mathfrak{m}}$, where $B_{\mathfrak{m}} \subseteq L$ is the localisation of $B$ at $\mathfrak{m}$, is a bijection from the set of the maximal ideals of $B$ onto $\mathcal{V}$. Its inverse sends $O$ to $\mathfrak{m}_O \cap B$, where $\mathfrak{m}_O$ is the maximal ideal of $O$.

The case $A = K$ is allowed; then $B = L$ and $\mathcal{V} = \{L\}$.

## Expansion

A valuation ring is integrally closed, so $B$ is contained in each $O \in \mathcal{V}$. If $x \in L$ is not integral over $A$, then the maximal ideal of $A$ and $x^{-1}$ together generate a proper ideal of $A[x^{-1}]$; a valuation ring of $L$ that dominates the localisation of $A[x^{-1}]$ at a maximal ideal containing it lies in $\mathcal{V}$ and does not contain $x$. For the second claim let $O$ be a valuation ring of $L$ that dominates $B_{\mathfrak{m}}$; it lies in $\mathcal{V}$. A nonzero $x \in O$ satisfies an equation $\sum_i a_i x^i = 0$ with $a_i \in A$ in which some coefficient is $1$. Let $k$ be the largest index such that $a_k$ is a unit, and divide by $a_k$. With $y = 1 + \sum_{i > k} a_i x^{i-k}$ and $z = \sum_{i < k} a_i x^{i-k+1}$ one has $xy = -z$. Both $y$ and $z$ lie in every member of $\mathcal{V}$, hence in $B$, and $y \notin \mathfrak{m}$, so $x \in B_{\mathfrak{m}}$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Engler and Prestel for the integral closure of a valuation ring in an algebraic extension and its localisations, compare the statement with it and give the place.

## Depends on

- [Valuation subrings of a field](../discrete-valuation-rings/valuation-subring.md)
- [The elements integral over a commutative ring form a subalgebra](../../integral-extensions/algebraic-integers-ring.md)
- [Algebraic extension of fields](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/algebraic-extension.md)

## Proof depends on

- [A valuation subring dominates any given local subring of a field](dominating-valuation-subring.md)
- [Valuation subrings are the maximal elements for domination](maximality-for-domination.md)
- [Valuation rings are integrally closed](../discrete-valuation-rings/valuation-ring-integrally-closed.md)
- [A prime of an integral extension is maximal exactly when its contraction is](../../integral-extensions/krull-cohen-seidenberg-theory/maximality-in-integral-extensions.md)

## Related topics

- [Extensions of a Henselian valuation ring](forall-mem-iff-is-integral-and-eq-of-hen.md)

## Sources

- A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, Springer, 2005 (not read; unverified).
- N. Bourbaki, *Commutative Algebra, Chapters 1–7*, Springer, 1989 (not read; unverified).
