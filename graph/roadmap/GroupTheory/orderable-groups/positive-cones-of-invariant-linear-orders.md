# Positive cones of left-invariant and bi-invariant linear orders on a group

Let $G$ be a group, which may be trivial. A linear order $\le$ on $G$ is *left-invariant* if $a \le b$ implies $ca \le cb$ for all $a, b, c \in G$, and it is [bi-invariant](word-problem-for-orderable-groups/bi-orders.md) if $a \le b$ implies $ca \le cb$ and $ac \le bc$ for all $a, b, c \in G$. Call a subset $P$ of $G$ a *positive cone* here if

1. $ab \in P$ for all $a, b \in P$, and
2. $1 \notin P$, and for every $g \in G$ with $g \ne 1$ exactly one of the elements $g$ and $g^{-1}$ lies in $P$.

Then $\le \ \mapsto \{ g \in G : 1 < g \}$ is a bijection from the set of the left-invariant linear orders on $G$ to the set of the positive cones of $G$. The order that belongs to a positive cone $P$ is given by

$$
a \le b \quad \Longleftrightarrow \quad a = b \ \text{ or } \ a^{-1} b \in P.
$$

This order is bi-invariant if and only if $g P g^{-1} \subseteq P$ for all $g \in G$.

In particular $G$ is [left-orderable](unique-product-groups/is-left-orderable.md) if and only if it has a positive cone, and $G$ has a bi-invariant linear order if and only if it has a positive cone $P$ with $g P g^{-1} \subseteq P$ for all $g \in G$.

## Expansion

Let $\le$ be a left-invariant linear order and let $P$ be the set of the elements greater than $1$. If $1 < a$ and $1 < b$, then $a < ab$, so $1 < ab$. Multiplying $1 < g$ from the left by $g^{-1}$ gives $g^{-1} < 1$, and in the same way $g < 1$ gives $1 < g^{-1}$. So $P$ is a positive cone, and $a < b$ holds if and only if $a^{-1} b \in P$. This shows that the order is determined by $P$. Conversely, let $P$ be a positive cone and define $\le$ as above. From $a^{-1} c = (a^{-1} b)(b^{-1} c)$ one gets that the relation is transitive. For $a \ne b$ exactly one of $a^{-1} b$ and its inverse $b^{-1} a$ lies in $P$, so the relation is antisymmetric and any two elements are comparable. Since $(ca)^{-1} (cb) = a^{-1} b$, it is left-invariant, and its positive elements are those of $P$. If the order is bi-invariant and $p \in P$, then multiplying $1 < p$ by $g$ from the left and by $g^{-1}$ from the right gives $1 < g p g^{-1}$. Conversely, $(ac)^{-1} (bc) = c^{-1} (a^{-1} b) c$ shows that the condition on $P$ makes the order invariant under multiplication from the right. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Clay and Rolfsen for positive cones of left-orderable and of bi-orderable groups, compare the definition, in particular whether the identity belongs to the cone, and the statement with it and give the places.

## Depends on

- [Group](../group-basics/group.md)
- [Left-orderable groups](unique-product-groups/is-left-orderable.md)
- [Bi-invariant linear orders on a group](word-problem-for-orderable-groups/bi-orders.md)

## Proof depends on

None.

## Related topics

- [Positive cones of bi-invariant partial orders](pro-orderable-groups/is-partial-order-cone.md), where the identity belongs to the cone
- [Right-orderable group](orderability-of-amalgamated-free-products/is-right-orderable.md)

## Sources

- A. Clay and D. Rolfsen, *Ordered Groups and Topology*, Graduate Studies in Mathematics 176, American Mathematical Society, 2016 (not read; unverified).
- L. Fuchs, *Partially Ordered Algebraic Systems*, Pergamon Press, 1963 (not read; unverified).
