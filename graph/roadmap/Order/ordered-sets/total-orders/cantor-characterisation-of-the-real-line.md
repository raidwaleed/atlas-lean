# Cantor's characterisation of the order of the real line

Let $L$ be a linearly ordered set. Then there is an order isomorphism from $L$ to the set $\mathbb{R}$ of the real numbers with its usual order if and only if $L$ has the following three properties.

1. $L$ is not empty, and it has no least and no greatest element.
2. Every nonempty subset of $L$ that has an upper bound in $L$ has a least upper bound in $L$.
3. There is a countable subset $D$ of $L$ such that for all $a, b \in L$ with $a < b$ there is $d \in D$ with $a < d < b$.

## Expansion

The real line has the three properties, with $D = \mathbb{Q}$. Conversely, let $L$ have them. Then $D$ is not empty, it has no least and no greatest element, and between any two different elements of $D$ there is a third. By Cantor's theorem on countable dense orders there is an order isomorphism $\varphi : D \to \mathbb{Q}$. Every $x \in L$ has elements of $D$ below and above it. So one can send $x$ to the supremum of the numbers $\varphi(d)$ with $d \in D$ and $d < x$. For $x < y$ choose $d, e \in D$ with $x < d < e < y$; the two suprema are separated by $\varphi(d) < \varphi(e)$, so this map $L \to \mathbb{R}$ is strictly increasing. For $r \in \mathbb{R}$ let $x$ be the least upper bound in $L$ of the set of the $d \in D$ with $\varphi(d) < r$. This set is nonempty, bounded above and has no greatest element, so it consists exactly of the elements of $D$ below $x$, and $x$ is sent to $r$. So the map is surjective. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Cantor and in the book of Rosenstein for the characterisation of the order of the real line, compare the statement, which is for an order without end points, with them and give the places.

## Depends on

- [Strict total order](../preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)
- [The least-upper-bound property](../preorders-partial-orders-and-bounds/has-least-upper-bound-property.md)
- [Least upper bound of a subset](../preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

- [Cantor's isomorphism theorem for countable dense orders](../preorders-partial-orders-and-bounds/cantor-s-isomorphism-theorem-for-countable-dense/cantor-s-isomorphism-theorem-for-countable-dense.md)
- [Existence of suprema in the real line](../../../SetTheory/number-systems/order-completeness-of-the-real-line/real-supremum-existence.md)

## Sources

- G. Cantor, *Beiträge zur Begründung der transfiniten Mengenlehre*, Mathematische Annalen 46 (1895), 481–512 (not read; unverified).
- J. G. Rosenstein, *Linear Orderings*, Pure and Applied Mathematics 98, Academic Press, 1982 (not read; unverified).
