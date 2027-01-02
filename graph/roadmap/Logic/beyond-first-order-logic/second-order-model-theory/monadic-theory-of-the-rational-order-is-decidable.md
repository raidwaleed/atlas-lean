# The monadic second-order theory of the rational order is decidable

There is an algorithm that decides, for a given sentence $\varphi$ of [monadic second-order logic](../../model-theory/undecidable-theories/monadic-second-order-theories/monadic-second-order-theory-of-linear-orders.md) over the signature $\{<\}$, whether $\varphi$ is true in the ordered set $(\mathbb Q, <)$ of the rational numbers, where the individual variables range over $\mathbb Q$ and the set variables over all subsets of $\mathbb Q$.

## Expansion

Let $\delta$ be a first-order sentence that says that there is an element, that $<$ is a strict linear order, that between two different elements there is always a third one, and that there is no least and no greatest element. By a theorem of Cantor, every countable model of $\delta$ is isomorphic to $(\mathbb Q, <)$. So $\varphi$ is true in $(\mathbb Q, <)$ if and only if $\delta \to \varphi$ is true in every countable linear order, and the set of the monadic second-order sentences that are true in every countable linear order is decidable. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Rabin's article for the decidability of the monadic second-order theory of the rational order, compare the statement with it and give the place.

## Depends on

- [Monadic second-order theory of linear orders](../../model-theory/undecidable-theories/monadic-second-order-theories/monadic-second-order-theory-of-linear-orders.md)

## Proof depends on

- [Cantor's isomorphism theorem for countable dense orders](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/cantor-s-isomorphism-theorem-for-countable-dense/cantor-s-isomorphism-theorem-for-countable-dense.md)
- [Shelah's composition method for monadic theories of order](../../model-theory/ws1s-syntax-semantics-and-g-del-numbering/shelah-monadic-theory-of-order.md), for the class of all countable linear orders

## Sources

- M. O. Rabin, "Decidability of second-order theories and automata on infinite trees", *Transactions of the American Mathematical Society* 141 (1969), 1–35 (not read; unverified).
- S. Shelah, "The monadic theory of order", Annals of Mathematics 102(3) (1975), 379–419, [doi:10.2307/1971037](https://doi.org/10.2307/1971037) (not read; unverified).
