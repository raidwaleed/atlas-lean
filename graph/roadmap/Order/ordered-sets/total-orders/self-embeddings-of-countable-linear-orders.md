# Self-embeddings of countably infinite linear orders

Let $L$ be a linearly ordered set that is countably infinite. Then there is a map $f : L \to L$ that is strictly increasing, that is, $f(x) < f(y)$ for all $x, y \in L$ with $x < y$, and that is not the identity map of $L$.

## Expansion

Call two elements of $L$ equivalent if there are only finitely many elements of $L$ between them. This is an equivalence relation, and with two elements a class contains all elements between them. Suppose first that there is an infinite class. Then each of its elements has a next larger element in the class, or each has a next smaller one. Let $f$ move every element of the class to the next larger one in the first case and to the next smaller one in the second case, and let it fix all other elements of $L$. Now suppose that all classes are finite. Then there are infinitely many, and between two different classes there is always a third, because otherwise only finitely many elements would lie between an element of one and an element of the other. Choose one element from each class other than the least and the greatest class, where these exist. The set $Q$ of the chosen elements is countable and dense without end points, so by Cantor's theorem it is isomorphic to $\mathbb{Q}$. Fix $q \in Q$. The product $L \times \mathbb{Q}$ with the lexicographic order and the set of the elements of $Q$ above $q$ are isomorphic to $\mathbb{Q}$ by the same theorem. So $L$ embeds in this set, and the embedding does not have $q$ as a value. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Dushnik and Miller for the similarity transformations of a countably infinite linear order into itself, and in the book of Rosenstein, compare the statement with them and give the places.

## Depends on

- [Strict total order](../preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)

## Proof depends on

- [Equivalence relation](../preorders-partial-orders-and-bounds/equivalence-relation.md)
- [Cantor's isomorphism theorem for countable dense orders](../preorders-partial-orders-and-bounds/cantor-s-isomorphism-theorem-for-countable-dense/cantor-s-isomorphism-theorem-for-countable-dense.md)

## Sources

- B. Dushnik and E. W. Miller, *Concerning similarity transformations of linearly ordered sets*, Bulletin of the American Mathematical Society 46 (1940), 322–326 (not read; unverified).
- J. G. Rosenstein, *Linear Orderings*, Pure and Applied Mathematics 98, Academic Press, 1982 (not read; unverified).
