# Hanf's theorem for finite structures of bounded degree

Let $\sigma$ be a finite relational signature. The *Gaifman graph* of a [finite $\sigma$-structure](first-order-logic-on-finite-structures.md) $\mathfrak A$ has the elements of $\mathfrak A$ as vertices, and two different elements are adjacent if they occur together in a tuple of some relation of $\mathfrak A$. For an integer $r \ge 0$ let $B_r(a)$ be the set of the elements at distance at most $r$ from $a$ in this graph. For an element $a$ of $\mathfrak A$ and an element $b$ of a finite $\sigma$-structure $\mathfrak B$, say that $a$ and $b$ have the same *$r$-type* if there is an isomorphism from the substructure of $\mathfrak A$ induced on $B_r(a)$ to the substructure of $\mathfrak B$ induced on $B_r(b)$ that maps $a$ to $b$.

For all integers $q \ge 0$ and $d \ge 0$ there are integers $r \ge 0$ and $m \ge 1$ such that the following holds. Let $\mathfrak A$ and $\mathfrak B$ be finite $\sigma$-structures in whose Gaifman graphs every vertex has at most $d$ neighbours. If, for each $r$-type $\tau$, the number of elements of type $\tau$ in $\mathfrak A$ and the number of elements of type $\tau$ in $\mathfrak B$ are equal or are both at least $m$, then $\mathfrak A$ and $\mathfrak B$ satisfy the same first-order $\sigma$-sentences of [quantifier rank](ehrenfeuchtfraisse-theorem.md) at most $q$.

## Expansion

Put $r_q = 0$ and $r_i = 3 r_{i+1} + 1$ for $0 \le i < q$, and take $r = r_0$ and $m$ large. In the $q$-round Ehrenfeucht–Fraïssé game the Duplicator keeps, after $i$ rounds, an isomorphism between the substructures induced on the unions of the balls of radius $r_i$ around the elements played, which maps the elements played in $\mathfrak A$ to those played in $\mathfrak B$. Let $\rho = r_{i+1}$. If the next element of the Spoiler is at distance at most $2\rho + 1$ from an element already played in the same structure, the isomorphism gives the answer. Otherwise the Duplicator needs an element of the same $\rho$-type that is at distance more than $2\rho + 1$ from the elements played in the other structure. The two structures have the same number of elements of this type near the elements played, and at most $i (1 + d + \dots + d^{2\rho+1})$ of them, so the hypothesis on the numbers of types gives such an element. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Fagin, Stockmeyer and Vardi and in Libkin's book for the version of Hanf's theorem with a threshold for structures of bounded degree, compare the statement with them and give the place.

## Depends on

- [First-order logic on finite structures and the queries it defines](first-order-logic-on-finite-structures.md)
- [Ehrenfeucht–Fraïssé theorem](ehrenfeuchtfraisse-theorem.md), for the definition of the quantifier rank

## Proof depends on

- [Ehrenfeucht–Fraïssé theorem](ehrenfeuchtfraisse-theorem.md)

## Sources

- R. Fagin, L. J. Stockmeyer and M. Y. Vardi, "On monadic NP vs. monadic co-NP", *Information and Computation* 120(1) (1995), 78–92 (not read; unverified).
- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004, [doi:10.1007/978-3-662-07003-1](https://doi.org/10.1007/978-3-662-07003-1) (not read; unverified).
