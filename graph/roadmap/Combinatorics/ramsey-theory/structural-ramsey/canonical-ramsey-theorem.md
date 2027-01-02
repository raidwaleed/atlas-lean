# The canonical Ramsey theorem of Erdős and Rado

Let $r \ge 1$ be an integer. Write an $r$-element set of natural numbers as $\{a_1 < a_2 < \dots < a_r\}$. Let $M$ be an infinite set of natural numbers, and let $f$ be a function on the set of all $r$-element subsets of $M$ with values in an arbitrary set.

Then there are an infinite subset $H \subseteq M$ and a set $I \subseteq \{1, \dots, r\}$ such that, for all $r$-element subsets $\{a_1 < \dots < a_r\}$ and $\{b_1 < \dots < b_r\}$ of $H$,

$$f(\{a_1, \dots, a_r\}) = f(\{b_1, \dots, b_r\}) \quad \text{if and only if} \quad a_i = b_i \text{ for every } i \in I.$$

For $I = \emptyset$ this says that $f$ is constant on the $r$-element subsets of $H$, and for $I = \{1, \dots, r\}$ that $f$ is injective on them.

## Expansion

Colour each $2r$-element subset $T$ of $M$ by the set of the pairs of $r$-element subsets of $\{1, \dots, 2r\}$ for which $f$ takes the same value on the two subsets of $T$ in these positions. These are finitely many colours, so by Ramsey's theorem there is an infinite set $H$ all of whose $2r$-element subsets have the same colour. Hence for two $r$-element subsets $A$ and $B$ of $H$ the truth of $f(A) = f(B)$ depends only on the relative order of the elements of $A$ and $B$. Let $I$ be the set of the $i$ for which $f(A) \ne f(B)$ whenever $A$ and $B$ differ exactly in their $i$-th elements. For $i \notin I$ a change of the $i$-th element alone never changes $f$. If $A$ and $B$ agree in the places of $I$, one passes from each of them to the set of the maxima $\max(a_i, b_i)$ by such changes, from the largest element down, so $f(A) = f(B)$. Conversely, let $f(A) = f(B)$, and suppose that $a_i \ne b_i$ for some $i \in I$. Take the least such $i$, and let $a_i < b_i$ without loss of generality. Replace $A$ and $B$ by two subsets of $H$ in the same relative order between whose elements there are unused elements of $H$; the two values of $f$ are then still equal. If $a_i \notin B$, one can move $a_i$ alone, without a change of the relative order. This gives $f(A) = f(A')$ for a set $A'$ that differs from $A$ exactly in the $i$-th element, a contradiction to $i \in I$. If $a_i = b_j$, then $j < i$, and $j \notin I$ by the choice of $i$; moving this common element in both sets gives $f(A') = f(B') = f(B) = f(A)$, again a contradiction. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Erdős and Rado for the theorem on canonical distributions of the subsets of fixed size of an infinite set, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [Infinite Ramsey theorem](infinite-ramsey-theorem.md)

## Sources

- P. Erdős and R. Rado, "A combinatorial theorem", *Journal of the London Mathematical Society* 25 (1950), 249–255 (not read; unverified).
