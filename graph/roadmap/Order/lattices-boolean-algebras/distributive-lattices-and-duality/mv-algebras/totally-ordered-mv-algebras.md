# Totally ordered MV-algebras and totally ordered abelian groups

MV-algebras, with the operations $\oplus$ and $\neg$, the elements $0$ and $1 = \neg 0$ and the order $\le$, are as in [Subdirect representation of MV-algebras by chains](subdirect-representation-by-chains.md).

Let $G$ be a totally ordered abelian group, written additively: $x \le y$ implies $x + z \le y + z$. Let $u \in G$ with $u > 0$, and let $\Gamma(G, u)$ be the set of all $x \in G$ with $0 \le x \le u$, with the element $0$ and the operations

$$x \oplus y = \min(u, x + y), \qquad \neg x = u - x.$$

Then an algebra with a binary operation $\oplus$, a unary operation $\neg$ and an element $0$ is a totally ordered MV-algebra with at least two elements if and only if it is isomorphic to $\Gamma(G, u)$ for some totally ordered abelian group $G$ and some $u > 0$ in $G$ such that every element of $G$ is at most $nu$ for some integer $n \ge 1$. The order of the MV-algebra $\Gamma(G, u)$ is the order of $G$ on this interval.

## Expansion

In $\Gamma(G, u)$ the element $\neg(\neg x \oplus y) \oplus y$ is the maximum of $x$ and $y$, which gives the third axiom; the other ones are clear. This holds for every $u > 0$; the last condition on $u$ can always be reached without changing the interval, by passing to the subgroup of the $g \in G$ with $-nu \le g \le nu$ for some $n \ge 1$. Conversely, let $A$ be a totally ordered MV-algebra with at least two elements, and write $x \odot y = \neg(\neg x \oplus \neg y)$. In $A$, $x \oplus y \ne 1$ implies $x \odot y = 0$. Let $G$ be the set of all pairs $(n, a)$ of an integer $n$ and an element $a \in A$ with $a \ne 1$, with the addition

$$(n, a) + (m, b) = \begin{cases} (n + m, \, a \oplus b) & \text{if } a \oplus b \ne 1, \\ (n + m + 1, \, a \odot b) & \text{if } a \oplus b = 1. \end{cases}$$

The associative law follows from the identity $(a \oplus b) \odot c = a \odot (b \oplus c)$ for $a \odot b = b \odot c = 0$, from its dual, and from the identity $(a \odot b) \oplus c = a \odot (b \oplus c)$ for $a \oplus b = 1$ and $b \oplus c \ne 1$. The zero element is $(0, 0)$, the inverse of $(n, 0)$ is $(-n, 0)$, and that of $(n, a)$ with $a \ne 0$ is $(-n - 1, \neg a)$. The elements $(n, a)$ with $n \ge 0$ are the elements $\ge 0$ of an order on the group $G$. By the formula for the inverse, for each element different from zero exactly one of it and its inverse has an integer $\ge 0$ in its first place, so the order is total. Every $(n, a)$ is at most $(m, 0)$ with $m = \max(1, n + 1)$. With $u = (1, 0)$ the map $a \mapsto (0, a)$ for $a \ne 1$ and $1 \mapsto u$ is an isomorphism from $A$ onto $\Gamma(G, u)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Chang's article of 1959 for the ordered group that belongs to a totally ordered MV-algebra, compare the construction and the statement with it and give the place.

## Depends on

- [Subdirect representation of MV-algebras by chains](subdirect-representation-by-chains.md), for the definition of MV-algebras and of their order
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md), for the group $G$

## Proof depends on

- [Comparing group elements by a pointed cone](../../../../Algebra/ordered-algebraic-structures/ordered-monoids-and-groups/comparing-group-elements-by-a-pointed-cone/statement.md), for the order on $G$ given by its elements $\ge 0$

## Sources

- C. C. Chang, *A new proof of the completeness of the Łukasiewicz axioms*, *Transactions of the American Mathematical Society* 93 (1959), 74–80 (not read; unverified).
- R. Cignoli, I. M. L. D'Ottaviano and D. Mundici, *Algebraic Foundations of Many-Valued Reasoning*, Trends in Logic 7, Kluwer Academic Publishers, 2000 (not read; unverified).
