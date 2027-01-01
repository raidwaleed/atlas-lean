# Common transversals of two finite families of finite sets

Let $n \ge 0$ be an integer, and let $(A_1, \dots, A_n)$ and $(B_1, \dots, B_n)$ be two families of finite sets. In each family sets may be empty, and sets with different indices may be equal. A *common transversal* of the two families is a set $T$ with $n$ elements for which there are bijections $a, b : \{1, \dots, n\} \to T$ with $a(i) \in A_i$ and $b(i) \in B_i$ for all $i$.

Then the two families have a common transversal if and only if

$$\Bigl| \Bigl( \bigcup_{i \in J} A_i \Bigr) \cap \Bigl( \bigcup_{j \in L} B_j \Bigr) \Bigr| \ge |J| + |L| - n$$

for all subsets $J$ and $L$ of $\{1, \dots, n\}$.

## Expansion

If $T$ is a common transversal, then $\bigcup_{i \in J} A_i$ contains at least $|J|$ elements of $T$ and $\bigcup_{j \in L} B_j$ contains at least $|L|$ of them, so at least $|J| + |L| - n$ elements of $T$ are in both unions. Conversely, suppose that the inequalities hold. Let $E$ be the union of all the sets, let $E' = \{e' : e \in E\}$ be a disjoint copy of $E$, and let $y_1, \dots, y_n$ be new elements. Consider the family that consists of the sets $\{e' : e \in A_i\}$ for $1 \le i \le n$ and of the sets $\{e'\} \cup \{y_j : e \in B_j\}$ for $e \in E$. These are $n + |E|$ sets in a set of $n + |E|$ elements. The inequalities imply Hall's condition for this family, so there is a system of distinct representatives, and it uses every element. The elements $e \in E$ whose set is represented by one of the elements $y_j$ form a common transversal. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Ford and Fulkerson for the criterion for a common system of representatives, compare the statement with it and give the place.

## Depends on

- [Distinct representatives of a family of finite sets](../hall-s-marriage-theorem/distinct-representatives-of-a-family-of-finite-s.md), for representatives of one family

## Proof depends on

- [Distinct representatives of a family of finite sets](../hall-s-marriage-theorem/distinct-representatives-of-a-family-of-finite-s.md)

## Related topics

- [Edmonds' matroid intersection theorem](../../../Combinatorics/matroid-theory/matroid-intersection-theorem/edmonds-matroid-intersection.md)

## Sources

- L. R. Ford, Jr. and D. R. Fulkerson, *Network flow and systems of representatives*, Canadian Journal of Mathematics 10 (1958), 78–84 (not read; unverified).
