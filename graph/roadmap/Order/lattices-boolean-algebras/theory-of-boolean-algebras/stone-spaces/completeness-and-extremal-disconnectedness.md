# Complete Boolean algebras and extremally disconnected Stone spaces

Let $B$ be a Boolean algebra; its least and greatest element may be equal. Let $S(B)$ be its [Stone space](ideals-and-open-subsets.md): the points are the ultrafilters of $B$, and the open sets are the unions of sets $\hat a = \{u \in S(B) : a \in u\}$ with $a \in B$. Then every subset of $B$ has a least upper bound in $B$ if and only if the closure of every open subset of $S(B)$ is open.

## Expansion

Suppose first that all least upper bounds exist, let $U$ be open, and let $s$ be the least upper bound of the set $A$ of all $a \in B$ with $\hat a \subseteq U$. Then $U$ is contained in the closed set $\hat s$. If a point $u$ of $\hat s$ were not in the closure of $U$, there would be $b \in u$ such that $\hat b$ does not meet $U$. Then $a \wedge b = 0$ for all $a \in A$, so $a \le b'$ for all $a \in A$, hence $s \le b'$, which contradicts $s, b \in u$. So the closure of $U$ is $\hat s$, which is open. Conversely, suppose that closures of open sets are open, and let $A$ be any subset of $B$. The closure of $U = \bigcup_{a \in A} \hat a$ is open and closed, so it is $\hat s$ for some $s \in B$, because every open and closed subset of $S(B)$ has this form. Then $s$ is an upper bound of $A$. If $t$ is an upper bound of $A$, then $\hat t$ is a closed set that contains $U$, so $\hat s \subseteq \hat t$ and $s \le t$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Koppelberg's volume of the Handbook for the topological dual of completeness, compare the statement with it and give the place.

## Depends on

- [Boolean algebra](../../boolean-and-heyting-algebras/boolean-algebra.md), for $B$
- [Ideals of a Boolean algebra and open subsets of its Stone space](ideals-and-open-subsets.md), for the definition of an ultrafilter and of the Stone space
- [Least upper bound of a subset](../../../ordered-sets/preorders-partial-orders-and-bounds/supremum.md), for completeness
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md), for the condition on $S(B)$

## Proof depends on

- [A point lies in the closure of a subset of a topological space iff every open set containing the point meets the subset](../../../../Topology/topological-spaces/closure-neighbourhood-characterization.md), for the points of $\hat s$
- [A Boolean ring as the ring of clopen subsets of its spectrum](../../../../Algebra/rings-and-fields/boolean-rings-basics/boolean-ring-as-ring-of-clopen-sets.md), for the form of the open and closed sets and for the order on them: the complements of the ultrafilters are the prime ideals of the Boolean ring of $B$
- [Prime quotients of Boolean rings are two-element fields](../../../../Algebra/rings-and-fields/boolean-rings-basics/quotient-at-a-prime.md), for the passage from prime ideals to ultrafilters
- [The ring of a Boolean algebra](../../../../Algebra/rings-and-fields/boolean-rings-basics/ring-from-a-boolean-algebra.md), for the ring structure on $B$

## Related topics

- [Stonean spaces](../../../../Topology/categorical-topology/category-of-stonean-spaces/stonean-spaces.md), for compact Hausdorff spaces with this property

## Sources

- S. Koppelberg, *General Theory of Boolean Algebras*, Handbook of Boolean Algebras, vol. 1, edited by J. D. Monk and R. Bonnet, North-Holland, 1989 (not read; unverified).
