# Ideals of a Boolean algebra and open subsets of its Stone space

Let $B$ be a Boolean algebra with least element $0$ and greatest element $1$; the case $0 = 1$ is allowed. An *ultrafilter* of $B$ is a subset $u$ of $B$ such that $0 \notin u$ and $1 \in u$, such that $a \wedge b \in u$ if and only if $a \in u$ and $b \in u$, and such that $a \in u$ or $a' \in u$, for all $a, b \in B$, where $a'$ is the complement of $a$. The *Stone space* $S(B)$ is the set of all ultrafilters of $B$ with the topology whose open sets are the unions of sets of the form

$$
\hat a = \{u \in S(B) : a \in u\} \qquad (a \in B).
$$

An *ideal* of $B$ is a subset $I$ of $B$ with $0 \in I$ that contains $a \vee b$ for all $a, b \in I$ and contains every $c \in B$ with $c \le a$ for some $a \in I$. The map

$$
I \longmapsto \bigcup_{a \in I} \hat a
$$

is a bijection from the set of the ideals of $B$ onto the set of the open subsets of $S(B)$, and for two ideals $I$ and $J$ one has $I \subseteq J$ if and only if $\bigcup_{a \in I} \hat a \subseteq \bigcup_{a \in J} \hat a$. Its inverse sends an open set $U$ to $\{a \in B : \hat a \subseteq U\}$.

## Expansion

The proof uses three facts. The space $S(B)$ is compact and every set $\hat a$ is open and closed in it; the map $a \mapsto \hat a$ turns finite joins into finite unions; and $\hat a \subseteq \hat b$ holds if and only if $a \le b$. By the last two facts $\{a : \hat a \subseteq U\}$ is an ideal for every open set $U$, and $U$ is the union of the sets $\hat a$ with $a$ in this ideal, by the definition of the topology. Conversely, let $I$ be an ideal with the open set $U$, and let $\hat a \subseteq U$. As $\hat a$ is compact, it is covered by finitely many sets $\hat b$ with $b \in I$, so $a$ lies below the join of finitely many elements of $I$, where the join of no elements is $0$, and $a \in I$. So the two maps are inverse to each other, and both preserve inclusion. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Koppelberg's volume of the Handbook for the correspondence between ideals and open sets, compare the statement and the definition of the Stone space with it and give the place.

## Depends on

- [Boolean algebra](../../boolean-and-heyting-algebras/boolean-algebra.md), for the operations of $B$
- [Topological space](../../../../Topology/topological-spaces/topological-space.md), for open sets

## Proof depends on

- [The prime spectrum of a Boolean ring is compact and Hausdorff](../../../../Algebra/rings-and-fields/boolean-rings-basics/spectrum-of-a-boolean-ring-is-compact-hausdorff.md), for the first fact: the complements of the ultrafilters are the prime ideals of the Boolean ring of $B$
- [A Boolean ring as the ring of clopen subsets of its spectrum](../../../../Algebra/rings-and-fields/boolean-rings-basics/boolean-ring-as-ring-of-clopen-sets.md), for the other two facts
- [Prime quotients of Boolean rings are two-element fields](../../../../Algebra/rings-and-fields/boolean-rings-basics/quotient-at-a-prime.md), for the passage from prime ideals to ultrafilters
- [The ring of a Boolean algebra](../../../../Algebra/rings-and-fields/boolean-rings-basics/ring-from-a-boolean-algebra.md), for the ring structure on $B$
- [A closed subset of a compact space is compact](../../../../Topology/compactness/closed-subset-compact.md), for the sets $\hat a$

## Sources

- S. Koppelberg, *General Theory of Boolean Algebras*, Handbook of Boolean Algebras, vol. 1, edited by J. D. Monk and R. Bonnet, North-Holland, 1989 (not read; unverified).
- M. H. Stone, *Applications of the theory of Boolean rings to general topology*, Transactions of the American Mathematical Society 41 (1937), 375–481 (not read; unverified).
