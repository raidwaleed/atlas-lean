# The Cantor cube as the Stone space of a free Boolean algebra

Let $I$ be a set, and let $X = \{0, 1\}^I$ be the set of all maps $f \colon I \to \{0, 1\}$ with the product topology, where $\{0, 1\}$ is discrete. Let $F$ be the Boolean algebra of the subsets of $X$ that are both open and closed, with union, intersection and complement, and for $i \in I$ put $x_i = \{f \in X : f(i) = 1\} \in F$. A Boolean algebra $A$ with a family $(a_i)_{i \in I}$ of elements is *free* on this family if for every Boolean algebra $C$ and every family $(c_i)_{i \in I}$ in $C$ there is exactly one map $A \to C$ that preserves joins and meets of two elements, complements, and the least and the greatest element, and that sends $a_i$ to $c_i$ for all $i \in I$.

Then $X$ is homeomorphic to the [Stone space](ideals-and-open-subsets.md) of a Boolean algebra that is free on a family indexed by $I$, namely of $F$ with the family $(x_i)_{i \in I}$, by the map $f \mapsto \{U \in F : f \in U\}$.

## Expansion

First, $F$ is free on the family $(x_i)$. Let $C$ and $(c_i)$ be as above, and write $h \colon F \to C$ for the map that is looked for. The space $X$ is compact by Tychonoff's theorem. Each $U \in F$ is therefore a finite union of sets that are given by prescribing finitely many coordinates, so $U$ is obtained from finitely many $x_i$ by the operations of $F$. This gives the uniqueness of $h$. For the existence, define a map $g$ from the Stone space $S(C)$ to $X$ by $g(u)(i) = 1$ if $c_i \in u$ and $g(u)(i) = 0$ otherwise. It is continuous, as each coordinate is continuous. For $U \in F$ the set $g^{-1}(U)$ is open and closed, so it is the set of the ultrafilters that contain $h(U)$, for exactly one element $h(U)$ of $C$. The map $h$ has the required properties. To identify the Stone space, note that $\{U \in F : f \in U\}$ is an ultrafilter of $F$. Two different maps $f$ are separated by some $x_i$. If $u$ is any ultrafilter of $F$, let $f(i) = 1$ exactly when $x_i \in u$; then $u$ and $\{U \in F : f \in U\}$ contain the same $x_i$, and so they are equal, since the $x_i$ generate $F$. The bijection sends each $U \in F$ onto the set of the ultrafilters that contain $U$. These sets form bases of the two topologies, so the map is a homeomorphism. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Koppelberg's volume of the Handbook for the Stone space of a free Boolean algebra, compare the statement with it and give the place.

## Depends on

- [Boolean algebra](../../boolean-and-heyting-algebras/boolean-algebra.md), for $F$ and $C$
- [Clopen subsets of a topological space](../../../../Topology/topological-spaces/clopen-sets/clopen-subsets-of-a-topological-space.md), for the elements of $F$
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md), for the topology of $X$
- [Ideals of a Boolean algebra and open subsets of its Stone space](ideals-and-open-subsets.md), for the definition of an ultrafilter and of the Stone space
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md), for the identification of the cube

## Proof depends on

- [Finite topological spaces are compact](../../../../Topology/compactness/finite-topological-space-compact.md), for the factors of $X$
- [Tychonoff's theorem](../../../../Topology/compactness/tychonoff-theorem.md), for the compactness of $X$
- [A closed subset of a compact space is compact](../../../../Topology/compactness/closed-subset-compact.md), for the elements of $F$
- [A map into a product space is continuous iff each coordinate function is continuous](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/continuous-into-product-iff-coordinates.md), for the map $g$
- [A Boolean ring as the ring of clopen subsets of its spectrum](../../../../Algebra/rings-and-fields/boolean-rings-basics/boolean-ring-as-ring-of-clopen-sets.md), for the open and closed subsets of $S(C)$: the complements of the ultrafilters are the prime ideals of the Boolean ring of $C$
- [Prime quotients of Boolean rings are two-element fields](../../../../Algebra/rings-and-fields/boolean-rings-basics/quotient-at-a-prime.md), for the passage from prime ideals to ultrafilters
- [The ring of a Boolean algebra](../../../../Algebra/rings-and-fields/boolean-rings-basics/ring-from-a-boolean-algebra.md), for the ring structure on $C$

## Sources

- S. Koppelberg, *General Theory of Boolean Algebras*, Handbook of Boolean Algebras, vol. 1, edited by J. D. Monk and R. Bonnet, North-Holland, 1989 (not read; unverified).
