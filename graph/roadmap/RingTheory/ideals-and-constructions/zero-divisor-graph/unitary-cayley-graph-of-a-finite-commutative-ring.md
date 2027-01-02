# Chromatic number and clique number of the unitary Cayley graph of a finite commutative ring

Let $R$ be a finite [commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) in which $1 \ne 0$. The *unitary Cayley graph* of $R$ has all elements of $R$ as its vertices, and two elements $a$ and $b$ are adjacent if and only if $a - b$ is a [unit](../../../GroupTheory/semigroups-and-monoids/ring-unit.md) of $R$. Since $-1$ is a unit and $0$ is not, this is a simple graph.

Let $q$ be the smallest number of elements of a field $R / \mathfrak{m}$, where $\mathfrak{m}$ is a [maximal ideal](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md) of $R$. Then the largest number of elements of a clique in the unitary Cayley graph and the least number of colours of a proper colouring of its vertices are both equal to $q$.

## Expansion

Let $\mathfrak{m}$ be a maximal ideal for which $R / \mathfrak{m}$ has $q$ elements. Colour each element of $R$ by its class modulo $\mathfrak{m}$. If $a$ and $b$ have the same colour, then $a - b \in \mathfrak{m}$ is not a unit, so this is a proper colouring with $q$ colours. Now let $\mathfrak{m}_1, \dots, \mathfrak{m}_s$ be all maximal ideals of $R$. Each field $R / \mathfrak{m}_i$ has at least $q$ elements, so one can choose $q$ different elements $c_{i1}, \dots, c_{iq}$ in it. By the Chinese remainder theorem there are $y_1, \dots, y_q \in R$ such that the class of $y_j$ modulo $\mathfrak{m}_i$ is $c_{ij}$ for all $i$ and $j$. For $j \ne k$ the difference $y_j - y_k$ lies in no maximal ideal, so it is a unit. Hence $y_1, \dots, y_q$ form a clique with $q$ elements, and a proper colouring needs at least as many colours as a clique has elements. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Akhtar and his coauthors for the clique number and the chromatic number of the unitary Cayley graph of a finite ring, compare the assumptions on the ring and the statement with it and give the place.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Maximal ideal of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)
- [A clique as a set of pairwise adjacent vertices](../../../GraphTheory/independence-and-domination/cliques-in-simple-graphs/a-clique-as-a-set-of-pairwise-adjacent-vertices.md)
- [A coloring as a homomorphism to a complete graph](../../../GraphTheory/graph-coloring/proper-vertex-colorings-of-simple-graphs/a-coloring-as-a-homomorphism-to-a-complete-graph.md), for proper colourings

## Proof depends on

- [An element of a commutative ring is a unit if and only if it lies in no maximal ideal](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/unit-iff-in-no-maximal-ideal.md), for the differences of the $y_j$
- [Chinese remainder theorem for pairwise comaximal ideals](../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md), for the elements $y_j$
- [Distinct maximal ideals are pairwise comaximal](../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/distinct-maximal-ideals-are-comaximal.md), for the hypothesis of the Chinese remainder theorem

## Sources

- R. Akhtar, M. Boggess, T. Jackson-Henderson, I. Jiménez, R. Karpman, A. Kinzel and D. Pritikin, *On the unitary Cayley graph of a finite ring*, The Electronic Journal of Combinatorics 16 (2009), R117 (not read; unverified).
