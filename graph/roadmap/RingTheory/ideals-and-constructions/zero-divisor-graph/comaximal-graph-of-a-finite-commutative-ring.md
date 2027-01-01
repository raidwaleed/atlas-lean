# Chromatic number and clique number of the comaximal graph of a finite commutative ring

Let $R$ be a finite [commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) in which $1 \ne 0$. The *comaximal graph* of $R$ has all elements of $R$ as its vertices, and two different elements $a$ and $b$ are adjacent if and only if $Ra + Rb = R$.

Let $u$ be the number of [units](../../../GroupTheory/semigroups-and-monoids/ring-unit.md) of $R$ and let $s$ be the number of its [maximal ideals](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md). Then the largest number of elements of a clique in the comaximal graph and the least number of colours of a proper colouring of its vertices are both equal to $u + s$.

## Expansion

Let $\mathfrak{m}_1, \dots, \mathfrak{m}_s$ be the maximal ideals of $R$. Give each unit a colour of its own, and give each nonunit the colour $i$ of some maximal ideal $\mathfrak{m}_i$ that contains it. Two nonunits of the same colour $i$ generate an ideal inside $\mathfrak{m}_i$, so they are not adjacent. This is a proper colouring with at most $u + s$ colours. By the Chinese remainder theorem there is for each $i$ an element $x_i \in \mathfrak{m}_i$ with $x_i \equiv 1$ modulo $\mathfrak{m}_j$ for all $j \ne i$. For $i \ne j$ no maximal ideal contains both $x_i$ and $x_j$, so $x_i$ and $x_j$ are different and adjacent. Every unit is adjacent to every other element. So the units together with $x_1, \dots, x_s$ form a clique with $u + s$ elements, and a proper colouring needs at least as many colours as a clique has elements. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Sharma and Bhatwadekar for the chromatic number of the graph on a ring in which two elements are joined if they generate the unit ideal, compare the definition and the statement with it and give the place.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Maximal ideal of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)
- [A clique as a set of pairwise adjacent vertices](../../../GraphTheory/independence-and-domination/cliques-in-simple-graphs/a-clique-as-a-set-of-pairwise-adjacent-vertices.md)
- [A coloring as a homomorphism to a complete graph](../../../GraphTheory/graph-coloring/proper-vertex-colorings-of-simple-graphs/a-coloring-as-a-homomorphism-to-a-complete-graph.md), for proper colourings

## Proof depends on

- [Every proper ideal of a commutative ring lies in a maximal ideal](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/proper-ideal-in-maximal-ideal.md), for the colours of the nonunits and for the adjacency of the $x_i$
- [Chinese remainder theorem for pairwise comaximal ideals](../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md), for the elements $x_i$
- [Distinct maximal ideals are pairwise comaximal](../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/distinct-maximal-ideals-are-comaximal.md), for the hypothesis of the Chinese remainder theorem

## Sources

- P. K. Sharma and S. M. Bhatwadekar, *A note on graphical representation of rings*, Journal of Algebra 176 (1995), 124–127 (not read; unverified).
