# Tree vertices in an admixture graph

Let $X$ be a finite set of $n\ge 1$ labels and let $k\ge 0$ be an integer. Consider a rooted binary phylogenetic network on $X$ with $k$ hybrid vertices. Parallel edges count separately in the degrees. Let $t$ count the tree vertices, meaning the vertices of indegree one and outdegree two, not the root. Then

$$t+2=n+k.$$

Thus $t=n+k-2$ whenever such a network exists. There is no such network for $n=1$ and $k=0$.

## Depends on

- [Rooted Binary Network](../../../coalescent-theory/level-1-network-identifiability/rooted-binary-network.md)

## Proof depends on

- [Vertex count and finiteness of general phylogenetic networks](general-phylogenetic-network-vertex-count.md), for the number $2n+2k-1$ of vertices of a network with $n\ge1$ leaves and $k$ hybrid vertices.
- The vertex set is the disjoint union of the root, the leaves, the hybrid vertices and the tree vertices, as the four classes have the distinct degree pairs $(0,2)$, $(1,0)$, $(2,1)$ and $(1,2)$, so its cardinality is the sum of theirs (plain text; Mathlib, `Finset.card_disjUnion`); the root class has one element (Mathlib, `Finset.card_singleton`), and the leaves are in bijection with $X$, so there are $n$ of them ([Counting finite types by a bijection](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/counting-using-a-bijection.md)).

## Expansion

- Formalize the statement.

## Sources

- The tree-vertex identity and the excluded case are derived here from the binary degree conventions.
- M. Mansouri, *Counting general phylogenetic networks*, Australasian Journal of Combinatorics 83(1) (2022), pp. 40–86, §§2.1 and 4.0.2 (not read; unverified). Background on network enumeration only.
