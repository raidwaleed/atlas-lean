# Reduction of the two-state parsimony distance to convex characters

**Setting.** Let $T, T'$ be unrooted binary phylogenetic trees on a taxon set $X$ with $|X| = n$. A *character* is a partition of $X$ into states; an *extension* of $f$ to $T$ labels all vertices, and the parsimony score $l_f(T)$ is the minimum number of edges with differently labeled ends over all extensions. The *two-state maximum parsimony distance* is

$$d^2_{MP}(T, T') = \max_{f \text{ two-state}} |l_f(T) - l_f(T')|.$$

A character is *convex* on $T$ if the minimal subtrees spanning its states are vertex-disjoint; it is *covering* if these subtrees together cover all vertices of $T$ (the *natural covering extension*).

**Theorem.** There is a covering convex character $f_c$ on one of the two trees, say $T$, such that each state of $f_c$ contains at least two taxa, and its states can be recolored red and blue in polynomial time to give a two-state character $f_2$ with

$$d^2_{MP}(T, T') = |l_{f_2}(T) - l_{f_2}(T')| = l_{f_2}(T') - l_{f_2}(T).$$

Moreover $f_c$ has a unique optimal extension to $T$, its natural covering extension.

## Expansion

In an optimal two-state extension, cutting the mutation edges leaves a forest whose components can be taken to contain at least two taxa each; reading the components as states gives a convex character that pays exactly one mutation per cut edge on $T$, while on $T'$ the red/blue recoloring can only cost more, so the maximum is attained by such characters. For characters with any number of states, see [Exists convex maximiser](../../distance-methods/tree-distances-consensus-and-supertrees/exists-convex-maximiser.md).

## Depends on

- [Unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)
- [Vertices of the subtree spanned by taxa](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/span-verts.md)

## Proof depends on

None.

## Sources

- Steven Kelk, Ruben Meuwese and Stephan Wagner, "Convex Characters, Algorithms, and Matchings", SIAM Journal on Discrete Mathematics 38 (2024), 380–411, <https://doi.org/10.1137/21m1463999>; numbering as in arXiv:2111.12632: Definition 1, Corollary 2, Theorems 4–5, Definition 4.
