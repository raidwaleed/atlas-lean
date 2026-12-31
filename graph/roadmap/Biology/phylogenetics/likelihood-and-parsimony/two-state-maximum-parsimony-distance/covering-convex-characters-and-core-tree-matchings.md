# Covering convex characters and core-tree matchings

**Setting.** Let $T$ be an unrooted binary phylogenetic tree on a taxon set $X$. A *character* is a partition of $X$ into states. A character is *convex* on $T$ if the minimal subtrees of $T$ spanning its states are vertex-disjoint, and *covering* if these subtrees together cover all vertices of $T$. The *core tree* $T_c$ is $T$ with all leaves removed, and a *matching* of $T_c$ is a set of edges of $T_c$ no two of which share a vertex.

**Theorem (matching correspondence).** The covering convex characters of $T$ in which each state contains at least two taxa are in bijection with the matchings of $T_c$.

## Expansion

A covering convex character is determined by which internal edges it cuts, and those cut edges form a matching in the core tree because every internal vertex must keep two neighbors in its own block.

## Depends on

- [Unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)
- [Vertices of the subtree spanned by taxa](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/span-verts.md)

## Proof depends on

None.

## Sources

- Steven Kelk, Ruben Meuwese and Stephan Wagner, "Convex Characters, Algorithms, and Matchings", SIAM Journal on Discrete Mathematics 38 (2024), 380–411, <https://doi.org/10.1137/21m1463999>; numbering as in arXiv:2111.12632: Lemma 6.
