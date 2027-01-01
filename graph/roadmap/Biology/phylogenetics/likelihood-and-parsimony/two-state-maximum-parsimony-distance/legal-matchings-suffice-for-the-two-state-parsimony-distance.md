# Legal matchings suffice for the two-state parsimony distance

**Setting.** Let $T, T'$ be unrooted binary phylogenetic trees on a taxon set $X$ with $|X| = n$. A *character* is a partition of $X$ into states; an *extension* of $f$ to $T$ labels all vertices, and the parsimony score $l_f(T)$ is the minimum number of edges with differently labeled ends over all extensions. The *two-state maximum parsimony distance* is

$$d^2_{MP}(T, T') = \max_{f \text{ two-state}} |l_f(T) - l_f(T')|.$$

A character is *convex* on $T$ if the minimal subtrees spanning its states are vertex-disjoint; it is *covering* if these subtrees together cover all vertices of $T$. The *core tree* $T_c$ is $T$ with all leaves removed; a matching $M$ in $T_c$ is *legal* if $T_c - M$ has no component consisting of a single edge joined to two edges of $M$. For a covering convex character $f$ of $T$ in which each state contains at least two taxa, $M(f)$ is the set of edges of $T$ whose two ends lie in the subtrees spanning different states of $f$; these cut edges form a matching of $T_c$ that determines $f$, as in the [bijection between covering convex characters with at least two taxa per state and the matchings of $T_c$](covering-convex-characters-and-core-tree-matchings.md).

**Theorem.** Assume $n\ge4$, and let a two-state character have exactly two nonempty states. There is a covering convex character $f_c$ on one of the two trees, say $T$, such that each state of $f_c$ contains at least two taxa, its matching $M(f_c)$ is legal, and its states can be recolored red and blue to give a two-state character $f_2$ with

$$d^2_{MP}(T, T') = |l_{f_2}(T) - l_{f_2}(T')| = l_{f_2}(T') - l_{f_2}(T).$$

So in the [reduction of the two-state parsimony distance to convex characters](reduction-of-the-two-state-parsimony-distance-to-convex-characters.md) it suffices to consider legal matchings.

## Depends on

- [Unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)
- [Vertices of the subtree spanned by taxa](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/span-verts.md)
- [Char Length](../models-estimators-and-characters-on-trees/no-common-mechanism-parsimony/char-length.md)

## Proof depends on

- [Reduction of the two-state parsimony distance to convex characters](reduction-of-the-two-state-parsimony-distance-to-convex-characters.md)
- [Covering convex characters and core-tree matchings](covering-convex-characters-and-core-tree-matchings.md)

## Sources

- Steven Kelk, Ruben Meuwese and Stephan Wagner, "Convex Characters, Algorithms, and Matchings", SIAM Journal on Discrete Mathematics 38 (2024), 380–411, <https://doi.org/10.1137/21m1463999>; numbering as in arXiv:2111.12632: Definition 1, Corollary 2, Theorems 4–5, Lemma 6 and Definition 4, Theorems 6–7.
