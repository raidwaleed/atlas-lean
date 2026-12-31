# Legal matchings suffice for the two-state parsimony distance

**Setting.** Let $T, T'$ be unrooted binary phylogenetic trees on a taxon set $X$, named so that the covering convex character $f_c$ of the reduction below lies on $T$. The *core tree* $T_c$ is $T$ with all leaves removed; a matching $M$ in $T_c$ is *legal* if $T_c - M$ has no component consisting of a single edge joined to two edges of $M$.

**Theorem.** In the [reduction of the two-state parsimony distance to convex characters](reduction-of-the-two-state-parsimony-distance-to-convex-characters.md), the covering convex character $f_c$ can be chosen so that the matching of $T_c$ it corresponds to under the [bijection between covering convex characters with at least two taxa per state and the matchings of $T_c$](covering-convex-characters-and-core-tree-matchings.md) is legal: it suffices to consider legal matchings.

## Depends on

- [Unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)
- [Reduction of the two-state parsimony distance to convex characters](reduction-of-the-two-state-parsimony-distance-to-convex-characters.md)
- [Covering convex characters and core-tree matchings](covering-convex-characters-and-core-tree-matchings.md)

## Proof depends on

None.

## Sources

- Steven Kelk, Ruben Meuwese and Stephan Wagner, "Convex Characters, Algorithms, and Matchings", SIAM Journal on Discrete Mathematics 38 (2024), 380–411, <https://doi.org/10.1137/21m1463999>; numbering as in arXiv:2111.12632: Definition 1, Corollary 2, Theorems 4–5, Lemma 6 and Definition 4, Theorems 6–7.
