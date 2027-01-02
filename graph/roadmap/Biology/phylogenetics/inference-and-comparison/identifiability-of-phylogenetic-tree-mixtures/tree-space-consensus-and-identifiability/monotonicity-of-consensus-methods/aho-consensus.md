# Aho consensus

Let $X$ be a nonempty finite set of taxa and let $\mathcal P=(T_i)_{i\in I}$ be a family of rooted phylogenetic trees on $X$, indexed by a nonempty finite set $I$ and each given by its clusters, a [hierarchy](../../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/is-hierarchy.md) on $X$. For a set $Y\subseteq X$ with at least two elements, consider the graph on $Y$ that joins two different taxa $u,v$ if there is a $w\in Y$ such that every $T_i$ [displays the triplet](../../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/displays-triplet.md) $uv\mid w$, that is, some cluster of $T_i$ contains $u$ and $v$ but not $w$. Let the *blocks* of $Y$ be the connected components of this graph. They are proper subsets of $Y$.

The Aho consensus tree of $\mathcal P$ is the tree whose clusters are the sets obtained from $X$ as follows: $X$ is a cluster, and every cluster with at least two elements is cut into its blocks, which are clusters again, until all blocks have one element.

See [Aho consensus is not monotonic in general](aho-consensus-is-not-monotonic.md) and [Aho consensus between profiles ordered by refinement](aho-consensus-between-profiles-ordered-by-refinement.md) for its behaviour when trees are refined, and [Aho consensus is not non-contradictory in general](aho-consensus-is-not-non-contradictory.md) for its compatibility with the trees of the profile.

## Sources

- Mareike Fischer, Michael Hendriksen, "A survey of the monotonicity and non-contradiction of consensus methods and supertree methods", arXiv:2102.04502 (2021), Section 2.2, <https://doi.org/10.48550/arXiv.2102.04502> (not read; unverified).
