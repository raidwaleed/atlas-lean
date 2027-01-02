# Adams consensus

Let $X$ be a nonempty finite set of taxa and let $\mathcal P=(T_i)_{i\in I}$ be a family of rooted phylogenetic trees on $X$, indexed by a nonempty finite set $I$ and each given by its clusters, a [hierarchy](../../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/is-hierarchy.md) on $X$. For a set $Y\subseteq X$ with at least two elements, let the *block* of $x\in Y$ be the set of the $y\in Y$ such that, for every $i\in I$, some cluster of $T_i$ contains $x$ and $y$ but does not contain $Y$. These blocks form a partition of $Y$ into proper subsets.

The Adams consensus tree of $\mathcal P$ is the tree whose clusters are the sets obtained from $X$ as follows: $X$ is a cluster, and every cluster with at least two elements is cut into its blocks, which are clusters again, until all blocks have one element.

See [Adams consensus is not monotonic in general](adams-consensus-is-not-monotonic.md) and [Adams consensus between profiles ordered by refinement](adams-consensus-between-profiles-ordered-by-refinement.md) for its behaviour when trees are refined, and [Adams consensus is not non-contradictory in general](adams-consensus-is-not-non-contradictory.md) for its compatibility with the trees of the profile.

## Sources

- Mareike Fischer, Michael Hendriksen, "A survey of the monotonicity and non-contradiction of consensus methods and supertree methods", arXiv:2102.04502 (2021), Section 2.2, <https://doi.org/10.48550/arXiv.2102.04502> (not read; unverified).
