# Adams consensus between profiles ordered by refinement

Let $X$ be a nonempty finite set of taxa, $I$ a nonempty finite set, and let $\mathcal P=(T_i)_{i\in I}$ and $\mathcal P'=(T_i')_{i\in I}$ be profiles of rooted phylogenetic trees on $X$. Suppose that $T_i'$ refines $T_i$ for every $i\in I$, that of any two trees of $\mathcal P$ one refines the other, and that of any two trees of $\mathcal P'$ one refines the other. Then the [Adams consensus](adams-consensus.md) tree of $\mathcal P'$ refines that of $\mathcal P$.

## Remarks

- Under these conditions each profile has a tree that all its trees refine, and the Adams consensus tree is this coarsest tree.
- It is not enough that the trees of $\mathcal P'$ are ordered by refinement. On the taxa $1,2,3,4$, listing the clusters other than the set of all taxa and the single taxa, let $T_1=T_1'$ have $\{1,2,3\}$, let $T_2$ have $\{1,2\}$, and let $T_2'$ have $\{1,2\}$ and $\{1,2,3\}$. Then $T_2'$ refines $T_1'$, but $\{1,2\}$ is a cluster of the Adams consensus tree of $(T_1,T_2)$ and not of that of $(T_1',T_2')$.

These remarks are not part of the formal statement.

## Sources

- Mareike Fischer, Michael Hendriksen, "A survey of the monotonicity and non-contradiction of consensus methods and supertree methods", arXiv:2102.04502 (2021), Proposition 3.3, <https://doi.org/10.48550/arXiv.2102.04502> (not read; unverified).
