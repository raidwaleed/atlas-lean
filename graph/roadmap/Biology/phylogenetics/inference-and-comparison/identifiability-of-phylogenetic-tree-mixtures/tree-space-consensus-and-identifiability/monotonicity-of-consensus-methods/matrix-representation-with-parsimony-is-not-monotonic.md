# Matrix representation with parsimony is not monotonic in general

An *MRP tree* of a profile of unrooted phylogenetic trees on a finite set $X$ is an [unrooted phylogenetic tree](../../../../likelihood-and-parsimony/models-estimators-and-characters-on-trees/no-common-mechanism-parsimony/unrooted-phylo-tree.md) $U$ on $X$, not necessarily binary, for which the [parsimony score of the matrix representation](parsimony-score-of-the-matrix-representation-of-a-profile.md) of the profile is the least among all unrooted phylogenetic trees on $X$. There are profiles $\mathcal P=(T_1,T_2,T_3)$ and $\mathcal P'=(T_1',T_2',T_3')$ of unrooted phylogenetic trees on four taxa such that every split of $T_i$ is a split of $T_i'$ for $i=1,2,3$, and unrooted phylogenetic trees $T$ and $T'$ on these taxa such that

- the MRP trees of $\mathcal P$ are exactly the trees with the same nontrivial splits as $T$;
- the MRP trees of $\mathcal P'$ are exactly the trees with the same nontrivial splits as $T'$;
- some nontrivial split of $T$ is not a split of $T'$.

## Sources

- Mareike Fischer, Michael Hendriksen, "A survey of the monotonicity and non-contradiction of consensus methods and supertree methods", arXiv:2102.04502 (2021), Theorem 3.5, <https://doi.org/10.48550/arXiv.2102.04502> (not read; unverified).
