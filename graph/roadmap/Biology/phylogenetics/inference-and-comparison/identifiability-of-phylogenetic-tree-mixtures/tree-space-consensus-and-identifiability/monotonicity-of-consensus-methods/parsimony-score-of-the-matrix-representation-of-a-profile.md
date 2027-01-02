# Parsimony score of the matrix representation of a profile

An unrooted phylogenetic tree on a finite set $X$ of taxa is given here by the set $\Sigma(T)$ of the sides of its nontrivial splits: a family of subsets $A\subseteq X$ that contains $X\setminus A$ with $A$, in which $A$ and $X\setminus A$ have at least two elements each, and any two members of which are sides of [compatible splits](../../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/compatible.md). Let $\mathcal P=(T_i)_{i\in I}$ be a family of such trees on $X$, indexed by a finite set $I$. Let $G$ be a finite simple graph and $\ell:X\to V(G)$ a map that places the taxa at vertices. For $A\subseteq X$ let $\mathrm{ps}_G(A)$ be the [parsimony score](../../../../likelihood-and-parsimony/models-estimators-and-characters-on-trees/no-common-mechanism-parsimony/char-length.md) of the character with value $1$ on $A$ and $0$ on $X\setminus A$: the least number of edges of $G$ with different values at their two ends, over all maps $V(G)\to\{0,1\}$ whose value at $\ell(x)$ is the value of the character at $x$, for every $x\in X$.

The parsimony score of the matrix representation of $\mathcal P$ on $(G,\ell)$ is

$$
\sum_{i\in I}\ \sum_{A\in\Sigma(T_i)}\mathrm{ps}_G(A).
$$

If no such map exists, $\mathrm{ps}_G(A)=0$ by convention.

See [Matrix representation with parsimony is not monotonic in general](matrix-representation-with-parsimony-is-not-monotonic.md) and [Matrix representation with parsimony is not non-contradictory in general](matrix-representation-with-parsimony-is-not-non-contradictory.md) for the trees with the least score.

## Remarks

If $\ell$ is injective, such a map exists for every $A$. A phylogenetic tree on $X$ has different taxa at different leaves, so its $\ell$ is injective and the convention above is not used. The sets $A$ and $X\setminus A$ have the same score, so every nontrivial split of every $T_i$ is counted twice. These remarks are not part of the definition.

## Sources

- Mareike Fischer, Michael Hendriksen, "A survey of the monotonicity and non-contradiction of consensus methods and supertree methods", arXiv:2102.04502 (2021), Section 2.3, <https://doi.org/10.48550/arXiv.2102.04502> (not read; unverified).
