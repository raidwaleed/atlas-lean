# e-CCC bound with anticorrelated patterns

This page is about contiguous-column biclusters with approximate patterns in a discretized gene expression time series, where a gene may also follow the opposite of the bicluster's pattern. It asks whether all maximal such biclusters can be listed within the same time as without opposite patterns.

**Definitions.** Let $A$ be a discretized expression matrix with a set of rows $R$ (genes) and a set of columns $C$ (time points). Its entries are symbols of an alphabet $\Sigma$, ordered as $\Sigma[1] < \Sigma[2] < \dots < \Sigma[|\Sigma|]$ from lowest to highest activation level. For a string $S$ over $\Sigma$ and an integer $e \ge 0$, the $e$-neighbourhood $N(e,S)$ is the set of strings of length $|S|$ within Hamming distance $e$ of $S$.

The *opposite pattern* $S^{-1}$ of $S$ is the string of the same length that has $\Sigma[|\Sigma|+1-j]$ wherever $S$ has $\Sigma[j]$. Each symbol is mirrored in the order of $\Sigma$. For $\Sigma = \{D, N, U\}$ (down, no change, up) this swaps $D$ and $U$ and keeps $N$, so the opposite of $[D\,U\,D]$ is $[U\,D\,U]$.

An *$e$-CCC-bicluster with sign-changes* is a set of rows $I$ and a set of contiguous columns $J$, together with a pattern $S$ of length $|J|$, such that the string $S_i$ of every row $i \in I$ on $J$ satisfies $S_i \in N(e,S)$ or $S_i \in N(e,S^{-1})$. It is *maximal* if it is row-, left- and right-maximal. That means no row can be added to $I$, and no contiguous column can be added to $J$ at its left or right end, while keeping this property. The optional minimums are a row quorum $q_r \ge 2$ and a column quorum $q_c \ge 1$.

**Theorem.** The same bound holds when anticorrelated patterns are included. All maximal $e$-CCC-biclusters with sign-changes, optionally subject to minimum numbers of rows and columns, can be found and reported in time

$$O\Big(\max\big(|R|^2|C|^{1+e}|\Sigma|^e,\ |R||C|^{2+e}|\Sigma|^e\big)\Big).$$

## Depends on

- [Time bound for maximal e-CCC-biclusters](time-bound-for-maximal-e-ccc-biclusters.md)
- [Maximal CCC-biclusters correspond to MaxNodes of a generalized suffix tree](maximal-ccc-biclusters-and-maxnodes-of-a-generalized-suffix-tree.md)

## Proof depends on

- [Time bound for maximal e-CCC-biclusters](time-bound-for-maximal-e-ccc-biclusters.md)

## Sources

- Madeira SC, Oliveira AL, "A polynomial time biclustering algorithm for finding approximate expression patterns in gene expression time series", Algorithms Mol Biol (2009), section "Extensions to handle missing values, anticorrelated and scaled expression patterns", subsection "Handling anticorrelated expression patterns" (Definitions 12–13), <https://doi.org/10.1186/1748-7188-4-8>, PMCID PMC2709627.
