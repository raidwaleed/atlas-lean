# e-CCC bound with missing values as errors

This page is about discretized gene expression time series that have missing entries. It asks whether all maximal contiguous-column biclusters with approximate patterns can still be listed within the same time when each missing entry counts as one of a row's allowed errors.

**Definitions.** Let $A$ be a discretized expression matrix with a set of rows $R$ (genes) and a set of columns $C$ (time points). Its entries are symbols of an alphabet $\Sigma$, and some entries may be missing. For a string $S$ over $\Sigma$ and an integer $e \ge 0$, the $e$-neighbourhood $N(e,S)$ is the set of strings of length $|S|$ within Hamming distance $e$ of $S$. An *$e$-CCC-bicluster* is a set of rows $I$ and a set of contiguous columns $J$, together with a pattern $S$ of length $|J|$, such that the string of every row of $I$ on $J$ lies in $N(e,S)$. *Treating missing values as errors* means that a missing entry of a row at a column of $J$ counts as a mismatch with $S$ at that column, so it uses up one of the row's $e$ allowed errors. An $e$-CCC-bicluster is *maximal* if it is row-, left- and right-maximal. That means no row can be added to $I$, and no contiguous column can be added to $J$ at its left or right end, while keeping this property. The optional minimums are a row quorum $q_r \ge 2$ and a column quorum $q_c \ge 1$.

**Theorem.** The same bound holds when missing values are treated as errors. In a discretized matrix with missing entries, all maximal $e$-CCC-biclusters, optionally subject to minimum numbers of rows and columns, can be found and reported in time

$$O\Big(\max\big(|R|^2|C|^{1+e}|\Sigma|^e,\ |R||C|^{2+e}|\Sigma|^e\big)\Big).$$

## Depends on

- [Time bound for maximal e-CCC-biclusters](time-bound-for-maximal-e-ccc-biclusters.md)
- [Maximal CCC-biclusters correspond to MaxNodes of a generalized suffix tree](maximal-ccc-biclusters-and-maxnodes-of-a-generalized-suffix-tree.md)

## Proof depends on

- [Time bound for maximal e-CCC-biclusters](time-bound-for-maximal-e-ccc-biclusters.md)

## Sources

- Madeira SC, Oliveira AL, "A polynomial time biclustering algorithm for finding approximate expression patterns in gene expression time series", Algorithms Mol Biol (2009), section "Extensions to handle missing values, anticorrelated and scaled expression patterns", subsection "Handling missing values", <https://doi.org/10.1186/1748-7188-4-8>, PMCID PMC2709627.
