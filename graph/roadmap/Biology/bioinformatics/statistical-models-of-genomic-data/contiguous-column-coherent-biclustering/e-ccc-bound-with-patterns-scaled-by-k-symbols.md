# e-CCC bound with patterns scaled by K symbols

This page is about contiguous-column biclusters with approximate patterns in a discretized gene expression time series, where a gene's pattern may also be shifted up or down by a fixed number of levels to allow for different expression rates. It asks how the time to list all maximal such biclusters grows with that shift.

**Definitions.** Let $A$ be a discretized expression matrix with a set of rows $R$ (genes) and a set of columns $C$ (time points). Its entries are symbols of an alphabet $\Sigma$, in lexicographic order $\Sigma[1] < \Sigma[2] < \dots < \Sigma[|\Sigma|]$. For a string $S$ over $\Sigma$ and an integer $e \ge 0$, the $e$-neighbourhood $N(e,S)$ is the set of strings of length $|S|$ within Hamming distance $e$ of $S$.

Let $K$ be an integer with $1 \le K \le |\Sigma|-1$. Add two alphabets of $K$ new symbols each, $\Sigma{\downarrow}$ and $\Sigma{\uparrow}$, and order $\widehat\Sigma = \Sigma{\downarrow} \cup \Sigma \cup \Sigma{\uparrow}$ as $\Sigma{\downarrow}[1] < \dots < \Sigma{\downarrow}[K] < \Sigma[1] < \dots < \Sigma[|\Sigma|] < \Sigma{\uparrow}[1] < \dots < \Sigma{\uparrow}[K]$. For each $k$ with $1 \le k \le K$, the pattern $S{\uparrow}_k$ ($S$ shifted $k$ symbols up) replaces each symbol of $S$ by the symbol $k$ places above it in $\widehat\Sigma$, and $S{\downarrow}_k$ ($S$ shifted $k$ symbols down) replaces it by the symbol $k$ places below it.

An *$e$-CCC-bicluster with scaled patterns* is a set of rows $I$ and a set of contiguous columns $J$, together with a pattern $S$ of length $|J|$, such that the string $S_i$ of every row $i \in I$ on $J$ satisfies $S_i \in N(e,S)$, or $S_i \in N(e,S{\uparrow}_k)$ or $S_i \in N(e,S{\downarrow}_k)$ for some $k$ with $1 \le k \le K$. It is *maximal* if it is row-, left- and right-maximal. That means no row can be added to $I$, and no contiguous column can be added to $J$ at its left or right end, while keeping this property. The optional minimums are a row quorum $q_r \ge 2$ and a column quorum $q_c \ge 1$.

**Theorem.** Take the bound $O\big(\max(|R|^2|C|^{1+e}|\Sigma|^e,\ |R||C|^{2+e}|\Sigma|^e)\big)$ for maximal $e$-CCC-biclusters. Allowing every shift by $k$ symbols up or down, $1 \le k \le K$, multiplies it by $K$: all maximal $e$-CCC-biclusters with scaled patterns, optionally subject to minimum numbers of rows and columns, can be found and reported in time

$$O\Big(K\cdot\max\big(|R|^2|C|^{1+e}|\Sigma|^e,\ |R||C|^{2+e}|\Sigma|^e\big)\Big).$$

The algorithm inserts, for each row, its pattern shifted $k$ symbols up and down for each such $k$: $2K|R|$ shifted strings, each with its own terminator.

## Depends on

- [Time bound for maximal e-CCC-biclusters](time-bound-for-maximal-e-ccc-biclusters.md)
- [Maximal CCC-biclusters correspond to MaxNodes of a generalized suffix tree](maximal-ccc-biclusters-and-maxnodes-of-a-generalized-suffix-tree.md)

## Proof depends on

- [Time bound for maximal e-CCC-biclusters](time-bound-for-maximal-e-ccc-biclusters.md)

## Sources

- Madeira SC, Oliveira AL, "A polynomial time biclustering algorithm for finding approximate expression patterns in gene expression time series", Algorithms Mol Biol (2009), section "Extensions to handle missing values, anticorrelated and scaled expression patterns", subsection "Handling scaled expression patterns" (Definitions 14–15), <https://doi.org/10.1186/1748-7188-4-8>, PMCID PMC2709627.
