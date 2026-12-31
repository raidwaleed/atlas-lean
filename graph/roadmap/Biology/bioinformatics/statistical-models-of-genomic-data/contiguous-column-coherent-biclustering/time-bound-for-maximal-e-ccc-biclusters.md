# Time bound for maximal e-CCC-biclusters

This page is about biclusters with contiguous columns and approximate patterns in a discretized gene expression time series. It asks how fast all maximal ones can be listed, in terms of the matrix size, the alphabet and the number of errors allowed per row.

**Definitions.** Let $A$ be a discretized expression matrix with a set of rows $R$ (genes) and a set of columns $C$ (time points). Its entries are symbols of an alphabet $\Sigma$. For a string $S$ over $\Sigma$ and an integer $e \ge 0$, the $e$-neighbourhood $N(e,S)$ is the set of strings of length $|S|$ within Hamming distance $e$ of $S$. It has

$$|N(e,S)| = \sum_{i=0}^{e}\binom{|S|}{i}(|\Sigma|-1)^i = O\big(|S|^e|\Sigma|^e\big)$$

elements. An *$e$-CCC-bicluster* is a set of rows $I$ and a set of contiguous columns $J$, together with a pattern $S$ of length $|J|$, such that the string of every row of $I$ on $J$ lies in $N(e,S)$. It is *maximal* if it is row-, left- and right-maximal, as for exact [CCC-biclusters](maximal-ccc-biclusters-and-maxnodes-of-a-generalized-suffix-tree.md). That means no row can be added to $I$, and no contiguous column can be added to $J$ at its left or right end, while keeping this property. No other $e$-CCC-bicluster properly contains a maximal one. The optional minimums are a row quorum $q_r \ge 2$ and a column quorum $q_c \ge 1$.

**Theorem.** All maximal $e$-CCC-biclusters, optionally subject to minimum numbers of rows and columns, can be found and reported in time

$$O\Big(\max\big(|R|^2|C|^{1+e}|\Sigma|^e,\ |R||C|^{2+e}|\Sigma|^e\big)\Big),$$

which is $O(|R|^2|C|^{1+e}|\Sigma|^e)$ when $|R| \gg |C|$.

## Expansion

The algorithm spells candidate patterns (models) over the transformed alphabet along a generalized suffix tree of the rows. For each model it tracks the node-occurrences together with the number of errors used, as common-motif algorithms do. A model is valid when enough distinct rows occur within $e$ errors, and this yields all right-maximal $e$-CCC-biclusters. There are $O(|R||C|^{1+e}|\Sigma|^e)$ models, and each is extended in $O(|R|)$ work. A second pass inserts the valid models into a trie built from their reversed strings and deletes those that are not left-maximal. A hashing pass then removes models that define the same bicluster. With $e > 0$ the suffix-link characterization of left-maximality no longer applies directly, so the explicit deletion step is needed.

## Depends on

- [Maximal CCC-biclusters correspond to MaxNodes of a generalized suffix tree](maximal-ccc-biclusters-and-maxnodes-of-a-generalized-suffix-tree.md)

## Proof depends on

None.

## Sources

- Madeira SC, Oliveira AL, "A polynomial time biclustering algorithm for finding approximate expression patterns in gene expression time series", Algorithms Mol Biol (2009), section "e-CCC-Biclustering: Complexity analysis" (with Definitions 8–10 and Problem 2), <https://doi.org/10.1186/1748-7188-4-8>, PMCID PMC2709627.
