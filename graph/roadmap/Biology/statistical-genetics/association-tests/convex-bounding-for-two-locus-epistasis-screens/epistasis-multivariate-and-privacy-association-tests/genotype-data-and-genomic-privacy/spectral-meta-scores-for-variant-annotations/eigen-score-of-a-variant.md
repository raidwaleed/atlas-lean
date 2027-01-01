# Eigen score of a variant

Let $k$ annotation scores be divided into disjoint blocks. Let $X$ be a real matrix with one row for each variant and $k$ columns, whose entry $X_{vj}$ is the $j$-th score of variant $v$. Let $Q = (q_{ij})$ and $R = (r_{ij})$ be real $k \times k$ matrices and let $e \in \mathbb R^k$. For $t \in \mathbb R^k$ put

$$L(t) = \sum_{\substack{(i,j) \\ i,\, j \text{ in different blocks}}} \bigl(\log|q_{ij}| - t_i - t_j\bigr)^2 .$$

A family $(s_v)$ of real numbers, one for each variant, is called an Eigen score for these blocks and for $X$, $Q$, $R$ and $e$ when all of the following hold:

- $q_{ij} \neq 0$ for all $i$ and $j$ in different blocks;
- the function $L$ has a minimizer $t$ on $\mathbb R^k$ with $|r_{ij}| = \exp(t_i + t_j)$ for all $i$ and $j$;
- $R$ is symmetric and positive semidefinite and has rank one;
- $e \neq 0$ is an eigenvector of $R$ for the largest real eigenvalue of $R$;
- for every variant $v$,

    $$s_v = \sum_{j=1}^k X_{vj}\,e_j .$$

## Remarks

The source's claims beyond the statement above. In the source, $e$ is the leading eigenvector of the estimated $\hat R$, obtained by least squares on the sample covariances. So $Q$ stands for the sample covariance matrix of the scores.

See [Rank-one covariance identification of annotation accuracies](rank-one-covariance-identification-of-annotation-accuracies.md) for conditions under which the covariances between different blocks determine the between-class covariance matrix.

## Sources

- I. Ionita-Laza, K. McCallum, B. Xu, J. D. Buxbaum, "A spectral approach integrating functional genomic annotations for coding and noncoding variants", Nature Genetics 48:214–220 (2016), Methods, the meta-predictor definition, <https://doi.org/10.1038/ng.3477>, PMCID PMC4731313.
