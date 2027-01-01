# Covariance of annotation scores under a two-class functional status

Let $Z = (Z_1, \dots, Z_k)$ be the vector of $k$ functional annotation scores of a variant, square-integrable random variables with $\mathbb E[Z_j] = 0$ and $\operatorname{Var}(Z_j) = 1$ for every $j$. Let $C \in \{0,1\}$ be the functional status of the variant, with $\pi = P(C = 1) \in (0,1)$. For $l \in \{0,1\}$ let $F_{jl}$ be the law of $Z_j$ given $C = l$, let $\mu_{jl} = \mathbb E[Z_j \mid C = l]$, and let $\Sigma_l$ be the covariance matrix of $Z$ given $C = l$. Let $F_j$ be the law of $Z_j$, let $Q$ be the covariance matrix of $Z$, with entries $q_{ij}$, and let $R$ be the $k \times k$ matrix with entries

$$r_{ij} = \frac{1-\pi}{\pi}\,\mu_{i0}\,\mu_{j0}.$$

Then:

1. For every $j$, the law of $Z_j$ is the two-component mixture $F_j = \pi F_{j1} + (1-\pi) F_{j0}$.
2. For every $j$,

    $$\mu_{j1} = -\frac{1-\pi}{\pi}\,\mu_{j0}, \qquad \mu_{j1} - \mu_{j0} = -\frac{1}{\pi}\,\mu_{j0}.$$

3. The matrix $Q$ has diagonal entries $1$, and

    $$Q = \pi\,\Sigma_1 + (1-\pi)\,\Sigma_0 + R.$$

4. The matrix $Q - R$ is positive semidefinite, and its trace is

    $$\sum_{j=1}^k \bigl(\pi \operatorname{Var}(Z_j \mid C = 1) + (1-\pi) \operatorname{Var}(Z_j \mid C = 0)\bigr).$$

5. For all $i$ and $j$ such that $Z_i$ and $Z_j$ are independent given $C = 0$ and independent given $C = 1$,

    $$\operatorname{Cov}(Z_i, Z_j) = \frac{1-\pi}{\pi}\,\mu_{i0}\,\mu_{j0}.$$

In particular, if this conditional independence holds for all $i \neq j$, then the off-diagonal entries of $Q$ coincide with those of $R$.

See [Rank-one covariance identification of annotation accuracies](rank-one-covariance-identification-of-annotation-accuracies.md) for the recovery of $R$ from at least three nonempty blocks of scores, when every two scores of different blocks are independent given $C = 0$ and given $C = 1$ and have a nonzero covariance.

## Proof sketch

(outline; not compared with the source's proof)

The decomposition is the law of total covariance applied to the two-component mixture; conditional independence kills the within-component covariances off the diagonal, leaving the between-component term $R$.

## Sources

- I. Ionita-Laza, K. McCallum, B. Xu, J. D. Buxbaum, "A spectral approach integrating functional genomic annotations for coding and noncoding variants", Nature Genetics 48:214–220 (2016), Methods, Eqs (1)–(5), <https://doi.org/10.1038/ng.3477>, PMCID PMC4731313.
