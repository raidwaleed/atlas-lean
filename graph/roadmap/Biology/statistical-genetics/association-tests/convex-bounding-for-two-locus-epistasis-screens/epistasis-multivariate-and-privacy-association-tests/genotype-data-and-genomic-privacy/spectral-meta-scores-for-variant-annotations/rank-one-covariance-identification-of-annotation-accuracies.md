# Rank-one covariance identification of annotation accuracies

Let $Z = (Z_1, \dots, Z_k)$ be the vector of $k$ functional annotation scores of a variant, square-integrable random variables standardized so that $\mathbb E[Z_j] = 0$ and $\operatorname{Var}(Z_j) = 1$ for every $j$. Let $C \in \{0,1\}$ be the unobserved functional status of the variant, with $\pi = P(C = 1) \in (0,1)$, and let $\mu_{j0} = \mathbb E[Z_j \mid C = 0]$. Let $Q$ be the covariance matrix of $Z$, with entries $q_{ij} = \operatorname{Cov}(Z_i, Z_j)$, and let $R$ be the $k \times k$ matrix with entries

$$r_{ij} = \frac{1-\pi}{\pi}\,\mu_{i0}\,\mu_{j0}.$$

Suppose that the scores are divided into three or more nonempty disjoint blocks such that, for every two scores $Z_i$ and $Z_j$ in different blocks,

- $Z_i$ and $Z_j$ are independent given $C = 0$ and independent given $C = 1$;
- $q_{ij} \neq 0$.

Scores of the same block may be dependent given $C$. Then:

1. $R$ has rank one.
2. The system

    $$\log|q_{ij}| = t_i + t_j \qquad (i, j \text{ in different blocks})$$

    has exactly one solution $t = (t_1, \dots, t_k) \in \mathbb R^k$.
3. This solution gives the size of every entry of $R$, within-block and diagonal entries included: $|r_{ij}| = e^{t_i + t_j}$ for all $i$ and $j$.
4. It also gives the signs. For all $i$ and $j$ there is a score $Z_h$ whose block contains neither $Z_i$ nor $Z_j$, and for every such $h$

    $$r_{ij} = \frac{q_{ih}\,q_{jh}}{e^{2t_h}}.$$

In particular, the covariances between different blocks determine every entry of $R$.

See [Covariance of annotation scores under a two-class functional status](annotation-covariance-under-a-two-class-status.md) for the decomposition $Q = \pi\,\Sigma_1 + (1-\pi)\,\Sigma_0 + R$, where $\Sigma_l$ is the covariance matrix of $Z$ given $C = l$, [Leading eigenvector of a rank-one positive semidefinite matrix](leading-eigenvector-of-the-between-class-covariance.md) for the leading eigenvector of $R$, and [Eigen score of a variant](eigen-score-of-a-variant.md) for a meta-score whose weights are a leading eigenvector of a matrix of rank one. See [Eigen-PC direction and within-class variance](eigen-pc-direction-and-within-class-variance.md) for the trace bound on $Q-R$ and the resulting approximation to the class-mean direction.

## Remarks

The source's claims beyond the statement above. With only two blocks the system is invariant under $t_i \mapsto t_i + c$ on one block and $t_j \mapsto t_j - c$ on the other, so three blocks are needed.

In the model of the source the score vectors $Z_1, \dots, Z_m$ of the variants are i.i.d. The statement is on one of them.

## Proof sketch

(outline; not compared with the source's proof)

For identification, taking $i \in B_1$, $j \in B_2$, $l \in B_3$ in three different blocks gives $t_i = \tfrac12(\log|q_{ij}| + \log|q_{il}| - \log|q_{jl}|)$, which fixes every $t_i$.

## Sources

- I. Ionita-Laza, K. McCallum, B. Xu, J. D. Buxbaum, "A spectral approach integrating functional genomic annotations for coding and noncoding variants", Nature Genetics 48:214–220 (2016), Methods, Eqs (1)–(5), Lemma 1 and the meta-predictor definition, <https://doi.org/10.1038/ng.3477>, PMCID PMC4731313.
