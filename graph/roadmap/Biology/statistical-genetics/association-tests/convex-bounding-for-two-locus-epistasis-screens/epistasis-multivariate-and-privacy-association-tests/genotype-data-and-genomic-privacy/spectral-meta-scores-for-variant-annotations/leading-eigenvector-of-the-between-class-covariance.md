# Leading eigenvector of a rank-one positive semidefinite matrix

Let $a > 0$ be a real number, let $u \in \mathbb R^k$ be a nonzero column vector, and let

$$R = a\,u u^{\mathsf T}, \qquad \lambda = a \sum_{i=1}^k u_i^2 .$$

Then $R$ has rank one, $\lambda > 0$ and $Ru = \lambda u$. Every real eigenvalue of $R$ is at most $\lambda$, and every eigenvector $v \in \mathbb R^k$ of $R$ for the eigenvalue $\lambda$ is a multiple of $u$.

See [Covariance of annotation scores under a two-class functional status](annotation-covariance-under-a-two-class-status.md) for the matrix of this form that arises from the class means of annotation scores when these are not all $0$.

## Remarks

The source's claims beyond the statement above. In the two-class model of that page, $a = (1-\pi)/\pi$ and $u = (\mu_{10}, \dots, \mu_{k0})$. For $u \neq 0$ the leading eigenvector of $R$ is proportional to $u$, i.e. to the separations $\mu_{j1} - \mu_{j0} = -\mu_{j0}/\pi$ of the scores. Eigenvector entries of larger absolute value flag more discriminative annotations, so they serve as weights in the linear [meta-score](eigen-score-of-a-variant.md).

## Sources

- derived here. For the covariance matrix in the remarks: I. Ionita-Laza, K. McCallum, B. Xu, J. D. Buxbaum, "A spectral approach integrating functional genomic annotations for coding and noncoding variants", Nature Genetics 48:214–220 (2016), Methods, Eqs (1)–(5), <https://doi.org/10.1038/ng.3477>, PMCID PMC4731313.
