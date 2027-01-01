# Eigen-PC direction and within-class variance

Let $Q$ be a real $k \times k$ matrix, let $a > 0$ be a real number and let $u \in \mathbb R^k$ be a nonzero column vector. Suppose that the matrix

$$D = Q - a\,uu^{\mathsf T}$$

is symmetric and positive semidefinite. Let $e \in \mathbb R^k$ be a unit vector at which the quotient $w^{\mathsf T} Q w / w^{\mathsf T} w$ takes its largest value over all nonzero $w \in \mathbb R^k$. Then:

1. $0 \leq w^{\mathsf T} D w \leq \operatorname{tr} D$ for every unit vector $w \in \mathbb R^k$.
2. $0 \leq a\,\bigl(|u|^2 - (u \cdot e)^2\bigr) \leq \operatorname{tr} D$.

Here $|u|$ is the Euclidean norm, and $|u|^2 - (u \cdot e)^2$ is the squared length of the component of $u$ orthogonal to $e$. So the quantity in item 2 is the same for $e$ and for $-e$.

See [Covariance of annotation scores under a two-class functional status](annotation-covariance-under-a-two-class-status.md) for a matrix $Q$ of this kind, when the means in class $0$ are not all $0$, and [Eigen score of a variant](eigen-score-of-a-variant.md) for the meta-score that uses a leading eigenvector of a matrix of rank one instead of one of $Q$.

## Remarks

The source's claims beyond the statement above. In the two-class model, $Q$ is the covariance matrix of the standardized scores, $a = (1-\pi)/\pi$, and $u$ is the vector $\mu_0$ of the means in class $0$. If the total within-class variance $\operatorname{tr} D$ is small relative to $a|\mu_0|^2$, then $Q \approx R$ with $R = a\,uu^{\mathsf T}$, and the leading eigenvector of $Q$ itself (Eigen-PC) approximates the direction of $\mu_0 \neq 0$, by item 2.

## Sources

- derived here, for the approximation of the class means by the leading eigenvector of $Q$ (Eigen-PC) in I. Ionita-Laza, K. McCallum, B. Xu, J. D. Buxbaum, "A spectral approach integrating functional genomic annotations for coding and noncoding variants", Nature Genetics 48:214–220 (2016), Methods, <https://doi.org/10.1038/ng.3477>, PMCID PMC4731313.
