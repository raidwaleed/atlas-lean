# For a finite graph, the real positive definite completion of largest determinant has an inverse that is zero off the graph

Let $G$ be a simple graph on a nonempty finite set $\iota$, and let $\Sigma$ be a real symmetric [positive definite](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md) $\iota \times \iota$ matrix. Let $\mathcal{M}$ be the set of the real symmetric positive definite $\iota \times \iota$ matrices $M$ with $M_{ij} = \Sigma_{ij}$ whenever $i = j$ or $i$ and $j$ are adjacent in $G$.

Then there is exactly one matrix $\hat{\Sigma} \in \mathcal{M}$ with $\det \hat{\Sigma} \ge \det M$ for all $M \in \mathcal{M}$, and it is the only matrix in $\mathcal{M}$ whose inverse is [supported on](is-supported-on.md) $G$, that is, $(\hat{\Sigma}^{-1})_{ij} = 0$ for all distinct non-adjacent $i$ and $j$.

## Remarks

If $\Sigma$ is a positive definite sample covariance matrix, then $\hat{\Sigma}^{-1}$ satisfies the conditions on $\hat{K}$ in [Dempster's covariance-selection MLE](gauss-log-lik-le-of-inv-eq-on-graph.md).

## Expansion

The positive semidefinite matrices with the prescribed entries form a compact set, because their diagonal is fixed. The determinant has a maximum on this set, and the maximum is positive, since $\Sigma$ belongs to the set; so it is attained in $\mathcal{M}$. The set $\mathcal{M}$ is convex and $\log \det$ is strictly concave on it, which gives uniqueness. A matrix $M \in \mathcal{M}$ is the maximizer exactly when the derivative of $\log \det$ at $M$, which is $\operatorname{tr}(M^{-1} N)$ in the direction $N$, is zero for every symmetric matrix $N$ whose entries vanish on the diagonal and at the edges. This means that $(M^{-1})_{ij} = 0$ for all distinct non-adjacent $i$ and $j$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Dempster's article for the completion of largest determinant and the zeros of its inverse, compare the statement with it and give the place.

## Depends on

- [Positive definite matrix](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Matrix supported on the edges of a graph](is-supported-on.md)

## Proof depends on

None.

## Sources

- A. P. Dempster, *Covariance selection*, Biometrics 28 (1972), 157–175 (not read; unverified).
