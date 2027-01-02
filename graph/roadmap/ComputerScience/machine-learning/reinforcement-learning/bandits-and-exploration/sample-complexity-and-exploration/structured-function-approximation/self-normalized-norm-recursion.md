# One-step recursion for the norm of a noise sum in the inverse Gram matrix

Let $Z$ be a symmetric positive definite real $d \times d$ matrix, let $u, x \in \mathbb R^d$ and $\eta \in \mathbb R$, and let $Z' = Z + x x^{\mathsf T}$. Write $\lVert u \rVert_{B}^2 = u^{\mathsf T} B u$, and let $\omega = \lVert x \rVert_{Z^{-1}}$ and $c = x^{\mathsf T} Z^{-1} u$. Then

$$
\lVert u + \eta x \rVert_{Z'^{-1}}^2 = \lVert u \rVert_{Z^{-1}}^2 + \frac{2 \eta c + \eta^2 \omega^2 - c^2}{1 + \omega^2} .
$$

In particular

$$
\lVert u + \eta x \rVert_{Z'^{-1}}^2 \le \lVert u \rVert_{Z^{-1}}^2 + \frac{2 \eta c}{1 + \omega^2} + \eta^2 \min\{1, \omega^2\} , \qquad |c| \le \omega\, \lVert u \rVert_{Z^{-1}} .
$$

With $Z = Z_{t-1}$, $x = x_t$, $\eta = \eta_t$ and $u = \sum_{i < t} x_i \eta_i$ this is the step from $t - 1$ to $t$ for the norm of a noise sum in the inverse of a regularized Gram matrix.

## Depends on

- [Positive definite matrix](../../../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)

## Proof depends on

- [Sherman–Morrison applied to the candidate marker](../../../../../../Biology/statistical-genetics/mixed-models-and-correction-for-confounding/proximal-contamination-in-mixed-model-associatio/inv-add-smul-vec-mul-vec-mul-vec.md), for $Z'^{-1} x$
- [Woodbury identity for positive definite matrices](../../../../../../LinearAlgebra/matrix-decompositions/variational-data-assimilation-3d-var/woodbury.md), with $B = Z^{-1}$, $H = x^{\mathsf T}$ and $R = 1$, for $Z'^{-1} u$
- [The inverse of a positive definite matrix is positive definite](../../../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-inv.md)
- [Positive definite matrices are positive semidefinite](../../../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-pos-semidef.md)
- [Cauchy–Schwarz inequality for a positive semidefinite form](../../../../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/hadamard-s-inequality-and-determinant-bounds-for/dot-product-mul-vec-sq-le.md), with $Y = Z^{-1}$, for $|c| \le \omega\, \lVert u \rVert_{Z^{-1}}$

## Expansion

Expand $\lVert u + \eta x \rVert_{Z'^{-1}}^2$ with $Z'^{-1} x = Z^{-1} x / (1 + \omega^2)$ and $Z'^{-1} u = Z^{-1} u - c\, Z^{-1} x / (1 + \omega^2)$. For the inequality drop the term $-c^2 / (1 + \omega^2)$ and use $\omega^2 / (1 + \omega^2) \le \min\{1, \omega^2\}$.

## Related topics

- [Quadratic form of an action in the inverse Gram matrix](../../multi-armed-bandits/linear-bandits/elliptical-quadratic.md): in the application to a noise sum, $\omega^2$ is this quadratic form for $x_t$.

## Sources

- D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", arXiv:2012.08507v2, <https://arxiv.org/abs/2012.08507v2>, Appendix B.1 (not read; unverified), for the use of rank-one updates in the proof of a Bernstein-type bound.

The statement and its proof are derived here.
