# Covariance shift (C-SHIFT) normalization of sample-bias in log gene expression

**Model.** Let $X^{(i)}_n > 0$ be the expression of gene $n$, one of $M \ge 1$ genes, in sample $i$, one of $N$ samples, distorted by a sample-wide multiplicative bias $W^{(i)} > 0$ (e.g. variable RNA degradation) to the observed expression $\tilde X^{(i)}_n = W^{(i)}X^{(i)}_n$. Write $Y^{(i)}_n = \log X^{(i)}_n$, $V^{(i)} = \log W^{(i)}$ and $\tilde Y^{(i)}_n = \log \tilde X^{(i)}_n$, let $C$ and $\tilde C$ be the empirical covariance matrices, with weight $1/N$ on each sample, of the true and the observed log-expressions, and let $\hat a_n = -\widehat{\mathrm{Cov}}(Y_n, V)$ and $\hat\omega = \widehat{\mathrm{Var}}(V)$. With $\mathbf 1$ the all-ones vector, write $A_\alpha = \tilde C + \alpha\mathbf{1}^{\mathsf T} + \mathbf{1}\alpha^{\mathsf T}$ for $\alpha \in \mathbb{R}^M$, $v(\alpha) = 1/(\mathbf{1}^{\mathsf T}A_\alpha^{-1}\mathbf{1})$ and $C_\alpha = A_\alpha - v(\alpha)\mathbf{1}\mathbf{1}^{\mathsf T}$. The C-SHIFT normalised covariance is $C_{\alpha^*}$ for an $\alpha^*$ that minimises $\|C_\alpha\|_F^2$ over the $\alpha$ with $A_\alpha$ positive definite.

**Theorem.**

1. On the log scale, $\tilde Y^{(i)}_n = Y^{(i)}_n + V^{(i)}$.
2. $C = \tilde C + \hat a\mathbf{1}^{\mathsf T} + \mathbf{1}\hat a^{\mathsf T} - \hat\omega\,\mathbf{1}\mathbf{1}^{\mathsf T}$.
3. For every symmetric positive definite $\mathcal{M}$, $v^* = 1/(\mathbf{1}^{\mathsf T}\mathcal{M}^{-1}\mathbf{1})$ is the largest $v$ such that $\mathcal{M} - v\,\mathbf{1}\mathbf{1}^{\mathsf T}$ is positive semidefinite, and $\mathcal{M} - v^*\mathbf{1}\mathbf{1}^{\mathsf T}$ is singular.
4. For every $\alpha$ with $A_\alpha$ positive definite, $v(\alpha)$ is the largest $v$ such that $A_\alpha - v\,\mathbf{1}\mathbf{1}^{\mathsf T}$ is positive semidefinite, and $\det C_\alpha = 0$.
5. If $\tilde C$ has full rank, then $A_0 = \tilde C$ is positive definite, so the domain $\{\alpha : A_\alpha \succ 0\}$ is not empty; $\alpha \mapsto \|C_\alpha\|_F^2$ is convex on this domain; and at every $\alpha$ of the domain it is differentiable, with

$$\tfrac14\nabla\|C_\alpha\|_F^2 = M\alpha + \tilde C\mathbf{1} + [a - Mv(\alpha)]\mathbf{1} + [M^2v(\alpha)^2 - c\,v(\alpha) - 2Ma\,v(\alpha)]A_\alpha^{-1}\mathbf{1},$$

where $a = \mathbf{1}^{\mathsf T}\alpha$ and $c = \mathbf{1}^{\mathsf T}\tilde C\mathbf{1}$.

## Proof sketch

For $\mathcal{M} \succ 0$, $\mathcal{M} - v\mathbf{1}\mathbf{1}^{\mathsf T} \succeq 0$ iff $x^{\mathsf T}\mathcal{M}x \ge v(\mathbf{1}^{\mathsf T}x)^2$ for all $x$, and by Cauchy–Schwarz in the $\mathcal{M}$-inner product $\min_{\mathbf{1}^{\mathsf T}x = 1}x^{\mathsf T}\mathcal{M}x = 1/(\mathbf{1}^{\mathsf T}\mathcal{M}^{-1}\mathbf{1})$, attained at $x \propto \mathcal{M}^{-1}\mathbf{1}$. Convexity (shown via the Hessian) guarantees a unique basin.

## Remarks

The source's claims beyond the statement above. The source takes the biases $W^{(i)}$ i.i.d. and independent of $X$. The empirical variance $\hat\omega$ is positive unless all the $W^{(i)}$ are equal; a large $\hat\omega$ shifts all covariances upwards and erases strong negative correlations, and the aim is to recover $C$ from $\tilde C$. Since the true $C$ is itself of the form $A_\alpha - \omega\mathbf{1}\mathbf{1}^{\mathsf T}$ with $\alpha = \hat a$, the family $\{C_\alpha\}$ contains matrices close to $C$. The minimisation is motivated by the high-dimensional heuristic that the true covariance has the smallest Frobenius norm among admissible shifts (most gene pairs are nearly uncorrelated). By the theorem the minimiser can be sought by gradient descent; if $\tilde C$ is singular, e.g. $N < M$, its diagonal is perturbed slightly first. Simulations on random multiplicative gene cascades show recovery of strong negative correlations removed by the bias.

## Sources

- Evgenia Chunikhina, Paul Logan, Yevgeniy Kovchegov, Anatoly Yambartsev, Debashis Mondal and Andrey Morgun, "The C-SHIFT Algorithm for Normalizing Covariances", *IEEE/ACM Transactions on Computational Biology and Bioinformatics* 20 (2023), 720–730, <https://doi.org/10.1109/tcbb.2022.3151840>. Preprint version: arXiv:2003.12936 (2020), Section 1 (bias model, Proposition on the maximal rank-one shift, gradient and Hessian lemmas, convexity theorem), <https://doi.org/10.48550/arXiv.2003.12936>.
