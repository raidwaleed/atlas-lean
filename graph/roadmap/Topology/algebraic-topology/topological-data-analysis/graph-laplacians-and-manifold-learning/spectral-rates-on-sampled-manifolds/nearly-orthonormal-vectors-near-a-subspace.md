# Nearly orthonormal vectors near a subspace of the same dimension

Let $H$ be a finite-dimensional real inner product space and $E\subseteq H$ a subspace of dimension $k\ge1$, with the orthogonal projection $\Pi$ onto $E$. Let $v_1,\dots,v_k\in H$ and $\rho,\kappa\ge0$ satisfy

$$
\|v_i-\Pi v_i\|\le\rho,\qquad |\langle v_i,v_j\rangle-\delta_{ij}|\le\kappa\qquad(1\le i,j\le k).
$$

Then for every unit vector $u\in E$ there is $a\in\mathbb R^k$ with $a_1^2+\dots+a_k^2=1$ and

$$
\Bigl\|u-\sum_{i=1}^k a_iv_i\Bigr\|\le 9k(\rho+\kappa).
$$

The number of vectors must be the dimension of $E$: for fewer vectors a unit vector of $E$ can be orthogonal to all of them.

## Depends on

None.

## Proof depends on

None.

## Expansion

Look for the statement in a textbook on perturbation of invariant subspaces and cite it with an exact locator.

## Related results

- [Davis–Kahan sin θ theorem with a population eigengap](../../../../../Analysis/numerical-analysis/numerical-linear-algebra/eigenvalue-error-bounds/davis-kahan-sin-theta-theorem.md), for the distance of eigenspaces of two matrices

## Sources

- J. Calder and N. García Trillos, *Improved spectral convergence rates for graph Laplacians on $\varepsilon$-graphs and $k$-NN graphs*, Appl. Comput. Harmon. Anal. 60 (2022), 123–175, <https://doi.org/10.1016/j.acha.2022.02.004>; in arXiv:1910.13476v2, §4.1, pp. 27–29 (not read; unverified): background, for the projection of restricted eigenfunctions.
- The statement in this form and its proof are derived here.
