# Multidimensional Brownian motion

Let $d\ge1$ and let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ be a filtered probability space.
A [standard $d$-dimensional Brownian motion](d-dimensional-brownian-motion.md) is an $\mathbb R^d$-valued process
$B=(B^1,\ldots,B^d)$ whose coordinates are independent real Brownian motions started at $0$.
Independence here is independence of the σ-fields $\sigma(B^i_t:t\ge0)$, $1\le i\le d$.
For the construction in each dimension see [independent Brownian motions on a finite product](../../coalescing-brownian-paths/of-product.md).

The process $B$ is an $(\mathcal F_t)$-Brownian motion if moreover it is
[adapted](../../../stochastic-processes/adapted-processes/measurability-at-the-current-time.md) and each increment
$B_t-B_s$, $0\le s\le t$, is independent of $\mathcal F_s$.

Let $C$ be a real symmetric positive semidefinite $d\times d$ matrix, possibly singular, and let $C^{1/2}$ be its
positive semidefinite square root. The process $B^C_t=C^{1/2}B_t$ is a Brownian motion with *covariance matrix*
$C$. In the [drift and diffusion matrix convention](brownian-motion-with-drift-and-diffusion-matrix.md), its drift
is $0$ and its diffusion matrix is $C^{1/2}$.

Path continuity and starting values are understood almost surely. Process laws below are Borel laws on the
space of continuous paths $\mathcal C([0,\infty),\mathbb R^d)$ with the topology of uniform convergence on compact
intervals. The $(i,j)$ entry of $\operatorname{Cov}(U,V)$ for random vectors $U,V$ is
$\operatorname{Cov}(U^i,V^j)$.

1. $B$ has continuous paths, $B_0=0$, and independent stationary increments with $B_t-B_s\sim\mathcal N(0,(t-s)I_d)$
   for $0\le s\le t$, where $I_d$ is the identity matrix.
2. The finite-dimensional laws of $B^C$ are centred Gaussian with

    $$\operatorname{Cov}\bigl(B^C_s,B^C_t\bigr)=\min(s,t)\,C,\qquad s,t\ge0,$$

    and conversely a continuous centred Gaussian process $X$ with $X_0=0$ and $\operatorname{Cov}(X_s,X_t)=\min(s,t)C$ has the law of $B^C$.
3. For $C=I_d$ the process $B^C$ is the standard $d$-dimensional Brownian motion; any $A\in\mathbb R^{d\times d}$ with $AA^{\mathsf T}=C$ gives a process $AB$ with the same law as $C^{1/2}B$.

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, multidimensional Brownian motion (definition).
- P. Mörters and Y. Peres, *Brownian Motion*, Cambridge University Press (2010), Motivation, pp. 1–2, and Definition 2.1, p. 36.
- J.-F. Le Gall, *Intégration, Probabilités et Processus Aléatoires*, lecture notes, École normale supérieure, version of September 2006, Chapter 14, pp. 221–227.
