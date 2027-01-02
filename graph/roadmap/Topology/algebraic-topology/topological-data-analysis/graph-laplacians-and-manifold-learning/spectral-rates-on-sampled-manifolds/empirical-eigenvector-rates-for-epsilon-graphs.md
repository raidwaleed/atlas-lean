# Empirical eigenvector rates for epsilon graphs

Use the epsilon graph comparison parameters. Fix $1\le\ell\le n$ and assume $E_\ell\nu_\ell\le c_\ell$ for a sufficiently small positive constant. With probability at least $1-Cn\exp(-cn\theta^2s^m)$, for every $L_\varepsilon$ eigenvector $u$ of eigenvalue $\nu_\ell^\varepsilon$ normalized by $\|u\|_n=1$, there is a $\Delta_p$ eigenfunction $f$ of eigenvalue $\nu_\ell$ with $\|f\|=1$ satisfying

$$
\|u-f|_{\{X_1,\ldots,X_n\}}\|_n\le \sqrt{C_\ell(s/\varepsilon+\varepsilon+\theta)}+C_\ell s.
$$

With probability at least $1-Cn\exp(-cn\theta^2s^m)-Cn\exp(-cn\varepsilon^{m+4})$, every such $u$ admits such an $f$ with

$$
\|u-f|_{\{X_1,\ldots,X_n\}}\|_n\le C_\ell\varepsilon.
$$

The positive constants may change between estimates and are independent of $n,\varepsilon,s,\theta$. In the linear estimate $C_\ell$ depends on the $C^3$ bounds for unit eigenfunctions and inversely on the distance $\min_{\nu_j\ne\nu_\ell}|\nu_j-\nu_\ell|$ to the other distinct eigenvalues.

## Depends on

- [Comparison parameters for the unnormalized epsilon graph](epsilon-graph-comparison-parameters.md)

## Proof depends on

- [The epsilon graph is connected on the transport event](connected-epsilon-graph-on-the-transport-event.md), for the eigenvalue $0$
- [Cell averages of smooth functions for an auxiliary density](cell-averages-for-an-auxiliary-density.md), for the first estimate
- [Eigenvalue clusters of the epsilon graph](eigenvalue-clusters-of-the-epsilon-graph.md)
- [Regularity of the eigenfunctions of a weighted Laplacian](regularity-of-eigenfunctions-of-the-weighted-laplacian.md), for the cell averages and the consistency of eigenfunctions
- [Eigenfunctions restricted to the sample are approximate eigenvectors](eigenfunctions-restricted-to-the-sample.md), for the linear estimate
- [Nearly orthonormal vectors near a subspace of the same dimension](nearly-orthonormal-vectors-near-a-subspace.md), for both estimates
- [Transport from an auxiliary sampling density](transport-from-an-auxiliary-sampling-density.md)
- [Kernel of the weighted Laplacian on a connected network](../../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/weighted-laplacian-mul-vec-eq-zero-iff-o.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [Variational eigenvalue bound with an auxiliary density](variational-eigenvalue-bound-with-an-auxiliary-density.md)
- [Uniform sample-point consistency via conditional Bernstein bounds](uniform-sample-point-consistency-via-conditional-bernstein-bounds.md)

## Expansion

The steps of the proof have pages, listed above. The two inputs from geometry and from the theory of elliptic equations have pages as well: the [small-scale geometry of a compact submanifold](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/small-scale-geometry-of-a-compact-submanifold.md) and the [regularity of the eigenfunctions](regularity-of-eigenfunctions-of-the-weighted-laplacian.md). It remains to settle these two pages, and to compare the statement and its proof with Theorem 2.6 and Remark 2.7 of the article cited below.

## Sources

- J. Calder and N. García Trillos, [*Improved spectral convergence rates for graph Laplacians on $\varepsilon$-graphs and $k$-NN graphs*](https://doi.org/10.1016/j.acha.2022.02.004), Appl. Comput. Harmon. Anal. 60 (2022), 123–175, [arXiv:1910.13476v2](https://arxiv.org/pdf/1910.13476v2#page=10), §2.3, Theorem 2.6(1)–(2) and Remark 2.7, pp. 10–11; §4.1, pp. 27–29, (4.12)–(4.15), for the projection argument and the first positive cluster in the energy estimate.
