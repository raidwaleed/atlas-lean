# Cell averages of smooth functions for an auxiliary density

Use the [epsilon graph comparison parameters](epsilon-graph-comparison-parameters.md) and suppose that there are a probability density $\widetilde p$ with respect to $V$ and a measurable map $\widetilde T$ from $M$ to the sample with

$$
\|\widetilde p-p\|_{L^\infty(\mu)}\le C_0(\theta+s),\qquad \widetilde T_\#(\widetilde p\,dV)=\mu_n,\qquad \sup_{x\in M}d(x,\widetilde T(x))\le s,
$$

as on the event of the page [Transport from an auxiliary sampling density](transport-from-an-auxiliary-sampling-density.md). For a bounded measurable function $f$ on $M$ let

$$
(\widetilde Pf)(X_i)=n\int_{\widetilde U_i}f\,\widetilde p\,dV,\qquad \widetilde U_i=\widetilde T^{-1}(\{X_i\}).
$$

For all $f,g\in C^2(M)$ the following bounds hold, with a constant $C$ that depends on bounds for $f$ and $g$ and their first two derivatives and is independent of the sample and of $n,\varepsilon,s,\theta$.

1. $|(\widetilde Pf)(X_i)-f(X_i)|\le Cs$ for every $i$.
2. $|\langle\widetilde Pf,\widetilde Pg\rangle_{L^2(\mu_n)}-\langle f,g\rangle_{L^2(\mu)}|\le C(s+\theta)$.
3. $\langle L_\varepsilon\widetilde Pf,\widetilde Pf\rangle_{L^2(\mu_n)}\le\sigma\langle f,\Delta_pf\rangle_{L^2(\mu)}+C\,(\varepsilon+s/\varepsilon+\theta)$, where $\langle f,\Delta_pf\rangle_{L^2(\mu)}=\frac12\int_M|\nabla f|^2p^2\,dV$.

## Depends on

- [Comparison parameters for the unnormalized epsilon graph](epsilon-graph-comparison-parameters.md)
- [Transport from an auxiliary sampling density](transport-from-an-auxiliary-sampling-density.md)

## Proof depends on

- [Small-scale geometry of a compact submanifold](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/small-scale-geometry-of-a-compact-submanifold.md), for the distances $|x-y|$ and $d(x,y)$, the volume in exponential coordinates and the first-order expansion of $f$
- [Jensen's inequality](../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md), for the squares of differences of averages

## Expansion

Compare the three estimates with Propositions 4.1–4.2 of the article cited below.

## Related results

- [Norm and Dirichlet energy of cell averages](dirichlet-energy-of-cell-averages.md): the case of transport maps from $\mu$ itself, for functions in $H^1(M)$.

## Sources

- J. Calder and N. García Trillos, *Improved spectral convergence rates for graph Laplacians on $\varepsilon$-graphs and $k$-NN graphs*, Appl. Comput. Harmon. Anal. 60 (2022), 123–175, <https://doi.org/10.1016/j.acha.2022.02.004>; in arXiv:1910.13476v2, §4.1, Propositions 4.1–4.2, pp. 22–23 (not read; unverified): background, for cell averages with an auxiliary density.
- The statement in this form and its proof are derived here.
