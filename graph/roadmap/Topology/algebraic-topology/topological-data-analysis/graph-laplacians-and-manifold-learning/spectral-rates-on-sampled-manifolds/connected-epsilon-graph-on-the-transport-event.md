# The epsilon graph is connected on the transport event

Use the [epsilon graph comparison parameters](epsilon-graph-comparison-parameters.md) and suppose that there are a probability density $\widetilde p$ with respect to $V$ and a measurable map $\widetilde T$ from $M$ to the sample with $\widetilde T_\#(\widetilde p\,dV)=\mu_n$ and $\sup_{x\in M}d(x,\widetilde T(x))\le s$, as on the event of the page [Transport from an auxiliary sampling density](transport-from-an-auxiliary-sampling-density.md).

1. The graph on $\{X_1,\dots,X_n\}$ in which $X_i$ and $X_j$ are adjacent when $|X_i-X_j|\le\varepsilon/2$ is connected. Its edges have weights $\eta(|X_i-X_j|/\varepsilon)\ge\eta(1/2)>0$.
2. The kernel of $L_\varepsilon$ consists of the constant functions. So $\nu_1^\varepsilon=0$, and this eigenvalue is simple.

## Depends on

- [Comparison parameters for the unnormalized epsilon graph](epsilon-graph-comparison-parameters.md)
- [Transport from an auxiliary sampling density](transport-from-an-auxiliary-sampling-density.md)

## Proof depends on

- [Kernel of the weighted Laplacian on a connected network](../../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/weighted-laplacian-mul-vec-eq-zero-iff-o.md), for item 2

## Expansion

Compare the statement with the conditions for connected neighborhood graphs in the cited article.

## Sources

- J. Calder and N. García Trillos, *Improved spectral convergence rates for graph Laplacians on $\varepsilon$-graphs and $k$-NN graphs*, Appl. Comput. Harmon. Anal. 60 (2022), 123–175, <https://doi.org/10.1016/j.acha.2022.02.004>; in arXiv:1910.13476v2, §2, pp. 4–8 (not read; unverified): background, for the graph and its parameters.
- The statement in this form and its proof are derived here.
