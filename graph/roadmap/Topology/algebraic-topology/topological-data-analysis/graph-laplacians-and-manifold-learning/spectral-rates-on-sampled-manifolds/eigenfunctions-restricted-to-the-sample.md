# Eigenfunctions restricted to the sample are approximate eigenvectors

Use the setting of the page [Uniform sample-point consistency via conditional Bernstein bounds](uniform-sample-point-consistency-via-conditional-bernstein-bounds.md). Let $\nu$ be an eigenvalue of $\Delta_p$ and let $\mathcal H$ be its eigenspace. There are positive constants $c,C$, independent of $n$ and $\varepsilon$, such that, with probability at least $1-Cn\exp(-cn\varepsilon^{m+4})$, all $f,g\in\mathcal H$ with $\|f\|=\|g\|=1$ satisfy

$$
\bigl\|L_\varepsilon(f|_{\{X_1,\dots,X_n\}})-\sigma\nu\,f|_{\{X_1,\dots,X_n\}}\bigr\|_n\le C\varepsilon,\qquad
\bigl|\langle f|_{\{X_1,\dots,X_n\}},g|_{\{X_1,\dots,X_n\}}\rangle_{L^2(\mu_n)}-\langle f,g\rangle_{L^2(\mu)}\bigr|\le C\varepsilon .
$$

The event does not depend on $f$ and $g$. So the bounds also hold for functions of $\mathcal H$ that are chosen after the sample is seen.

## Depends on

- [Comparison parameters for the unnormalized epsilon graph](epsilon-graph-comparison-parameters.md)
- [Uniform sample-point consistency via conditional Bernstein bounds](uniform-sample-point-consistency-via-conditional-bernstein-bounds.md)

## Proof depends on

- [Uniform sample-point consistency via conditional Bernstein bounds](uniform-sample-point-consistency-via-conditional-bernstein-bounds.md), for an orthonormal basis of $\mathcal H$ and $t=\varepsilon$
- [Regularity of the eigenfunctions of a weighted Laplacian](regularity-of-eigenfunctions-of-the-weighted-laplacian.md), for the regularity that the consistency needs
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md), for the products of two basis functions

## Expansion

Compare the use of consistency for eigenfunctions with the cited article.

## Sources

- J. Calder and N. García Trillos, *Improved spectral convergence rates for graph Laplacians on $\varepsilon$-graphs and $k$-NN graphs*, Appl. Comput. Harmon. Anal. 60 (2022), 123–175, <https://doi.org/10.1016/j.acha.2022.02.004>; in arXiv:1910.13476v2, §4.1, pp. 27–29 (not read; unverified): background, for the use of consistency for eigenfunctions.
- The statement in this form and its proof are derived here.
