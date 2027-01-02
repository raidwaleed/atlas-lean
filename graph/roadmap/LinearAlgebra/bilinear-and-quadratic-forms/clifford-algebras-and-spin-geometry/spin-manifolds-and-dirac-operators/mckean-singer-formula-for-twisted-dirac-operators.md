# McKean–Singer formula for twisted Dirac operators

Let $(M, g)$ be a closed oriented Riemannian spin manifold of even dimension $2m$, $m \ge 1$, let $(E, \langle\cdot,\cdot\rangle_E, \nabla^E)$ be a Hermitian vector bundle with metric-compatible connection, and let $D_E$ be the [twisted Dirac operator](atiyah-singer-dirac-operator.md) on $\Sigma M \otimes E = (\Sigma^+ M \otimes E) \oplus (\Sigma^- M \otimes E)$, with the [chiral splitting](spinor-bundle-and-chirality-splitting.md) and chiral parts $D_E^\pm$. Let $k_t$ be the [heat kernel](heat-kernel-of-the-square-of-a-dirac-operator.md) of $D_E^2$. For an endomorphism $a$ of a fibre $(\Sigma M \otimes E)_x$ write $\operatorname{str} a = \operatorname{tr}(a|_{+}) - \operatorname{tr}(a|_{-})$ for the supertrace, where $a|_\pm$ is the diagonal block of $a$ on $(\Sigma^\pm M \otimes E)_x$. Then for every $t > 0$

$$
\operatorname{ind}(D_E^+) = \dim_{\mathbb{C}} \ker D_E^+ - \dim_{\mathbb{C}} \ker D_E^- = \int_M \operatorname{str} k_t(x, x)\, d\mathrm{vol}_g(x).
$$

In particular the right-hand side does not depend on $t$.

## Depends on

- [Complex spinor bundle and chiral half-spinor splitting](spinor-bundle-and-chirality-splitting.md)
- [Atiyah–Singer spin Dirac operator and twisted Dirac operators](atiyah-singer-dirac-operator.md)
- [Fredholm index of the twisted chiral Dirac operator](dirac-domains-and-spectrum/twisted-chiral-fredholm-index.md)
- [Heat kernel of the square of a Dirac operator and its small-time expansion](heat-kernel-of-the-square-of-a-dirac-operator.md)

## Proof depends on

- [Principal symbol, ellipticity, and formal self-adjointness of the Dirac operator](dirac-operator-ellipticity-and-self-adjointness.md)
- [Discrete spectrum of a closed-manifold Dirac operator](dirac-domains-and-spectrum/closed-dirac-spectrum.md)
- [Heat kernel of the square of a Dirac operator and its small-time expansion](heat-kernel-of-the-square-of-a-dirac-operator.md)

## Expansion

A good expansion first compares the statement with the treatment of this formula in Berline, Getzler and Vergne and gives the exact theorem and page. It then states on separate pages: that $D_E$ maps the $\mu$-eigenspaces of $D_E^2$ on $\Sigma^+ M \otimes E$ and $\Sigma^- M \otimes E$ isomorphically onto each other for every $\mu > 0$; and that the integral of $\operatorname{str} k_t(x, x)$ is the sum of $\pm e^{-t\mu}$ over the eigenvalues $\mu$ of $D_E^2$, counted with multiplicity and with the sign of the chirality.

## Sources

- The main result is derived here.
- The formula is named after H. P. McKean and I. M. Singer, *Curvature and the eigenvalues of the Laplacian*, J. Differential Geometry 1 (1967) (not read; unverified).
- N. Berline, E. Getzler and M. Vergne, [*Heat Kernels and Dirac Operators*](https://doi.org/10.1007/978-3-642-58088-8), Springer, 1992, Chapter 3 (not read; unverified), for background on supertraces.
