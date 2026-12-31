# The continuous vectors of the standard complex form an admissible resolution

Let $G$ be a locally compact second countable Hausdorff group and $V$ a [Banach $G$-module](banach-g-module-and-coefficient-module.md), whose action need not be continuous. For $n\ge0$ let $C_{\mathrm b}(G^{n+1},V)$ be the Banach $G$-module of [continuous bounded maps](continuous-bounded-cohomology-of-locally-compact-groups.md) $G^{n+1}\to V$ with the supremum norm, the action $(g\cdot f)(g_0,\dots,g_n)=g\cdot f(g^{-1}g_0,\dots,g^{-1}g_n)$ and the homogeneous coboundary $\delta^n$. Let $\varepsilon:V\to C_{\mathrm b}(G,V)$ map $v$ to the constant function $v$. For a Banach $G$-module $W$ let $\mathcal CW$ be the submodule of its [continuous vectors](continuous-vectors.md).

Let $\chi:G\to[0,\infty)$ be a continuous function with compact support and $\int_G\chi(s)\,ds=1$ for a left Haar measure $ds$; such functions exist. For $f\in C_{\mathrm b}(G^{n+1},V)$ put

$$
(k^nf)(g_1,\dots,g_n)=\int_G\chi(s)\,f(s,g_1,\dots,g_n)\,ds ,
$$

which for $n=0$ is the vector $\int_G\chi(s)f(s)\,ds$ of $V$. Then $k^n$ maps $C_{\mathrm b}(G^{n+1},V)$ to $C_{\mathrm b}(G^n,V)$ (to $V$ for $n=0$) with norm at most $1$, it maps continuous vectors to continuous vectors, and with $\delta^{-1}=\varepsilon$

$$
k^0\varepsilon=\mathrm{id}_V,\qquad \delta^{n-1}k^n+k^{n+1}\delta^n=\mathrm{id}\quad(n\ge0).
$$

So $0\to\mathcal CV\to\mathcal CC_{\mathrm b}(G,V)\to\mathcal CC_{\mathrm b}(G^2,V)\to\cdots$ is an [admissible resolution](relatively-injective-banach-g-module-and-strong-resolution.md) of $\mathcal CV$.

## Depends on

- [Banach G-module and coefficient module](banach-g-module-and-coefficient-module.md)
- [Continuous bounded cohomology of a locally compact group](continuous-bounded-cohomology-of-locally-compact-groups.md), for the cochains, the action and the coboundary
- [Relatively injective Banach G-module and strong resolution](relatively-injective-banach-g-module-and-strong-resolution.md)
- [Continuous Vectors](continuous-vectors.md)

## Proof depends on

- [Existence of Haar measure](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-haar-measure-haar-measure.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md), for left invariance, positivity on open sets and finiteness on compact sets
- [Normal space](../../../Topology/general-topology/normal-space.md), for the compact closure of a neighbourhood of the identity
- [Urysohn's lemma](../../../Topology/general-topology/urysohn-lemma.md), on that compact closure, for a compactly supported continuous function equal to $1$ at the identity
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Generalized tube lemma](../../../Topology/compactness/generalized-tube-lemma.md), for the continuity of the averaged cochains
- [Passing a continuous linear map through a Bochner integral](../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md), for moving the action of $G$ under the integral

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- Nicolas Monod, *Continuous Bounded Cohomology of Locally Compact Groups*, Lecture Notes in Mathematics, vol. 1758, Springer (2001), [DOI 10.1007/b80626](https://doi.org/10.1007/b80626) (not read; unverified): background, for the standard resolution.
- The statement in this form and its proof are derived here.
