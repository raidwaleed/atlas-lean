# Convex hull of the grid-like patterns

Let $M$ grid modules have periods $\lambda_1,\dots,\lambda_M$, natural numbers, and let $C_\lambda$ be the set of their [grid-like patterns](grid-like-patterns-of-a-modular-grid-code.md): the vectors $c\in\mathbb R^{\lambda_1}\times\dots\times\mathbb R^{\lambda_M}$ whose entries $c_{m,i}$ lie in $\{0,1\}$ and sum to one over the cells $i$ of each module $m$.

The convex hull of $C_\lambda$ is the product $\Delta_{\lambda_1}\times\dots\times\Delta_{\lambda_M}$ of standard simplices, that is, the set of all $y\in\mathbb R^{\lambda_1}\times\dots\times\mathbb R^{\lambda_M}$ with

$$y_{m,i}\ge0\ \text{ for all } m \text{ and } i,\qquad \sum_{i=1}^{\lambda_m}y_{m,i}=1\ \text{ for every } m.$$

For periods $\lambda_m\ge1$, see [Dimension of the convex hull of the grid-like patterns](dimension-of-the-convex-hull-of-the-grid-like-patterns.md) for its dimension. See [Vertices of the convex hull of the grid-like patterns](vertices-of-the-convex-hull-of-the-grid-like-patterns.md) for its extreme points.

## Sources

- M. Y. Yim, L. A. Sadun, I. R. Fiete, T. Taillefumier, "Place-cell capacity and volatility with grid-like inputs", eLife 10 (2021) e62702, Appendix 1, Proposition 3, <https://doi.org/10.7554/eLife.62702>, PMCID PMC8294848.
