# Grid-like patterns of a modular grid code

Let $M$ grid modules have periods $\lambda_1,\dots,\lambda_M$, where $M$ and the periods are natural numbers, zero allowed; module $m$ has $\lambda_m$ cells. For a vector $c=(c_1,\dots,c_M)$ in $\mathbb R^{\lambda_1}\times\dots\times\mathbb R^{\lambda_M}$, write $c_{m,i}$ for its entry at cell $i$ of module $m$.

The set $C_\lambda$ of **grid-like patterns** consists of the vectors $c$ such that

$$c_{m,i}\in\{0,1\}\ \text{ for all } m \text{ and } i,\qquad \sum_{i=1}^{\lambda_m}c_{m,i}=1\ \text{ for every } m.$$

So in each module of a pattern exactly one cell is active, that is, has the entry $1$.

See [Linearly separable dichotomies of a modular grid code](linearly-separable-dichotomies-of-a-modular-grid-code.md) for the sets of patterns on which a perceptron is active, and [Convex hull of the grid-like patterns](convex-hull-of-the-grid-like-patterns.md) for the convex combinations of patterns. For periods $\lambda_m\ge1$, see [Linear span of the grid-like patterns](linear-span-of-the-grid-like-patterns.md). See [Number of grid-like patterns](number-of-grid-like-patterns.md) for the size of $C_\lambda$.

## Sources

- M. Y. Yim, L. A. Sadun, I. R. Fiete, T. Taillefumier, "Place-cell capacity and volatility with grid-like inputs", eLife 10 (2021) e62702, Appendix 1, Equation (8), <https://doi.org/10.7554/eLife.62702>, PMCID PMC8294848.
