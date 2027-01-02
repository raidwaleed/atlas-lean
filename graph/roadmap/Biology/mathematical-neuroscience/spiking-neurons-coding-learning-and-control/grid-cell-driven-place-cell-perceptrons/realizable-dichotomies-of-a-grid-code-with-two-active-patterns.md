# Linearly separable dichotomies of a grid code with two active patterns

Let $M$ grid modules have periods $\lambda_1,\dots,\lambda_M$, natural numbers, and let $C_\lambda$ be the set of their [grid-like patterns](grid-like-patterns-of-a-modular-grid-code.md): the vectors $c\in\mathbb R^{\lambda_1}\times\dots\times\mathbb R^{\lambda_M}$ whose entries $c_{m,i}$ lie in $\{0,1\}$ and sum to one over the cells $i$ of each module $m$. A [realizable dichotomy](linearly-separable-dichotomies-of-a-modular-grid-code.md) of $C_\lambda$ is a set $\{c\in C_\lambda:\ w^{\mathsf T}c>\theta\}$ with weights $w\in\mathbb R^{\lambda_1}\times\dots\times\mathbb R^{\lambda_M}$ and a threshold $\theta\in\mathbb R$, where $w^{\mathsf T}c$ is the sum of the products of corresponding entries of $w$ and $c$.

The number of realizable dichotomies of $C_\lambda$ that contain exactly two patterns is

$$\sum_{m=1}^{M}\binom{\lambda_m}2\prod_{n\ne m}\lambda_n,\qquad \binom{\lambda_m}2=\frac{\lambda_m(\lambda_m-1)}2.$$

See [Number of linearly separable dichotomies of a two-module grid code](number-of-linearly-separable-dichotomies-of-a-two-module-grid-code.md) for the count of all realizable dichotomies when $M=2$.

## Sources

- M. Y. Yim, L. A. Sadun, I. R. Fiete, T. Taillefumier, "Place-cell capacity and volatility with grid-like inputs", eLife 10 (2021) e62702, Appendix 2, Equation (36), <https://doi.org/10.7554/eLife.62702>, PMCID PMC8294848.
