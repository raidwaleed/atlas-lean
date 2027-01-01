# Nonnegative weights for linearly separable dichotomies of a grid code

Let $M$ grid modules have periods $\lambda_1,\dots,\lambda_M$, natural numbers, and let $C_\lambda$ be the set of their [grid-like patterns](grid-like-patterns-of-a-modular-grid-code.md): the vectors $c\in\mathbb R^{\lambda_1}\times\dots\times\mathbb R^{\lambda_M}$ whose entries $c_{m,i}$ lie in $\{0,1\}$ and sum to one over the cells $i$ of each module $m$. Let $A$ be a [realizable dichotomy](linearly-separable-dichotomies-of-a-modular-grid-code.md) of $C_\lambda$: a set $A=\{c\in C_\lambda:\ w^{\mathsf T}c>\theta\}$ for some weights $w\in\mathbb R^{\lambda_1}\times\dots\times\mathbb R^{\lambda_M}$ and some threshold $\theta\in\mathbb R$, where $w^{\mathsf T}c=\sum_m\sum_iw_{m,i}\,c_{m,i}$.

Then there are weights $w'$ with all entries $w'_{m,i}\ge0$ and a threshold $\theta'\in\mathbb R$ such that

$$A=\{c\in C_\lambda:\ w'^{\mathsf T}c>\theta'\}.$$

For $M\ge1$, see [Zero threshold for linearly separable dichotomies of a grid code with at least one module](zero-threshold-for-dichotomies-of-a-grid-code.md) for a perceptron with threshold $0$.

## Proof sketch

The entries of a pattern sum to one in each module, so adding a number $t$ to every weight adds $tM$ to $w^{\mathsf T}c$ for every $c\in C_\lambda$. Choose $t$ so large that all weights $w_{m,i}+t$ are nonnegative, and replace $\theta$ by $\theta+tM$.

## Sources

- M. Y. Yim, L. A. Sadun, I. R. Fiete, T. Taillefumier, "Place-cell capacity and volatility with grid-like inputs", eLife 10 (2021) e62702, Appendix 1, Proposition 2 (i), Equation (15), <https://doi.org/10.7554/eLife.62702>, PMCID PMC8294848.
