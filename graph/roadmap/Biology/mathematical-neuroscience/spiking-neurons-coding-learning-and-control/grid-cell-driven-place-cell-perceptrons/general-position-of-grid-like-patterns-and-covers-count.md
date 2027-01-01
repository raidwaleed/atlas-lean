# General position of grid-like patterns and Cover's count

Let $M$ grid modules have periods $\lambda_1,\dots,\lambda_M\ge1$, and let $C_\lambda$ be the set of their [grid-like patterns](grid-like-patterns-of-a-modular-grid-code.md): the vectors $c\in\mathbb R^{\lambda_1}\times\dots\times\mathbb R^{\lambda_M}$ whose entries $c_{m,i}$ lie in $\{0,1\}$ and sum to one over the cells $i$ of each module $m$. Suppose that at least two modules have at least two cells each, and put $n=\sum_{m=1}^M\lambda_m$, the dimension of the space $\mathbb R^{\lambda_1}\times\dots\times\mathbb R^{\lambda_M}$ in which $C_\lambda$ lies.

Points of an $n$-dimensional real vector space are in general position when any $n$ or fewer of them are linearly independent. For $P\ge1$ points in general position, Cover's count says that

$$2\sum_{k=0}^{n-1}\binom{P-1}k$$

of their subsets have the form $\{c:\ w^{\mathsf T}c>0\}$, where $w$ is a vector with $w^{\mathsf T}c\ne0$ for each of the points $c$.

The patterns in $C_\lambda$ are not in general position, so Cover's count does not apply to them. For two modules of period $2$, for instance, $C_\lambda$ has $14$ [realizable dichotomies](linearly-separable-dichotomies-of-a-modular-grid-code.md), while the formula with $P=4$ and $n=4$ gives $16$.

## Depends on

- [Grid-like patterns of a modular grid code](grid-like-patterns-of-a-modular-grid-code.md): the set $C_\lambda$.
- [Linearly separable dichotomies of a modular grid code](linearly-separable-dichotomies-of-a-modular-grid-code.md): the realizable dichotomies in the example.

## Proof depends on

- [Affinely dependent grid-like patterns](affinely-dependent-grid-like-patterns.md): four dependent patterns.
- [Number of linearly separable dichotomies of a two-module grid code](number-of-linearly-separable-dichotomies-of-a-two-module-grid-code.md): the count in the example.

## Proof sketch

Four distinct patterns in $C_\lambda$ are affinely dependent, hence linearly dependent, and $n\ge4$ because two modules have at least two cells each. So $C_\lambda$ is not in general position. For the example, the count for two modules with $a=b=2$ is $1+3\cdot3+4=14$, and $2(1+3+3+1)=16$.

## Expansion

- Check in the source, at Equation (17) and in the remark after it, how general position is defined and for which dichotomies Cover's count is stated.
- Check whether the source treats the example with two modules of period $2$.

## Sources

- M. Y. Yim, L. A. Sadun, I. R. Fiete, T. Taillefumier, "Place-cell capacity and volatility with grid-like inputs", eLife 10 (2021) e62702, Appendix 1, Equation (17) and the remark after it, <https://doi.org/10.7554/eLife.62702>, PMCID PMC8294848. The proof and the example with two modules of period $2$ are derived here.
