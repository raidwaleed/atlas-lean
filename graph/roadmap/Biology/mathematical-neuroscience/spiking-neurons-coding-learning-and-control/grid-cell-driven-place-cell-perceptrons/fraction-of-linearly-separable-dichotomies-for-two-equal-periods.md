# Fraction of linearly separable dichotomies for two equal periods

For a natural number $n$, let two grid modules both have period $n$, and let $C_{(n,n)}$ be the set of their $n^2$ [grid-like patterns](grid-like-patterns-of-a-modular-grid-code.md): the vectors $c\in\mathbb R^n\times\mathbb R^n$ whose entries lie in $\{0,1\}$ and sum to one over the cells of each of the two modules. Let $N_{n,n}$ be the number of [realizable dichotomies](linearly-separable-dichotomies-of-a-modular-grid-code.md) of $C_{(n,n)}$: the sets $\{c\in C_{(n,n)}:\ w^{\mathsf T}c>\theta\}$ with $w\in\mathbb R^n\times\mathbb R^n$ and $\theta\in\mathbb R$, the empty set and the whole of $C_{(n,n)}$ included. Here $w^{\mathsf T}c$ is the sum of the products of corresponding entries of $w$ and $c$. Then

$$\lim_{n\to\infty}\frac{N_{n,n}}{2^{n^2}}=0.$$

So the realizable dichotomies are a vanishing fraction of all $2^{n^2}$ subsets of $C_{(n,n)}$.

See [Growth of the number of linearly separable dichotomies for two equal periods](growth-of-the-number-of-dichotomies-for-two-equal-periods.md) for the growth of $N_{n,n}$ itself.

## Proof sketch

A pattern is a pair $(i,j)$ of cells, one of each module. A realizable dichotomy is determined by the number of its pairs with first cell $i$, for each $i$, and the number of its pairs with second cell $j$, for each $j$. Each of these $2n$ numbers lies in $\{0,\dots,n\}$, so $N_{n,n}\le(n+1)^{2n}$ and $N_{n,n}/2^{n^2}\le\bigl((n+1)^2/2^n\bigr)^n$, which tends to $0$.

## Sources

- M. Y. Yim, L. A. Sadun, I. R. Fiete, T. Taillefumier, "Place-cell capacity and volatility with grid-like inputs", eLife 10 (2021) e62702, Results, the paragraph after Equation (3), <https://doi.org/10.7554/eLife.62702>, PMCID PMC8294848.
