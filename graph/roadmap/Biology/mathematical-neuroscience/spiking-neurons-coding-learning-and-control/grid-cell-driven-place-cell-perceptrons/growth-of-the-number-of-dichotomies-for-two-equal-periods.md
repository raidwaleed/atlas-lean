# Growth of the number of linearly separable dichotomies for two equal periods

For a natural number $n$, let two grid modules both have period $n$, and let $C_{(n,n)}$ be the set of their [grid-like patterns](grid-like-patterns-of-a-modular-grid-code.md): the vectors $c\in\mathbb R^n\times\mathbb R^n$ whose entries lie in $\{0,1\}$ and sum to one over the cells of each of the two modules. Let $N_{n,n}$ be the number of [realizable dichotomies](linearly-separable-dichotomies-of-a-modular-grid-code.md) of $C_{(n,n)}$: the sets $\{c\in C_{(n,n)}:\ w^{\mathsf T}c>\theta\}$ with $w\in\mathbb R^n\times\mathbb R^n$ and $\theta\in\mathbb R$, the empty set and the whole of $C_{(n,n)}$ included. Here $w^{\mathsf T}c$ is the sum of the products of corresponding entries of $w$ and $c$. Then

$$\lim_{n\to\infty}N_{n,n}\,\frac{(2\log2)^{2n}}{(2n)!}=\frac{1}{\log2\,\sqrt{1-\log2}},$$

where $\log$ is the natural logarithm.

See [Number of linearly separable dichotomies of a two-module grid code](number-of-linearly-separable-dichotomies-of-a-two-module-grid-code.md) for a formula for $N_{n,n}$, and [Fraction of linearly separable dichotomies for two equal periods](fraction-of-linearly-separable-dichotomies-for-two-equal-periods.md) for the comparison with the number of all subsets.

## Sources

- M. Y. Yim, L. A. Sadun, I. R. Fiete, T. Taillefumier, "Place-cell capacity and volatility with grid-like inputs", eLife 10 (2021) e62702, Appendix 2, Equation (62), <https://doi.org/10.7554/eLife.62702>, PMCID PMC8294848.
