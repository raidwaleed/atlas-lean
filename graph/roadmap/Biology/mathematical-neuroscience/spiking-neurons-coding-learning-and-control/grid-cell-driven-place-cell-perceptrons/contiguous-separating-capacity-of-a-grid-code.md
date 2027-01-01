# Contiguous-separating capacity of a grid code

**Setting.** Discretize one-dimensional space into positions $j\in\mathbb Z$ and encode them with $M\ge1$ grid modules of integer periods $\lambda=(\lambda_1,\dots,\lambda_M)$, all at least $1$, as in the [modular grid code](grid-like-patterns-of-a-modular-grid-code.md). Let $J_\lambda=\operatorname{diag}(J_{\lambda_1},\dots,J_{\lambda_M})$ be the block-diagonal shift whose block $J_{\lambda_m}$ is the cyclic permutation matrix of order $\lambda_m$. The grid-cell activity matrix $A_\lambda$ has columns $c_j=J_\lambda^{\,j-1}c_1$, one per position, up to its period $L=\operatorname{lcm}(\lambda_1,\dots,\lambda_M)$; the first column $c_1$ is a grid-like pattern. The contiguous-separating capacity $l^*$ is the largest $l$ such that every dichotomy of every $l$ contiguous positions is linearly separable (realizable by a place-cell perceptron).

**Theorem.** $l^*=\operatorname{rank}A_\lambda$, and

$$\operatorname{rank}A_\lambda=\sum_{k=1}^{M}(-1)^{k-1}\sum_{S\subset\{\lambda_1,\dots,\lambda_M\},\ |S|=k}\gcd(S).$$

For pairwise coprime periods this equals $\sum_m\lambda_m-M+1$; for example periods $\{3,4\}$ code $L=12$ positions uniquely but give $l^*=6$.

For pairwise coprime periods, the contiguous-separating capacity is $1+\sum_m(\lambda_m-1)$, and the number of positions with distinct codes in one cycle is $\prod_m\lambda_m$.

The theorem in this form, with at least one module, is derived here.

## Remarks

Let $d\ge1$, and let positions be the points of $\mathbb Z^d$, where module $m$ has $\lambda_m^d$ cells, one for each class of positions modulo $\lambda_m$ in every coordinate, and the cell of the class of a position is active there. The activity matrix with one column for each position in $\{0,\dots,L-1\}^d$ then has the rank

$$\sum_{k=1}^{M}(-1)^{k-1}\sum_{S\subset\{\lambda_1,\dots,\lambda_M\},\ |S|=k}\gcd(S)^d.$$

This rank is the largest number of elements of a set of positions all of whose dichotomies are linearly separable. For $d\ge2$ a set of this many neighbouring positions need not have this property: for one module of period $2$ and $d=2$ the rank is $4$, and four consecutive positions in a row have only two distinct codes. This is derived here. It is not part of the theorem.

## Depends on

- [Grid-like patterns of a modular grid code](grid-like-patterns-of-a-modular-grid-code.md)
- [Linearly separable dichotomies of a modular grid code](linearly-separable-dichotomies-of-a-modular-grid-code.md)

## Expansion

Take zero threshold. Contiguous columns form a Krylov sequence $c_1,J_\lambda c_1,J_\lambda^2c_1,\dots$; the dimensions $d_k$ of their spans increase by exactly one per step until they stabilize at $r=\operatorname{rank}A_\lambda$. Hence any $l\le r$ contiguous columns are linearly independent and every dichotomy of them is realizable, while $l>r$ contiguous columns are dependent and some dichotomy is not. The rank formula is an inclusion–exclusion over the common sub-periods $\gcd(S)$ shared by groups of modules.

- Compare the statement with Propositions 9, 10 and 11 of the source.

## Sources

- M. Y. Yim, L. A. Sadun, I. R. Fiete, T. Taillefumier, "Place-cell capacity and volatility with grid-like inputs", eLife 10 (2021) e62702, Results (place-cell-separating capacity) and Appendix 3: Propositions 9, 10 and 11, Equations (64), (68) and (74), <https://doi.org/10.7554/eLife.62702>, PMCID PMC8294848.
