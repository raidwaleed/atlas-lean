# The kernel of the complex-to-species rate matrix of the n-site phosphorylation system

Fix the [n-site phosphorylation network](n-site-phosphorylation-network.md), with positive integer $n$ and strictly positive rates, its complex numbering and its [complex-to-species rate matrix](n-site-phosphorylation-sigma-matrix.md) $\Sigma_n$. For $1\le j\le n$ write $k_{\mathrm{on}},k_{\mathrm{off}},k_{\mathrm{cat}},l_{\mathrm{on}},l_{\mathrm{off}},l_{\mathrm{cat}}$ for the six rates with index $i=j-1$, and let $w^j\in\mathbb R^{4n+2}$ have the entries

$$
w^j_j=\frac{(k_{\mathrm{off}}+k_{\mathrm{cat}})\,l_{\mathrm{cat}}}{k_{\mathrm{on}}\,k_{\mathrm{cat}}},\qquad
w^j_{n+j+1}=\frac{l_{\mathrm{cat}}}{k_{\mathrm{cat}}},\qquad
w^j_{2n+j+2}=\frac{l_{\mathrm{off}}+l_{\mathrm{cat}}}{l_{\mathrm{on}}},\qquad
w^j_{3n+j+2}=1,
$$

and $0$ at all other complexes. So $w^j$ has positive entries exactly on the [block](n-site-phosphorylation-complex-partition.md) $I_j$.

1. The vectors $w^1,\dots,w^n,e_{n+1},e_{2n+2}$ form a basis of $\ker\Sigma_n$. So $\ker\Sigma_n$ has dimension $n+2$, and $\Sigma_n$ has rank $3n$.
2. Let $w\in\mathbb R^{4n+2}$ have $\Sigma_n'w=0$, for the matrix $\Sigma_n'$ of the page on [reduced matrices](n-site-phosphorylation-reduced-matrices.md), with $w$ read without its entries at $n+1$ and $2n+2$. Then $w$, with any entries at $n+1$ and $2n+2$, lies in $\ker\Sigma_n$.

Here $e_a$ is the canonical basis vector at the complex $a$; the columns $n+1$ and $2n+2$ of $\Sigma_n$ are zero, as no reaction starts at $S_n+E$ or $S_0+F$.

## Depends on

- [The n-site phosphorylation network](n-site-phosphorylation-network.md)
- [Complex-to-species rate matrix of the n-site phosphorylation system](n-site-phosphorylation-sigma-matrix.md)
- [Reduced matrices for the n-site phosphorylation system](n-site-phosphorylation-reduced-matrices.md), for item 2
- [Complex blocks for the n-site phosphorylation system](n-site-phosphorylation-complex-partition.md)

## Proof depends on

- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md), for the rank of $\Sigma_n$

## Expansion

Compare the kernel with Section 4 of the article cited below.

## Sources

- M. Pérez Millán, A. Dickenstein, A. Shiu and C. Conradi, Chemical reaction systems with toric steady states, Bull. Math. Biol. 74 (2012), 1027–1065, <https://doi.org/10.1007/s11538-011-9685-x>, Section 4 (not read; unverified): background, for the kernel of this matrix.
- The statement in this form and its proof are derived here.
