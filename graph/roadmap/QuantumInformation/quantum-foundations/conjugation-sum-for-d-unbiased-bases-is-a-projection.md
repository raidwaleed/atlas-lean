# For d mutually unbiased bases, conjugation by the remaining space is a projection

Let $d\ge2$. Write $\mathcal H_d$ for the real vector space of Hermitian $d\times d$ complex matrices, with the inner product $\langle X,Y\rangle=\operatorname{tr}(XY)$, and $M_d$ for all complex $d\times d$ matrices, with $\langle X,Y\rangle=\operatorname{tr}(X^*Y)$. For an orthonormal basis $B$ of $\mathbb C^d$ put $D_B=\operatorname{span}_{\mathbb R}\{uu^*:u\in B\}$ and $W_B=\{X\in D_B:\operatorname{tr}X=0\}$. Two orthonormal bases $B,B'$ are mutually unbiased if $|\langle u,v\rangle|^2=1/d$ for all $u\in B$, $v\in B'$.

Let $B_1,\dots,B_d$ be pairwise mutually unbiased bases of $\mathbb C^d$, let $\mathcal W\subseteq\mathcal H_d$ be the orthogonal complement of $W_{B_1}\oplus\dots\oplus W_{B_d}$, of dimension $d$ by the page on [traceless diagonal spaces](traceless-diagonal-spaces-of-unbiased-bases-are-orthogonal.md), and let $a_1,\dots,a_d$ be an orthonormal basis of $\mathcal W$. Then for every $Y\in M_d$

$$
\sum_{j=1}^da_jYa_j=\sum_{j=1}^d\operatorname{tr}(a_jY)\,a_j ,
$$

the orthogonal projection of $Y$ onto the complex span of $\mathcal W$ in $M_d$. In particular $\sum_ja_jYa_j=Y$ for $Y\in\mathcal W$, and $\sum_ja_j^2=I$.

The number $d$ of the bases matters: for fewer bases the two sides differ in general.

## Depends on

- [The traceless diagonal spaces of mutually unbiased bases are orthogonal](traceless-diagonal-spaces-of-unbiased-bases-are-orthogonal.md)

## Proof depends on

- [The traceless diagonal spaces of mutually unbiased bases are orthogonal](traceless-diagonal-spaces-of-unbiased-bases-are-orthogonal.md)

## Expansion

Find a place in the literature for the statement, and cite it with an exact locator.

## Sources

- The statement and its proof are derived here.
