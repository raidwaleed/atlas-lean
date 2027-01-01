# Conditional negative semidefiniteness of Euclidean distance matrices

Let $D=(d_{ij})$ be a real $n\times n$ matrix with $d_{ij}=d_{ji}$ and $d_{ii}=0$ for all $i,j$. Then $D$ is [conditionally negative semidefinite](../../../Biology/population-structure/f-statistics/inner-product-geometry-and-realizability-of-f-st/is-cond-neg-semidef.md), that is,

$$
u^{\mathsf T}Du\le0\qquad\text{for every }u\in\mathbb R^n\text{ with }u_1+\dots+u_n=0,
$$

if and only if there are points $x_1,\dots,x_n\in\mathbb R^n$ with $d_{ij}=\lVert x_i-x_j\rVert^2$ for all $i,j$.

## Remarks

See [Schoenberg's Euclidean distance matrix theorem](schoenberg-euclidean-distance-matrix-theorem.md) for the criterion with the doubly centered Gram matrix $G$, where $n\ge1$. By item 2 there, a matrix $D$ that has such points in some $\mathbb R^r$ has them in dimension at most $n-1$, hence also in $\mathbb R^n$. So $D$ is a Euclidean distance matrix in some dimension if and only if it is conditionally negative semidefinite. The two criteria are equivalent because $G$ vanishes on $\mathbf 1$ and $u^{\mathsf T}Gu=-\frac12u^{\mathsf T}Du$ when $u_1+\dots+u_n=0$. This is not part of the formal statement.

## Sources

- I. J. Schoenberg, *Remarks to Maurice Frechet's Article "Sur La Definition Axiomatique D'Une Classe D'Espace Distances Vectoriellement Applicable Sur L'Espace De Hilbert"*, The Annals of Mathematics 36 (1935), no. 3, 724–732. <https://doi.org/10.2307/1968654> (not read; unverified).
