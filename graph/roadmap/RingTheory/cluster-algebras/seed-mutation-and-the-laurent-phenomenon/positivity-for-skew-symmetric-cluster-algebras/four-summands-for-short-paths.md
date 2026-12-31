# Four summands for paths of two or three edges

Let $\mathbb P$ be a [coefficient semifield](coefficient-semifields.md), $S=\mathbb Z_{\ge0}[\mathbb P]$, and consider a [seed pattern](patterns-and-the-coefficient-subalgebra-of-cluster-variables.md) of rank $N$ with skew-symmetrizable matrices. Write $\mathbf x_t=(x_{1;t},\ldots,x_{N;t})$ for the cluster at the vertex $t$ of the tree. Let $u$ be a cluster variable, let $t$ be a vertex, and choose $t_0$ minimizing the distance to $t$ among all vertices whose cluster contains $u$. Assume that the path from $t_0$ to $t$ has two or three edges. Write $d',d$ for its last two labels in that order, and choose $e\in\{1,\ldots,N\}$ distinct from $d'$ and $d$.

Let $z_d$ be the new entry at the place $d$ after the mutation at $t$ in direction $d$, let $w_e$ be the new entry at the place $e$ after mutating from $t$ first in direction $d$ and then in direction $e$, and put

$$
R=S[x_{f;t}^{\pm1}:1\le f\le N,\ f\notin\{d,e\}].
$$

1. If the path has two edges, then $u\in R[z_d,x_{e;t}]$.
2. If the path has three edges and its first label is not $d$ or $e$, then $u\in R[z_d,x_{e;t}]$.
3. If the path has three edges and its first label is $e$, then $u=A+B$ with $A\in R[z_d,w_e]$ and $B\in R[z_d,x_{e;t}]$.
4. If the path has three edges and its first label is $d$, then $u=B+C$ with $B\in R[z_d,x_{e;t}]$ and $C\in R[x_{d;t},x_{e;t}]$.

Here brackets over $R$ allow finite sums of products with coefficients in $R$ and only nonnegative powers of the two displayed entries. So in all cases $u=A+B+C+D$ as in [four summands in neighboring clusters](four-neighboring-expansions.md), with $D=0$.

## Depends on

- [Coefficient semifields and geometric type](coefficient-semifields.md)
- [Patterns and the coefficient subalgebra of cluster variables](patterns-and-the-coefficient-subalgebra-of-cluster-variables.md)
- [Laurent polynomials in the initial cluster](../laurent-subalgebra.md), for the powers allowed in directions other than $d,e$.

## Proof depends on

- [Two successive mutations compared with one](two-mutations-compared-with-one.md), for three edges

## Expansion

Compare these cases with the first cases of the induction in the cited article.

## Sources

- Kyungyong Lee and Ralf Schiffler, *Positivity for cluster algebras*, *Annals of Mathematics* (2) **182** (2015), no. 1, 73–125, doi:10.4007/annals.2015.182.1.2, in the numbering of arXiv:1306.2415v3, Theorem 4.1, pp. 14–15, and §5, p. 16 (not read; unverified): background, for the four summands and the induction on the length of the path.
- The statement in this form and its proof are derived here.
