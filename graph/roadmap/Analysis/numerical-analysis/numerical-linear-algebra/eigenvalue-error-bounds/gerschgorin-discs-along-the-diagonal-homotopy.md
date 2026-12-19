# Gerschgorin discs along the diagonal homotopy

Let $A=(a_{ij})$ be an $n\times n$ complex matrix with $n\ge 1$. For $1\le i\le n$, write $r_i=\sum_{j\ne i}|a_{ij}|$ and let $D_i=\{z\in\mathbb C:|z-a_{ii}|\le r_i\}$ be its $i$th row disc.

For $0\le t\le 1$, let $A(t)$ keep the diagonal of $A$ and have off-diagonal entries $t a_{ij}$. Its $i$th row disc has center $a_{ii}$ and radius $t r_i$, so it lies in $D_i$. Every eigenvalue of $A(t)$ lies in $\bigcup_{i=1}^n D_i$.

Equivalently, $A(t)=A_0+t\,(A-A_0)$ with $A_0=\operatorname{diag}(a_{11},\ldots,a_{nn})$, so that $A(0)=A_0$ and $A(1)=A$. The $i$th row disc of $A(0)$ is the single point $a_{ii}$.

For $I\subseteq\{1,\ldots,n\}$, put

$$U=\bigcup_{i\in I}D_i,\qquad V=\bigcup_{j\notin I}D_j.$$

If both groups of indices are nonempty and $U\cap V=\varnothing$, there is an $\eta>0$ such that $|u-v|\ge\eta$ for all $u\in U$ and $v\in V$.

## Sources

- [Sources for the Gerschgorin disc count](README.md#sources-for-the-gerschgorin-disc-count)
- Y. Saad, [*Numerical Methods for Large Eigenvalue Problems*](https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf), revised edition, SIAM, 2011, §3.4, proof of Theorem 3.12, p. 79, the matrices $A(t)=D+tH$, $0\le t\le1$, with $D$ the diagonal and $H$ the off-diagonal part of $A$ (introduced in the proof of Theorem 3.11, p. 78), whose discs at $t=0$ have radius $0$ and centres $a_{ii}$.
- C.-K. Li and F. Zhang, [*Eigenvalue Continuity and Geršgorin's Theorem*](https://doi.org/10.13001/ela.2019.5179), *Electronic Journal of Linear Algebra* 35 (2019), pp. 619–625, §4, p. 623: in the proof of Proposition 6, for $0\le t\le1$ the $i$-th disc of $A(t)$ is contained in the $i$-th disc of $A$, both centred at $a_{ii}$; in the proof of Proposition 5, part (1) of Theorem 4 puts the eigenvalues of every $A(t)$ in the union of the discs of $A$.
