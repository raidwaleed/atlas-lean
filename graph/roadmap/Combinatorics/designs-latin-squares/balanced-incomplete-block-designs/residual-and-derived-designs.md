# Residual and derived designs of a symmetric design

Let $B_1, \dots, B_v$ be the blocks of a symmetric $2$-$(v, k, \lambda)$ design on a set $X$ of $v$ points, that is, a [$2$-design](two-design.md) with as many blocks as points; so $2 \le k < v$ and $\lambda \ge 1$. Fix an index $s$ and put $B = B_s$.

- The *derived design* at $B_s$ has the point set $B$, with $k$ points, and the $v - 1$ blocks $B \cap B_i$ for $i \ne s$. Each of these blocks has $\lambda$ points, and each pair of distinct points of $B$ lies in exactly $\lambda - 1$ of them.
- The *residual design* at $B_s$ has the point set $X \setminus B$, with $v - k$ points, and the $v - 1$ blocks $B_i \setminus B$ for $i \ne s$. Each of these blocks has $k - \lambda$ points, and each pair of distinct points of $X \setminus B$ lies in exactly $\lambda$ of them.

Blocks are counted by their index, so equal sets may occur several times. The derived design is a $2$-$(k, \lambda, \lambda - 1)$ design if $\lambda \ge 2$, and the residual design is a $2$-$(v - k, k - \lambda, \lambda)$ design if $k - \lambda \ge 2$.

## Expansion

Two blocks with different indices of a symmetric design have exactly $\lambda$ points in common. This gives the block sizes $\lambda$ and $k - \lambda$. A pair of distinct points of $B$ lies in $\lambda$ blocks of the design, and one of them is $B_s$. A pair of distinct points outside $B$ lies in $\lambda$ blocks, and $B_s$ is not one of them. For the last sentence of the statement one also needs $\lambda < k$, and $k - \lambda < v - k$ if $k - \lambda \ge 2$; both follow from $\lambda (v - 1) = k (k - 1)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Stinson for the residual and the derived design of a symmetric design, compare the statement and the conditions on the parameters with it and give the place.

## Depends on

- [Balanced incomplete block designs](two-design.md)

## Proof depends on

- [Block intersections in symmetric designs](symmetric-designs-blocks-meet-in-lambda-points.md)
- [Parameter relations](parameter-relations.md)

## Sources

- D. R. Stinson, *Combinatorial Designs: Constructions and Analysis*, Springer, 2004 (not read; unverified).
- J. H. van Lint and R. M. Wilson, *A Course in Combinatorics*, 2nd ed., Cambridge University Press, 2001 (not read; unverified).
