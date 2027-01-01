# Filling fully heterochronous F matrices entry by entry

Fix an integer $n\ge2$, the number of leaves. Order the positions $(i,j)$ with $0\le j\le i$ lexicographically: row by row, and from left to right in each row. For $0\le M\le N$, a *partial filling* up to $(N,M)$ gives a nonnegative integer $f_{i,j}$ to each position up to $(N,M)$, itself included. An entry with a negative index is read as $0$. The filling is an *F-sequence* when the following conditions hold for the filled positions:

1. $f_{0,0}=2$; every diagonal entry satisfies $0 \lt f_{i,i}\le 2n-i-2$; and $f_{i,i}=f_{i-1,i-1}+1$ or $f_{i,i}=f_{i-1,i-1}-1$ if $i\ge 1$;
2. for $j\le i-2$, $L(i,j)\le f_{i,j}\le U(i,j)$ with

    $$L(i,j)=\max(f_{i,j-1},\ f_{i-1,j}-1,\ f_{i,j-1}+f_{i-1,j}-f_{i-1,j-1}-1),$$

    $$U(i,j)=\min(f_{i-1,j},\ f_{i,j-1}+f_{i-1,j}-f_{i-1,j-1});$$

3. for $i\ge 1$ and $j \lt i$, if $f_{i-1,j}=f_{i-1,i-1}$, then $f_{i,j}=f_{i-1,i-1}-1$.

The position after $(N,M)$ is $(N,M+1)$ if $M \lt N$, and $(N+1,0)$ if $M=N$. Every F-sequence up to $(N,M)$ whose next position lies in a row with number at most $2n-3$ extends to an F-sequence up to that next position: there is a nonnegative integer that can be put there.

Step by step, every F-sequence up to $(N,M)$ with $N\le 2n-3$ extends to a complete F matrix of a fully heterochronous ranked tree shape with $n$ leaves. So these F matrices can be filled in one pass without backtracking. This is not part of the formal statement.

See [F-matrix bijection for fully heterochronous ranked tree shapes](f-matrix-bijection-for-fully-heterochronous-ranked-tree-shapes.md) for the constraints on complete matrices, and [a partial F matrix for three leaves without completion](a-partial-f-matrix-for-three-leaves-without-completion.md) for condition 3.

## Remarks

By filling the matrices entry by entry the fully heterochronous ranked tree shapes with $n$ leaves can be enumerated or sampled by sequential choices of the entries, which defines probability models on these tree shapes. The $L_1$ and $L_2$ distances between the F matrices define distances between the tree shapes; see [F-matrix encoding and metrics on ranked tree shapes](../../../coalescent-theory/ranked-labeled-histories-of-coalescent-trees/f-matrix-distances-between-ranked-tree-shapes/f-matrix-encoding-and-metrics-on-ranked-tree-shapes.md). This is not part of the formal statement.

## Proof sketch

Let $(i,j)$ be the next position. If $j\le i-2$ and $f_{i-1,j}=f_{i-1,i-1}$, put $f_{i-1,i-1}-1$ there. If $j\le i-2$ and $f_{i-1,j}\ne f_{i-1,i-1}$, put either bound $L(i,j)$ or $U(i,j)$. If $j=i-1$, put $f_{i-1,i-1}-1$, as condition 3 asks. If $j=i$, move the last diagonal entry by $+1$ or $-1$ within the bounds of condition 1.

## Sources

- C. Jennings-Shaffer, Z. Chen, J. A. Palacios and F. A. Matsen IV, "Generalizing matrix representations to fully heterochronous ranked tree shapes", *Bulletin of Mathematical Biology* 88(5) (2026), 85, Proposition 1, <https://doi.org/10.1007/s11538-026-01632-4> (preprint arXiv:2510.27030).
