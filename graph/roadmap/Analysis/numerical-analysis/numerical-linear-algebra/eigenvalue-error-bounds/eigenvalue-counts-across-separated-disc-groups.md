# Eigenvalue counts across separated disc groups

Let $A$ be an $n\times n$ complex matrix with $n\ge 1$. Use the [diagonal homotopy](gerschgorin-discs-along-the-diagonal-homotopy.md) $A(t)$, $0\le t\le 1$, and split the original row discs into two nonempty groups indexed by $I\subseteq\{1,\ldots,n\}$ and its complement. Write $U$ and $V$ for their respective unions. Suppose $|u-v|\ge\eta$ for all $u\in U$ and $v\in V$, where $\eta>0$.

Let $N(t)$ count the eigenvalues of $A(t)$ in the fixed set $U$, with algebraic multiplicity. For $s,t\in[0,1]$, suppose the eigenvalues of $A(s)$ and $A(t)$, listed with those multiplicities, can be paired so that each pair is at distance strictly less than $\eta$. Then $N(s)=N(t)$.

The count $N$ is locally constant on $[0,1]$. At the diagonal matrix $A(0)$ it is $N(0)=|I|$, counting the diagonal entries by index even when some coincide.

If $U\cap V=\varnothing$, such an $\eta$ exists, and so $N(t)$ is the same for every $t\in[0,1]$. The same holds when one of the two groups is empty: for $I=\varnothing$ the set $U$ is empty and the count is $0$, and for $I=\{1,\ldots,n\}$ the set $V$ is empty and the count is $n$ for every $t$, since every eigenvalue of $A(t)$ lies in the union of the original row discs.

## Depends on

- [Gerschgorin discs along the diagonal homotopy](gerschgorin-discs-along-the-diagonal-homotopy.md)

## Proof depends on

- [Eigenvalue multisets depend continuously on the matrix](eigenvalue-multisets-depend-continuously-on-the-matrix.md)
- [Matched lists keep their count in each of two separated sets](matched-lists-keep-their-count-in-separated-sets.md): gives the local constancy, applied to $U$ and $V$ with $0<2\varepsilon<\eta$.
- Two disjoint nonempty compact subsets of $\mathbb C$ are at positive distance, and a continuous map on the compact interval $[0,1]$ is uniformly continuous.
- The eigenvalues of a diagonal matrix, counted with algebraic multiplicity, are its diagonal entries.

## Sources

- [Sources for the Gerschgorin disc count](README.md#sources-for-the-gerschgorin-disc-count)
- Y. Saad, [*Numerical Methods for Large Eigenvalue Problems*](https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf), revised edition, SIAM, 2011, §3.4, proof of Theorem 3.12, p. 79, the continuity argument along $A(t)=D+tH$, $0\le t\le1$: if $m$ discs of $A$ have a union disjoint from the remaining discs, then for every $t$ the discs of $A(t)$ with the same indices together hold $m$ eigenvalues.
- C.-K. Li and F. Zhang, [*Eigenvalue Continuity and Geršgorin's Theorem*](https://doi.org/10.13001/ela.2019.5179), *Electronic Journal of Linear Algebra* 35 (2019), pp. 619–625, §4, Proposition 6, p. 623, with its proof, pp. 623–624: for each connected component of the union of the discs of $A$, the number of eigenvalues of $A(t)$ in it does not depend on $t\in[0,1]$; the proof combines matching continuity of the eigenvalues, uniform continuity on $[0,1]$ and a partition of $[0,1]$ into short subintervals.
