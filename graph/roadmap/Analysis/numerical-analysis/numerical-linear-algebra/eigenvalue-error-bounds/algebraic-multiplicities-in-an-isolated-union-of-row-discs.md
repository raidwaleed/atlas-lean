# Algebraic multiplicities in an isolated union of row discs

Let $A=(a_{ij})$ be an $n\times n$ complex matrix with $n\ge 1$. Its Gerschgorin row discs are

$$D_i=\left\{z\in\mathbb C: |z-a_{ii}|\le \sum_{j\ne i}|a_{ij}|\right\},\qquad 1\le i\le n.$$

For $I\subseteq\{1,\ldots,n\}$, suppose $U=\bigcup_{i\in I}D_i$ is disjoint from every $D_j$ with $j\notin I$. Then $U$ contains exactly $|I|$ eigenvalues of $A$, counted with algebraic multiplicity. The union need not be connected, and coincident discs count once for each selected index.

For $I=\varnothing$ the count is zero. If $I$ contains every index, the count is $n$. In particular, a single disc disjoint from all the others contains exactly one eigenvalue, counted with algebraic multiplicity.

## Depends on

None.

## Proof depends on

- [Gerschgorin discs along the diagonal homotopy](gerschgorin-discs-along-the-diagonal-homotopy.md)
- [Eigenvalue counts across separated disc groups](eigenvalue-counts-across-separated-disc-groups.md)
- [Gerschgorin's circle theorem](gerschgorin-circle-theorem.md)

## Related topics

- [Eigenvalues on the boundary of the Gershgorin region](../stationary-iterative-methods/taussky-boundary-theorem.md)

## Sources

- [Sources for the Gerschgorin disc count](README.md#sources-for-the-gerschgorin-disc-count)
- Y. Saad, [*Numerical Methods for Large Eigenvalue Problems*](https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf), revised edition, SIAM, 2011, §3.4, Theorem 3.12, p. 78, with its proof and the case of an isolated single disc after the proof, p. 79.
- C.-K. Li and F. Zhang, [*Eigenvalue Continuity and Geršgorin's Theorem*](https://doi.org/10.13001/ela.2019.5179), *Electronic Journal of Linear Algebra* 35 (2019), pp. 619–625, §4, Theorem 4 (2), pp. 622–623, the count for each connected component of the union of all discs, with Proposition 6 and its proof, pp. 623–624, comparing with the diagonal matrix $A(0)$, whose eigenvalues in a region are the diagonal entries there.
