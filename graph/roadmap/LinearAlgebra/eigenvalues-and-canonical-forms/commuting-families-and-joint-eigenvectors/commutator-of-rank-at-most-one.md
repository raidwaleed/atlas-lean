# Simultaneous triangularisation over an algebraically closed field of two matrices with a commutator of rank at most one

Let $K$ be an algebraically closed field, let $n \ge 1$, and let $A$ and $B$ be $n \times n$ matrices over $K$ such that the matrix $AB - BA$ has rank at most $1$. Then there is an invertible $n \times n$ matrix $P$ over $K$ such that $P^{-1} A P$ and $P^{-1} B P$ are both upper triangular.

## Expansion

One uses induction on $n$; for $n = 1$ there is nothing to prove. Let $n \ge 2$ and $C = AB - BA$. It is enough to find a subspace $W$ of $V = K^n$ with $0 \ne W \ne V$ that is invariant under $A$ and $B$: the commutators of the maps that $A$ and $B$ induce on $W$ and on $V / W$ have again rank at most $1$, and triangular forms on $W$ and on $V/W$ give one on $V$. Subtracting from $A$ a multiple of the identity matrix by an eigenvalue does not change $C$, so one can assume that $A$ is singular. If $A = 0$, the line spanned by an eigenvector of $B$ is such a subspace. Let $A \ne 0$. If the kernel of $A$ is contained in the kernel of $C$, then for $x$ with $Ax = 0$ one has $ABx = BAx + Cx = 0$, so the kernel of $A$ is invariant under $B$, and one takes it as $W$. Otherwise there is an $x$ with $Ax = 0$ and $Cx \ne 0$. Then $Cx = ABx$, so the image of $C$, which is spanned by $Cx$, is contained in the image of $A$. For every $y$ the vector $BAy = ABy - Cy$ lies in the image of $A$. So the image of $A$ is invariant under $B$, and since $A$ is singular and not zero, one takes it as $W$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the articles of Laffey and of Guralnick for the theorem on pairs of matrices with a commutator of rank one, compare the statement and the assumption on the field with them and give the places.

## Depends on

- [Rank of a matrix](../../matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)
- [Inverse of a square matrix](../../matrix-algebra/invertible-matrices/inv.md)

## Proof depends on

- [Existence of an eigenvalue over an algebraically closed field](../canonical-and-normal-forms-of-matrices/existence-of-eigenvalues/exists-eigenvalue.md)
- [Invariant subspace of a linear operator](../../linear-maps-and-duality/invariant-subspace.md)
- [Restriction to an invariant subspace](../../linear-maps-and-duality/restriction-to-an-invariant-subspace.md)

## Related topics

- [A common triangularizing basis for two commuting operators](simultaneous-triangularization/exists-basis-is-upper-triangular.md)

## Sources

- T. J. Laffey, "Simultaneous triangularization of matrices—low rank cases and the nonderogatory case", *Linear and Multilinear Algebra* 6 (1978), 269–305 (not read; unverified).
- R. M. Guralnick, "A note on pairs of matrices with rank one commutator", *Linear and Multilinear Algebra* 8 (1979), 97–99 (not read; unverified).
