# The eigenmatrices of a symmetric association scheme and their orthogonality relations

Let $R_0, \dots, R_d$ be a [symmetric association scheme](bose-mesner-algebra-idempotents.md) on a finite nonempty set $X$ with $n$ elements, where $R_0$ is the diagonal. Let $A_0, \dots, A_d$ be the $0$-$1$ matrices of the relations, and let $E_0, \dots, E_d$ be the primitive idempotents of its Bose–Mesner algebra, in a fixed order with $E_0 = \frac{1}{n} J$, where $J$ is the matrix with all entries $1$. The *eigenmatrices* of the scheme are the real matrices $P = (P_{ij})$ and $Q = (Q_{ij})$ with rows and columns indexed by $0, \dots, d$ that are determined by

$$A_j = \sum_{i=0}^{d} P_{ij} E_i, \qquad E_j = \frac{1}{n} \sum_{i=0}^{d} Q_{ij} A_i \qquad (0 \le j \le d).$$

Let $k_j \ge 1$ be the valency of $R_j$, the number of $y \in X$ with $(x, y) \in R_j$, which is the same for every $x \in X$, and let $m_i \ge 1$ be the rank of $E_i$. Then $P Q = Q P = n I$, and for all $i, j$ in $\{0, \dots, d\}$

$$\frac{Q_{ij}}{m_j} = \frac{P_{ji}}{k_i}, \qquad \sum_{l=0}^{d} m_l \, P_{li} P_{lj} = \begin{cases} n \, k_i & \text{if } i = j, \\ 0 & \text{if } i \ne j, \end{cases} \qquad \sum_{l=0}^{d} \frac{P_{il} P_{jl}}{k_l} = \begin{cases} n / m_i & \text{if } i = j, \\ 0 & \text{if } i \ne j. \end{cases}$$

## Expansion

The two families are bases of the Bose–Mesner algebra, and $P$ and $\frac{1}{n} Q$ are the two matrices of the change of basis, so they are inverse to each other. The trace of $A_i A_j$ is the number of pairs in $R_i \cap R_j$, so it is $n k_i$ for $i = j$ and $0$ otherwise. In terms of the idempotents, $A_i A_j = \sum_l P_{li} P_{lj} E_l$ has the trace $\sum_l m_l P_{li} P_{lj}$. This gives the first orthogonality relation. The trace of $A_i E_j$ is $P_{ji} m_j$, and it is also $\frac{1}{n} Q_{ij} \cdot n k_i = Q_{ij} k_i$. This gives the relation between $Q$ and $P$, and with it the equation $P Q = n I$ becomes the second orthogonality relation. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the thesis of Delsarte for the eigenmatrices of an association scheme and their orthogonality relations, compare the convention for rows and columns with the statement and give the place.

## Depends on

- [The Bose–Mesner algebra of a symmetric association scheme and its primitive idempotents](bose-mesner-algebra-idempotents.md)
- [Rank of a matrix](../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)

## Proof depends on

- [The Bose–Mesner algebra of a symmetric association scheme and its primitive idempotents](bose-mesner-algebra-idempotents.md)

## Sources

- P. Delsarte, "An algebraic approach to the association schemes of coding theory", *Philips Research Reports Supplements* 10 (1973) (not read; unverified).
- E. Bannai and T. Ito, *Algebraic Combinatorics I: Association Schemes*, Benjamin/Cummings, 1984 (not read; unverified).
