# Approximation of real orthogonal matrices by rational orthogonal matrices

Let $n \ge 1$ be an integer. Let $Q = (q_{ij})$ be a real $n \times n$ matrix with $Q^{\mathsf T} Q = I$, and let $\varepsilon > 0$. Then there is an $n \times n$ matrix $R = (r_{ij})$ with rational entries such that $R^{\mathsf T} R = I$ and $|q_{ij} - r_{ij}| < \varepsilon$ for all $i$ and $j$.

So the orthogonal matrices with rational entries are dense in the group of all real orthogonal $n \times n$ matrices, with the topology given by the entries.

## Expansion

First one finds a diagonal matrix $D$ with diagonal entries $1$ or $-1$ such that $DQ$ does not have the eigenvalue $-1$. For this consider $\det(X + Q)$ for a diagonal matrix $X$ with the entries $x_1, \dots, x_n$. It is a polynomial of degree at most $1$ in each variable, and the coefficient of $x_1 \cdots x_n$ is $1$. Such a polynomial is different from $0$ for at least one choice of the values $x_i$ in $\{1, -1\}$. So there is a matrix $D$ of the stated kind with $\det(D + Q) \ne 0$, and since $D^2 = I$, also $\det(I + DQ) \ne 0$. By Cayley's parametrisation $DQ = (I - S)(I + S)^{-1}$ with a skew-symmetric real matrix $S$. The right-hand side depends continuously on $S$, and there are skew-symmetric matrices $S'$ with rational entries that are as near to $S$ as one likes. Then $R = D(I - S')(I + S')^{-1}$ has rational entries, it is orthogonal, and it is near to $Q$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Liebeck and Osborne for the description of the rational orthogonal matrices by Cayley's formula and for their density, compare the statement with it and give the place.

## Depends on

- [Five equivalent conditions for a real matrix to be orthogonal](../../../../GroupTheory/linear-groups/orthogonal-and-unitary-groups/plane-symmetry-groups/criteria-for-a-real-orthogonal-matrix.md), for orthogonal matrices

## Proof depends on

- [Cayley's parametrisation of real orthogonal matrices without the eigenvalue $-1$](cayley-parametrisation.md)

## Sources

- Hans Liebeck and Anthony Osborne, *The generation of all rational orthogonal matrices*, The American Mathematical Monthly 98 (1991), 131–133 (not read; unverified).
