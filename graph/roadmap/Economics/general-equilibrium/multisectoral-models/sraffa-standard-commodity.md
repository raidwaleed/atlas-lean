# Sraffa's standard commodity and the linear wage–profit relation

Consider $n \ge 1$ goods, each produced by one industry that makes no other good. Let $A$ be the $n \times n$ input matrix, where $A_{ij} \ge 0$ is the amount of good $i$ used per unit of good $j$, and let $\ell$ be the row vector of the amounts $\ell_j \ge 0$ of labour used per unit of good $j$, with $\ell \ne 0$. Suppose that $A$ is irreducible, that is, for all $i, j$ there is a path $i = i_0, i_1, \dots, i_k = j$ of length $k \ge 1$ with $A_{i_{t-1} i_t} > 0$ for every $t$, and that its spectral radius $\lambda$ satisfies $\lambda < 1$.

Then $\lambda > 0$, and there is a column vector $q$ with positive entries such that $Aq = \lambda q$ and $\ell q = 1$; it is called a *standard commodity*. Put $R = (1 - \lambda)/\lambda$. For every rate of profit $r$ with $0 \le r < R$ there is exactly one pair of a row vector $p \in \mathbb{R}^n$ of prices and a real wage rate $w$ such that

$$p = (1 + r)\, pA + w \ell \qquad \text{and} \qquad p(I - A)q = 1,$$

that is, wages are paid at the end of the period and the value of the net product of $q$ is the unit of account. In this pair all prices are positive, and

$$w = 1 - \frac{r}{R}.$$

## Expansion

Multiply the price equation by $q$ from the right. Since $Aq = \lambda q$ and $\ell q = 1$, it becomes $pq = (1 + r) \lambda\, pq + w$, and the choice of the unit of account gives $(1 - \lambda)\, pq = 1$; eliminating $pq$ gives the formula for $w$. For $r < R$ the matrix $(1 + r)A$ has spectral radius less than $1$, so $p = w \ell \sum_{k \ge 0} (1 + r)^k A^k$, and irreducibility makes every entry positive. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Sraffa's book for the standard commodity and for the linear relation between the wage and the rate of profits, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius.md)
- [Neumann series under a spectral radius below one](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/has-sum-pow-of-spectral-radius-lt-one.md)

## Sources

- P. Sraffa, *Production of Commodities by Means of Commodities: Prelude to a Critique of Economic Theory*, Cambridge University Press, 1960 (not read; unverified).
- H. D. Kurz and N. Salvadori, *Theory of Production: A Long-Period Analysis*, Cambridge University Press, 1995 (not read; unverified).
