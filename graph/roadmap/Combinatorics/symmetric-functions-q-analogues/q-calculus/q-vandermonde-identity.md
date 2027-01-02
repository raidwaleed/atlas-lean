# $q$-Vandermonde identity for Gaussian binomial coefficients

Let $R$ be a commutative semiring, let $Q \in R$, and let $m, n, k \ge 0$ be integers. Then the [Gaussian binomial coefficients](../gaussian-binomial-coefficients/gauss-binom.md) satisfy

$$\binom{m+n}{k}_Q = \sum_{j} Q^{(m-j)(k-j)} \binom{m}{j}_Q \binom{n}{k-j}_Q,$$

where $j$ runs over the integers with $\max(0, k-n) \le j \le \min(m, k)$. If $k > m + n$, there is no such $j$, and both sides are $0$.

## Expansion

Let first $Q = q$ be a prime power, in the natural numbers. Let $V$ be a vector space of dimension $m + n$ over a field with $q$ elements, and let $U$ be a subspace of dimension $m$. Sort the $k$-dimensional subspaces $W$ of $V$ by $j = \dim (W \cap U)$. There are $\binom{m}{j}_q$ choices for $A = W \cap U$ and $\binom{n}{k-j}_q$ choices for the image $B$ of $W$ in $V/U$. For given $A$ and $B$, the subspaces $W$ correspond to the complements of $U/A$ in the quotient by $A$ of the preimage of $B$, and there are $q^{(m-j)(k-j)}$ of these. So the identity holds for every prime power. Both sides are the values at $q$ of polynomials with natural-number coefficients, and two polynomials that agree at infinitely many numbers are equal. The identity of polynomials gives the identity for every $Q$ by evaluation. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Stanley's book for the $q$-analogue of Vandermonde's identity, compare the statement with it, the exponent of $Q$ included, and give the place.

## Depends on

- [Gaussian binomial coefficient](../gaussian-binomial-coefficients/gauss-binom.md)

## Proof depends on

- [Number of subspaces of a given dimension of a finite vector space](gaussian-binomials-count-subspaces.md)

## Sources

- R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012 (not read; unverified).
