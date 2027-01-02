# Number of subspaces of a given dimension of a finite vector space

Let $q$ be a prime power, let $\mathbb F_q$ be a field with $q$ elements, and let $V$ be a vector space over $\mathbb F_q$ of finite dimension $n \ge 0$. For every integer $k \ge 0$, the number of $k$-dimensional subspaces of $V$ is the [Gaussian binomial coefficient](../gaussian-binomial-coefficients/gauss-binom.md) $\binom{n}{k}_q$, computed in the natural numbers.

## Expansion

For $k \le n$, count the ordered linearly independent $k$-tuples of vectors of $V$ in two ways. Choosing the vectors one after the other gives $\prod_{i=0}^{k-1}(q^n - q^i)$ tuples. Each $k$-dimensional subspace is spanned by $\prod_{i=0}^{k-1}(q^k - q^i)$ of them, and each tuple spans one such subspace. So the number of these subspaces is

$$\prod_{i=0}^{k-1} \frac{q^n - q^i}{q^k - q^i} = \prod_{i=0}^{k-1} \frac{q^{n-i} - 1}{q^{k-i} - 1},$$

where the empty product, for $k = 0$, is $1$, and the product formula for Gaussian binomial coefficients identifies it with $\binom{n}{k}_q$. For $k > n$ both numbers are $0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Stanley's book for the number of subspaces of a given dimension of a finite vector space, compare the statement with it and give the place.

## Depends on

- [Gaussian binomial coefficient](../gaussian-binomial-coefficients/gauss-binom.md)

## Proof depends on

- [Product formula for Gaussian binomial coefficients](../gaussian-binomial-coefficients/gauss-binom-mul-q-poch-fin-mul-q-poch-fi.md)
- [Gaussian binomial coefficients vanish when $k > M$](../gaussian-binomial-coefficients/gauss-binom-eq-zero-of-lt.md)

## Sources

- R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012 (not read; unverified).
