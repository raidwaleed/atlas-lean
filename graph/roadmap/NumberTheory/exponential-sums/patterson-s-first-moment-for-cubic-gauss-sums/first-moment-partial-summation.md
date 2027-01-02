# Partial summation of the norms of primary Eisenstein primes

Let the sum run over the [primary prime elements](counting-primary-eisenstein-primes.md) $p$ of $\mathbb Z[\omega]$, $\omega=e^{2\pi i/3}$, and let $N(p)=|p|^2$. Then

$$
\sum_{\substack{p\ \mathrm{primary\ prime}\\ N(p)\le X}}N(p)^{-1/6}=\Bigl(\frac65+o(1)\Bigr)\frac{X^{5/6}}{\log X}\qquad(X\to\infty).
$$

## Depends on

- [Counting primary Eisenstein primes](counting-primary-eisenstein-primes.md)

## Proof depends on

- [Counting primary Eisenstein primes](counting-primary-eisenstein-primes.md)
- [Converting a weighted sum to an integral of partial sums](../../arithmetic-functions/abel-summation-with-a-differentiable-weight/converting-a-weighted-sum-to-an-integral-of-part.md)

## Expansion

A good expansion states the general fact behind this: if the number of terms with norm at most $t$ is asymptotic to $t/\log t$, then for $0<a<1$ the sum of $N^{-a}$ over the terms with $N\le X$ is asymptotic to $\frac1{1-a}\,X^{1-a}/\log X$. The case $a=1/6$ gives the factor $6/5$.

## Sources

- The main result is derived here.
