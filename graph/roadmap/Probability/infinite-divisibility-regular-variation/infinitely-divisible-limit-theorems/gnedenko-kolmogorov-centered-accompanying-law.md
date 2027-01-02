# Centered accompanying-law approximation for infinitesimal arrays

For each $n\ge 1$, let $X_{n,1},\dots,X_{n,k_n}$ be row-wise independent
real random variables forming a uniformly asymptotically negligible array.
Define the truncated means $\beta_{n,k}=E[X_{n,k}\mathbf 1\{|X_{n,k}|\le 1\}]$,
the centered variables $\bar X_{n,k}=X_{n,k}-\beta_{n,k}$, and their
characteristic functions $\bar\phi_{n,k}(t)=E[e^{it\bar X_{n,k}}]$.

1. The truncated means vanish uniformly: $\max_{1\le k\le k_n}|\beta_{n,k}|\to 0$
   as $n\to\infty$.
2. For every fixed $t\in\mathbb R$,
   $\max_{1\le k\le k_n}|\bar\phi_{n,k}(t)-1|\to 0$.
3. Along any subsequence where $\sum_{k=1}^{k_n}|\bar\phi_{n,k}(t)-1|$ remains
   bounded, one has $\sum_{k=1}^{k_n}|\bar\phi_{n,k}(t)-1|^2\to 0$, and the
   characteristic function of $\sum_k \bar X_{n,k}$ is asymptotically equivalent
   to the accompanying compound Poisson characteristic function:

$$
\left|\prod_{k=1}^{k_n}\bar\phi_{n,k}(t)
-\exp\!\left(\sum_{k=1}^{k_n}\bigl(\bar\phi_{n,k}(t)-1\bigr)\right)\right|
\le \sum_{k=1}^{k_n}|\bar\phi_{n,k}(t)-1|^2
\longrightarrow 0
$$

once $\max_k|\bar\phi_{n,k}(t)-1|\le 1$, using $|1+z-e^z|\le |z|^2$ for
$|z|\le 1$ and the telescoping inequality for factors of modulus at most $1$.

## Depends on

- [Khintchine's theorem on limits of infinitesimal triangular arrays](khintchine-limits-of-infinitesimal-arrays.md)

## Proof depends on

- [Khintchine's theorem on limits of infinitesimal triangular arrays](khintchine-limits-of-infinitesimal-arrays.md)

## Sources

- V. V. Petrov, Sums of Independent Random Variables, Ergebnisse der Mathematik
  und ihrer Grenzgebiete 82, Springer (1975), Chapter IV,
  <https://doi.org/10.1007/978-3-642-65809-9>
- The explicit factor-comparison bound in item 3 is derived here as background
  for the unit-truncation criterion.
