# Gnedenko-Kolmogorov convergence criterion with unit truncation

For each $n\ge 1$, let $X_{n,1},\dots,X_{n,k_n}$ be row-wise independent
real random variables forming a uniformly asymptotically negligible array, and
let $\mu$ be the infinitely divisible law with Lévy-Khintchine triplet
$(b,\sigma^2,\nu)$ with respect to the truncation level $1$, where
$\nu(\{-1,1\})=0$.

Then there exist deterministic constants $a_n$ such that
$\sum_{k=1}^{k_n}X_{n,k}-a_n$ converges in distribution to $\mu$ if and only
if both of the following conditions hold:

1. For every $x>0$ with $\nu(\{-x,x\})=0$,

$$
\sum_{k=1}^{k_n}P(X_{n,k}>x)\to\nu((x,\infty)),\qquad
\sum_{k=1}^{k_n}P(X_{n,k}<-x)\to\nu((-\infty,-x)).
$$

2. Setting $Y_{n,k}^{\varepsilon}=X_{n,k}\mathbf 1\{|X_{n,k}|\le\varepsilon\}$,

$$
\lim_{\varepsilon\downarrow 0}\limsup_{n\to\infty}
\sum_{k=1}^{k_n}\operatorname{Var}\bigl(Y_{n,k}^{\varepsilon}\bigr)
=\lim_{\varepsilon\downarrow 0}\liminf_{n\to\infty}
\sum_{k=1}^{k_n}\operatorname{Var}\bigl(Y_{n,k}^{\varepsilon}\bigr)
=\sigma^2.
$$

In that case one may take
$a_n=\sum_{k=1}^{k_n}E\bigl[X_{n,k}\mathbf 1\{|X_{n,k}|\le 1\}\bigr]-b$.

## Depends on

- [Lévy–Khintchin representation on the real line](../levy-khintchin.md)
- [Khintchine's theorem on limits of infinitesimal triangular arrays](khintchine-limits-of-infinitesimal-arrays.md)
- [Centered accompanying-law approximation for infinitesimal arrays](gnedenko-kolmogorov-centered-accompanying-law.md)

## Proof depends on

- [Lévy–Khintchin representation on the real line](../levy-khintchin.md)
- [Uniqueness of the Lévy–Khintchin triple](../uniqueness-of-the-levy-khintchin-triple.md)
- [Khintchine's theorem on limits of infinitesimal triangular arrays](khintchine-limits-of-infinitesimal-arrays.md)
- [Centered accompanying-law approximation for infinitesimal arrays](gnedenko-kolmogorov-centered-accompanying-law.md)

## Sources

- V. V. Petrov, Sums of Independent Random Variables, Ergebnisse der Mathematik
  und ihrer Grenzgebiete 82, Springer (1975), Chapter IV,
  <https://doi.org/10.1007/978-3-642-65809-9>
- O. Kallenberg, Foundations of Modern Probability, 3rd ed., Probability Theory
  and Stochastic Modelling 99, Springer (2021), Chapter 8,
  <https://doi.org/10.1007/978-3-030-61871-1>
