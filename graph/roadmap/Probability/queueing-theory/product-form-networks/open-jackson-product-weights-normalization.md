# Normalization of the Jackson product weights

Given an open Jackson network with single servers and a traffic solution $\Lambda$ with $0\le\Lambda_i<\mu_i$ for every station $i$, put $\rho_i=\Lambda_i/\mu_i$ and let $\pi$ be the Jackson product weights on $S=\mathbb Z_{\ge0}^N$,

$$
\pi(n)=\prod_{i=1}^N (1-\rho_i)\rho_i^{n_i}\qquad(n\in S).
$$

Then $\pi(n)\ge0$ for every $n\in S$, and the family $(\pi(n))_{n\in S}$ is summable with

$$
\sum_{n\in S}\pi(n)=1.
$$

So $\pi$ is a probability distribution on $S$.

## Depends on

- [Product weights for an open Jackson network](open-jackson-product-weights.md)

## Proof depends on

- [Product weights for an open Jackson network](open-jackson-product-weights.md): the weights are $\pi(n)=\prod_{i=1}^Nf_i(n_i)$ with $f_i(k)=(1-\rho_i)\rho_i^k$ on $S=\mathbb Z_{\ge0}^N$, the functions from the $N$ stations to $\mathbb Z_{\ge0}$, and $\rho_i^0=1$ also when $\rho_i=0$.
- [Geometric number of trials](../../distributions/discrete/geometric-distribution/geometric-trials-pmf.md): with success parameter $p=1-\rho_i$, the trial mass is $0$ at $d=0$ and $p(1-p)^{d-1}$ at $d\ge1$, so $f_i(k)$ is the mass at $d=k+1$.
- [Normalization of the geometric law](../../distributions/discrete/geometric-distribution/has-sum-geometric-trials-pmf.md): for $0<p\le1$ the trial masses over $d\ge0$ sum to $1$.
- [Sum of a series after removing its initial terms](../../../Topology/infinite-sums/sum-of-a-series-after-removing-its-initial-terms.md): with $k=1$, the shifted series $\sum_{k\ge0}f_i(k)$ sums to $1$ minus the mass at $d=0$, which is zero, so $\sum_{k\ge0}f_i(k)=1$.
- Order facts: the service rates are positive and $0\le\Lambda_i<\mu_i$, so $0\le\rho_i<1$ (Mathlib, `div_nonneg`, `div_lt_one`), hence $p=1-\rho_i\in(0,1]$ and $f_i(k)=(1-\rho_i)\rho_i^k\ge0$ (Mathlib, `sub_pos`, `pow_nonneg`, `mul_nonneg`).
- [Sum of a finite product over a function space](../../../Topology/infinite-sums/has-sum-prod-pi.md): with the finite index type of stations, $\kappa=\mathbb Z_{\ge0}$, the nonnegative families $f_i$ and their sums $a_i=1$, the family $n\mapsto\prod_if_i(n_i)=\pi(n)$ has sum $\prod_i1=1$ (Mathlib, `Finset.prod_const_one`); so $\pi$ is summable and $\sum_{n\in S}\pi(n)=1$ (Mathlib, `HasSum.summable`, `HasSum.tsum_eq`).
- Nonnegativity: $\pi(n)$ is a finite product of the nonnegative numbers $(1-\rho_i)\rho_i^{n_i}$ (Mathlib, `Finset.prod_nonneg`).

## Expansion

- Formalize the statement, derived here.

## Sources

The summation is derived here. The proof is in the commit message. The following reference is for the product weights only.

- H. Daduna, [*Stochastic Networks with Product Form Equilibrium*](https://doi.org/10.1016/S0169-7161(01)19013-9), *Handbook of Statistics* 19 (2001), Theorem 2.6, p. 314, equation (3) and the displayed formula for $\pi_j$: the normalized geometric factors of the product law (not read; unverified).
