# Measure estimates for a nonnegative solution and its distance to an upper bound on small balls

Let $n\ge1$, $\theta>0$ and $\Lambda\ge\theta$, and let $\varepsilon$ and $C$ be the constants of the page on [superlevel sets of nonnegative supersolutions](dyadic-iteration-of-the-low-set-fraction.md). For every $\kappa\ge1$ there is a number $\rho_\kappa\in(0,1]$ that depends only on $n,\theta,\Lambda$ and $\kappa$, and does not increase in $\kappa$, with the following property.

Let $G\subseteq\mathbb R^n$ be open, and let $Lu=-\sum_{i,j}a^{ij}u_{x_ix_j}+\sum_ib^iu_{x_i}+cu$ be an operator in [nondivergence form](nondivergence-uniformly-elliptic-operator.md) with measurable coefficients on $G$ that satisfy $a^{ij}=a^{ji}$, $\sum_{i,j}a^{ij}\xi_i\xi_j\ge\theta|\xi|^2$ for all $\xi\in\mathbb R^n$ and $|a^{ij}|,|b^i|,|c|\le\Lambda$. Let $u\in W^{2,n}(G)$ be continuous and nonnegative with $Lu=0$ almost everywhere. Let $0<\rho\le\rho_\kappa$ and $\overline{B_{8\rho}(z)}\subset G$, let $m>0$, and let $x_*$ be a point with $|x_*-z|\le\rho$.

1. If $u(x_*)\le m$, then $|\{x\in B_\rho(z):u(x)>tm\}|\le C\,t^{-\varepsilon}\rho^n$ for all $t>0$.
2. Let $0<K\le\kappa m$ and $u\le K$ on $\overline{B_{8\rho}(z)}$. If $K-u(x_*)\le m$, then $|\{x\in B_\rho(z):K-u(x)>tm\}|\le C\,t^{-\varepsilon}\rho^n$ for all $t>0$.

## Depends on

- [Dyadic iteration of the low-set fraction](dyadic-iteration-of-the-low-set-fraction.md), for the constants
- [Nondivergence-form second-order uniformly elliptic operator](nondivergence-uniformly-elliptic-operator.md)

## Proof depends on

- [Dyadic iteration of the low-set fraction](dyadic-iteration-of-the-low-set-fraction.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001, <https://doi.org/10.1007/978-3-642-61798-0>, Section 9.8 (not read; unverified): background, for the Harnack inequality in nondivergence form.
- The statement in this form and its proof are derived here.
