# Uniform exponential decay of a periodic linear system with all multipliers inside the unit disc

Let $n\ge1$ and $T>0$, let $A:\mathbb R\to\mathbb R^{n\times n}$ be continuous and $T$-periodic, and let $\Pi(t,s)$ be the principal matrix solution at $s$ of $\dot x=A(t)x$. Suppose that the [monodromy matrix](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md) $\Pi(T,0)$ has spectral radius less than $1$. Then there are constants $K\ge1$ and $c>0$ such that, for a fixed matrix norm,

$$
\|\Pi(t,s)\|\le Ke^{-c(t-s)}\qquad\text{for all real }s\le t .
$$

## Depends on

- [Monodromy matrix of a periodic linear system](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [Floquet multipliers of a periodic linear system](floquet-multipliers-of-a-periodic-linear-system.md)

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md), for $\Pi(t,u)\Pi(u,s)=\Pi(t,s)$ and $\Pi(s,t)=\Pi(t,s)^{-1}$
- [Shift invariance of the principal matrix solution of a periodic linear system](principal-matrix-solution-of-a-periodic-system-is-shift-invariant.md)
- [Powers of a matrix tend to zero exactly when its spectral radius is less than one](../../numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/matrix-powers-tend-to-zero.md)

## Related results

- [Stability of periodic linear systems from Floquet multipliers](stability-of-periodic-linear-systems-from-floquet-multipliers.md), the asymptotic stability without a uniform rate

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
