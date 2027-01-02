# The insulating mode of a layered sphere is positive and decreasing

Let $M\ge1$ and $n\ge1$ be integers, let $0<h_1<\dots<h_M=1$, and let $\lambda_1,\dots,\lambda_{M-1}>0$. For $1\le k\le M$ put $F_k(s)=A_ks^n+B_ks^{-n-1}$ for $s>0$, where $A_M=(n+1)/n$, $B_M=1$, and for $k=M-1,\dots,1$

$$
A_k=\frac{(n+1+n\lambda_k)A_{k+1}+(n+1)(1-\lambda_k)h_k^{-2n-1}B_{k+1}}{2n+1},\qquad
B_k=\frac{n(1-\lambda_k)h_k^{2n+1}A_{k+1}+(n+(n+1)\lambda_k)B_{k+1}}{2n+1}.
$$

This is the recursion of the [inward transfer of a spherical harmonic across conducting shells](spherical-harmonic-shell-transfer.md), with $\lambda_k=\sigma_{k+1}/\sigma_k$. Then for every $1\le k\le M$:

1. $B_k>0$, and $F_k(s)>0$ and $F_k'(s)<0$ for $0<s<h_k$; for $k<M$ also at $s=h_k$, while $F_M'(1)=0$.
2. For $k<M$ the number $\rho_k=A_{k+1}h_k^{2n+1}/B_{k+1}$ satisfies $-1<\rho_k<(n+1)/n$, and $B_k/B_{k+1}=\theta_k+(1-\theta_k)\lambda_k$ with $\theta_k=n(1+\rho_k)/(2n+1)\in(0,1)$.

So $B_k/B_{k+1}$ lies between $1$ and $\lambda_k$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
