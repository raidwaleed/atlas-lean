# Quadratic form of the linear part of the λ-return

Let $P$ be a stochastic matrix on a finite nonempty set $S$ with a stationary probability vector $\pi$, and let $D=\operatorname{diag}(\pi)$ and $\|v\|_D^2=v^\top Dv$. Let $0\le\gamma<1$ and $0\le\lambda\le1$, put $q=\gamma\lambda$ and $R=(I-qP)^{-1}$, with $I$ the identity on $\mathbb R^S$. Then $R(\gamma P-I)=\gamma(1-\lambda)PR-I$, and for every $v\in\mathbb R^S$

$$
v^\top D\,R(\gamma P-I)\,v\le-\frac{1-\gamma}{1-\gamma\lambda}\,\|v\|_D^2 .
$$

The matrix $R(\gamma P-I)$ is the linear part of $J\mapsto T^{(\lambda)}J-J$ for the [λ-return](lambda-return-resolvent.md).

## Depends on

- [The λ-return operator and its resolvent](lambda-return-resolvent.md)
- [A transition matrix is nonexpansive in the stationary norm](stationary-norm-nonexpansiveness.md), for the stationary norm

## Proof depends on

- [A transition matrix is nonexpansive in the stationary norm](stationary-norm-nonexpansiveness.md)
- [Neumann series with row sums below one](../../../../../../Economics/general-equilibrium/leontief-input-output-model/has-sum-pow-of-row-sum-lt-one.md), for $R=\sum_{k\ge0}q^kP^k$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- Derived here with the [on-policy prediction conventions](README.md#on-policy-prediction).
