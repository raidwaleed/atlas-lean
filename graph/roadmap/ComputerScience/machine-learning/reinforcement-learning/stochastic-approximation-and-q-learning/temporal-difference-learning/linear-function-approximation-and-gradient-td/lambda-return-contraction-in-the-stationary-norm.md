# The λ-return is a contraction in the stationary norm

Let $P$ be a stochastic matrix on a finite nonempty set $S$ with a stationary probability vector $\pi$, some of whose weights may vanish. Put $D=\operatorname{diag}(\pi)$ and $\|v\|_D=\sqrt{v^\top Dv}$. Let $0\le\gamma<1$ and $0\le\lambda\le1$, let $g$ be a real transition reward on $S\times S$, and let $T^{(\lambda)}$ be the [λ-return operator](lambda-return-resolvent.md). Then for all $J,K\in\mathbb R^S$

$$
T^{(\lambda)}J-T^{(\lambda)}K=\gamma(1-\lambda)\sum_{k\ge0}(\gamma\lambda)^kP^{k+1}(J-K),
$$

and therefore

$$
\|T^{(\lambda)}J-T^{(\lambda)}K\|_D\le\beta\,\|J-K\|_D,\qquad \beta=\frac{\gamma(1-\lambda)}{1-\gamma\lambda}\le\gamma<1 .
$$

For $\gamma=0$ or $\lambda=1$ the operator $T^{(\lambda)}$ is constant. No reversibility of $P$ is assumed.

## Depends on

- [The λ-return operator and its resolvent](lambda-return-resolvent.md)
- [A transition matrix is nonexpansive in the stationary norm](stationary-norm-nonexpansiveness.md), for the stationary norm

## Proof depends on

- [The λ-return operator and its resolvent](lambda-return-resolvent.md), for the formula for $T^{(\lambda)}J-J$
- [A transition matrix is nonexpansive in the stationary norm](stationary-norm-nonexpansiveness.md), for all powers of $P$
- [Neumann series with row sums below one](../../../../../../Economics/general-equilibrium/leontief-input-output-model/has-sum-pow-of-row-sum-lt-one.md), for $(I-\gamma\lambda P)^{-1}=\sum_{k\ge0}(\gamma\lambda)^kP^k$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- Derived here with the [on-policy prediction conventions](README.md#on-policy-prediction).
