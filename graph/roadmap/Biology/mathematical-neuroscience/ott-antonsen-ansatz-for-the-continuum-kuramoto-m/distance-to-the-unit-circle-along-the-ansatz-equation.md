# Distance to the unit circle along the ansatz equation

Let $\omega,\Omega$ be real, let $T>0$, let $F:[0,T]\to\mathbb C$ be continuous, and let $\alpha:[0,T]\to\mathbb C$ solve the [ansatz equation](ansatz-field.md) $\alpha'=-\frac12(F\alpha^2-\overline F)-i(\omega-\Omega)\alpha$. Then for every $t\in[0,T]$

$$
1-|\alpha(t)|^2=\bigl(1-|\alpha(0)|^2\bigr)\exp\Bigl(-\int_0^t\operatorname{Re}\bigl(F(s)\alpha(s)\bigr)\,ds\Bigr).
$$

So for a real frequency $\omega$ the solutions that start on the unit circle stay on it, and those that start in the open unit disc stay there.

## Depends on

- [Ansatz field](ansatz-field.md)

## Proof depends on

- [Damping and rotation in the ansatz field](ansatz-field-eq-damping-add.md)
- [Variation of constants for time-varying linear systems](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

The function $1-|\alpha|^2$ solves a scalar linear equation with coefficient $-\operatorname{Re}(F\alpha)$.

## Sources

- E. Ott and T. M. Antonsen, Low dimensional behavior of large systems of globally coupled oscillators, Chaos 18 (2008), 037113, <https://arxiv.org/abs/0806.0004>, Eq. (9), for the invariance of the unit circle (not read; unverified). The formula is derived here.
