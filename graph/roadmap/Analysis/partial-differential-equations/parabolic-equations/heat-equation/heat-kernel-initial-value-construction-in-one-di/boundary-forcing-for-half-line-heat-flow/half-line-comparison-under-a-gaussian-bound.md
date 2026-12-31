# Comparison for the heat equation on a half-line under a one-sided Gaussian bound

Let $k>0$, $\sigma<T$ and $m\in\mathbb R$. Let $u$ be a continuous real function on $[0,\infty)\times[\sigma,T]$ with continuous derivatives $u_t,u_x,u_{xx}$ for $x>0$, $\sigma<t\le T$ (at $t=T$ from the left), such that

$$
u_t\le k\,u_{xx}\qquad(x>0,\ \sigma<t\le T).
$$

Suppose that there are constants $A,a>0$ with $u(x,t)\le Ae^{ax^2}$ on $[0,\infty)\times[\sigma,T]$, that $u(x,\sigma)\le m$ for all $x\ge0$, and that for every $t\in(\sigma,T]$ at least one of the following holds:

- $u(0,t)\le m$;
- the one-sided derivative $u_x(0,t)=\lim_{x\downarrow0}(u(x,t)-u(0,t))/x$ exists and is $\ge0$.

Then $u\le m$ on $[0,\infty)\times[\sigma,T]$.

Which of the two endpoint conditions holds may depend on $t$. The bound on $u$ is only from above, and $T-\sigma$ need not be small compared with $1/(ka)$.

## Depends on

- [Continuous map between topological spaces](../../../../../../Topology/topological-spaces/continuous-map.md)
- [Classical time derivative](../../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Partial derivative](../../../../../function-spaces/sobolev-embedding-theorem/partial-deriv.md)

## Proof depends on

- [Extreme value theorem](../../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Fermat's theorem in normed spaces](../../../../../calculus-in-normed-spaces/fermat-rule/is-local-extr-has-fderiv-at-eq-zero.md)
- [Strict second-derivative test, minimum version](../../../../../real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/is-strict-local-min-of-deriv-deriv-pos.md)

## Related topics

- [Whole-space maximum principle under a one-sided Gaussian bound](../../heat-equation-on-euclidean-space/whole-space-maximum-principle-under-gaussian-growth.md): no endpoint condition occurs there.

## Sources

- Bruce K. Driver, *Analysis Tools with Applications*, part 2, UC San Diego lecture notes, June 9, 2003, §45.3, proof of Theorem 45.18, pp. 959–961, for a growing Gaussian barrier on short time strips in the whole space (not read; unverified).
- The statement on the half-line and its proof are derived here.
