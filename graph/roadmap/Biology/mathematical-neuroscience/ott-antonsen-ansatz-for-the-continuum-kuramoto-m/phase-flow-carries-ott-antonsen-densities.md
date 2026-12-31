# The phase flow carries Ott–Antonsen densities to Ott–Antonsen densities

Let $\omega,\Omega$ be real, let $F:[0,\infty)\to\mathbb C$ be continuous, and let $|a_0|<1$. Let $a:[0,\infty)\to\mathbb C$ be the solution of the [ansatz equation](ansatz-field.md)

$$
a'=-\tfrac12\bigl(F(t)a^2-\overline{F(t)}\bigr)-i(\omega-\Omega)a,\qquad a(0)=a_0,
$$

which stays in the open unit disc. For $\theta\in\mathbb R$ let $X_t(\theta)$ be the solution of $\dot x=(\omega-\Omega)+\operatorname{Im}(F(t)e^{-ix})$ with $x(0)=\theta$. For $|\alpha|<1$ let

$$
p_\alpha(\theta)=\frac{1-|\alpha|^2}{2\pi\,|1-\alpha e^{i\theta}|^2}
$$

be the [Poisson density](poisson-density.md). Then for every $t\ge0$ the image of the measure $p_{a_0}(\theta)\,d\theta$ on $\mathbb T$ under $X_t$ is $p_{a(t)}(\theta)\,d\theta$.

## Depends on

- [Ansatz field](ansatz-field.md)
- [Phase velocity](velocity.md)
- [Poisson density](poisson-density.md)

## Proof depends on

- [The ansatz solves the continuity equation](continuity-poisson-density.md)
- [For continuous r and Im w ≤ 0, the open unit disk is forward invariant](exists-unique-ansatz-solution.md)
- [Rational form of the Ott–Antonsen density](poisson-density-eq-div-norm-sq.md)
- [Global existence and uniqueness for globally Lipschitz ODEs](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

By the continuity equation, $p_{a(t)}(X_t(\theta))\,\partial_\theta X_t(\theta)$ does not depend on $t$. A change of variables gives the image measure.

## Sources

- Derived here from the continuity equation for the ansatz.
