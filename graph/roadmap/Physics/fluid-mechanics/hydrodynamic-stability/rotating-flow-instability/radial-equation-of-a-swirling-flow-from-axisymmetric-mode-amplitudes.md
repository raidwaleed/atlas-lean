# The radial equation of a swirling flow from the amplitude equations of axisymmetric normal modes

Here an axisymmetric normal mode of an inviscid swirling flow between two coaxial cylinders is, by definition, given by four amplitudes $u$, $v$, $w$, $p$ that satisfy all of condition (b) below. The four equations in (b) come from the linearised Euler equations for an incompressible fluid of unit density in purely azimuthal motion with angular velocity $\Omega(r)$, under a small axisymmetric disturbance proportional to $e^{st + ikz}$ whose radial, azimuthal and axial velocity and pressure have the amplitudes $u$, $v$, $w$ and $p$. This derivation is not part of the formal statement.

Let $R_1$, $R_2$ and $k$ be real numbers, let $\Omega : \mathbb{R} \to \mathbb{R}$, let $s$ be a complex number and let $u : \mathbb{R} \to \mathbb{C}$. All derivatives below are taken within $[R_1, R_2]$, so one-sided at $R_1$ and $R_2$. The Rayleigh discriminant is

$$\Phi(r) = \frac{1}{r^3} \frac{d}{dr}\bigl(r^4 \Omega(r)^2\bigr).$$

The following two conditions are equivalent.

(a) $0 < R_1 < R_2$, $\Omega$ is continuously differentiable on $[R_1, R_2]$, $s \neq 0$, and $u$ is twice continuously differentiable on $[R_1, R_2]$, satisfies $u(R_1) = u(R_2) = 0$, is nonzero at some point of $[R_1, R_2]$, and satisfies

$$s^2 \left(u'' + \frac{u'}{r} - \frac{u}{r^2} - k^2 u\right) = k^2\,\Phi\,u$$

at every point $r$ of $[R_1, R_2]$.

(b) There are functions $v, w, p : \mathbb{R} \to \mathbb{C}$ such that $0 < R_1 < R_2$, $\Omega$ is continuously differentiable on $[R_1, R_2]$, $u$ and $p$ are differentiable on $[R_1, R_2]$, $s \neq 0$, $k \neq 0$, $u(R_1) = u(R_2) = 0$, at least one of $u$, $v$, $w$, $p$ is nonzero at some point of $[R_1, R_2]$, and at every point $r$ of $[R_1, R_2]$

$$s u - 2 \Omega v = -p', \qquad s v + (2 \Omega + r \Omega') u = 0, \qquad s w = -i k p, \qquad \frac{(r u)'}{r} + i k w = 0.$$

The condition $k \neq 0$ is part of (b) and, through the equivalence, a consequence of (a); for $k = 0$ neither condition holds.

## Background

- [Axisymmetric modes of the swirling-flow boundary-value problem are neutral when the Rayleigh discriminant is nonnegative](../../inviscid-flow/rotational-fluid-motion/neutral-axisymmetric-modes-of-a-swirling-flow.md) takes the problem of condition (a), with $k$ any real number, as its definition of an axisymmetric normal mode and shows that $\operatorname{Re} s = 0$ when $\Phi \ge 0$ on $[R_1, R_2]$. By the equivalence, the same holds for every $u$, $v$, $w$, $p$ satisfying condition (b).

## Sources

- P. G. Drazin and W. H. Reid, *Hydrodynamic Stability*, 2nd ed., Cambridge University Press, 2004 (not read; unverified).
