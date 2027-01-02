# Inviscid lift-up of streamwise-independent disturbances

Here a streamwise-independent disturbance of an inviscid parallel shear flow is, by definition, a solution of the linear system below. The system comes from the linearised Euler equations for a small disturbance of the parallel flow with velocity $U(y)$ in the $x$ direction, when the disturbance does not depend on $x$ and is proportional to $e^{i\beta z}$. This derivation is not part of the formal statement.

Let $a < b$, let $\beta \neq 0$ be real, and let $U : \mathbb{R} \to \mathbb{R}$ be differentiable on $[a, b]$, with derivative $U'$ taken within $[a, b]$, so one-sided at $a$ and $b$. Let $J \subseteq \mathbb{R}$ be an interval that contains $0$ and more than one point; it may be bounded and may contain negative times. Let $u, v, w, p : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$ be functions of $(t, y)$ such that, at each $t \in J$, $v(t, \cdot)$ and $p(t, \cdot)$ are differentiable on $[a, b]$ and $w(t, \cdot)$ is continuous on $[a, b]$, and such that $p$ and $\partial_y p$ are jointly continuous on $J \times [a, b]$. Suppose that for all $t \in J$ and $y \in [a, b]$

$$\partial_t u = -U'(y)\, v, \qquad \partial_t v = -\partial_y p, \qquad \partial_t w = -i \beta p, \qquad \partial_y v + i \beta w = 0,$$

where the time derivatives are taken within $J$ and are required to exist, and the derivatives in $y$ are taken within $[a, b]$. Suppose also that $v(t, a) = v(t, b) = 0$ for every $t \in J$.

Then for every $t \in J$ and every $y \in [a, b]$

$$p(t, y) = 0, \qquad v(t, y) = v(0, y), \qquad w(t, y) = w(0, y), \qquad u(t, y) = u(0, y) - t\, U'(y)\, v(0, y).$$

## Background

- [Orr–Sommerfeld and Squire equations](orr-sommerfeld-and-squire-equations.md): for a viscous normal mode with streamwise and spanwise wavenumbers $k_x > 0$ and $k_y > 0$, the Squire equation there is forced by the wall-normal velocity through the shear $U'$. The equation for $u$ above is forced in the same way, by $-U'(y)\,v$, for a disturbance that does not depend on $x$; that case, $k_x = 0$, is not covered there. The wall-normal coordinate is $z$ there and $y$ here.
- [Squire's theorem for inviscid parallel shear flows](squire-s-theorem-for-inviscid-parallel-shear-flows.md) maps a normal-mode solution with streamwise and spanwise wavenumbers $k_x > 0$ and $k_y > 0$ to a two-dimensional solution; a disturbance that does not depend on $x$, as here, has $k_x = 0$ and is outside it.

## Sources

- P. J. Schmid and D. S. Henningson, *Stability and Transition in Shear Flows*, Springer, 2001 (not read; unverified).
