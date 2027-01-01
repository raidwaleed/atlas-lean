# The collisionless Boltzmann equation

Bodies that move in a smooth gravitational potential, with none created or removed, carry their phase-space density along their orbits: the density obeys a transport equation along the [Hamiltonian flow](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/hamiltonian-vector-field.md).

Let $\Phi(\vec x, t)$ be a potential on $\mathbb R^3 \times \mathbb R$, twice continuously differentiable in $(\vec x, t)$, and let every body move by $\dot{\vec x} = \vec v$ and $\dot{\vec v} = -\nabla\Phi(\vec x, t)$. Let $f(\vec x, \vec v, t) \ge 0$ be a continuously differentiable phase-space density of the bodies, normalised as a probability density: at time $t$ each body is found in a region $\mathcal V$ of phase space with probability $\int_{\mathcal V} f\,\mathrm d\vec x\,\mathrm d\vec v$, and no body is created or removed. Then

$$
\frac{\partial f}{\partial t} + \vec v\cdot\frac{\partial f}{\partial \vec x} - \frac{\partial \Phi}{\partial \vec x}\cdot\frac{\partial f}{\partial \vec v} = 0.
$$

The same equation holds in canonical coordinates $(\vec q, \vec p)$ obtained from $(\vec x, \vec v)$ by a twice continuously differentiable canonical transformation, defined on an open set of phase space, that does not depend on time, with Hamiltonian $H(\vec q, \vec p, t)$ equal to $\tfrac12|\vec v|^2 + \Phi(\vec x, t)$ written in $(\vec q, \vec p)$; there the density takes the same values as in $(\vec x, \vec v)$, and

$$
\frac{\partial f}{\partial t} + \frac{\partial H}{\partial \vec p}\cdot\frac{\partial f}{\partial \vec q} - \frac{\partial H}{\partial \vec q}\cdot\frac{\partial f}{\partial \vec p} = 0.
$$

**Number density.** Both equations also hold when $f$ describes a whole population instead of a single body. Then a fixed positive constant times $\int_{\mathcal V} f\,\mathrm d\vec x\,\mathrm d\vec v$ is the amount of a continuous population in $\mathcal V$, or the expected number of bodies there. Again $f \ge 0$ is continuously differentiable and no body is created or removed. The bodies need not have the same probability law. The exact count of finitely many bodies is not covered: it is a sum of point masses and has no such density.

## Depends on

- [Hamiltonian Vector Field](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/hamiltonian-vector-field.md)

## Proof depends on

- The divergence theorem
- [Jacobian matrix](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)
- [Liouville's theorem for Hamiltonian flows](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md)

## Expansion

- Prove that the density satisfies the continuity equation $\partial f/\partial t + \nabla_{\vec w}\cdot(f\,\dot{\vec w}) = 0$ in the phase-space coordinates $\vec w = (\vec x, \vec v)$: for a fixed bounded region with smooth boundary, the time derivative of the probability $\int f\,\mathrm d\vec w$ over the region (or of the amount or expected number of bodies, up to the same constant factor) equals minus the outward flux of $f\,\dot{\vec w}$ through its boundary, the divergence theorem turns that flux into a volume integral, and the region is arbitrary (Bovy, 2026, §5.3, Equations (5.24)–(5.26)).
- Prove that $\partial\dot{\vec x}/\partial\vec x = \partial\dot{\vec v}/\partial\vec v = 0$, so that the continuity equation becomes $\partial f/\partial t + \dot{\vec x}\cdot\partial f/\partial\vec x + \dot{\vec v}\cdot\partial f/\partial\vec v = 0$, which with $\dot{\vec x} = \vec v$ and $\dot{\vec v} = -\partial\Phi/\partial\vec x$ is the first equation of the statement (Bovy, 2026, §5.3, Equations (5.27), (5.28) and (5.30)).
- Prove that a canonical transformation that does not depend on time has a [Jacobian matrix](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md) whose determinant has absolute value $1$, so that, by the [change of variables formula](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md), it preserves the phase-space volume $|\mathrm d\vec q\,\mathrm d\vec p|$ and the density takes the same values in the new coordinates (Bovy, 2026, §3.4.2, Equation (3.55) and the argument after it).
- Prove that [Hamilton's equations](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/hamiltonian-vector-field.md) $\dot{\vec q} = \partial H/\partial\vec p$ and $\dot{\vec p} = -\partial H/\partial\vec q$ give $\sum_i\bigl(\partial\dot q_i/\partial q_i + \partial\dot p_i/\partial p_i\bigr) = 0$, since the mixed second derivatives of $H$ commute ([Liouville's theorem for Hamiltonian flows](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md)). The phase-space velocity thus has zero divergence, so that the continuity equation in $(\vec q, \vec p)$ becomes the second equation of the statement (stated without proof in Bovy, 2026, §5.3, Equations (5.29) and (5.31)).

## Sources

- J. Bovy, *Dynamics and Astrophysics of Galaxies*, Princeton University Press, 2026, in its open online edition at <https://galaxiesbook.org>, Section 5.3 (the collisionless Boltzmann equation) and Section 3.4.2 (canonical transformations preserve phase-space volume).
- Online edition of Bovy (2026), pages for Sections 5.3 and 3.4 read 17 December 2026 (page SHA-256 0aeaab17d4c3f24baa5826ebf81d2d8b4a48910ae5560a81a8571c9dd156f5e9 and 3fe0d5353681813fd2484bc99f4574dc286f3e5c5800037908d74d04f71f88e8); the step locators follow its section and equation numbers.
