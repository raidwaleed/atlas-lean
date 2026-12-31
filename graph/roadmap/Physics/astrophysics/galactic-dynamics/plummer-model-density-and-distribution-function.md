# Density and an isotropic distribution function of Plummer's model

Let $G, M, a > 0$. For $x \in \mathbb R^3$ let

$$
\Phi(x) = -\frac{GM}{\sqrt{|x|^2 + a^2}}, \qquad \rho(x) = \frac{3 M a^2}{4\pi\,(|x|^2 + a^2)^{5/2}},
$$

and for $x, v \in \mathbb R^3$ let $E(x, v) = \tfrac12 |v|^2 + \Phi(x)$ and

$$
f(x, v) = \begin{cases} \dfrac{24\sqrt2\; a^2}{7\pi^3\, G^5 M^4}\,\bigl(-E(x, v)\bigr)^{7/2} & \text{if } E(x, v) < 0, \\[2ex] 0 & \text{if } E(x, v) \ge 0. \end{cases}
$$

Then:

1. $\Delta\Phi = 4\pi G\rho$ on $\mathbb R^3$, $\Phi(x) \to 0$ as $|x| \to \infty$, and $\int_{\mathbb R^3} \rho(x)\,dx = M$;
2. $f$ is nonnegative and continuously differentiable on $\mathbb R^3 \times \mathbb R^3$, for each $x$ the value $f(x, v)$ depends on $v$ through $|v|$ alone, and $v \cdot \nabla_x f - \nabla\Phi(x) \cdot \nabla_v f = 0$ at every point $(x, v)$;
3. $\int_{\mathbb R^3} f(x, v)\,dv = \rho(x)$ for every $x \in \mathbb R^3$.

## Remarks

The equation in item 2 has the form of the [collisionless Boltzmann equation](collisionless-boltzmann-equation.md) for a density that does not depend on time. In this model $\rho$ is the mass density of the stars and $f$ is their mass density in phase space. This is not part of the statement.

See [Eddington's Abel inversion theorem for isotropic spherical galaxies](eddington-abel-inversion-formula.md) for a formula that gives a distribution function of the energy from the density as a function of the relative potential.

## Expansion

*Item 1.* Put $r = |x|$. For $r > 0$,

$$
r^2\,\frac{d\Phi}{dr} = \frac{GM r^3}{(r^2 + a^2)^{3/2}}, \qquad \frac{1}{r^2}\frac{d}{dr}\Bigl(r^2\,\frac{d\Phi}{dr}\Bigr) = \frac{3GM a^2}{(r^2 + a^2)^{5/2}} = 4\pi G\rho .
$$

The functions $\Delta\Phi$ and $\rho$ are continuous on $\mathbb R^3$, so the equation holds at $x = 0$ as well. The mass in the ball of radius $r$ is $M r^3 (r^2 + a^2)^{-3/2}$, which tends to $M$ as $r \to \infty$.

*Item 2.* The function $f$ is $F(E)$ with $F(e) = C \max(-e, 0)^{7/2}$ and a constant $C > 0$. The function $F$ is nonnegative and continuously differentiable on $\mathbb R$, and $E(x, v)$ depends on $v$ through $|v|$ alone. The left side of the equation is therefore $F'(E)\,(v \cdot \nabla\Phi(x) - \nabla\Phi(x) \cdot v) = 0$.

*Item 3.* Fix $x$ and put $\Psi = -\Phi(x) > 0$. In polar coordinates for $v$, with $|v| = \sqrt{2\Psi}\,\sin\theta$ for $0 \le \theta \le \pi/2$,

$$
\int_{\mathbb R^3} f(x, v)\,dv = 4\pi C \int_0^{\sqrt{2\Psi}} \Bigl(\Psi - \frac{u^2}{2}\Bigr)^{7/2} u^2\,du = 8\sqrt2\,\pi\,C\,\Psi^5 \int_0^{\pi/2} \cos^8\theta\,\sin^2\theta\,d\theta = \frac{7\sqrt2\,\pi^2}{64}\,C\,\Psi^5 .
$$

With $C = 24\sqrt2\,a^2/(7\pi^3 G^5 M^4)$ the right side is $3a^2\Psi^5/(4\pi G^5 M^4)$, and this is $\rho(x)$, because $(|x|^2 + a^2)^{1/2} = GM/\Psi$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Binney and Tremaine's book for Plummer's model and its distribution function, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Binney and S. Tremaine, Galactic Dynamics, 2nd edition, Princeton University Press, 2008. ISBN 978-0-691-13027-9 (not read; unverified).
