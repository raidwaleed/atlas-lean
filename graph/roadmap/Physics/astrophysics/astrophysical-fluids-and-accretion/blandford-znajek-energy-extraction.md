# Blandford–Znajek electromagnetic energy extraction

A force-free magnetosphere threading a rotating black hole can carry rotational energy of the hole to infinity as a Poynting flux. Regularity of the field on the future horizon imposes the Znajek condition linking the poloidal current to the difference between the horizon angular velocity and the field-line angular velocity, and the outward energy flux through the horizon is positive exactly where field lines thread the horizon and rotate in the same sense as the hole, but slower.

Setting: Kerr spacetime of mass $M$ and spin $0< a< M$ in Boyer–Lindquist coordinates, horizon radius $r_+ = M + \sqrt{M^2 - a^2}$, horizon angular velocity $\Omega_H = a/(r_+^2 + a^2)$; a stationary, axisymmetric, degenerate, magnetically dominated electromagnetic field $F$ satisfying the force-free condition $F_{\mu\nu}J^\nu = 0$, regular on the future horizon in ingoing Kerr coordinates; geometrized units with $G = c = 1$. In the coordinates $(t,r,\theta,\phi)$ the poloidal flux function $\psi(r,\theta)$, the field-line angular velocity $\Omega_F(\psi)$ and the poloidal current function $I(\psi)$ are fixed, signs included, by $F_{r\phi} = \partial_r\psi$, $F_{\theta\phi} = \partial_\theta\psi$, $F_{t\theta} = \Omega_F\,\partial_\theta\psi$ and $I = \sqrt{-\det g}\,F^{\theta r}$.

**Theorem (Blandford–Znajek 1977).** The field is determined by $\psi$, $\Omega_F(\psi)$ and $I(\psi)$, and regularity at the horizon implies, at $r = r_+$,

$$
I = (\Omega_H - \Omega_F)\,\frac{(r_+^2 + a^2)\sin\theta}{r_+^2 + a^2\cos^2\theta}\,\frac{\partial\psi}{\partial\theta}.
$$

If the current is counted with the opposite sign, the right-hand side changes its sign. Per unit of $\theta$ and $\phi$, the conserved outward energy flux through the horizon is a positive unit-dependent multiple of $\Omega_F I\,\partial\psi/\partial\theta$, that is, of $\Omega_F I$ per unit of poloidal flux. At a point of the horizon with $\partial\psi/\partial\theta \ne 0$, where field lines thread it, the flux per unit area of the horizon is therefore $\Omega_F(\Omega_H - \Omega_F)\left(\partial\psi/\partial\theta\right)^2$ times a positive factor that depends only on $\theta$, the hole and the units; it is positive if and only if $0 < \Omega_F < \Omega_H$, and for fixed horizon flux distribution it is maximized at $\Omega_F = \Omega_H/2$. For the slowly rotating split monopole, to leading order in $a/M$, the solution has $\Omega_F = \Omega_H/2$.

## Depends on

- [Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md)
- [Kerr horizons and extremality](../../physical-cosmology/rotating-black-holes/kerr-horizons-and-extremality.md)
- [Kerr ergoregion](../../physical-cosmology/rotating-black-holes/kerr-ergoregion.md)

## Proof depends on

- [Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md)
- [Kerr horizons and extremality](../../physical-cosmology/rotating-black-holes/kerr-horizons-and-extremality.md)

## Expansion

1. Define degenerate force-free fields on a stationary axisymmetric spacetime and show that they are described by $\psi$, $\Omega_F$ and $I$.
2. Derive the stream equation (the relativistic Grad–Shafranov equation) on the Kerr background.
3. Transform to ingoing Kerr coordinates and show that regularity of $F$ in these coordinates on the future horizon is equivalent to the Znajek condition; finiteness of the field invariants alone would leave its sign open. With $\Delta = r^2 - 2Mr + a^2$, regularity means $\Delta\,F_{r\theta} = \big((r_+^2 + a^2)\Omega_F - a\big)\,\partial_\theta\psi$ at $r = r_+$, and $I = -\Delta\sin\theta\,F_{r\theta}/(r^2 + a^2\cos^2\theta)$.
4. Define the conserved energy current from the Killing field $\partial_t$ and compute its flux through the horizon in terms of $\Omega_F$ and $I$.
5. Solve the stream equation perturbatively in $a/M$ about the Schwarzschild split monopole and show that matching at infinity fixes $\Omega_F = \Omega_H/2$.

## Sources

- R. D. Blandford and R. L. Znajek, "Electromagnetic extraction of energy from Kerr black holes", Monthly Notices of the Royal Astronomical Society 179 (1977), 433–456, doi:10.1093/mnras/179.3.433. Force-free formalism, horizon boundary condition, energy flux and the perturbative monopole solution.
