# Energy transport by a conservative plane wave

Take a homogeneous linear wave system on $\mathbb R^3$ with $m$ real field components, $m\ge 1$ an integer. For a state $u\in\mathbb R^m$, let the energy density $E$ and flux components $F_1,F_2,F_3$ have fixed quadratic expressions:

$$
E(u)=B_0(u,u),\qquad F_j(u)=B_j(u,u)\quad (1\le j\le 3),
$$

where each $B_j$ is a real bilinear form on $\mathbb R^m$. Assume that the system admits the following family of plane waves, including variations of the wavevector in complex directions.

Fix a real wavevector $k\in\mathbb R^3$ and an open set $V\subseteq\mathbb C^3$ containing $k$. Assume complex differentiability throughout $V$ for both the dispersion branch $\Omega:V\to\mathbb C$ and the amplitude $a:V\to\mathbb C^m$. Require $\Omega(V\cap\mathbb R^3)\subseteq\mathbb R$. For $z\in V$, write the plane wave at $(x,t)\in\mathbb R^3\times\mathbb R$ with phase offset $\alpha\in\mathbb R$ as

$$
u_{z,\alpha}(x,t)=\operatorname{Re}\!\left(a(z)e^{i(z\cdot x-\Omega(z)t+\alpha)}\right),
\qquad z\cdot x=\sum_{j=1}^3 z_j x_j,\quad i^2=-1.
$$

Require local conservation for every member $u=u_{z,\alpha}$ of this family:

$$
\partial_t E(u)+\sum_{j=1}^3\partial_{x_j} F_j(u)=0
\quad\text{at every }(x,t).
$$

At the real wavevector $k$, average each quantity $Q=E,F_1,F_2,F_3$ over phase at fixed $x,t$:

$$
\langle Q\rangle=\frac{1}{2\pi}\int_0^{2\pi} Q(u_{k,\alpha}(x,t))\,d\alpha.
$$

Then the mean flux equals the mean density times the group velocity:

$$
\langle F\rangle=\langle E\rangle\,\nabla_k\Omega(k),
$$

where $\langle F\rangle$ collects the three component means and the gradient uses the real wavevector coordinates.

## Depends on

- [Fréchet differentiability at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/differentiability-at-a-point.md) over $\mathbb C$ for $\Omega$ and $a$.
- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Mean over one period](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/period-mean.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Derivative of the exponential curve in a Banach algebra](../../../Analysis/ordinary-differential-equations/one-parameter-groups-of-matrices/derivative-of-the-exponential-curve-in-a-banach-algebra.md)
- [Derivative of a product of functions with values in a normed algebra](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Continuity at a point of Fréchet differentiability](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/continuity.md) for $a(z)$ as $z$ tends to $k$.
- [Complex differentiability implies the Cauchy–Riemann equations](../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/cauchy-riemann-equations-at-a-point.md) on each complex coordinate line.

## Related topics

- [Energy flux at group velocity for surface gravity waves](gravity-wave-energy-flux.md)
- [Pressure work and surface work in the energy flux of a capillary wave](capillary-wave-energy-flux.md)

## Sources

- A. Noda, [*A General Relationship between Group Velocity and Fluxes Quadratic in Wave Amplitude*](https://www.jstage.jst.go.jp/article/jmsj1965/64/3/64_3_319/_pdf), Journal of the Meteorological Society of Japan 64 (1986), §1, p. 319, and §2, (2.1)–(2.7), (2.9), (2.15)–(2.25), pp. 320–322. We take the homogeneous conservative case of (2.4) with identity derivative matrix, no lower-order term and zero source. The time component of the flux is $E$. In (2.9) use the time component for the denominator and write the dispersion relation as $k_0+\Omega(z)=0$, where $k_0$ is the time component of the phase gradient. Complex differentiability makes the variations in (2.15)–(2.21) explicit. The mean in (2.25) is used only at the real carrier.
