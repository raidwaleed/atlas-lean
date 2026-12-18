# The potential and circular velocity of a razor-thin axisymmetric disk through the Hankel transform

The potential of a razor-thin axisymmetric disk is a superposition, weighted by the zeroth-order Hankel transform of the surface density, of the potentials $-2\pi G\,e^{-k|z|}J_0(kR)$.

Let a disk in the plane $z = 0$ have a smooth axisymmetric surface density $\Sigma(R) \ge 0$, in cylindrical coordinates $(R, \varphi, z)$, and let

$$
S_0(k) = \int_0^\infty J_0(kR')\,R'\,\Sigma(R')\,\mathrm dR' \qquad (k > 0)
$$

be its zeroth-order Hankel transform, where $J_m$ is the [Bessel function of the first kind](../../../Analysis/special-functions/bessel-functions/bessel-j.md) of order $m$. Then, for surface densities for which the integrals below converge, a solution, in the sense of distributions, of the Poisson equation $\nabla^2\Phi = 4\pi G\,\Sigma(R)\,\delta(z)$ is

$$
\Phi(R, z) = -2\pi G\int_0^\infty e^{-k|z|}\,J_0(kR)\,S_0(k)\,\mathrm dk,
$$

and for $R > 0$ its radial derivative in the plane $z = 0$ satisfies

$$
R\,\frac{\partial\Phi}{\partial R}(R, 0) = 2\pi G\,R\int_0^\infty J_1(kR)\,k\,S_0(k)\,\mathrm dk.
$$

Where this quantity is positive, it is the square $v_c^2(R)$ of the circular velocity in the plane. Where it is negative, as near the centre of a disk whose mass lies in an annulus, the force in the plane points outwards and there is no circular orbit of that radius.

## Depends on

- [Bessel function of the first kind](../../../Analysis/special-functions/bessel-functions/bessel-j.md)

## Proof depends on

- [Order-zero Bessel equation with a scaled argument](../../../Analysis/special-functions/bessel-functions/scaled-order-zero-equation.md)
- [Differentiation shifts the order of the first-kind Bessel series](../../../Analysis/special-functions/bessel-functions/two-order-shifts-of-the-complex-bessel-series.md)
- The Fourier–Bessel theorem $\int_0^\infty J_m(kR)\,J_m(k'R)\,R\,\mathrm dR = \delta(k - k')/k$ for integers $m \ge 0$, used here with $m = 0$. It is an equality of distributions in $k, k' > 0$: both sides are tested against smooth functions with compact support in $(0, \infty)^2$

## Expansion

- Prove that for each $k > 0$ the function $-2\pi G\,e^{-k|z|}J_0(kR)$ solves the razor-thin Poisson equation $R^{-1}\,\partial_R(R\,\partial_R\Phi) + \partial_z^2\Phi = 4\pi G\,\Sigma(R)\,\delta(z)$ for the surface density $k\,J_0(kR)$, using that $J_0(kR)$ solves the [order-zero Bessel equation with a scaled argument](../../../Analysis/special-functions/bessel-functions/scaled-order-zero-equation.md) (stated without proof in Bovy, 2026, §7.3.2, Equations (7.28)–(7.30)).
- Prove that $\Sigma(R) = \int_0^\infty J_0(kR)\,k\,S_0(k)\,\mathrm dk$, by the Fourier–Bessel theorem of order zero, $\int_0^\infty J_0(kR)\,J_0(k'R)\,R\,\mathrm dR = \delta(k - k')/k$ as distributions in $k, k' > 0$ (stated without proof in Bovy, 2026, §7.3.2, Equations (7.31) and (7.32), with Appendix B, §B.3.5, Equation (B.50)).
- Prove that $\mathrm dJ_0(x)/\mathrm dx = -J_1(x)$ ([Differentiation shifts the order of the first-kind Bessel series](../../../Analysis/special-functions/bessel-functions/two-order-shifts-of-the-complex-bessel-series.md)), so that differentiating the potential in $R$ at $z = 0$ gives the formula of the statement for $R\,\partial\Phi/\partial R$, and hence the square of the circular velocity where this quantity is positive (Bovy, 2026, §7.3.2, Equation (7.35), with Appendix B, §B.3.5, Equation (B.48)).

## Sources

- J. Bovy, *Dynamics and Astrophysics of Galaxies*, Princeton University Press, 2026, in its open online edition at <https://galaxiesbook.org>, Section 7.3.2 (potentials of razor-thin disks) and Appendix B, Section B.3.5 (Bessel functions).
- Online edition of Bovy (2026), pages for Section 7.3 and Appendix B.3 read 17 December 2026 (page SHA-256 8681643888ed8519a14616fe30345dd13d5eb7459d39704344b5cd2717538651 and c370784ba89787a66987379d6298285e85f0c939cf1b97f52f0e30f622606fd6); the step locators follow its section and equation numbers.
