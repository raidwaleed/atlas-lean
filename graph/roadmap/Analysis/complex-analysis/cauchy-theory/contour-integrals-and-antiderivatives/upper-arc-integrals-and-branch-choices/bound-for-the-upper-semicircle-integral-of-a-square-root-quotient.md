# Bound for the upper semicircle integral of a square-root quotient

For $R>1$, let $C_R$ run from $R$ to $-R$ along the arc $z=Re^{it}$, $0\le t\le\pi$, of a [circle](../../../../../Geometry/euclidean-geometry/circles-and-conics/descartes-and-apollonian-packings/apollonian-circle-packings/plane-circle.md). Use the square-root branch $z^{1/2}=\sqrt r\,e^{i\theta/2}$ for $z=re^{i\theta}$ with $r>0$ and $-\pi/2<\theta<3\pi/2$, where $\sqrt r$ is the [real square root](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md). Then

$$
\left|\int_{C_R}\frac{z^{1/2}}{z^2+1}\,dz\right|
\le\frac{\pi R\sqrt R}{R^2-1}.
$$

For a smooth parametrization $z=\gamma(t)$ on $[a,b]$, the oriented contour integral of $g$ is the [integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md) $\int_a^b g(\gamma(t))\gamma'(t)\,dt$.

See [Vanishing upper semicircle integral of a square-root quotient](vanishing-upper-semicircle-integral-of-a-square-root-quotient.md).

## Proof sketch

On the arc, the [triangle inequality](../../../../banach-spaces/normed-spaces/normed-space.md) gives $|z^2+1|\ge R^2-1$, while $|z^{1/2}|=\sqrt R$. So the integrand has modulus at most $\sqrt R/(R^2-1)$. The semicircle has [length](../../../../real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md) $\pi R$. The [ML estimate for contour integrals](../norm-contour-integral-le.md), with the constant speed $\pi R$ on the unit parameter interval, gives the bound.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 4, [“Complex Integration,” subsection “Properties”](https://complex-analysis.com/content/complex_integration.html#section4), Example 4, branch convention and semicircle estimate.
