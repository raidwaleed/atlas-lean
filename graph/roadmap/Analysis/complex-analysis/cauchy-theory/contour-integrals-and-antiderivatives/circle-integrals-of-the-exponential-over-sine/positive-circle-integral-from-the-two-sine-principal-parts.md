# Positive circle integral from the two sine principal parts

Let $C$ be the circle $|z-2|=3$, traversed once counterclockwise by
$z(t)=2+3\exp(it)$ for $0\le t\le 2\pi$. With $z'(t)=3i\exp(it)$,
its unnormalized contour integral is

$$
\oint_C \frac{\exp(z)}{\sin(z)}\,dz
=\int_0^{2\pi}\frac{\exp(z(t))}{\sin(z(t))}\,z'(t)\,dt
=2\pi i\bigl(1-\exp(\pi)\bigr).
$$

Here $i$ is the imaginary unit, $\exp(w)=\sum_{k=0}^\infty w^k/k!$ and
$\sin(w)=(\exp(iw)-\exp(-iw))/(2i)$ for $w\in\mathbb C$.

## Depends on

- [Circle in the plane](../../../../../Geometry/euclidean-geometry/circles-and-conics/descartes-and-apollonian-packings/apollonian-circle-packings/plane-circle.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Complex exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential.md)
- [Complex sine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-sine.md)

## Proof depends on

- [Principal parts of exp divided by sine within the disk about two](principal-parts-of-exp-divided-by-sine-within-the-disk-about-two.md)
- [Analyticity of complex sine](analyticity-of-complex-sine.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Circle integrals of functions with simple poles](../../isolated-singularities-laurent-series-and-residues/residue-theorem/circle-integral-eq-sum-residue-of-simple.md)

## Sources

The evaluation on this circle is derived here. The references give
context for the exercise, the orientation and the integral formulas.

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §3.6, posed as an exercise in Exercise 3.6.31, p. 56; §4.1, Definition 4.1.1, p. 60; Theorem 4.3.4, p. 68; §4.4, p. 71; chapter 7, equation (7.1) and Figure 7.0.1, pp. 100–101; §8.3, Example 8.3.10, p. 132 (not read; unverified).
- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf), version 1.10, Definition 3.1.3, p. 53, and Remark 3.1.6, p. 56 (path integral and counterclockwise circle parametrization); Proposition 4.1.3, p. 95 (winding number on the unbounded component); Theorem 5.3.2 and its proof, p. 132 (decomposition into small-circle integrals weighted by winding numbers) (not read; unverified).
- Pinned Mathlib references: [Circle integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CircleIntegral.lean#L433 "circleIntegral"), [Cauchy kernel integral at an interior point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CircleIntegral.lean#L746 "circleIntegral.integral_sub_inv_of_mem_ball") (not read; unverified).

## Related topics

- [Unit-circle integral of the exponential divided by sine](unit-circle-integral-of-the-exponential-divided-by-sine.md)
- [Circle integral of the exponential divided by sine around $\pi$](circle-integral-of-the-exponential-divided-by-sine-around-pi.md)
- [Winding number of a circle around an exterior point](../../winding-numbers-of-closed-piecewise-c1-paths/winding-number-circle-path-of-not-mem-cl.md)
- [Cauchy's theorem for a curve minus small circles](../../isolated-singularities-laurent-series-and-residues/residue-theorem/curve-integral-eq-sum-circle-integral.md)
