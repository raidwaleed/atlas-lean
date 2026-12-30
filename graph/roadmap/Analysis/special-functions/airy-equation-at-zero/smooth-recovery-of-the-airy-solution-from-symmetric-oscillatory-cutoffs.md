# Smooth recovery of the Airy solution from symmetric oscillatory cutoffs

Let $y$ be a complex tempered distribution on $\mathbb R$ satisfying $y''=xy$ by duality. Use the unnormalized Fourier transform with kernel $e^{-ix\xi}$, acting on distributions by transposition. Then there is a $C\in\mathbb C$ with $\widehat y(\xi)=C\exp(i\xi^3/3)$ for which the following formula gives a smooth representative $f:\mathbb R\to\mathbb C$ of $y$:

$$
f(x)=\frac{C}{2\pi}\lim_{R\to+\infty}\int_{-R}^{R}
\exp\bigl(i(\xi^3/3+x\xi)\bigr)\,d\xi.
$$

The limit exists for every real $x$ and uses the same cutoff at both ends. For $C\ne 0$ the integral with amplitude $C$ is not absolutely convergent. For $C=0$ the representative is zero. Representation means that $\langle y,\varphi\rangle=\int_{\mathbb R}f(x)\varphi(x)\,dx$ for every Schwartz test $\varphi$.

## Depends on

- [Airy’s ordinary differential equation](airy-equation.md): on Schwartz tests $\varphi$ the equation reads $\langle y,\varphi''\rangle=\langle y,x\varphi\rangle$.
- [Tempered distribution](../../distributions/tempered-distributions/definitions-and-examples/tempered-distribution.md)
- [Partial derivatives are continuous linear operators on the Schwartz space](../../distributions/tempered-distributions/definitions-and-examples/differentiation-is-continuous-on-schwartz-space.md)
- [Angular Fourier transforms on tempered distributions](../../distributions/fourier-transforms-of-tempered-distributions/angular-fourier-transforms-on-tempered-distributions.md): the forward transform here is $\sqrt{2\pi}$ times the one there.
- [Regular tempered distributions of polynomially weighted integrable functions](../../distributions/tempered-distributions/definitions-and-examples/regular-tempered-distribution.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [The successive derivative criterion](../../calculus-in-normed-spaces/smooth-maps/higher-differentiability-in-normed-spaces/the-successive-derivative-criterion.md): smoothness is of every finite order over $\mathbb R$.

## Proof depends on

- [Tempered solutions of the Airy equation in angular frequency](tempered-solutions-of-the-airy-equation-in-angular-frequency.md)
- [The interval integral of the product rule](../../real-functions/integration/integration-of-the-derivative-of-a-product/the-interval-integral-of-the-product-rule.md)
- [Modulus of the complex exponential](../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Derivative of an interval integral at the upper endpoint](../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): for a second primitive of $x f(x)$.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md): apply it to Schwartz tests, not to the cubic phase.
- [The full derivative of a distribution](../../distributions/distributional-derivatives/exists-fderiv-distribution.md)
- [Vanishing derivatives of fixed order force a distribution to be polynomial](../../distributions/distributional-derivatives/vanishing-derivatives-of-distributions/polynomial-distributions-on-a-bounded-interval.md): use order two on bounded open intervals.

## Remarks

The source's claims beyond the statement above. Every classical solution of $y''=xy$ that is not a multiple of the profile with $C=1$ grows superexponentially as $x\to+\infty$ (Ivrii, §5.3.7, p. 204) (not read; unverified).

## Expansion

- Uniform convergence of the truncated integrals on compact sets of $x$, with a bound linear in $1+|x|$ independent of the cutoff.
- Recovery of smoothness from the distributional equation for the continuous limit.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=214), snapshot of 7 June 2021: transform normalization, §5.2.1, p. 184 (not read; unverified); the growth remark, §5.3.7, p. 204 (not read; unverified).
- The main result is derived here.
