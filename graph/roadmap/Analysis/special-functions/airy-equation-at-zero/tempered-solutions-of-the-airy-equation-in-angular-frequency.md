# Tempered solutions of the Airy equation in angular frequency

Let $y\in\mathcal S'(\mathbb R)$ be a complex tempered distribution. For each Schwartz test $\varphi$ use the bilinear pairing and the unnormalized angular Fourier transform

$$
\widehat\varphi(\xi)=\int_{\mathbb R}e^{-ix\xi}\varphi(x)\,dx,\qquad
\langle\widehat y,\varphi\rangle=\langle y,\widehat\varphi\rangle.
$$

Define $\langle y'',\varphi\rangle=\langle y,\varphi''\rangle$ and $\langle xy,\varphi\rangle=\langle y,x\varphi\rangle$. Then

$$
y''=xy\quad\Longleftrightarrow\quad
\widehat y(\xi)=C\exp(i\xi^3/3)\quad\text{for some }C\in\mathbb C.
$$

The equality on the right is in $\mathcal S'(\mathbb R)$: the bounded function acts by integration against the test, without complex conjugation. The zero solution corresponds to $C=0$.

## Depends on

- [Airy’s ordinary differential equation](airy-equation.md): here the equation is interpreted on complex tempered distributions.
- [Tempered distribution](../../distributions/tempered-distributions/definitions-and-examples/tempered-distribution.md)
- [Partial derivatives are continuous linear operators on the Schwartz space](../../distributions/tempered-distributions/definitions-and-examples/differentiation-is-continuous-on-schwartz-space.md)
- [Regular tempered distributions of polynomially weighted integrable functions](../../distributions/tempered-distributions/definitions-and-examples/regular-tempered-distribution.md)
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md): evaluate the transform there at $\xi/(2\pi)$.
- [Angular Fourier transforms on tempered distributions](../../distributions/fourier-transforms-of-tempered-distributions/angular-fourier-transforms-on-tempered-distributions.md): multiply the forward transform there by $\sqrt{2\pi}$ in dimension one.

## Proof depends on

- [Polynomial Fourier symbols of differential operators on tempered distributions](../../distributions/fourier-transforms-of-tempered-distributions/fourier-symbol-of-a-constant-coefficient-operator-on-tempered-distributions.md): the second derivative has symbol $-\xi^2$ in either angular normalization.
- [The interval integral of the product rule](../../real-functions/integration/integration-of-the-derivative-of-a-product/the-interval-integral-of-the-product-rule.md): integration by parts on Schwartz tests gives the transform of $xy$.
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md): inversion on Schwartz tests gives injectivity on their dual.
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): differentiate the Fourier kernel against a Schwartz test.
- [Derivative of an interval integral at the upper endpoint](../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): for the primitive of a Schwartz test of integral zero.
- [Modulus of the complex exponential](../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [The complex exponential is holomorphic and equal to its own derivative](../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)

## Expansion

- Multiplication by either cubic phase $\exp(\pm i\xi^3/3)$ on Schwartz tests and its product rule on the dual.
- Constancy of a tempered distribution with zero derivative on the line, using Schwartz primitives of tests with integral zero.
- Derivative rules for the transform above on $\mathcal S'(\mathbb R)$: $\widehat{y'}=i\xi\,\widehat y$ and $\widehat{xy}=i\,(\widehat y)'$.
- Multiplication by any smooth function whose derivatives all grow at most polynomially is continuous on $\mathcal S(\mathbb R)$, hence acts on $\mathcal S'(\mathbb R)$, with the product rule for derivatives. The cubic phases are a special case.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=214), snapshot of 7 June 2021: transform normalization, §5.2.1, p. 184 (not read; unverified); derivative rules on Schwartz functions, Theorem 5.2.3(iii)–(iv), p. 185 (not read; unverified); duality, §11.2.3, Definition 11.2.5, p. 337 (not read; unverified).
- The mathlib Community, *mathlib4*, [`TemperedDistribution.fourier_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/TemperedDistribution.lean#L482) for duality, `lineDerivOp_fourier_eq` and `fourier_lineDerivOp_eq` for the derivative rules, all in the $2\pi$-frequency convention, not the classification.
- The main result is derived here.
