# Two cubic tests for a separated Sturm–Liouville domain

Let $L$ be a regular Sturm–Liouville operator on $[a,b]$ with separated conditions at angles $\theta_a=\alpha$ and $\theta_b=\beta$. For $g\in C^2([a,b],\mathbb C)$, not required to satisfy either condition, put $w_g=pg'$, $\tau g=(qg-w_g')/r$ and

$$
R_e(g)=g(e)\cos\theta_e-w_g(e)\sin\theta_e,\qquad
A_e(g)=g(e)\sin\theta_e+w_g(e)\cos\theta_e\quad(e=a,b).
$$

For $f\in D(L)$ use the pairing

$$B(f,g)=\langle Lf,g\rangle_r-\langle f,\tau g\rangle_r.$$

For $e=a,b$ let $h_e$ be the real Hermite cubic of degree at most three with state $(h_e,w_{h_e})=(\sin\theta_e,\cos\theta_e)$ at $e$ and $(0,0)$ at the other endpoint. Then $h_a,h_b\in D(L)$, and for every such $f,g$,

$$B(f,g)=\overline{A_a(f)}R_a(g)-\overline{A_b(f)}R_b(g).$$

In particular $g\in D(L)$ if and only if $B(h_a,g)=B(h_b,g)=0$, equivalently if and only if $B(f,g)=0$ for every $f\in D(L)$.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md)
- [Regular Sturm–Liouville equation](regular-equation.md)
- [Sturm–Liouville expression with locally integrable coefficients](../boundary-data-for-sturm-liouville-operators/sturm-liouville-expression-with-locally-integrable-coefficients.md): the expression without domain conditions.
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Hermite cubic](../../../../approximation-theory/polynomial-approximation-and-interpolation/hermite-cubic/hermite.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Positive-definite real or complex inner product](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [Real sine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/real-sine-and-cosine/real-sine.md)
- [Real cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/real-sine-and-cosine/real-cosine.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [End values of the Hermite cubic](../../../../approximation-theory/polynomial-approximation-and-interpolation/hermite-cubic/hermite-end-values.md)
- [End slopes of the Hermite cubic](../../../../approximation-theory/polynomial-approximation-and-interpolation/hermite-cubic/hermite-end-slopes.md)
- [Locally polynomial maps have all differentiability orders](../../../../calculus-in-normed-spaces/smooth-maps/smoothness-of-polynomial-maps/locally-polynomial-maps-have-all-differentiabili.md)
- [Sum of squares of real sine and cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/real-sine-and-cosine/sine-cosine-squares.md)
- [Modified Wronskian in quasi-derivatives](../boundary-data-for-sturm-liouville-operators/modified-wronskian-in-quasi-derivatives.md)
- [Lagrange identity at the endpoints](../boundary-data-for-sturm-liouville-operators/lagrange-identity-at-the-endpoints.md): the endpoint identity; the regular calculation below also gives it directly.
- [Derivative of a product of functions with values in a normed algebra](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Derivative of a difference](../../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/derivative-of-a-difference.md)
- [Interval integrability from continuity on the closed segment](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/interval-integrability-from-continuity-on-the-segment.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Bochner integral of a difference](../../../../harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integrating-a-difference.md)
- Mathlib, `Complex.conjCLE`: conjugation is continuous and real-linear.
- Mathlib, `intervalIntegral.integral_sub`: subtract the two interval integrals.

## Sources

- The result is derived here.
- Mathlib, [`Complex.conjCLE`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Basic.lean#L252-L255) and [`intervalIntegral.integral_sub`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L796-L798).
