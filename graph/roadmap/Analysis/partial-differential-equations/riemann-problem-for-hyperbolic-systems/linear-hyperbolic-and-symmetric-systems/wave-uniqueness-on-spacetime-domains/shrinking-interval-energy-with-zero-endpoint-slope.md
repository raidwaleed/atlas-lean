# Shrinking-interval energy of a half-line wave with zero endpoint slope

Let $c>0$ and $X>0$, and let $u$ be a real function on $[0,\infty)\times[0,\infty)$ with continuous partial derivatives up to order two, satisfying $u_{tt}=c^2u_{xx}$ there and $u_x(0,t)=0$ for $0\le t\le X/c$. For $0\le t\le X/c$ put

$$
e(t)=\frac12\int_0^{X-ct}\bigl(u_t(x,t)^2+c^2u_x(x,t)^2\bigr)\,dx .
$$

Then $e$ is nonincreasing on $[0,X/c]$. In particular, if $u(x,0)=u_t(x,0)=0$ for $0\le x\le X$, then $e(t)=0$ for every $0\le t\le X/c$. At $t=X/c$ the interval is empty and $e(X/c)=0$.

## Depends on

- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): differentiates the integrand in $t$ on the fixed interval $[0,y]$; the integrand and its $t$-derivative are continuous on compact sets.
- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): the derivative in the moving upper limit $y=X-ct$.
- [Adding the two partial derivatives](../../../../calculus-in-normed-spaces/frechet-derivatives/geometry-and-regularity-of-first-derivatives/strict-differentiation-from-continuous-partials/adding-the-two-partial-derivatives.md): both partial derivatives of $G(t,y)=\frac12\int_0^y(u_t^2+c^2u_x^2)\,dx$ are jointly continuous, so $G$ is strictly differentiable.
- [Strict chain rule](../../../../calculus-in-normed-spaces/frechet-derivatives/strict-chain-rule/strict-chain-rule.md): combines the two derivatives along $y=X-ct$.
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): $u_{xt}=u_{tx}$.
- [Product rule for partial derivatives](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): $\partial_x(u_tu_x)=u_{tx}u_x+u_tu_{xx}$.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrates $\partial_x(u_tu_x)$ over $[0,X-ct]$.
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): a nonpositive derivative makes $e$ nonincreasing.

## Expansion

- Formalize the monotonicity, derived here.

## Sources

- Derived here.
