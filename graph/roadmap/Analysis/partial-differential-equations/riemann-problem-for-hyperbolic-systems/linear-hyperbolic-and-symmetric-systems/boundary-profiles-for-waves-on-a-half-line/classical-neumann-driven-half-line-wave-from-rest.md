# Classical Neumann-driven half-line wave from rest

Let $c,T>0$ and let $q\colon\mathbb R\to\mathbb R$ be infinitely differentiable with compact support contained in $(0,T)$. Put

$$
u(x,t)=-c\int_0^{t-x/c}q(s)\,ds\qquad(x,t\in\mathbb R).
$$

Then $u$ has continuous partial derivatives up to order two on $[0,\infty)\times[0,\infty)$ and satisfies

$$
u_{tt}=c^2u_{xx}\ \text{on }[0,\infty)\times[0,\infty),\qquad u(x,0)=u_t(x,0)=0\ (x\ge0),\qquad u_x(0,t)=q(t)\ (t\ge0).
$$

It is the only real function on $[0,\infty)\times[0,\infty)$ with continuous partial derivatives up to order two that has these properties. It vanishes where $x\ge ct$, and $u_x(x,t)=q(t-x/c)$, $u_t(x,t)=-c\,q(t-x/c)$.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the control is infinitely differentiable.
- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): $\frac{d}{d\tau}\int_0^\tau q=q(\tau)$ for the continuous $q$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): for the partial derivatives of a function of $t-x/c$.
- [Shrinking-interval energy of a half-line wave with zero endpoint slope](../wave-uniqueness-on-spacetime-domains/shrinking-interval-energy-with-zero-endpoint-slope.md): applied to the difference of two solutions, which has zero data and zero endpoint slope.
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md): zero energy on a nondegenerate slice $[0,X-ct]$ with $X>x+ct$ forces the density to vanish almost everywhere there.
- [Integral of a nonnegative integrable function](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md): the energy of the continuous nonnegative density is its extended nonnegative integral.
- [Continuous functions equal almost everywhere for a measure of full support](../../../../../MeasureTheory/measures/regular-measures/supports-and-positivity-of-measures/equality-of-continuous-functions-almost-everywhere.md): the continuous density, equal to $0$ almost everywhere on that slice, vanishes everywhere on it.
- [A function with zero derivative within a closed interval is constant on that interval](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): a difference with $u_t=0$ and zero initial displacement vanishes.

## Expansion

- Formalize the existence and uniqueness, derived here.

## Related topics

- [Endpoint spatial derivative determines the missing profile of a half-line wave](endpoint-spatial-derivative-for-a-wave-on-a-half-line.md): the same formula under the profile description, for solutions that are twice continuously differentiable in the open quadrant.

## Sources

- Derived here.
