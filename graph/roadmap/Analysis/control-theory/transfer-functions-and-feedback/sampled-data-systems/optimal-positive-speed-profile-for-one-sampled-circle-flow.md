# Optimal positive speed profile for one sampled circle flow

On $\mathbb T=\mathbb R/\mathbb Z$, consider the transport equation $u_t+v(x)u_x=0$ with a continuous, strictly positive, one-periodic velocity $v$. Its forward characteristic map at time $t$ sends $x(0)$ to $x(t)$ along $\dot x=v(x)$. The observation is the entire time-one map on the circle, not a prescribed displacement on the line.

Let $F$ be an orientation-preserving $C^1$ diffeomorphism of $\mathbb T$. For every integer $n$, take the derivative of $F^n$ using any increasing lift, with negative powers denoting iterates of the inverse and $(F^0)'=1$. Put

$$
D(F)=\sup_{n\in\mathbb Z,\ x\in\mathbb T}(F^n)'(x).
$$

There exists a velocity of the stated kind whose time-one map is $F$ if and only if $D(F) < \infty$. In that case

$$
V_F(x)=\sup_{n\in\mathbb Z}\frac{1}{(F^n)'(x)}
$$

is continuous, with $1\le V_F\le D(F)$ and $V_F(Fx)=F'(x)V_F(x)$. No equicontinuity of the iterate derivatives is assumed. The optimal ratio is

$$
\min_{v\ \mathrm{realizing}\ F}\frac{\max_{\mathbb T} v}{\min_{\mathbb T} v}=D(F).
$$

To specify a minimizing scale, set

$$
\rho_F(x)=\frac{1/V_F(x)}{\int_0^1 1/V_F(s)\,ds},\qquad H_F(x)=\int_0^x\rho_F(s)\,ds.
$$

The lift $H_F$ induces a circle diffeomorphism with $H_F F H_F^{-1}=R_\alpha$, where $R_\alpha(y)=y+\alpha\pmod 1$ and $\alpha\in[0,1)$ represents the rotation number of $F$ modulo one. For any $\omega>0$ with $\omega-\alpha\in\mathbb Z$, the multiple $v=\omega/\rho_F$ of $V_F$ realizes $F$ and attains the minimum.

## Depends on

- [Rotation number of a lift](../../../../Dynamics/low-dimensional-dynamics/linearization-of-circle-diffeomorphisms/has-rotation-number.md)
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md) and [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md) for the extrema of a speed profile.

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md), [Derivative of the inverse on the target](../../../calculus-in-normed-spaces/local-inversion/derivative-of-the-inverse.md) and [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md) for the travel-time coordinate.
- [The quantile function as a generalized inverse of the cdf](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md) and the interval-mass test for the Lipschitz bound on a single traversal of $[0,1]$.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) and [Arzelà–Ascoli for sequences](../../../../Topology/uniform-spaces/arzela-ascoli-for-sequences.md) for the averages of normalized lifts.
- [Infinite additive order detects density](../../../../Dynamics/topological-symbolic-dynamics/actions-orbits-and-limit-sets/dense-rotations-of-a-circle/infinite-additive-order-detects-density.md) for the irrational case.

## Related topics

- [Periodic orbits in circle order](../../../../Dynamics/low-dimensional-dynamics/circle-homeomorphisms/periodic-orbits-in-circle-order.md)
- [Herman's bounded-iterates criterion](../../../../Dynamics/low-dimensional-dynamics/linearization-of-circle-diffeomorphisms/recovering-the-top-derivative-in-the-bounded-iterate-conjugacy-criterion.md) and [Denjoy distortion and wandering intervals](../../../../Dynamics/low-dimensional-dynamics/linearization-of-circle-diffeomorphisms/denjoy-distortion.md)

## Expansion

Separate the coordinate obtained by averaging lifts from the differentiable coordinate built from $V_F$. For rational angles examine finite order. For irrational angles compare the oscillation of $\log V_F$ along a dense orbit, without assuming the supremum occurs at any finite iterate.

## Sources

The realization criterion and optimal profile are derived here. For the transport equation and its characteristic ODE: Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=37), University of Toronto APM346, snapshot of 7 June 2021, §2.1.1, (2.1.1)–(2.1.2), printed p. 27 (not read; unverified).
