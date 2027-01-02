# Collocation polynomials approximate the solution and its derivatives

Let $c_1,\dots,c_s\in[0,1]$ be distinct, let $f:\mathbb R\times\mathbb R^d\to\mathbb R^d$ be infinitely differentiable, and let $y$ be a solution of $y'=f(t,y)$ on $[t_0,t_0+H]$ with $y(t_0)=y_0$, where $H>0$. There are $h_0\in(0,H]$ and $C\ge0$ and, for every $h\in(0,h_0)$, a [collocation polynomial](polynomial-collocation-at-distinct-runge-kutta-nodes.md) $u_h$ for the step $h$ such that $u_h(t_0+c_ih)\to y_0$ as $h\to0$ for every $i$ and

$$
\max_{t_0\le t\le t_0+h}\bigl|u_h^{(k)}(t)-y^{(k)}(t)\bigr|\le C\,h^{s+1-k}\qquad(k=0,1,\dots,s).
$$

In particular every derivative of $u_h$ is bounded on $[t_0,t_0+h]$ uniformly in $h$.

## Depends on

- [Polynomial collocation at distinct Runge–Kutta nodes](polynomial-collocation-at-distinct-runge-kutta-nodes.md)

## Proof depends on

- [Collocation polynomial reconstruction and stage correspondence](collocation-polynomial-reconstruction-and-stage-correspondence.md)
- [Stage solutions near the initial state](stage-solutions-near-the-initial-state.md)
- [The conditions B(s) and C(s) determine a method with distinct nodes](collocation-methods-and-the-simplifying-conditions.md): the coefficients of the method are integrals of the Lagrange basis polynomials.
- [Lagrange interpolant](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant.md) and [Polynomial equality from agreement at distinct nodes](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/rational-interpolation-at-distinct-nodes-by-subr/polynomial-equality-at-distinct-nodes.md): interpolation at the nodes reproduces the Taylor polynomial of $y'$ of degree at most $s-1$.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): bounds $u_h-y$ by its derivative.
- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): the derivative of the collocation polynomial, which is an integral of the Lagrange basis polynomials.
- [Mean-value bound for a continuously differentiable Banach-valued path](../../../../calculus-in-normed-spaces/frechet-derivatives/directional-derivatives-on-banach-spaces/mean-value-bound-for-a-continuously-differentiable-path.md): for a Lipschitz constant of $f$ in the state on $[t_0,t_0+H]$ times a closed ball.
- [Taylor's theorem with the Lagrange remainder](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md): bounds the error of interpolating $y'$ at the nodes, together with the derivatives of that error.
- [Solutions of initial value problems with a $C^k$ right-hand side are $C^{k+1}$](../../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/solutions-of-c-k-equations-are-c-k-plus-one.md): the solution $y$ is infinitely differentiable.
- [Derivative errors for interpolation on a shrinking step](derivative-errors-for-interpolation-on-a-shrinking-step.md): take $v=y'$ and $m=k-1$ for $1\le k\le s$.
- [Absorption of collocation error at the nodes](absorption-of-collocation-error-at-the-nodes.md)
- [Iterated derivatives under scalar dilation](../../../../distributions/distributional-derivatives/weak-differentiation-on-the-real-line/iterated-derivatives-under-scalar-dilation.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): apply the pointwise real case to the translated variable.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md)
- [Continuous maps on a compact space are bounded](../../../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md)
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Continuity of the derivative on an open set](../../../../calculus-in-normed-spaces/local-inversion/continuity-of-the-derivative.md)
- [Fréchet derivative of a composition](../../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)
- [The linear part is the derivative](../../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-linear-and-affine-maps/the-linear-part-is-the-derivative.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Norm of an integral under a constant bound](../../../../harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integral-norm-under-a-constant-bound.md)
- [Lebesgue measure of a half-open interval](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md)

## Expansion

Check the bounds against the credited source, with an exact theorem and page. Use the branch through the initial state to fix a common ball for the numerical and exact nodal values. After absorbing the nodal error, differentiate the scaled interpolation basis for the slope discrepancy. Recover the value error by integration from $t_0$.

## Sources

The main result is derived here. The following source is credited for the subject only.

- E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff Problems*, 2nd edition, Springer, 1993, Section II.7, on the derivatives of the collocation polynomial (not read; unverified).
