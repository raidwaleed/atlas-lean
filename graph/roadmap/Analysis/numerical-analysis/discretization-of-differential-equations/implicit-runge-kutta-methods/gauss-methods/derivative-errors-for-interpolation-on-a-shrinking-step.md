# Derivative errors for interpolation on a shrinking step

Fix $s\ge1$ distinct nodes $c_1,\ldots,c_s\in[0,1]$ with Lagrange basis polynomials $\ell_j$. Let $v:[t_0,t_0+H]\to\mathbb R^d$ be $C^s$, where $H>0$. For $0<h\le H$ set

$$I_hv(t)=\sum_{j=1}^s \ell_j((t-t_0)/h)\,v(t_0+c_jh).$$

There is a constant $C$ independent of $h$ such that, for every $0\le m<s$,

$$\max_{t_0\le t\le t_0+h}|(I_hv)^{(m)}(t)-v^{(m)}(t)|\le C h^{s-m}.$$

Derivatives of $v$ at the two endpoints of its domain are one-sided.

## Depends on

- [Evaluated Lagrange basis polynomial](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-basis.md)
- [Lagrange interpolant](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant.md): interpolate each coordinate.
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [The Lagrange interpolant matches the function at the nodes](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant-at-node.md)
- [Polynomial equality from agreement at distinct nodes](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/rational-interpolation-at-distinct-nodes-by-subr/polynomial-equality-at-distinct-nodes.md)
- [Taylor's theorem with the Lagrange remainder](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md): apply separately to each coordinate of $v^{(m)}$, through degree $s-1-m$.
- [Iterated derivatives under scalar dilation](../../../../distributions/distributional-derivatives/weak-differentiation-on-the-real-line/iterated-derivatives-under-scalar-dilation.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): apply the pointwise real case to the translated variable.
- [Evaluating the formal derivative](../../../../calculus-in-normed-spaces/frechet-derivatives/differentiation-of-polynomial-functions/evaluating-the-formal-derivative.md)
- [A polynomial as a continuous function](../../../../../Topology/function-spaces/polynomial-functions-as-continuous-functions/a-polynomial-as-a-continuous-function.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md)
- [Continuous maps on a compact space are bounded](../../../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md)
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Expansion

Subtract the degree $s-1$ Taylor polynomial at the left endpoint. Bound derivatives of its remainder by Taylor's theorem applied to the derivatives, not by differentiating a pointwise error bound. Each derivative of a scaled basis polynomial costs a factor $h^{-1}$.

## Sources

Derived here from the linked interpolation and calculus results.
