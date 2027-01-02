# Absorption of collocation error at the nodes

Let $s\ge1$, let $c_1,\dots,c_s\in[0,1]$ be distinct with Lagrange basis $\ell_j$, and put $B=\max_{0\le x\le1}\sum_j|\ell_j(x)|$. Fix $h>0$, $t_i=t_0+c_i h$ and a field $f:\mathbb R\times\mathbb R^d\to\mathbb R^d$. Let $y$ be a $C^1$ solution of $y'=f(t,y)$ on $[t_0,t_0+h]$ and let $u$ be a collocation polynomial with $u(t_0)=y(t_0)$. Suppose, for $L\ge0$,

$$|f(t_i,u(t_i))-f(t_i,y(t_i))|\le L |u(t_i)-y(t_i)|\qquad(1\le i\le s).$$

Write $I_hy'$ for the degree at most $s-1$ interpolant of $y'$ at the $t_i$. If $hBL<1$, then

$$\max_i |u(t_i)-y(t_i)|\le \frac{h}{1-hBL}\max_{t_0\le t\le t_0+h}|I_hy'(t)-y'(t)|.$$

## Depends on

- [Polynomial collocation at distinct Runge–Kutta nodes](polynomial-collocation-at-distinct-runge-kutta-nodes.md)
- [Evaluated Lagrange basis polynomial](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-basis.md)
- [Lagrange interpolant](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant.md): interpolate each coordinate.
- [Lebesgue function](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/lebesgue-function.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [The Lagrange interpolant matches the function at the nodes](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant-at-node.md)
- [Polynomial equality from agreement at distinct nodes](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/rational-interpolation-at-distinct-nodes-by-subr/polynomial-equality-at-distinct-nodes.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Norm of an integral under a constant bound](../../../../harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integral-norm-under-a-constant-bound.md)
- [Lebesgue measure of a half-open interval](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md)
- [Continuous maps on a compact space are bounded](../../../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md)
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Expansion

Interpolate the difference between the collocation slopes and the exact slopes, bound it by $BL$ times the largest nodal error, then integrate to each node and move that error term to the left.

## Sources

Derived here from the linked interpolation and calculus results.
