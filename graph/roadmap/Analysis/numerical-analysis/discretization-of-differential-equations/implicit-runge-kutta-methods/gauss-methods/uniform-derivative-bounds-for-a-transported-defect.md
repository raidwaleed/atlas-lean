# Uniform derivative bounds for a transported defect

Let $f:\mathbb R\times\mathbb R^d\to\mathbb R^d$ be smooth, and let $R(T,t,x)$ be the solution at $T$ starting from $x$ at time $t$ for $y'=f(t,y)$, whenever defined. Fix $p\ge1$ an integer and $t_0,y_0$. For each sufficiently small $h>0$ write $T_h=t_0+h$. Suppose $u_h$ is a $C^{p+1}$ curve on an open interval containing $[t_0,T_h]$, $u_h(t_0)=y_0$, and its derivatives of orders $1,\dots,p+1$ are bounded on $[t_0,T_h]$ independently of $h$.

For all sufficiently small $h$ the function

$$G_h(t)=\partial_3R(T_h,t,u_h(t))\bigl(u_h'(t)-f(t,u_h(t))\bigr)$$

is defined and $C^p$ on $[t_0,T_h]$. There is a constant $C$ independent of $h$ such that $|G_h^{(j)}(t)|\le C$ for $0\le j\le p$ and $t_0\le t\le T_h$.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [The differential of a nonlinear ODE with respect to its initial data](../../../../ordinary-differential-equations/dependence-on-initial-data/first-variation-of-a-nonautonomous-banach-ode.md): notation for the solution map and its partial derivatives.

## Proof depends on

- [The differential of a nonlinear ODE with respect to its initial data](../../../../ordinary-differential-equations/dependence-on-initial-data/first-variation-of-a-nonautonomous-banach-ode.md): openness of the solution domain and the formula for $\partial_2R$ in the first variation statement.
- [Smooth dependence on initial data](../../../../ordinary-differential-equations/dependence-on-initial-data/cont-diff-on-solutions.md): use the field $(1,f)$ with elapsed time as parameter.
- [Composition of continuously differentiable maps on sets](../../../../calculus-in-normed-spaces/smooth-maps/composition-on-sets.md)
- [Testing smoothness in each coordinate](../../../../calculus-in-normed-spaces/smooth-maps/coordinatewise-smoothness-in-finite-products/testing-smoothness-in-each-coordinate.md)
- [A continuous affine map is smooth](../../../../calculus-in-normed-spaces/smooth-maps/smoothness-of-affine-maps-and-coordinates/a-continuous-affine-map-is-smooth.md)
- [The derivative criterion for one more order on an open set](../../../../calculus-in-normed-spaces/smooth-maps/derivative-criterion-on-an-open-set.md)
- [Fréchet derivative of a composition](../../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)
- [Mean-value bound for a continuously differentiable Banach-valued path](../../../../calculus-in-normed-spaces/frechet-derivatives/directional-derivatives-on-banach-spaces/mean-value-bound-for-a-continuously-differentiable-path.md)
- [The partition formula for a derivative along a curve](../../../../calculus-in-normed-spaces/smooth-maps/fa-di-bruno-formula/the-partition-formula-for-a-derivative-along-a-c.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md)
- [Continuous maps on a compact space are bounded](../../../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md)

## Expansion

Use the mean-value bound to keep $(T_h,t,u_h(t))$ inside a fixed compact subset of the solution domain. Identify $G_h$ as the derivative of $t\mapsto R(T_h,t,u_h(t))$ and control derivatives of this composite through order $p+1$. No differentiation with respect to $h$ is needed.

## Sources

Derived here from the linked results.
