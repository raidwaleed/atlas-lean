# When condition B determines the output weights

Let $s,p\ge1$ be integers. Fix Runge–Kutta nodes $c_1,\ldots,c_s\in[0,1]$,
not necessarily distinct, and any real $s\times s$ stage matrix $A$.
Let $D$ be the set of distinct node values, $d=|D|$,
$r=\min(p,d)$, and let $J$ be any set of $r$ indices with distinct node values.
Write $\ell_j^J$ for the Lagrange basis polynomial for $c_j$ on these
selected nodes only. Set $w(x)=\prod_{v\in D}(x-v)$.

Prescribe arbitrary real weights $b_k$ for $k\notin J$. They extend to
a vector $b$ satisfying the simplifying condition $B(p)$ if and only if

$$
\int_0^1 w(x)q(x)\,dx=0
\quad\text{for every real polynomial }q\text{ of degree below }p-d,
$$

with no test required when $p\le d$. If they extend, the extension is
unique and is given by

$$
b_j=\int_0^1\ell_j^J(x)\,dx-\sum_{k\notin J}b_k\ell_j^J(c_k)
\qquad(j\in J).
$$

In particular, for distinct nodes $B(s)$ alone determines all the
weights, with $b_j=\int_0^1\ell_j(x)\,dx$. For $1\le p<s$, $B(p)$ leaves
$s-p$ weights free at distinct nodes. With a repeated node, $B(s)$
either has no solution or leaves at least one weight free. No condition
on the rows of $A$ is needed.

## Depends on

- [Runge–Kutta method with a general Butcher tableau](../runge-kutta-method.md)
- [Simplifying conditions B and C](simplifying-conditions-b-and-c.md)
- [Evaluated Lagrange basis polynomial](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-basis.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Degree from the largest exponent](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/degree-from-the-largest-exponent/statement.md)
- [Cardinality of a finite set](../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Quadrature rule](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/quadrature-rule.md)
- [Weight function](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/weight-functions-and-exactness/weight-function.md): use the constant weight one.
- [Exactness of a quadrature rule](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/weight-functions-and-exactness/exactness-of-a-quadrature-rule.md)
- [Exact Up To iff moments](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/exact-up-to-iff-moments.md)
- [Integrable eval mul weight](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/integrable-eval-mul-weight.md)
- [Additivity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Linear map](../../../../../Algebra/modules/linear-map.md)
- [Sum over a union of pairwise disjoint finite sets](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-bi-union.md)
- [A linear functional on polynomials of degree below s is a unique combination of values at s distinct nodes](../../../quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/linear-functionals-as-combinations-of-values-at-nodes.md): item 1 applied to the integral minus the prescribed evaluations.
- [Lagrange basis polynomials equal one at their own node](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-basis-self.md)
- [Lagrange basis polynomials vanish at the other nodes](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-basis-of-ne.md)
- [Lagrange interpolant](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant.md)
- [The Lagrange interpolant matches the function at the nodes](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant-at-node.md)
- [Polynomials of degree at most $d$ vanishing at $m$ distinct points form a space of dimension $\max(d+1-m,0)$](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/polynomials-of-bounded-degree-vanishing-at-given-points.md): the product description with degree bound $p-1$ and prescribed zeros $D$.
- [Interpolatory quadrature rules](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/interpolatory-quadrature.md)

## Expansion

Solve the first $r$ moment equations on the selected indices. When $p>d$,
subtract the interpolant on $D$ from each polynomial test. The residual
vanishes at every node, so the extra moments are conditions on the nodes,
not on the free weights.

For example, two copies of $1/2$ allow every pair of weights summing to
one for $B(2)$, while two copies of zero admit no such pair.

## Sources

The argument is derived here.
