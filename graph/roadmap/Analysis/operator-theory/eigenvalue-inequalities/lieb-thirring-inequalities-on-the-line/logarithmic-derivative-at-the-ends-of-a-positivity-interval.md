# Logarithmic derivative at the ends of a positivity interval

Let $p>1$, let $0\le W\in L^p(\mathbb R)$ and let $u$ be the continuous representative of a real weak eigenvector at $-k^2$, with $k>0$. Let $(a,b)$ be a maximal open interval where $u>0$, with possibly infinite ends. Then $w=u'/u$ is locally absolutely continuous there, with $w'=k^2-W-w^2$ almost everywhere, and

$$\lim_{x\downarrow a}w(x)=\begin{cases}+\infty&a> -\infty,\\ k&a=-\infty,\end{cases}
\qquad \lim_{x\uparrow b}w(x)=\begin{cases}-\infty&b<+\infty,\\ -k&b=+\infty.\end{cases}$$

## Depends on

- [Weak eigenvectors and moments of negative eigenvalues on the line](weak-eigenvectors-and-spectral-moments-on-the-line.md)
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)

## Proof depends on

- [Local regularity of a weak eigenvector on the line](local-regularity-of-a-weak-eigenvector-on-the-line.md)
- [Sturm–Liouville initial data at an interior point](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/initial-data-at-an-interior-point.md): uniqueness with unit leading coefficient and weight, potential $-W$ and energy $-k^2$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Product rule in integral form](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/add-integral-mul-add-integral.md)
- [Derivative of a product of functions with values in a normed algebra](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the pointwise statement over the reals.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Continuous maps on a compact space are bounded](../../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md)
- [Absolute continuity of a Lipschitz map on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-of-a-lipschitz-map-on-an-interval.md)
- [Derivative of the real exponential](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/green-functions-for-dirichlet-problems/real-exponential-derivative.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Integral of a decaying exponential on a half-line](../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/integral-of-a-decaying-exponential-on-a-half-line.md)
- [Integral of a decaying exponential kernel](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/integral-exp-neg-mul-sub.md)
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): exhaust the line to make the potential norm on the tail small.

## Expansion

At a finite endpoint exclude simultaneous vanishing of $u,u'$. On a positive right tail first estimate $u'+ku$ using the supremum of $u$ on that tail. Then bound the supremum by a fixed multiple of the value at its initial point before dividing. Reflect for the left tail.

## Sources

Derived here for the stated weak eigenvector problem on the line.
