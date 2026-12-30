# Absolutely continuous representative of an interval Sobolev function

Let $I=(a,b)$ with $-\infty\le a<b\le\infty$, and let $u\in W^{1,2}(I)$ be real-valued, with weak derivative $u'\in L^2(I)$. Then there is a function $\tilde u\colon I\to\mathbb R$ equal to $u$ almost everywhere on $I$ that is absolutely continuous on every compact subinterval of $I$ and satisfies

$$
\tilde u(y)-\tilde u(x)=\int_x^y u'(s)\,ds\qquad\text{for all }x,y\in I,
$$

the integral being oriented. The integral exists because $u'$ is integrable on every compact subinterval of $I$.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Weak partial derivative on an open set](../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [Absolutely continuous function on an interval](../absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)
- [Oriented interval integral](../../../integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Nikodym’s characterization by absolute continuity on coordinate lines](nikodym-characterization-on-coordinate-lines.md): in one dimension, on each open subinterval with compact closure in $I$.
- [Fundamental theorem of calculus for absolutely continuous functions](../fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): turns the almost-everywhere derivative into the increment formula.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): with exponents $2$ and $2$, $u'$ is integrable on compact subintervals.

## Expansion

- Formalize the representative, derived here.

## Sources

- Derived here.
