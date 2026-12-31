# A bounded separator detected by one event

On a probability space $(\Omega,\mathcal F,P)$ let $C$ be a norm-closed convex cone in real $L^1(P)$. Write $L^1_+$ for the classes nonnegative almost surely. Suppose $-L^1_+\subseteq C$ and $C\cap L^1_+=\{0\}$. For every measurable $A$ with $P(A)>0$ there is a measurable $Y:\Omega\to[0,1]$ such that

$$E[YX]\le 0\quad(X\in C),\qquad E[Y\mathbf1_A]>0.$$

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Closed cones as nonnegative-scalar submodules](../../../Analysis/convex-analysis-and-variations/convex-cones-polars-and-convex-topology/closed-and-proper-convex-cones/closed-cones-as-nonnegative-scalar-submodules.md): in the real normed space $L^1$, the cone contains zero and is closed under addition and nonnegative scaling.
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Indicator function of a set](../../../Algebra/algebraic-identities/indicator-one.md)
- [Essential supremum of a function](../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md)

## Proof depends on

- [Integral of a constant on a set](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): $\|\mathbf1_A\|_1=P(A)>0$. Thus $\mathbf1_A$ is a nonzero positive element and lies outside $C$.
- [Strict separation of a point from a closed convex set](../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/strict-separation-of-a-point-from-a-closed-convex-set.md): the stated orientation gives $f(\mathbf1_A)<u<f(X)$ for $X\in C$. Take $g=-f$; then $g(X)<-u<g(\mathbf1_A)$ and $-u>0$ since $0\in C$.
- [A map between seminormed spaces is linear and continuous if and only if it is linear and bounded](../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-iff-continuous.md): $g$ is bounded.
- [σ-finite measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md): one set of finite measure covers the space.
- [The dual of $L^1$ is $L^\infty$ for a σ-finite measure](../../../MeasureTheory/lp-spaces/duality-of-lp-spaces/dual-of-l1/l1-dual-sigma-finite.md): write $g(X)=E[WX]$ with $W\in L^\infty(P)$ real. All the products are integrable.
- [The quotient of almost everywhere strongly measurable functions](../../../MeasureTheory/lp-spaces/almost-everywhere-strongly-measurable-functions/the-quotient-of-almost-everywhere-strongly-measu.md): take a representative that is a pointwise limit of measurable simple functions.
- [Pointwise limits of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md): this representative is measurable.
- [Integral of a nonnegative integrable function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md): apply to $-W\mathbf1_{\{W<0\}}$, whose integral is nonpositive by the cone test below.
- [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md): the negative part of $W$ therefore vanishes almost surely.
- [A measurable representative with values in a prescribed set](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-representative-with-prescribed-range.md): choose a finite $b>0$ with $|W|\le b$ almost surely and take the representative in $[0,b]$ everywhere.
- [Homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md): divide by $b$ to obtain $Y$.

## Expansion

If some $X\in C$ had $g(X)>0$, then $g(tX)=t g(X)$ would exceed $-u$ for large $t>0$, although $tX\in C$. Hence $g\le0$ on $C$, whereas $g(\mathbf1_A)>0$. In particular $-\mathbf1_{\{W<0\}}\in C$, so $E[-W\mathbf1_{\{W<0\}}]\le0$. This is where the entire negative cone is needed. The eventual rescaling preserves strict positivity on the chosen event in the integral sense, not necessarily at every point of it.

## Sources

- The result is derived here.
