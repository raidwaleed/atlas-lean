# Almost sure divergence of consumption and assets when β(1 + r) ≥ 1

Consider the [income-fluctuation problem with i.i.d. earnings](iid-earnings-euler-inequality.md).
Assets have a strictly feasible borrowing floor $\underline a$ and no ceiling.
Utility $u$ is strictly increasing, strictly concave and continuously differentiable
on $(0,\infty)$, with $u'(0+)=+\infty$ and $u'(+\infty)=0$.
Suppose either

- $\beta R=1$ and $\min_S y<\max_S y$, with every state of positive probability under $\pi$; or
- $\beta R>1$, even if earnings are constant.

For every initial pair $(a_0,s_0)\in[\underline a,\infty)\times S$ and every
integrable optimum from that pair, almost surely

$$
\lim_{t\to\infty}u'(c_t)=0,\qquad
\lim_{t\to\infty}c_t=+\infty,\qquad
\lim_{t\to\infty}a_t=+\infty.
$$

## Depends on

- [Household with i.i.d. earnings and integrable optima](iid-earnings-euler-inequality.md)

## Proof depends on

- [Limits of scaled and unscaled marginal utility](limits-of-scaled-and-unscaled-marginal-utility.md)
- [A strictly increasing consumption policy on an unbounded asset domain](consumption-policy-on-unbounded-assets.md)
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Second Borel–Cantelli lemma for independent measurable sets](../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/second-borel-cantelli-lemma/measure-limsup-eq-one.md)

## Expansion

The four steps are short and need no further pages. For $\beta R>1$ the page on the supermartingale gives $u'(c_t)\to0$. For $\beta R=1$ the limit of $u'(c_t)$ is $0$: on the event where it is positive, consumption converges, hence cash converges by the strictly increasing continuous policy, which is impossible as the next earnings take two different values infinitely often, by the second Borel–Cantelli lemma. Then $c_t\to+\infty$ as $u'$ is a decreasing bijection of $(0,\infty)$, and $a_t\to+\infty$ as consumption is at most cash. The pages on the Euler inequality, the supermartingale and the policy are still planned; it remains to settle them.

## Sources

For non-degenerate i.i.d. earnings and $\beta R\ge1$:

- Asset divergence: [Jack Schechtman and Vera L. S. Escudero, *Some results on “an income fluctuation problem”* (Journal of Economic Theory 16(2), 1977, §3, pp. 151–166)][schechtmanEscudero1977income] (not read; unverified).
- Consumption divergence: [Gary Chamberlain and Charles A. Wilson, *Optimal Intertemporal Consumption under Uncertainty* (Review of Economic Dynamics 3(3), 2000, §4, pp. 365–395)][chamberlainWilson2000consumption] (not read; unverified).

The formulation for every integrable optimum and the extension to constant
earnings when $\beta R>1$ are derived here.

[schechtmanEscudero1977income]: https://doi.org/10.1016/0022-0531(77)90003-5
[chamberlainWilson2000consumption]: https://doi.org/10.1006/redy.2000.0098
