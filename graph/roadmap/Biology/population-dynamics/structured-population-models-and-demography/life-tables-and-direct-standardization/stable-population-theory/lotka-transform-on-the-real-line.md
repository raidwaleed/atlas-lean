# Shape of the Lotka transform without an age cutoff

Let $\varphi\ge 0$ be measurable on $[0,\infty)$, not almost everywhere zero, with [all exponential moments finite](net-maternity-exponential-moments.md). Its [Lotka transform](../../matrix-population-models/char-fun.md)

$$
f(s)=\int_0^\infty e^{-sa}\varphi(a)\,da
$$

is continuous and strictly decreasing on $\mathbb R$, and

$$
\lim_{s\to-\infty}f(s)=+\infty,\qquad \lim_{s\to+\infty}f(s)=0.
$$

## Proof sketch

*Continuity.* For $|t-s|\le1$ and $a\ge0$ we have $0\le e^{-ta}\varphi(a)\le e^{-(s-1)a}\varphi(a)$, and the right side is integrable. So $f$ is continuous at $s$ by [dominated convergence](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md).

*Limit at $+\infty$.* For $s\ge0$ the integrands are at most $\varphi$, which is integrable, and [$e^{-sa}\to0$](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md) for every $a>0$. Dominated convergence gives $f(s)\to0$.

*Strict decrease.* Let $s<t$. The function $(e^{-sa}-e^{-ta})\varphi(a)$ is nonnegative, and [its integral is $f(s)-f(t)$](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md). If this were $0$, the function [would vanish almost everywhere](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md). As $e^{-sa}-e^{-ta}>0$ for $a>0$, $\varphi$ would be almost everywhere zero.

*Limit at $-\infty$.* Since $a\varphi(a)\le e^{a}\varphi(a)$, the integral $m=\int_0^\infty a\varphi(a)\,da$ is finite, and $m>0$ because $\varphi$ is not almost everywhere zero. From $e^{x}\ge x$ and the [monotonicity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md) we get $f(s)\ge-sm$, which tends to $+\infty$ as $s\to-\infty$.

## Related topics

- [Shape of the transform for a bounded reproductive span](../../matrix-population-models/char-fun-shape.md)

## Sources

- ATLAS, `library/Domains/Biology/Ecology/LotkaCharacteristicRoot.lean`, `charFun` and `IsNetMaternity.integrable_exp`, for the transform and moment condition (conventions only). The result without a last reproductive age is derived here.
