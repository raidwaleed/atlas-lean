# A uniform exponential quotient comparison for integer scales

On the nonnegative real axis write $g$ for the [continuous extension](../mathematical-neuroscience/hodgkin-huxley-model/vtrap.md)

$$
g(0)=1, \qquad g(y)=\frac{y}{e^y-1} \quad (y > 0).
$$

For an integer $M\ge 1$ and a real $s\ge 0$ set

$$
R_M(s)=\frac{M}{\sum_{j=0}^{M-1}e^{2js}}.
$$

Uniformly in $M$ and $s$,

$$
1-Ms \le g(2Ms) \le R_M(s)=\frac{g(2Ms)}{g(2s)} \le 1.
$$

For $s > 0$ the same quotient is

$$
R_M(s)=\frac{M(e^{2s}-1)}{e^{2Ms}-1}
      =\frac{e^{2s}-1}{2s}\,g(2Ms).
$$

At $s=0$ the continuous value is $R_M(0)=1$. For $M=1$ one has $R_1(s)=1$ for every $s$.
The function $g$ is positive, is strictly decreasing on $(0,\infty)$, satisfies
$g(y)\ge 1-y/2$ for all $y\ge 0$, and tends to zero as $y\to\infty$.

## Depends on

- [The function $x/(e^x-1)$ extended by one at zero](../mathematical-neuroscience/hodgkin-huxley-model/vtrap.md)

## Proof depends on

- [Positivity of the extension](../mathematical-neuroscience/hodgkin-huxley-model/vtrap-pos.md)
- [Continuous differentiability of the extension](../mathematical-neuroscience/hodgkin-huxley-model/cont-diff-vtrap.md)
- [The derivative bound $g(y)/2\le -g'(y)$](../mathematical-neuroscience/hodgkin-huxley-model/half-vtrap-le-neg-deriv.md)
- [Mean value theorem for real functions](../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Closed form of a finite geometric sum](../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geom-sum-eq.md)
- [Linear lower bound for the exponential](../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md)
- [Growth of the real exponential at positive infinity](../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/tendsto-exp-at-top.md)

## Sources

- The uniform comparison is derived here. Mathlib's `Real.exp_le_two_add_div_two_sub` gives the exponential bound for $0\le y < 2$.
