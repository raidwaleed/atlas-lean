# Von Mises' sufficient conditions for the maximum domains of attraction

Let $F$ be a [distribution function](../../convergence-of-measures/helly-s-selection-theorem/is-distribution-function.md) on $\mathbb{R}$, let $x_F = \sup\{x : F(x) < 1\} \in (-\infty, \infty]$, and write $\bar F = 1 - F$. Suppose that $F$ has a density $f$ near $x_F$: there are a real number $x_0 < x_F$ and a function $f : (x_0, x_F) \to [0, \infty)$ that is Lebesgue integrable on $[x, y]$ whenever $x_0 < x \le y < x_F$, with

$$F(y) - F(x) = \int_x^y f(u)\,du \qquad \text{for } x_0 < x \le y < x_F.$$

For $\alpha > 0$ let $\Phi_\alpha(x) = \exp(-x^{-\alpha})$ for $x > 0$ and $\Phi_\alpha(x) = 0$ for $x \le 0$, let $\Psi_\alpha(x) = \exp(-(-x)^{\alpha})$ for $x < 0$ and $\Psi_\alpha(x) = 1$ for $x \ge 0$, and let $\Lambda(x) = \exp(-e^{-x})$ for $x \in \mathbb{R}$.

1. If $x_F = \infty$ and $\dfrac{x\,f(x)}{\bar F(x)} \to \alpha$ as $x \to \infty$ for some $\alpha > 0$, then $F$ is in the [maximum domain of attraction](../distribution-functions/extreme-value-distributions/maxima-attraction.md) of $\Phi_\alpha$.
2. If $x_F < \infty$ and $\dfrac{(x_F - x)\,f(x)}{\bar F(x)} \to \alpha$ as $x \uparrow x_F$ for some $\alpha > 0$, then $F$ is in the maximum domain of attraction of $\Psi_\alpha$.
3. If $\bar F(x) \to 0$ as $x \uparrow x_F$ (which always holds when $x_F = \infty$), if $f$ is positive and differentiable on $(x_0, x_F)$, and if $\dfrac{f'(x)\,\bar F(x)}{f(x)^2} \to -1$ as $x \uparrow x_F$, then $F$ is in the maximum domain of attraction of $\Lambda$.

## Remarks

See [Gnedenko's characterization of maximum domains of attraction](gnedenko-max-domain-characterization.md) for conditions on $\bar F$ that are necessary and sufficient and that use no density.

In part 3 the condition $\bar F(x) \to 0$ cannot be left out when $x_F$ is finite. Let $F(x) = 0$ for $x < 0$, $F(x) = 1 - e^{-x}$ for $0 \le x < 1$ and $F(x) = 1$ for $x \ge 1$, so that $x_F = 1$. On $(0, 1)$ the density $f(x) = e^{-x}$ satisfies $f'\,\bar F/f^2 = -1$. But $F(t)^n \le (1 - e^{-1})^n$ for $t < 1$ and $F(t)^n = 1$ for $t \ge 1$, so limits of $F(b_n + a_n x)^n$ as $n \to \infty$ have no values other than $0$ and $1$, and $F$ is in no maximum domain of attraction. This is not part of the formal statement.

## Expansion

**Preparation.** Every $x < x_F$ has $\bar F(x) > 0$. The function $\bar F$ is absolutely continuous on compact subintervals of $(x_0, x_F)$, with derivative $-f$ almost everywhere, and it is bounded below by a positive number on each of them. So $\log \bar F$ is absolutely continuous there, and with $h = f/\bar F$ the fundamental theorem of calculus gives

$$\frac{\bar F(y)}{\bar F(x)} = \exp\Big(-\int_x^y h(u)\,du\Big) \qquad (x, y \in (x_0, x_F)), \qquad (1)$$

where $\int_x^y = -\int_y^x$ if $y < x$. In each of the three parts $\bar F(x) \to 0$ as $x \uparrow x_F$. For part 1 this holds because $F$ is a distribution function, and in part 3 it is assumed. In part 2 it follows from (1), because $h(u) \ge \frac{\alpha}{2}\,(x_F - u)^{-1}$ for $u$ near $x_F$, and the integral of the right-hand side up to $x_F$ diverges. By the intermediate value theorem there is therefore, for all large $n$, a point $u_n \in (x_0, x_F)$ with $\bar F(u_n) = 1/n$. Since $\bar F$ is nonincreasing and positive on $(-\infty, x_F)$, $u_n \to x_F$. By the criterion for a moving cutoff, for real $t_n$ and $0 \le \tau < \infty$,

$$n\,\bar F(t_n) \to \tau \quad \text{implies} \quad F(t_n)^n \to e^{-\tau}. \qquad (2)$$

The constants $a_n > 0$ and $b_n$ below are defined for all large $n$. For the other $n$ take $a_n = 1$ and $b_n = 0$.

**Part 1.** Let $x > 0$. For large $t$ the substitution $u = tv$ in (1) gives

$$\frac{\bar F(tx)}{\bar F(t)} = \exp\Big(-\int_1^x tv\,h(tv)\,\frac{dv}{v}\Big) \to \exp(-\alpha \log x) = x^{-\alpha} \qquad (t \to \infty),$$

because $tv\,h(tv) \to \alpha$ uniformly for $v$ between $1$ and $x$. Take $a_n = u_n$, which is positive for large $n$, and $b_n = 0$. Then $n\,\bar F(a_n x) = \bar F(u_n x)/\bar F(u_n) \to x^{-\alpha}$, and (2) gives $F(a_n x)^n \to \Phi_\alpha(x)$. If $x \le 0$, then $F(a_n x)^n \le F(a_n \varepsilon)^n \to \exp(-\varepsilon^{-\alpha})$ for every $\varepsilon > 0$, so $F(a_n x)^n \to 0 = \Phi_\alpha(x)$.

**Part 2.** Let $y > 0$. For small $s > 0$ the substitution $u = x_F - sv$ in (1) gives

$$\frac{\bar F(x_F - sy)}{\bar F(x_F - s)} = \exp\Big(-\int_y^1 sv\,h(x_F - sv)\,\frac{dv}{v}\Big) \to \exp(\alpha \log y) = y^{\alpha} \qquad (s \downarrow 0),$$

because $sv\,h(x_F - sv) \to \alpha$ uniformly for $v$ between $y$ and $1$. Take $a_n = x_F - u_n > 0$ and $b_n = x_F$. For $x < 0$ this gives, with $s = a_n$ and $y = -x$, that $n\,\bar F(b_n + a_n x) \to (-x)^{\alpha}$, and (2) gives $F(b_n + a_n x)^n \to \Psi_\alpha(x)$. If $x \ge 0$, then $F(b_n + a_n x) = 1$, because $F$ is $1$ on $(x_F, \infty)$ and is right-continuous.

**Part 3.** Here $f$ is continuous, so $\bar F' = -f$ on $(x_0, x_F)$. The function $a = \bar F/f = 1/h$ is positive and differentiable there, and

$$a'(t) = -1 - \frac{\bar F(t)\,f'(t)}{f(t)^2} \to 0 \qquad (t \uparrow x_F).$$

Let $r > 0$. As $t \uparrow x_F$, the interval $[t - r\,a(t),\, t + r\,a(t)]$ is contained in $(x_0, x_F)$ for all $t$ near $x_F$, and its left end tends to $x_F$:

- If $x_F = \infty$, the mean value theorem and $a' \to 0$ give $a(t)/t \to 0$, so $t - r\,a(t) \to \infty$.
- If $x_F < \infty$, then $a'$ is bounded near $x_F$, so $a(t)$ has a finite limit $c \ge 0$ as $t \uparrow x_F$. If $c$ were positive, $h = 1/a$ would be bounded near $x_F$, and by (1) $\bar F$ would not tend to $0$. So $c = 0$, and the mean value theorem gives $a(t) \le (x_F - t)\,\sup_{t < w < x_F} |a'(w)|$. Hence $a(t)/(x_F - t) \to 0$.

By the mean value theorem, $|a(t + v\,a(t))/a(t) - 1| \le r\,\sup\{|a'(w)| : t - r\,a(t) \le w < x_F\}$ for $|v| \le r$, and the right-hand side tends to $0$. Now let $x \in \mathbb{R}$ and $r > |x|$. The substitution $u = t + v\,a(t)$ in (1) gives

$$\frac{\bar F(t + x\,a(t))}{\bar F(t)} = \exp\Big(-\int_0^x \frac{a(t)}{a(t + v\,a(t))}\,dv\Big) \to e^{-x} \qquad (t \uparrow x_F).$$

Take $b_n = u_n$ and $a_n = a(u_n)$. Then $n\,\bar F(b_n + a_n x) \to e^{-x}$, and (2) gives $F(b_n + a_n x)^n \to \Lambda(x)$. This proof is not part of the statement.

- Source-check: look in de Haan and Ferreira's book for von Mises' conditions, compare the three parts with it and give the place.

## Depends on

- [Maximum domain of attraction](../distribution-functions/extreme-value-distributions/maxima-attraction.md)
- [Distribution function](../../convergence-of-measures/helly-s-selection-theorem/is-distribution-function.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [A moving cutoff for an IID maximum](../distribution-functions/iid-maximum/iid-maximum-tendsto-exp-neg-iff.md)
- [Almost-everywhere differentiation of an indefinite integral](../../../MeasureTheory/differentiation-of-measures/real-line-differentiation/ae-has-deriv-at-integral-iic.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Sources

- L. de Haan and A. Ferreira, *Extreme Value Theory: An Introduction*, Springer Series in Operations Research and Financial Engineering, Springer (2006), Chapter 1 (Limit Distributions and Domains of Attraction), <https://doi.org/10.1007/0-387-34471-3> (not read; unverified).
