# Scalar line integral with respect to arc length

Let $E$ be a real normed space, let $w:E\to\mathbb R$ and $\gamma:\mathbb R\to E$ be any functions, and let $a,b\in\mathbb R$. The scalar line integral of the weight $w$ along $\gamma$ from $a$ to $b$, with respect to arc length, is

$$
\int_a^b w(\gamma(t))\,\|\gamma'(t)\|\,dt,
$$

where $\gamma'(t)$ is the derivative of $\gamma:\mathbb R\to E$ at $t$, taken to be $0$ where it does not exist. The integral is a Lebesgue integral over the interval between $a$ and $b$, with a minus sign if $b < a$. It is $0$ when $a=b$, and it is given the value $0$ when the integrand is not integrable on this interval.

See [Scalar line integral along a straight segment](scalar-line-integral-along-a-segment.md) and [Scalar line integrals under a change of parameter](scalar-line-integral-under-a-change-of-parameter.md) for two results on this integral, and [Integrating a one-form along a path](line-integrals-of-differential-forms/integrating-a-one-form-along-a-path.md) for the integral that depends on the direction of the velocity.

## Remarks

For $a\le b$, a Banach space $E$, a curve $\gamma$ that is continuously differentiable on $[a,b]$, and $w=1$, the integral is the length of $\gamma$ on $[a,b]$: see [Length of a $C^1$ curve](length-of-a-curve/curve-length-eq-integral-norm-deriv.md). This is not part of the definition.

## Sources

- Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §9.2, Definition 9.2.14, p. 78.
