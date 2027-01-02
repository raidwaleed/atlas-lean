# Lax entropy condition for scalar conservation laws

Let $f : \mathbb{R} \to \mathbb{R}$ be a function, the flux of the one-dimensional scalar conservation law $u_t + f(u)_x = 0$, and let $u_-, u_+ \in \mathbb{R}$ be the left and right values of a jump. Put

$$
s = \frac{f(u_+) - f(u_-)}{u_+ - u_-},
$$

the shock speed in the [Rankine–Hugoniot jump condition](rankine-hugoniot-jump-condition.md). The jump satisfies the *Lax entropy condition* if

$$
f'(u_-) > s > f'(u_+).
$$

Here $f'(v)$ is the derivative of $f$ at $v$, read as $0$ if $f$ is not differentiable at $v$. If $u_- = u_+$, then $s$ is read as $0$, and the condition fails.

## Remarks

The source's claims beyond the statement above.

*Shocks.* Let $f \in C^2(\mathbb{R})$ be strictly convex ($f''(u) > 0$ for all $u \in \mathbb{R}$), and let $u$ be a piecewise $C^1$ weak solution of $u_t + f(u)_x = 0$ with jump discontinuity across a $C^1$ curve $x = \gamma(t)$ having left and right traces $u_-(t) \ne u_+(t)$ and speed $s(t) = \dot{\gamma}(t) = (f(u_+(t)) - f(u_-(t))) / (u_+(t) - u_-(t))$. The shock satisfies the Lax entropy condition at time $t$ if the jump from $u_-(t)$ to $u_+(t)$ does, that is, if $f'(u_-(t)) > s(t) > f'(u_+(t))$. The condition selects physically admissible shocks by requiring characteristics on both sides to impinge into the discontinuity curve. Under strict convexity $f'' > 0$, it is equivalent to $u_-(t) > u_+(t)$.

*Oleinik's condition.* For general nonconvex $C^1$ fluxes and $u_- \ne u_+$, the oriented Oleinik E-condition requires that for every $u$ strictly between $u_-$ and $u_+$,

$$
\frac{f(u) - f(u_-)}{u - u_-} \ge s \ge \frac{f(u) - f(u_+)}{u - u_+},
$$

meaning that between $u_-$ and $u_+$ the graph of $f$ lies on or below the chord joining $(u_-, f(u_-))$ and $(u_+, f(u_+))$ when $u_- > u_+$, and on or above the chord when $u_- < u_+$.

## Sources

- [P. D. Lax, Hyperbolic systems of conservation laws II, *Comm. Pure Appl. Math.* 10 (1957), 537–566](https://doi.org/10.1002/cpa.3160100406), Section 2, pp. 544–545.
- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 3.4.1, pp. 142–143.
- [C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed., Springer, 2016](https://doi.org/10.1007/978-3-662-49451-6), Section 8.4, pp. 255–258.
