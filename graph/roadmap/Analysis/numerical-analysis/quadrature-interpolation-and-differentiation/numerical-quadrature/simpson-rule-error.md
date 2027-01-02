# Error of Simpson's rule

Let $a < b$ and let $f : [a, b] \to \mathbb{R}$ have four continuous derivatives on $[a, b]$, with one-sided derivatives at the endpoints. Then there is $\xi \in (a, b)$ such that

$$\int_a^b f(x)\, dx - \frac{b - a}{6}\Bigl(f(a) + 4 f\Bigl(\frac{a + b}{2}\Bigr) + f(b)\Bigr) = -\frac{1}{90} \Bigl(\frac{b - a}{2}\Bigr)^5 f^{(4)}(\xi).$$

See [Exactness of Simpson's rule for polynomials of degree at most three](simpson-rule-exactness.md) for exactness through degree three.

## Proof sketch

With $c = (a + b)/2$, let $p_3$ be the polynomial of degree at most $3$ with $p_3 = f$ at $a, c, b$ and $p_3'(c) = f'(c)$. It differs from the quadratic interpolant at $a, c, b$ by a multiple of $(x - a)(x - c)(x - b)$, whose integral over $[a, b]$ vanishes, so Simpson's rule gives $\int_a^b p_3$. As in the [error of polynomial interpolation](../polynomial-and-spline-interpolation/interpolation-error-formula.md), fix $x \in [a, b]$ other than $a, c, b$ and choose $\lambda$ so that $y \mapsto f(y) - p_3(y) - \lambda (y - a)(y - c)^2 (y - b)$ vanishes at $x$. This function also vanishes at $a$, $c$ and $b$, and its derivative vanishes at $c$, so four applications of [Rolle's theorem](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/rolle-theorem.md) give $f(x) - p_3(x) = \frac{f^{(4)}(\eta_x)}{24}(x - a)(x - c)^2(x - b)$ with $\eta_x \in (a, b)$. The factor $(x - a)(x - c)^2(x - b)$ is at most $0$ on $[a, b]$, and off $a, c, b$ the quotient of $f - p_3$ by it takes only values of $f^{(4)}/24$ on $(a, b)$. These form an interval, so $\int_a^b (f - p_3)\,dx = \frac{f^{(4)}(\xi)}{24}\int_a^b (x - a)(x - c)^2(x - b)\,dx$ for some $\xi \in (a, b)$, and the last integral is $-\tfrac{4}{15}\bigl(\tfrac{b - a}{2}\bigr)^5$.

## Sources

- D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics, University of Maryland, version of 4 January 2021, Section 6.4.2, Simpson's quadrature (6.20), and Section 6.5.1, the error analysis (6.21)–(6.24). <https://www.math.umd.edu/~dlevy/resources/notes.pdf>

## Related topics

- [Error of Hermite interpolation](../polynomial-and-spline-interpolation/hermite-interpolation-error.md)
