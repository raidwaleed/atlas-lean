# Exactness of Simpson's rule for polynomials of degree at most three

Let $a < b$ be real numbers. Simpson's rule on $[a, b]$ is the [quadrature rule](quadrature-rule.md) with the nodes $a$, $(a + b)/2$ and $b$ and the coefficients $\frac{b - a}{6}$, $\frac{4(b - a)}{6}$ and $\frac{b - a}{6}$. It is [exact](weight-functions-and-exactness/exactness-of-a-quadrature-rule.md) through degree $3$ for the constant weight $1$: for every real polynomial $p$ of degree at most $3$, the zero polynomial included,

$$\frac{b - a}{6}\Bigl(p(a) + 4 p\Bigl(\frac{a + b}{2}\Bigr) + p(b)\Bigr) = \int_a^b p(x)\, dx.$$

See [Error of Simpson's rule](simpson-rule-error.md) for functions with four continuous derivatives, and [Interpolatory quadrature rules](interpolatory-quadrature.md) for the rules built from an interpolant.

## Remarks

Simpson's rule is built from the interpolant of degree at most $2$ at its three nodes, and still integrates polynomials of degree $3$ exactly. The equality is the case $f^{(4)} = 0$ of the error formula. This is not part of the formal statement.

## Sources

- D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics, University of Maryland, version of 4 January 2021, Section 6.4.2, Simpson's quadrature (6.20), and Section 6.5.1, the error analysis (6.21)–(6.24). <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
