# Exactness of the midpoint rule for polynomials of degree at most one

Let $a < b$ be real numbers. The midpoint rule on $[a, b]$ is the [quadrature rule](quadrature-rule.md) with the single node $(a + b)/2$ and the coefficient $b - a$. It is [exact](weight-functions-and-exactness/exactness-of-a-quadrature-rule.md) through degree $1$ for the constant weight $1$: for every real polynomial $p$ of degree at most $1$, the zero polynomial included,

$$(b - a)\, p\Bigl(\frac{a + b}{2}\Bigr) = \int_a^b p(x)\, dx.$$

See [Error of the midpoint rule](midpoint-rule-error.md) for functions with a continuous second derivative.

## Remarks

The equality is the case $f'' = 0$ of the error formula. This is not part of the formal statement.

## Sources

- D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics, University of Maryland, version of 4 January 2021, Section 6.1, the midpoint rule (6.4) and its error (6.6). <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
