# Gaussian quadrature

Let $w$ be a [weight function](weight-functions-and-exactness/weight-function.md) on $[a, b]$ and $n \ge 0$ an integer. A [quadrature rule](quadrature-rule.md) on $[a, b]$ with $n + 1$ nodes $x_0, \dots, x_n$ and coefficients $A_0, \dots, A_n$, also called its weights,

$$\int_a^b f(x)\, w(x)\, dx \approx \sum_{i=0}^{n} A_i f(x_i),$$

is a *Gaussian quadrature* for the weight $w$ if

- the nodes are distinct and lie in $(a, b)$;
- the coefficients are those of the [interpolatory rule](interpolatory-quadrature.md) on these nodes, $A_i = \int_a^b w(x) \prod_{j \ne i} \frac{x - x_j}{x_i - x_j}\, dx$ for every $i$;
- there is a real polynomial $q$ of degree $n + 1$ that is [$w$-orthogonal](orthogonal-polynomial-for-a-weight.md) to the polynomials of degree at most $n$ and satisfies $q(x_i) = 0$ for every $i$.

Since $q$ has at most $n + 1$ zeros, the nodes are all the zeros of $q$.

## Remarks

A nonzero polynomial of degree $n + 1$ that is $w$-orthogonal to the polynomials of degree at most $n$ has $n + 1$ distinct zeros, all in $(a, b)$, by the [zeros of orthogonal polynomials](zeros-of-orthogonal-polynomials.md). This is not part of the formal statement.

## Sources

- D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics, University of Maryland, version of 4 January 2021, Section 6.7.1, Theorem 6.7, the paragraph after it, and the definition of Gaussian quadrature at the end of Section 6.7.2 before Theorem 6.12. <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
