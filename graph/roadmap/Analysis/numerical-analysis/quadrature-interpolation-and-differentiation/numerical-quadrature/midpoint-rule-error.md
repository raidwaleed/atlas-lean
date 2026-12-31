# Error of the midpoint rule

Let $a < b$ and let $f : [a, b] \to \mathbb{R}$ have a continuous second derivative on $[a, b]$, with one-sided derivatives at the endpoints. Then there is $\xi \in (a, b)$ such that

$$\int_a^b f(x)\, dx - (b - a)\, f\Bigl(\frac{a + b}{2}\Bigr) = \frac{(b - a)^3}{24}\, f''(\xi).$$

See [Exactness of the midpoint rule for polynomials of degree at most one](midpoint-rule-exactness.md) for exactness through degree one.

## Proof sketch

Replace $f$ by its tangent line at the midpoint $c = (a + b)/2$, whose integral is $(b - a) f(c)$. At $x = c$ the remainder is $0$; for $x \ne c$ it is $\tfrac12 f''(\xi_x)(x - c)^2$ with $\xi_x$ strictly between $c$ and $x$. So the remainder divided by $\tfrac12(x - c)^2$ takes, off $c$, only values of $f''$ on $(a, b)$. These values form an interval, and the average with the weight $(x - c)^2$ lies in it, so it is $f''(\xi)$ for some $\xi \in (a, b)$. The integral of $\tfrac12(x - c)^2$ over $[a, b]$ is $\tfrac{(b - a)^3}{24}$.

## Sources

- D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics, University of Maryland, version of 4 January 2021, Section 6.1, the midpoint rule (6.4) and the derivation of its error ending in (6.6). <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
