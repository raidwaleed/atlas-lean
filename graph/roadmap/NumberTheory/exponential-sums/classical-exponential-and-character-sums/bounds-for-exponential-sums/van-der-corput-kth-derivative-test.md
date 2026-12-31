# Van der Corput's k-th derivative test for exponential sums

Write $e(t) = e^{2\pi i t}$ for real $t$. There is an absolute constant $C$ with the following property. Let $k \ge 2$ be an integer and put $K = 2^{k-1}$. Let $a, b$ be real numbers with $b - a \ge 1$, let $\lambda > 0$ and $h \ge 1$, and let $f \colon [a, b] \to \mathbb{R}$ be $k$ times continuously differentiable. Suppose that $\lambda \le f^{(k)}(x) \le h \lambda$ for all $x \in [a, b]$, or that $\lambda \le -f^{(k)}(x) \le h \lambda$ for all $x \in [a, b]$. Then

$$
\Bigl| \sum_{a < n \le b} e(f(n)) \Bigr|
\le C \Bigl( h^{2/K} (b - a)\, \lambda^{1/(2K - 2)} + (b - a)^{1 - 2/K} \lambda^{-1/(2K - 2)} \Bigr) ,
$$

where the sum is over integers $n$. The constant $C$ does not depend on $k$, $a$, $b$, $\lambda$, $h$ or $f$.

## Expansion

The proof is by induction on $k$, and the case $k = 2$ follows from the second derivative test if $\lambda < 1$ and the interval contains at least two integers; otherwise the trivial bound is enough. Let $k \ge 3$. The inequality of Weyl and van der Corput bounds the square of the sum by a constant times $(b - a)^2/q$ plus $(b - a)/q$ times the total of the absolute values of the sums over $a < n \le b - r$ with phase $f(n + r) - f(n)$, for $1 \le r < q$, where $q \le b - a$ is a positive integer. The derivative of order $k - 1$ of this phase lies between $r\lambda$ and $hr\lambda$ up to the sign, so the case $k - 1$ applies to each of these sums. The choice of $q$ near $\lambda^{-1/(K-1)}$ gives the result; if this number is larger than $b - a$, or if $\lambda \ge 1$, the trivial bound is enough. The constants of the successive steps stay bounded. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Titchmarsh's book for the bound of an exponential sum by the derivative of order $k$ of its phase, compare the statement with it and give the place.

## Depends on

- [The additive character e(t)](../../exponential-sums-of-sequences-in-the-unit-interv/e-circ.md)

## Proof depends on

- [Second-derivative test for exponential sums](../../../diophantine-approximation/uniform-distribution-metric/square-roots-of-cubic-polynomials-modulo-one/norm-sum-exp-two-pi-i-le-of-iterated-der.md)

## Sources

- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, second edition, revised by D. R. Heath-Brown, Oxford University Press, 1986 (not read; unverified).
- S. W. Graham and G. Kolesnik, *Van der Corput's Method of Exponential Sums*, London Mathematical Society Lecture Note Series 126, Cambridge University Press, 1991 (not read; unverified).
