# The Mittag-Leffler function $E_\alpha$ with $0 < \alpha < 1$ has infinitely many zeros, none of them real

Let $0 < \alpha < 1$, and let $E_\alpha$ be the entire function

$$
E_\alpha(z) = \sum_{k=0}^{\infty} \frac{z^k}{\Gamma(\alpha k + 1)} .
$$

Then the set $\{ z \in \mathbb C : E_\alpha(z) = 0 \}$ is infinite and contains no real number.

## Expansion

Write $E = E_\alpha$ and let $M(r)$ be the maximum of $|E(z)|$ over $|z| \le r$. The proof uses these two facts from other pages, linked below.

1. $\log M(r) / r^{1/\alpha} \to 1$ as $r \to \infty$.
2. There is a probability measure $\mu$ on $(0, \infty)$ with $E(-x) = \int e^{-x u} \, d\mu(u)$ for every $x \ge 0$.

*No real zeros.* For $x \ge 0$ the terms of the series of $E(x)$ are nonnegative and the first one is $1$, so $E(x) \ge 1$. By fact 2, $0 < E(-x) \le 1$ for $x \ge 0$. So $E > 0$ on $\mathbb R$.

*Infinitely many zeros.* Suppose that the set of zeros is finite.

(a) *A factorization.* The coefficients of $E$ are real, so $E(\overline z) = \overline{E(z)}$, and the zeros come in pairs of conjugate nonreal numbers with equal multiplicities. Let $P$ be the product of the factors $z - \zeta$ over the zeros $\zeta$ of $E$, each repeated according to its multiplicity, with $P = 1$ if there is none. Then $P$ is a polynomial with real coefficients and $P > 0$ on $\mathbb R$. The quotient $E / P$ extends to an entire function without zeros, so $E = P e^g$ with an entire function $g$. For real $x$ the number $e^{g(x)} = E(x) / P(x)$ is positive, so $\operatorname{Im} g(x) \in 2 \pi \mathbb Z$. By continuity $\operatorname{Im} g$ is constant on $\mathbb R$, say equal to $2 \pi q$ with $q \in \mathbb Z$. Replacing $g$ by $g - 2 \pi i q$, which does not change $e^g$, we may assume that $g$ is real on $\mathbb R$.

(b) *$g$ is a polynomial.* For all large $|z|$ we have $E(z) \ne 0$ and $|P(z)| \ge 1$. So by fact 1 there is $C > 0$ with $\operatorname{Re} g(z) = \log |E(z)| - \log |P(z)| \le C (1 + |z|)^{1/\alpha}$ for all large $|z|$. After enlarging $C$ this holds for all $z \in \mathbb C$, by the continuity of $g$. For $r > 0$, the Borel–Carathéodory inequality on the disc $|w| < 2 r$ gives

$$
|g(z)| \le 2 C (1 + 2 r)^{1/\alpha} + 3 |g(0)| \qquad (|z| = r) .
$$

So $g$ is a polynomial, and it has real coefficients, since it is real on $\mathbb R$.

(c) *$g$ has degree at most $1$.* Choose $K > 0$ with $m = \mu((0, K]) > 0$. For $x \ge 0$ fact 2 gives $m e^{-K x} \le E(-x) \le 1$. Hence

$$
|g(-x)| = |\log E(-x) - \log P(-x)| \le K x + |\log m| + |\log P(-x)| = O(x) \qquad (x \to \infty) ,
$$

because $\log P(-x) = O(\log x)$ as $x \to \infty$.

(d) *The contradiction.* By (c), $\log |E(z)| = \log |P(z)| + \operatorname{Re} g(z) \le C' (1 + |z|)$ for some $C' > 0$ and all $z$ with $E(z) \ne 0$. Since $M(r) \ge E(0) = 1$, this gives $\log M(r) \le C' (1 + r)$ for every $r > 0$. As $1/\alpha > 1$, it follows that $\log M(r) / r^{1/\alpha} \to 0$, against fact 1.

This is the proof, and it is not part of the statement.

- Source-check: look in Wiman's article for the zeros of $E_\alpha$ with $0 < \alpha < 1$, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [Order and type of the Mittag-Leffler function $E_{\alpha,\beta}$](order-and-type-of-the-mittag-leffler-function.md), for fact 1, with $\beta = 1$
- [Complete monotonicity of $E_\alpha(-x)$ for $0 < \alpha \le 1$](complete-monotonicity-of-the-mittag-leffler-function.md), for fact 2
- [Factorization of an entire function by its zeros and an exponential](../../../complex-analysis/entire-functions/interpolation-by-entire-functions/factorization-of-an-entire-function-by-its-zeros-and-an-exponential.md), for $E / P$, which has no zeros
- [Bounding modulus by the real part on a disc](../../../complex-analysis/cauchy-theory/the-borel-carath-odory-bound/bounding-modulus-by-the-real-part-on-a-disc.md)
- [An entire function of polynomial growth is a polynomial of bounded degree](../../../complex-analysis/entire-functions/liouville-type-theorems/an-entire-function-of-polynomial-growth-is-a-polynomial-of-bounded-degree.md)

## Sources

- A. Wiman, "Über die Nullstellen der Funktionen $E_a(x)$", Acta Mathematica 29 (1905), 217–234 (not read; unverified).
