# Initial and final value rules for the one-sided z-transform

Let $x = (x_n)_{n \ge 0}$ be a sequence of complex numbers, and let

$$X(z) = \sum_{n \ge 0} x_n z^{-n}$$

be its [one-sided z-transform](../../z-transform-region-of-convergence-shift-and-convolution.md), defined at the complex numbers $z \ne 0$ at which the series converges absolutely.

1. **Initial value.** If the series converges absolutely at some $z_0 \ne 0$, then it converges absolutely at every $z$ with $|z| \ge |z_0|$, and $X(z) \to x_0$ as $|z| \to \infty$.
2. **Final value.** If $x_n \to L$ as $n \to \infty$, with $L \in \mathbb{C}$, then the series converges absolutely at every $z$ with $|z| > 1$, and $(z - 1) X(z) \to L$ as $z$ tends to $1$ through the real numbers $z > 1$.

## Expansion

*Initial value.* If $|z| \ge |z_0|$ and $n \ge 1$, then $|z|^{-n} \le \frac{|z_0|}{|z|}\, |z_0|^{-n}$, since $(|z_0|/|z|)^n \le |z_0|/|z|$. So the series converges absolutely at $z$, and

$$|X(z) - x_0| \le \sum_{n \ge 1} |x_n|\, |z|^{-n} \le \frac{|z_0|}{|z|} \sum_{n \ge 1} |x_n|\, |z_0|^{-n},$$

which tends to $0$ as $|z| \to \infty$.

*Final value.* A convergent sequence is bounded, so there is $M \ge 0$ with $|x_n| \le M$ for every $n$. For $|z| > 1$ the series $\sum_n M |z|^{-n}$ is a convergent geometric series, so $X(z)$ converges absolutely. Now let $z > 1$ be real and put $r = 1/z$, so that $0 < r < 1$ and $z - 1 = z(1 - r)$. Since $(1 - r) \sum_{n \ge 0} r^n = 1$,

$$(z - 1) X(z) - zL = z (1 - r) \sum_{n \ge 0} (x_n - L)\, r^n.$$

Let $\varepsilon > 0$, and choose $N$ with $|x_n - L| \le \varepsilon$ for every $n \ge N$. The right-hand side has modulus at most

$$z (1 - r) \sum_{n=0}^{N-1} |x_n - L| + z \varepsilon,$$

which tends to $\varepsilon$ as $z \to 1$. As $\varepsilon > 0$ was arbitrary, $(z - 1) X(z) - zL \to 0$, and $zL \to L$. This proof is not part of the statement.

- Source-check: look in the books of Jury and of Elaydi for the initial value theorem and the final value theorem of the z-transform, compare the statement and its hypotheses with them and give the places.

## Depends on

- [The z-transform: region of convergence, shifts and convolution](../../z-transform-region-of-convergence-shift-and-convolution.md)

## Proof depends on

- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)

## Sources

- E. I. Jury, *Theory and Application of the z-Transform Method*, Wiley, 1964 (not read; unverified).
- S. Elaydi, *An Introduction to Difference Equations*, 3rd ed., Springer, 2005 (not read; unverified).
